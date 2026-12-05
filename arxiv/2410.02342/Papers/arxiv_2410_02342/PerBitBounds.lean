module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Tolga M. Duman, "Capacity
   Bounds for the Poisson-Repeat Channel", arXiv:2410.02342 (v1),
   https://arxiv.org/abs/2410.02342. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02342.SideInfoBounds

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Per-Bit and Combined Repetition Conditioning Bounds for the Poisson-Repeat Channel

Formalizes the PRC instantiations of Section IV (and the combined conditioning of Section V) of
Mohammad Kazemi and Tolga M. Duman, *Capacity Bounds for the Poisson-Repeat Channel*
(`arXiv:2410.02342v1`):

- **General pattern-event conditioning $Ch_\lambda(L, E)$** (`prcPatternConditionedChannel`,
  `prcPatternComplementChannel`, `prcBlockMutualInfo_eq_mix_sub_condMutualInfoSideInfo`):
  instantiates the side-information identity `\eqref{new1}` and the lower/upper bounds
  `\eqref{new2}`–`\eqref{new6}` on any finite repetition-pattern event
  $E \subseteq \mathbb{N}^L$.
- **Per-bit repetition conditioning ($Ch_\lambda(L, r \le r_m)$, Section IV,
  Eqs. `\eqref{new2}`, `\eqref{new3}`, `\eqref{new4}`, `\eqref{new60}`, `\eqref{new6}`,
  lines 324–374)**:
  - The finite set of per-bit bounded repetition patterns
    $\mathcal{E}_{\mathrm{bit}}(L, r_m) = \{r : \mathrm{Fin}\,L \to \mathbb{N} \mid \forall i,
    r_i \le r_m\}$ (`prcPerBitFinset`), whose probability under `prcPatternPMF lam L` equals
    $F(r_m; \lambda)^L$ (`prcPatternPMF_sum_perBitFinset`).
  - The per-bit conditioned finite-output channel
    $Ch_\lambda(L, r \le r_m) : \mathrm{DiscreteChannel}\,(\mathrm{Fin}\,L \to \mathrm{Bool})\,
    (\mathrm{BoundedBitWord}\,(L r_m))$ (`prcPerBitTruncatedChannel`).
  - **Equations `\eqref{new2}`, `\eqref{new3}` (repaired with $1/L$), `\eqref{new4}`,
    `\eqref{new60}` (repaired with $1/L$), and `\eqref{new6}` (repaired with $1/L$)**:
    $$C_V \ge \frac{1}{L} F(r_m; \lambda)^L f(Ch_\lambda(L, r \le r_m)) -
      \frac{1}{L} H_b(F(r_m; \lambda)^L),$$
    $$C_\lambda \le C_V \le \frac{1}{L} F(r_m; \lambda)^L f(Ch_\lambda(L, r \le r_m)) +
      1 - F(r_m; \lambda)^L$$
    (`prcBlockMutualInfo_ge_perBitTruncated`, `prcAuxCapacity_ge_perBitTruncated`,
    `prcBlockMutualInfo_le_perBitTruncated`, `prcAuxCapacity_le_perBitTruncated_at_input`,
    `prcAuxCapacity_le_perBitTruncated`, `prcCapacity_le_perBitTruncated`).
- **Combined per-bit and output-length repetition conditioning
  ($Ch_\lambda(L, r \le r_m, R \le R_m)$, Section IV Eqs. `\eqref{new2}`–`\eqref{new6}` and
  Section V lines 509–519)**:
  - `prcCombinedFinset`, `prcCombinedProb`, `prcCombinedTruncatedChannel`,
    `prcAuxCapacity_ge_combinedTruncated`, `prcAuxCapacity_le_combinedTruncated_at_input`,
    `prcAuxCapacity_le_combinedTruncated`, `prcCapacity_le_combinedTruncated`.

## Main declarations

- `Papers.arxiv_2410_02342.prcPatternConditionedChannel`,
  `Papers.arxiv_2410_02342.prcPatternComplementChannel`,
  `Papers.arxiv_2410_02342.prcBlockChannel_eq_mix_patternConditioned`,
  `Papers.arxiv_2410_02342.prcBlockMutualInfo_eq_mix_sub_condMutualInfoSideInfo`,
  `Papers.arxiv_2410_02342.prcPerBitFinset`,
  `Papers.arxiv_2410_02342.prcPatternPMF_sum_perBitFinset`,
  `Papers.arxiv_2410_02342.prcPerBitTruncatedChannel`,
  `Papers.arxiv_2410_02342.prcBlockMutualInfo_ge_perBitTruncated`,
  `Papers.arxiv_2410_02342.prcAuxCapacity_ge_perBitTruncated`,
  `Papers.arxiv_2410_02342.prcBlockMutualInfo_le_perBitTruncated`,
  `Papers.arxiv_2410_02342.prcAuxCapacity_le_perBitTruncated_at_input`,
  `Papers.arxiv_2410_02342.prcAuxCapacity_le_perBitTruncated`,
  `Papers.arxiv_2410_02342.prcCapacity_le_perBitTruncated`.
- `Papers.arxiv_2410_02342.prcCombinedFinset`,
  `Papers.arxiv_2410_02342.prcCombinedProb`,
  `Papers.arxiv_2410_02342.prcCombinedTruncatedChannel`,
  `Papers.arxiv_2410_02342.prcAuxCapacity_ge_combinedTruncated`,
  `Papers.arxiv_2410_02342.prcAuxCapacity_le_combinedTruncated_at_input`,
  `Papers.arxiv_2410_02342.prcAuxCapacity_le_combinedTruncated`,
  `Papers.arxiv_2410_02342.prcCapacity_le_combinedTruncated`.

## Source correspondence

In `Mohammad_ISIT_2023_v13.tex` (`arXiv:2410.02342v1`):
- Section IV, Eq. `\eqref{new1}` (lines 330–338):
  `prcPatternConditionedChannel`, `prcPatternComplementChannel`,
  `prcBlockChannel_eq_mix_patternConditioned`,
  `prcBlockMutualInfo_eq_mix_sub_condMutualInfoSideInfo`.
- Section IV, Eqs. `\eqref{new2}`–`\eqref{new6}` (lines 339–374):
  `prcPerBitFinset`, `prcPatternPMF_sum_perBitFinset`, `prcPerBitTruncatedChannel`,
  `prcBlockMutualInfo_ge_perBitTruncated`, `prcAuxCapacity_ge_perBitTruncated`,
  `prcBlockMutualInfo_le_perBitTruncated`, `prcAuxCapacity_le_perBitTruncated_at_input`,
  `prcAuxCapacity_le_perBitTruncated`, `prcCapacity_le_perBitTruncated`.
- Section IV, Eqs. `\eqref{new2}`–`\eqref{new6}` & Section V, lines 509–519:
  `prcCombinedFinset`, `prcCombinedProb`, `prcCombinedTruncatedChannel`,
  `prcAuxCapacity_ge_combinedTruncated`, `prcAuxCapacity_le_combinedTruncated_at_input`,
  `prcAuxCapacity_le_combinedTruncated`, `prcCapacity_le_combinedTruncated`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Nat Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2410_02342

private lemma summable_toReal_pmf {α : Type*} (μ : PMF α) :
    Summable fun a : α ↦ (μ a).toReal :=
  ENNReal.summable_toReal (f := fun a : α ↦ μ a) (by simp [μ.tsum_coe])

private lemma hasSum_one_toReal_pmf {α : Type*} (μ : PMF α) :
    HasSum (fun a : α ↦ (μ a).toReal) 1 := by
  have hsum := summable_toReal_pmf μ
  have htot : (∑' a : α, (μ a).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a ↦ μ.apply_ne_top a), μ.tsum_coe, ENNReal.toReal_one]
  exact htot ▸ hsum.hasSum

/-! ### General pattern-conditioned PRC channels $Ch_\lambda(L, E)$ -/

section PatternConditionedPRC

/-- The finite-set probability $P(Z^L \in E) = \sum_{r \in E} P(Z^L = r)$ of a repetition-pattern
event `E : Finset (Fin L → ℕ)` under `prcPatternPMF lam L`. -/
def prcEventProb (lam : ℝ≥0) (L : ℕ) (E : Finset (Fin L → ℕ)) : ℝ :=
  ∑ r ∈ E, (prcPatternPMF lam L r).toReal

/-- Definitional unfolding of `prcEventProb`. -/
lemma prcEventProb_def (lam : ℝ≥0) (L : ℕ) (E : Finset (Fin L → ℕ)) :
    prcEventProb lam L E = ∑ r ∈ E, (prcPatternPMF lam L r).toReal := rfl

/-- For every repetition pattern `r : Fin L → ℕ`, `(prcPatternPMF lam L 0).toReal > 0`. -/
theorem toReal_prcPatternPMF_zero_pos (lam : ℝ≥0) (L : ℕ) :
    0 < (prcPatternPMF lam L 0).toReal := by
  rw [toReal_prcPatternPMF_apply]
  refine Finset.prod_pos fun i _ ↦ ?_
  simp only [Pi.zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
  exact Real.exp_pos _

/-- If the all-zero pattern `0 : Fin L → ℕ` belongs to `E`, then `0 < prcEventProb lam L E` for all
`lam : ℝ≥0`. -/
theorem prcEventProb_pos_of_zero_mem (lam : ℝ≥0) (L : ℕ) {E : Finset (Fin L → ℕ)}
    (h0 : (0 : Fin L → ℕ) ∈ E) :
    0 < prcEventProb lam L E := by
  rw [prcEventProb_def]
  exact lt_of_lt_of_le (toReal_prcPatternPMF_zero_pos lam L)
    (Finset.single_le_sum (f := fun r : Fin L → ℕ ↦ (prcPatternPMF lam L r).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) h0)

/-- For any `E : Finset (Fin L → ℕ)`, `prcEventProb lam L E ≤ 1`. -/
theorem prcEventProb_le_one (lam : ℝ≥0) (L : ℕ) (E : Finset (Fin L → ℕ)) :
    prcEventProb lam L E ≤ 1 := by
  rw [prcEventProb_def]
  have h1 := hasSum_one_toReal_pmf (prcPatternPMF lam L)
  exact h1.summable.sum_le_tsum E (fun _ _ ↦ ENNReal.toReal_nonneg) |>.trans_eq h1.tsum_eq

/-- Every `E : Finset (Fin L → ℕ)` has `HasSum` equal to `prcEventProb lam L E` on the coercion
`(E : Set (Fin L → ℕ))`. -/
lemma hasSum_prcPatternPMF_finset (lam : ℝ≥0) (L : ℕ) (E : Finset (Fin L → ℕ)) :
    HasSum (fun r : (E : Set (Fin L → ℕ)) ↦ (prcPatternPMF lam L r.1).toReal)
      (prcEventProb lam L E) := by
  rw [prcEventProb_def, ← Finset.sum_coe_sort E (fun r ↦ (prcPatternPMF lam L r).toReal)]
  exact hasSum_fintype _

/-- The normalized repetition-pattern distribution on `E : Finset (Fin L → ℕ)` conditioned on
$Z^L \in E$. -/
def prcConditionedPatternPMF (lam : ℝ≥0) (L : ℕ) (E : Finset (Fin L → ℕ))
    (hq : 0 < prcEventProb lam L E) : PMF (E : Set (Fin L → ℕ)) :=
  restrictedPMF (prcPatternPMF lam L) (E : Set (Fin L → ℕ)) hq
    (hasSum_prcPatternPMF_finset lam L E)

/-- The pattern-event conditioned finite-output discrete memoryless channel
$Ch_\lambda(L, E) : \mathrm{DiscreteChannel}\,(\mathrm{Fin}\,L \to \mathrm{Bool})\,
(\mathrm{BoundedBitWord}\,R_m)$ obtained by conditioning the repetition pattern $Z^L$ on a finite
pattern set `E : Finset (Fin L → ℕ)` whose patterns all have total length $\sum_i r_i \le R_m$. -/
def prcPatternConditionedChannel (lam : ℝ≥0) (L R_m : ℕ) (E : Finset (Fin L → ℕ))
    (hq : 0 < prcEventProb lam L E) (hlen : ∀ r ∈ E, (∑ i : Fin L, r i) ≤ R_m) :
    DiscreteChannel (Fin L → Bool) (BoundedBitWord R_m) :=
  fun x ↦ (prcConditionedPatternPMF lam L E hq).map fun r ↦
    ⟨prcRepeatWord L x r.1, by rw [length_prcRepeatWord]; exact hlen r.1 r.2⟩

/-- Embedding `prcPatternConditionedChannel` from `BoundedBitWord R_m` into `List Bool` via
`Subtype.val` preserves `countableChannelMutualInfo` (`= channelMutualInfo`). -/
theorem countableChannelMutualInfo_map_val_prcPatternConditionedChannel (lam : ℝ≥0) (L R_m : ℕ)
    (E : Finset (Fin L → ℕ)) (hq : 0 < prcEventProb lam L E)
    (hlen : ∀ r ∈ E, (∑ i : Fin L, r i) ≤ R_m) (p : PMF (Fin L → Bool)) :
    countableChannelMutualInfo p
        (fun x ↦ (prcPatternConditionedChannel lam L R_m E hq hlen x).map Subtype.val) =
      channelMutualInfo p (prcPatternConditionedChannel lam L R_m E hq hlen) := by
  set W_fin := prcPatternConditionedChannel lam L R_m E hq hlen
  set W_list : DiscreteChannel (Fin L → Bool) (List Bool) := fun x ↦ (W_fin x).map Subtype.val
  have hval_apply : ∀ (μ : PMF (BoundedBitWord R_m)) (y : List Bool),
      (μ.map Subtype.val y).toReal =
        if hy : y.length ≤ R_m then (μ ⟨y, hy⟩).toReal else 0 := fun μ y ↦ by
    classical
    by_cases hy : y.length ≤ R_m
    · simp only [hy, ↓reduceDIte]
      have h1 : μ.map Subtype.val y = μ ⟨y, hy⟩ := by
        rw [PMF.map_apply, tsum_eq_single (⟨y, hy⟩ : BoundedBitWord R_m)]
        · simp
        · intro b hb
          have hne : y ≠ b.1 := fun hEq ↦ hb (Subtype.ext hEq.symm)
          simp [hne]
      rw [h1]
    · simp only [hy, ↓reduceDIte]
      have h1 : μ.map Subtype.val y = 0 := by
        rw [PMF.map_apply]
        have hne : ∀ b : BoundedBitWord R_m, y ≠ b.1 := fun b hEq ↦ hy (hEq ▸ b.2)
        simp [hne]
      simp [h1]
  have hout : channelOutputPMF p W_list = (channelOutputPMF p W_fin).map Subtype.val := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
  have hterm_in : ∀ y : BoundedBitWord R_m,
      outputInfoTerm p W_list y.1 = outputInfoTerm p W_fin y := fun y ↦ by
    rw [outputInfoTerm_def, outputInfoTerm_def, hout,
      hval_apply (channelOutputPMF p W_fin) y.1]
    simp only [y.2, ↓reduceDIte]
    congr 2
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [hval_apply (W_fin x) y.1]
      simp only [y.2, ↓reduceDIte]
  have hterm_out : ∀ y : ↑{y : List Bool | y.length ≤ R_m}ᶜ,
      outputInfoTerm p W_list y.1 = 0 := fun y ↦ by
    have hy : ¬ y.1.length ≤ R_m := y.2
    rw [outputInfoTerm_eq_sum_logb]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [hval_apply (W_fin x) y.1]
    simp only [hy, ↓reduceDIte, mul_zero, zero_mul]
  rw [← countableChannelMutualInfo_eq_channelMutualInfo p W_fin,
    countableChannelMutualInfo_def, countableChannelMutualInfo_def]
  have hsum := summable_outputInfoTerm p W_list
  let e : {y : List Bool | y.length ≤ R_m} ⊕ ↑{y : List Bool | y.length ≤ R_m}ᶜ ≃ List Bool :=
    by classical exact Equiv.Set.sumCompl {y : List Bool | y.length ≤ R_m}
  rw [← e.tsum_eq (outputInfoTerm p W_list),
    Summable.tsum_sum (f := fun z ↦ outputInfoTerm p W_list (e z))
      ((hsum.comp_injective e.injective).comp_injective Sum.inl_injective)
      ((hsum.comp_injective e.injective).comp_injective Sum.inr_injective)]
  have hr : (∑' y : ↑{y : List Bool | y.length ≤ R_m}ᶜ,
      outputInfoTerm p W_list (e (Sum.inr y))) = 0 := by
    have h0 : ∀ y : ↑{y : List Bool | y.length ≤ R_m}ᶜ,
        outputInfoTerm p W_list (e (Sum.inr y)) = 0 := fun y ↦ hterm_out y
    simp [h0]
  rw [hr, add_zero]
  exact tsum_congr fun y : BoundedBitWord R_m ↦ hterm_in y

/-- Sub-channel dominance for `prcPatternConditionedChannel`: for every input `x : Fin L → Bool`
and output word `y : List Bool`,
`prcEventProb lam L E *
((prcPatternConditionedChannel lam L R_m E hq hlen x).map Subtype.val y).toReal
≤ (prcBlockChannel lam L x y).toReal`. -/
theorem prcEventProb_mul_prcPatternConditionedChannel_le (lam : ℝ≥0) (L R_m : ℕ)
    (E : Finset (Fin L → ℕ)) (hq : 0 < prcEventProb lam L E)
    (hlen : ∀ r ∈ E, (∑ i : Fin L, r i) ≤ R_m) (x : Fin L → Bool) (y : List Bool) :
    prcEventProb lam L E *
        (((prcPatternConditionedChannel lam L R_m E hq hlen x).map Subtype.val) y).toReal ≤
      (prcBlockChannel lam L x y).toReal := by
  classical
  have hmap : (prcPatternConditionedChannel lam L R_m E hq hlen x).map Subtype.val =
      (prcConditionedPatternPMF lam L E hq).map (fun r : (E : Set (Fin L → ℕ)) ↦
        prcRepeatWord L x r.1) := by
    rw [prcPatternConditionedChannel, PMF.map_comp]; rfl
  rw [hmap, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun r _ ↦ by
      split_ifs <;>
        [exact (prcConditionedPatternPMF lam L E hq).apply_ne_top r; exact ENNReal.zero_ne_top],
    Finset.mul_sum]
  refine le_trans (le_of_eq (b := ∑ r ∈ E,
      (if y = prcRepeatWord L x r then prcPatternPMF lam L r else 0).toReal) ?_) ?_
  · rw [← Finset.sum_coe_sort E]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hy
    · dsimp [prcConditionedPatternPMF]
      rw [toReal_restrictedPMF_apply, mul_div_cancel₀ _ hq.ne']
    · simp
  rw [prcBlockChannel_apply, PMF.map_apply,
    ENNReal.tsum_toReal_eq fun r ↦ by
      split_ifs <;> [exact (prcPatternPMF lam L).apply_ne_top r; exact ENNReal.zero_ne_top]]
  have hsum : Summable fun r : Fin L → ℕ ↦
      (if y = prcRepeatWord L x r then prcPatternPMF lam L r else 0).toReal :=
    Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
      (fun r ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_toReal_pmf (prcPatternPMF lam L))
  convert hsum.sum_le_tsum E fun _ _ ↦ ENNReal.toReal_nonneg

/-- The complement `(E : Set (Fin L → ℕ))ᶜ` has `HasSum` equal to `1 - prcEventProb lam L E`
under `prcPatternPMF lam L`. -/
lemma hasSum_prcPatternPMF_compl (lam : ℝ≥0) (L : ℕ) (E : Finset (Fin L → ℕ)) :
    HasSum (fun r : ↑(E : Set (Fin L → ℕ))ᶜ ↦ (prcPatternPMF lam L r.1).toReal)
      (1 - prcEventProb lam L E) :=
  hasSum_compl_toReal_pmf (prcPatternPMF lam L) (E : Set (Fin L → ℕ))
    (hasSum_prcPatternPMF_finset lam L E)

/-- The normalized repetition-pattern distribution on the complement `(E : Set (Fin L → ℕ))ᶜ`,
representing $P(Z^L = r \mid Z^L \notin E)$ whenever $P(Z^L \in E) < 1$. -/
def prcComplementPatternPMF (lam : ℝ≥0) (L : ℕ) (E : Finset (Fin L → ℕ))
    (hq1 : prcEventProb lam L E < 1) : PMF ↑(E : Set (Fin L → ℕ))ᶜ :=
  restrictedPMF (prcPatternPMF lam L) (E : Set (Fin L → ℕ))ᶜ (sub_pos.mpr hq1)
    (hasSum_prcPatternPMF_compl lam L E)

/-- The complement pattern-event PRC channel $Ch_\lambda(L, E^c)$ obtained by conditioning the
repetition pattern $Z^L$ on $Z^L \notin E$. -/
def prcPatternComplementChannel (lam : ℝ≥0) (L : ℕ) (E : Finset (Fin L → ℕ))
    (hq1 : prcEventProb lam L E < 1) : DiscreteChannel (Fin L → Bool) (List Bool) :=
  fun x ↦ (prcComplementPatternPMF lam L E hq1).map (fun r ↦ prcRepeatWord L x r.1)

/-- Exact two-branch mixture decomposition of `prcBlockChannel lam L` across the pattern event
`Z^L ∈ E` (`prcPatternConditionedChannel`) and its complement `Z^L ∉ E`
(`prcPatternComplementChannel`). -/
theorem prcBlockChannel_eq_mix_patternConditioned (lam : ℝ≥0) (L R_m : ℕ)
    (E : Finset (Fin L → ℕ)) (hq : 0 < prcEventProb lam L E) (hq1 : prcEventProb lam L E < 1)
    (hlen : ∀ r ∈ E, (∑ i : Fin L, r i) ≤ R_m) (x : Fin L → Bool) (y : List Bool) :
    (prcBlockChannel lam L x y).toReal =
      prcEventProb lam L E *
          (((prcPatternConditionedChannel lam L R_m E hq hlen x).map Subtype.val) y).toReal +
        (1 - prcEventProb lam L E) *
          (prcPatternComplementChannel lam L E hq1 x y).toReal := by
  classical
  have h1q : 0 < 1 - prcEventProb lam L E := sub_pos.mpr hq1
  have hsum : Summable fun r : Fin L → ℕ ↦
      (if y = prcRepeatWord L x r then prcPatternPMF lam L r else 0).toReal :=
    Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
      (fun r ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_toReal_pmf (prcPatternPMF lam L))
  have hlhs : (prcBlockChannel lam L x y).toReal =
      (∑' r : (E : Set (Fin L → ℕ)),
        (if y = prcRepeatWord L x r.1 then prcPatternPMF lam L r.1 else 0).toReal) +
      (∑' r : ↑(E : Set (Fin L → ℕ))ᶜ,
        (if y = prcRepeatWord L x r.1 then prcPatternPMF lam L r.1 else 0).toReal) := by
    rw [prcBlockChannel_apply, PMF.map_apply,
      ENNReal.tsum_toReal_eq fun r ↦ by
        split_ifs <;> [exact (prcPatternPMF lam L).apply_ne_top r; exact ENNReal.zero_ne_top]]
    convert ((hsum.subtype (· ∈ (E : Set (Fin L → ℕ)))).tsum_add_tsum_compl
      (hsum.subtype (· ∈ (E : Set (Fin L → ℕ))ᶜ))).symm using 1
    exact tsum_congr fun r ↦ by split_ifs <;> rfl
  have hterm1 : prcEventProb lam L E *
      (((prcPatternConditionedChannel lam L R_m E hq hlen x).map Subtype.val) y).toReal =
      ∑' r : (E : Set (Fin L → ℕ)),
        (if y = prcRepeatWord L x r.1 then prcPatternPMF lam L r.1 else 0).toReal := by
    have hmap : (prcPatternConditionedChannel lam L R_m E hq hlen x).map Subtype.val =
        (prcConditionedPatternPMF lam L E hq).map (fun r : (E : Set (Fin L → ℕ)) ↦
          prcRepeatWord L x r.1) := by
      rw [prcPatternConditionedChannel, PMF.map_comp]; rfl
    rw [hmap, PMF.map_apply, tsum_fintype, tsum_fintype,
      ENNReal.toReal_sum fun r _ ↦ by
        split_ifs <;>
          [exact (prcConditionedPatternPMF lam L E hq).apply_ne_top r; exact ENNReal.zero_ne_top],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hy
    · dsimp [prcConditionedPatternPMF]
      rw [toReal_restrictedPMF_apply, mul_div_cancel₀ _ hq.ne']
    · simp
  have hterm2 : (1 - prcEventProb lam L E) *
      (prcPatternComplementChannel lam L E hq1 x y).toReal =
      ∑' r : ↑(E : Set (Fin L → ℕ))ᶜ,
        (if y = prcRepeatWord L x r.1 then prcPatternPMF lam L r.1 else 0).toReal := by
    rw [prcPatternComplementChannel, PMF.map_apply,
      ENNReal.tsum_toReal_eq fun r ↦ by
        split_ifs <;>
          [exact (prcComplementPatternPMF lam L E hq1).apply_ne_top r; exact ENNReal.zero_ne_top],
      ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    split_ifs with hy
    · dsimp [prcComplementPatternPMF]
      rw [toReal_restrictedPMF_apply, mul_div_cancel₀ _ h1q.ne']
    · simp
  rw [hlhs, hterm1, hterm2]

/-- **Section IV, Eq. `\eqref{new1}` instantiated on the PRC repetition-pattern event `E`**:
$$I(X^L; Y^{L'}) = P(Z^L \in E)\, R(Ch_\lambda(L, E), P(X^L))
  + (1 - P(Z^L \in E))\, R(Ch_\lambda(L, E^c), P(X^L)) - I(X^L; S \mid Y^{L'}),$$
where $S = \mathbf{1}\{Z^L \in E\}$ is the binary indicator of the repetition event `E`. -/
theorem prcBlockMutualInfo_eq_mix_sub_condMutualInfoSideInfo (lam : ℝ≥0) (L R_m : ℕ)
    (E : Finset (Fin L → ℕ)) (hq : 0 < prcEventProb lam L E) (hq1 : prcEventProb lam L E < 1)
    (hlen : ∀ r ∈ E, (∑ i : Fin L, r i) ≤ R_m) (p : PMF (Fin L → Bool)) :
    countableChannelMutualInfo p (prcBlockChannel lam L) =
      prcEventProb lam L E *
          channelMutualInfo p (prcPatternConditionedChannel lam L R_m E hq hlen) +
        (1 - prcEventProb lam L E) *
          countableChannelMutualInfo p (prcPatternComplementChannel lam L E hq1) -
        condMutualInfoSideInfo p
          (fun x ↦ (prcPatternConditionedChannel lam L R_m E hq hlen x).map Subtype.val)
          (prcPatternComplementChannel lam L E hq1)
          (prcEventProb lam L E) := by
  rw [← countableChannelMutualInfo_map_val_prcPatternConditionedChannel lam L R_m E hq hlen p]
  exact countableChannelMutualInfo_eq_mix_sub_condMutualInfoSideInfo p
    (prcBlockChannel lam L)
    (fun x ↦ (prcPatternConditionedChannel lam L R_m E hq hlen x).map Subtype.val)
    (prcPatternComplementChannel lam L E hq1)
    hq.le hq1.le (prcBlockChannel_eq_mix_patternConditioned lam L R_m E hq hq1 hlen)

/-- **General pattern-event mutual information lower bound (Section IV, Eq. `\eqref{new2}`)**:
for any finite pattern set `E : Finset (Fin L → ℕ)` with `0 < prcEventProb lam L E` and
`∀ r ∈ E, ∑ i, r i ≤ R_m`,
$$I(X^L; Y^{L'}) \ge P(Z^L \in E)\, R(Ch_\lambda(L, E), P(X^L)) - H_b(P(Z^L \in E)).$$ -/
theorem prcBlockMutualInfo_ge_patternConditioned (lam : ℝ≥0) (L R_m : ℕ)
    (E : Finset (Fin L → ℕ)) (hq : 0 < prcEventProb lam L E)
    (hlen : ∀ r ∈ E, (∑ i : Fin L, r i) ≤ R_m) (p : PMF (Fin L → Bool)) :
    prcEventProb lam L E *
        channelMutualInfo p (prcPatternConditionedChannel lam L R_m E hq hlen) -
      binEntropyBase2 (prcEventProb lam L E) ≤
      countableChannelMutualInfo p (prcBlockChannel lam L) := by
  rw [← countableChannelMutualInfo_map_val_prcPatternConditionedChannel lam L R_m E hq hlen p]
  exact subchannel_mutualInfo_lower_bound p (prcBlockChannel lam L)
    (fun x ↦ (prcPatternConditionedChannel lam L R_m E hq hlen x).map Subtype.val)
    hq (prcEventProb_le_one lam L E)
    (prcEventProb_mul_prcPatternConditionedChannel_le lam L R_m E hq hlen)

/-- **General pattern-event mutual information upper bound (Section IV, Eqs. `\eqref{new4}`,
`\eqref{new6}`)**:
$$I(X^L; Y^{L'}) \le P(Z^L \in E)\, R(Ch_\lambda(L, E), P(X^L)) + (1 - P(Z^L \in E))\, L.$$ -/
theorem prcBlockMutualInfo_le_patternConditioned (lam : ℝ≥0) (L R_m : ℕ)
    (E : Finset (Fin L → ℕ)) (hq : 0 < prcEventProb lam L E)
    (hlen : ∀ r ∈ E, (∑ i : Fin L, r i) ≤ R_m) (p : PMF (Fin L → Bool)) :
    countableChannelMutualInfo p (prcBlockChannel lam L) ≤
      prcEventProb lam L E *
        channelMutualInfo p (prcPatternConditionedChannel lam L R_m E hq hlen) +
        (1 - prcEventProb lam L E) * (L : ℝ) := by
  rw [← countableChannelMutualInfo_map_val_prcPatternConditionedChannel lam L R_m E hq hlen p]
  refine (subchannel_mutualInfo_upper_bound p (prcBlockChannel lam L)
    (fun x ↦ (prcPatternConditionedChannel lam L R_m E hq hlen x).map Subtype.val)
    hq (prcEventProb_mul_prcPatternConditionedChannel_le lam L R_m E hq hlen)).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **General pattern-event lower bound on $C_V$ (Section IV, Eqs. `\eqref{new3}`,
`\eqref{new60}`)**:
$$C_V \ge \frac{1}{L} P(Z^L \in E)\, f(Ch_\lambda(L, E)) - \frac{1}{L} H_b(P(Z^L \in E)).$$ -/
theorem prcAuxCapacity_ge_patternConditioned (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (R_m : ℕ)
    (E : Finset (Fin L → ℕ)) (hq : 0 < prcEventProb lam L E)
    (hlen : ∀ r ∈ E, (∑ i : Fin L, r i) ≤ R_m) :
    (prcEventProb lam L E *
        infoCapacity (prcPatternConditionedChannel lam L R_m E hq hlen)) / (L : ℝ) -
      binEntropyBase2 (prcEventProb lam L E) / (L : ℝ) ≤
      prcAuxCapacity lam L := by
  obtain ⟨p₀, hp₀⟩ :=
    (isGreatest_range_channelMutualInfo (prcPatternConditionedChannel lam L R_m E hq hlen)).1
  rw [← hp₀, ← sub_div]
  exact (div_le_div_of_nonneg_right
    (prcBlockMutualInfo_ge_patternConditioned lam L R_m E hq hlen p₀)
    (Nat.cast_pos.mpr hL).le).trans (div_le_prcAuxCapacity lam hL p₀)

/-- **General pattern-event upper bound on $C_V$ at a capacity-achieving input distribution
(Section IV, Eq. `\eqref{new60}`, lines 364–368)**: for any positive block length `0 < L` and any
input distribution `p' : PMF (Fin L → Bool)` achieving `prcAuxBlockCapacity lam L`,
$$C_V \le \frac{1}{L} P(Z^L \in E)\, R(Ch_\lambda(L, E), P'(X^L)) + 1 - P(Z^L \in E).$$ -/
theorem prcAuxCapacity_le_patternConditioned_at_input (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (R_m : ℕ)
    (E : Finset (Fin L → ℕ)) (hq : 0 < prcEventProb lam L E)
    (hlen : ∀ r ∈ E, (∑ i : Fin L, r i) ≤ R_m)
    (p' : PMF (Fin L → Bool))
    (hp' : prcAuxBlockCapacity lam L ≤ countableChannelMutualInfo p' (prcBlockChannel lam L)) :
    prcAuxCapacity lam L ≤
      (prcEventProb lam L E *
          channelMutualInfo p' (prcPatternConditionedChannel lam L R_m E hq hlen)) / (L : ℝ) +
        1 - prcEventProb lam L E := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [prcAuxCapacity_def, div_le_iff₀ hL_pos]
  have h1 : ((prcEventProb lam L E *
      channelMutualInfo p' (prcPatternConditionedChannel lam L R_m E hq hlen)) / (L : ℝ) +
      1 - prcEventProb lam L E) * (L : ℝ) =
      prcEventProb lam L E *
        channelMutualInfo p' (prcPatternConditionedChannel lam L R_m E hq hlen) +
        (1 - prcEventProb lam L E) * (L : ℝ) := by
    field_simp [hL_pos.ne']
    ring
  rw [h1]
  exact hp'.trans (prcBlockMutualInfo_le_patternConditioned lam L R_m E hq hlen p')

/-- **General pattern-event upper bound on $C_V$ (Section IV, Eq. `\eqref{new6}`, lines 370–373)**:
$$C_V \le \frac{1}{L} P(Z^L \in E)\, f(Ch_\lambda(L, E)) + 1 - P(Z^L \in E).$$ -/
theorem prcAuxCapacity_le_patternConditioned (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (R_m : ℕ)
    (E : Finset (Fin L → ℕ)) (hq : 0 < prcEventProb lam L E)
    (hlen : ∀ r ∈ E, (∑ i : Fin L, r i) ≤ R_m) :
    prcAuxCapacity lam L ≤
      (prcEventProb lam L E *
          infoCapacity (prcPatternConditionedChannel lam L R_m E hq hlen)) / (L : ℝ) +
        1 - prcEventProb lam L E := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [prcAuxCapacity_def, div_le_iff₀ hL_pos]
  have h1 : ((prcEventProb lam L E *
      infoCapacity (prcPatternConditionedChannel lam L R_m E hq hlen)) / (L : ℝ) +
      1 - prcEventProb lam L E) * (L : ℝ) =
      prcEventProb lam L E *
        infoCapacity (prcPatternConditionedChannel lam L R_m E hq hlen) +
        (1 - prcEventProb lam L E) * (L : ℝ) := by
    field_simp [hL_pos.ne']
    ring
  rw [h1, prcAuxBlockCapacity_def]
  refine csSup_le ⟨countableChannelMutualInfo (PMF.uniformFintype (Fin L → Bool))
    (prcBlockChannel lam L), ⟨PMF.uniformFintype (Fin L → Bool), rfl⟩⟩ ?_
  rintro _ ⟨p, rfl⟩
  refine (prcBlockMutualInfo_le_patternConditioned lam L R_m E hq hlen p).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left
    (channelMutualInfo_le_infoCapacity p (prcPatternConditionedChannel lam L R_m E hq hlen))
    hq.le) le_rfl

end PatternConditionedPRC

/-! ### Section IV: Per-bit repetition conditioning ($Ch_\lambda(L, r \le r_m)$,
Eqs. `\eqref{new2}`–`\eqref{new6}`) -/

section PerBitConditioning

/-- The finite set $\mathcal{E}_{\mathrm{bit}}(L, r_m) = \{r : \mathrm{Fin}\,L \to \mathbb{N} \mid
\forall i, r_i \le r_m\}$ of per-bit bounded repetition patterns (Section IV, line 329), constructed
as the image of `Finset.univ : Finset (Fin L → Fin (r_m + 1))` under coordinatewise `Fin.val`. -/
def prcPerBitFinset (L r_m : ℕ) : Finset (Fin L → ℕ) :=
  Finset.univ.map ⟨fun (f : Fin L → Fin (r_m + 1)) (i : Fin L) ↦ (f i).1,
    fun ⦃_ _⦄ h ↦ funext fun i ↦ Fin.ext (congrFun h i)⟩

/-- Membership characterization for `prcPerBitFinset L r_m`:
`r ∈ prcPerBitFinset L r_m ↔ ∀ i : Fin L, r i ≤ r_m`. -/
@[simp, grind =]
theorem mem_prcPerBitFinset_iff (L r_m : ℕ) (r : Fin L → ℕ) :
    r ∈ prcPerBitFinset L r_m ↔ ∀ i : Fin L, r i ≤ r_m := by
  simp only [prcPerBitFinset, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨?_, fun h ↦ ⟨fun i ↦ ⟨r i, Nat.lt_succ_of_le (h i)⟩, rfl⟩⟩
  rintro ⟨f, rfl⟩ i
  exact Nat.le_of_lt_succ (f i).2

/-- The all-zero pattern `0` belongs to `prcPerBitFinset L r_m`. -/
theorem zero_mem_prcPerBitFinset (L r_m : ℕ) : (0 : Fin L → ℕ) ∈ prcPerBitFinset L r_m := by
  rw [mem_prcPerBitFinset_iff]
  intro i; simp

/-- Every pattern `r ∈ prcPerBitFinset L r_m` has total sum `(∑ i : Fin L, r i) ≤ L * r_m`. -/
theorem sum_le_of_mem_prcPerBitFinset {L r_m : ℕ} {r : Fin L → ℕ}
    (hr : r ∈ prcPerBitFinset L r_m) :
    (∑ i : Fin L, r i) ≤ L * r_m := by
  rw [mem_prcPerBitFinset_iff] at hr
  calc (∑ i : Fin L, r i) ≤ ∑ _ : Fin L, r_m := Finset.sum_le_sum fun i _ ↦ hr i
    _ = L * r_m := by simp

/-- **Section IV per-bit event probability identity (line 331)**: under i.i.d.
$\mathrm{Pois}(\lambda)$ repetitions, the probability that every bit in a block of length $L$ is
repeated at most $r_m$ times equals $F(r_m; \lambda)^L$:
`prcEventProb lam L (prcPerBitFinset L r_m) = (poissonCDF r_m lam) ^ L`. -/
theorem prcPatternPMF_sum_perBitFinset (lam : ℝ≥0) (L r_m : ℕ) :
    prcEventProb lam L (prcPerBitFinset L r_m) = (poissonCDF r_m lam) ^ L := by
  rw [prcEventProb_def, prcPerBitFinset, Finset.sum_map]
  change (∑ f : Fin L → Fin (r_m + 1), (prcPatternPMF lam L fun i ↦ (f i).1).toReal) = _
  simp_rw [toReal_prcPatternPMF_apply, ← toReal_poissonPMF_apply]
  have hprod : (∑ f : Fin L → Fin (r_m + 1), ∏ i : Fin L, (poissonPMF lam (f i).1).toReal) =
      ∏ _ : Fin L, ∑ k : Fin (r_m + 1), (poissonPMF lam k.1).toReal :=
    (Fintype.prod_sum (fun (_ : Fin L) (k : Fin (r_m + 1)) ↦ (poissonPMF lam k.1).toReal)).symm
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (poissonPMF lam k).toReal) (r_m + 1)]
  simp_rw [toReal_poissonPMF_apply, ← poissonCDF_eq_sum]

/-- Strict positivity of `prcEventProb lam L (prcPerBitFinset L r_m)`. -/
theorem prcEventProb_perBitFinset_pos (lam : ℝ≥0) (L r_m : ℕ) :
    0 < prcEventProb lam L (prcPerBitFinset L r_m) :=
  prcEventProb_pos_of_zero_mem lam L (zero_mem_prcPerBitFinset L r_m)

/-- The per-bit repetition-conditioned discrete memoryless channel $Ch_\lambda(L, r \le r_m)$
(Section IV) with input alphabet `Fin L → Bool` and finite output alphabet
`BoundedBitWord (L * r_m)`. -/
def prcPerBitTruncatedChannel (lam : ℝ≥0) (L r_m : ℕ) :
    DiscreteChannel (Fin L → Bool) (BoundedBitWord (L * r_m)) :=
  prcPatternConditionedChannel lam L (L * r_m) (prcPerBitFinset L r_m)
    (prcEventProb_perBitFinset_pos lam L r_m) (fun _ hr ↦ sum_le_of_mem_prcPerBitFinset hr)

/-- Definitional unfolding of `prcPerBitTruncatedChannel`. -/
lemma prcPerBitTruncatedChannel_def (lam : ℝ≥0) (L r_m : ℕ) :
    prcPerBitTruncatedChannel lam L r_m =
      prcPatternConditionedChannel lam L (L * r_m) (prcPerBitFinset L r_m)
        (prcEventProb_perBitFinset_pos lam L r_m)
        (fun _ hr ↦ sum_le_of_mem_prcPerBitFinset hr) := rfl

/-- **Section IV, Eq. `\eqref{new2}` (lines 340–343)**: for any input distribution
`p : PMF (Fin L → Bool)` and per-bit maximum repetition count `r_m : ℕ`,
$$I(X^L; Y^{L'}) \ge F(r_m; \lambda)^L\, R(Ch_\lambda(L, r \le r_m), P(X^L)) -
  H_b(F(r_m; \lambda)^L).$$ -/
theorem prcBlockMutualInfo_ge_perBitTruncated (lam : ℝ≥0) (L r_m : ℕ)
    (p : PMF (Fin L → Bool)) :
    (poissonCDF r_m lam) ^ L *
        channelMutualInfo p (prcPerBitTruncatedChannel lam L r_m) -
      binEntropyBase2 ((poissonCDF r_m lam) ^ L) ≤
      countableChannelMutualInfo p (prcBlockChannel lam L) := by
  rw [← prcPatternPMF_sum_perBitFinset lam L r_m, prcPerBitTruncatedChannel_def]
  exact prcBlockMutualInfo_ge_patternConditioned lam L (L * r_m) (prcPerBitFinset L r_m)
    (prcEventProb_perBitFinset_pos lam L r_m) (fun _ hr ↦ sum_le_of_mem_prcPerBitFinset hr) p

/-- **Section IV, Eq. `\eqref{new3}` (lines 346–349)**: for any positive block length `0 < L` and
per-bit maximum repetition count `r_m : ℕ`,
$$C_V \ge \frac{1}{L} F(r_m; \lambda)^L\, f(Ch_\lambda(L, r \le r_m)) -
  \frac{1}{L} H_b(F(r_m; \lambda)^L).$$ -/
theorem prcAuxCapacity_ge_perBitTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (r_m : ℕ) :
    ((poissonCDF r_m lam) ^ L *
        infoCapacity (prcPerBitTruncatedChannel lam L r_m)) / (L : ℝ) -
      binEntropyBase2 ((poissonCDF r_m lam) ^ L) / (L : ℝ) ≤
      prcAuxCapacity lam L := by
  rw [← prcPatternPMF_sum_perBitFinset lam L r_m, prcPerBitTruncatedChannel_def]
  exact prcAuxCapacity_ge_patternConditioned lam hL (L * r_m) (prcPerBitFinset L r_m)
    (prcEventProb_perBitFinset_pos lam L r_m) (fun _ hr ↦ sum_le_of_mem_prcPerBitFinset hr)

/-- **Section IV, Eq. `\eqref{new4}` (lines 353–360)**: for any input distribution
`p : PMF (Fin L → Bool)`,
$$I(X^L; Y^{L'}) \le F(r_m; \lambda)^L\, R(Ch_\lambda(L, r \le r_m), P(X^L)) +
  (1 - F(r_m; \lambda)^L)\, L.$$ -/
theorem prcBlockMutualInfo_le_perBitTruncated (lam : ℝ≥0) (L r_m : ℕ)
    (p : PMF (Fin L → Bool)) :
    countableChannelMutualInfo p (prcBlockChannel lam L) ≤
      (poissonCDF r_m lam) ^ L *
        channelMutualInfo p (prcPerBitTruncatedChannel lam L r_m) +
        (1 - (poissonCDF r_m lam) ^ L) * (L : ℝ) := by
  rw [← prcPatternPMF_sum_perBitFinset lam L r_m, prcPerBitTruncatedChannel_def]
  exact prcBlockMutualInfo_le_patternConditioned lam L (L * r_m) (prcPerBitFinset L r_m)
    (prcEventProb_perBitFinset_pos lam L r_m) (fun _ hr ↦ sum_le_of_mem_prcPerBitFinset hr) p

/-- **Section IV, Eq. `\eqref{new60}` (per-bit conditioning upper bound on $C_V$ at a
capacity-achieving input distribution, lines 364–368)**: for any positive block length `0 < L` and
input distribution `p' : PMF (Fin L → Bool)` achieving `prcAuxBlockCapacity lam L`,
$$C_V \le \frac{1}{L} F(r_m; \lambda)^L\, R(Ch_\lambda(L, r \le r_m), P'(X^L)) +
  1 - F(r_m; \lambda)^L.$$ -/
theorem prcAuxCapacity_le_perBitTruncated_at_input (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (r_m : ℕ)
    (p' : PMF (Fin L → Bool))
    (hp' : prcAuxBlockCapacity lam L ≤ countableChannelMutualInfo p' (prcBlockChannel lam L)) :
    prcAuxCapacity lam L ≤
      ((poissonCDF r_m lam) ^ L *
          channelMutualInfo p' (prcPerBitTruncatedChannel lam L r_m)) / (L : ℝ) +
        1 - (poissonCDF r_m lam) ^ L := by
  rw [← prcPatternPMF_sum_perBitFinset lam L r_m, prcPerBitTruncatedChannel_def]
  exact prcAuxCapacity_le_patternConditioned_at_input lam hL (L * r_m) (prcPerBitFinset L r_m)
    (prcEventProb_perBitFinset_pos lam L r_m) (fun _ hr ↦ sum_le_of_mem_prcPerBitFinset hr) p' hp'

/-- **Section IV, Eq. `\eqref{new6}` (auxiliary capacity $C_V$ upper bound, lines 370–373)**: for
any positive block length `0 < L` and per-bit maximum repetition count `r_m : ℕ`,
$$C_V \le \frac{1}{L} F(r_m; \lambda)^L\, f(Ch_\lambda(L, r \le r_m)) +
  1 - F(r_m; \lambda)^L.$$ -/
theorem prcAuxCapacity_le_perBitTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (r_m : ℕ) :
    prcAuxCapacity lam L ≤
      ((poissonCDF r_m lam) ^ L *
          infoCapacity (prcPerBitTruncatedChannel lam L r_m)) / (L : ℝ) +
        1 - (poissonCDF r_m lam) ^ L := by
  rw [← prcPatternPMF_sum_perBitFinset lam L r_m, prcPerBitTruncatedChannel_def]
  exact prcAuxCapacity_le_patternConditioned lam hL (L * r_m) (prcPerBitFinset L r_m)
    (prcEventProb_perBitFinset_pos lam L r_m) (fun _ hr ↦ sum_le_of_mem_prcPerBitFinset hr)

/-- **Section IV, Eq. `\eqref{new6}` (PRC capacity $C_\lambda$ upper bound, lines 370–374)**: for
any positive block length `0 < L` and per-bit maximum repetition count `r_m : ℕ`,
$$C_\lambda \le C_V \le \frac{1}{L} F(r_m; \lambda)^L\, f(Ch_\lambda(L, r \le r_m)) +
  1 - F(r_m; \lambda)^L.$$ -/
theorem prcCapacity_le_perBitTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (r_m : ℕ) :
    prcCapacity lam ≤
      ((poissonCDF r_m lam) ^ L *
          infoCapacity (prcPerBitTruncatedChannel lam L r_m)) / (L : ℝ) +
        1 - (poissonCDF r_m lam) ^ L :=
  (prcCapacity_le_prcAuxCapacity lam hL).trans (prcAuxCapacity_le_perBitTruncated lam hL r_m)

end PerBitConditioning

/-! ### Section IV & Section V: Combined per-bit and output-length conditioning
(Eqs. `\eqref{new3}`, `\eqref{new60}`, `\eqref{new6}`) -/

section CombinedConditioning

/-- The finite set $\mathcal{E}_{\mathrm{comb}}(L, r_m, R_m) = \{r : \mathrm{Fin}\,L \to \mathbb{N}
\mid (\forall i, r_i \le r_m) \land \sum_i r_i \le R_m\}$ of repetition patterns satisfying both the
per-bit repetition bound $r_i \le r_m$ and the total output length bound $\sum_i r_i \le R_m$
(Section IV, line 329; Section V, lines 509–519). -/
def prcCombinedFinset (L r_m R_m : ℕ) : Finset (Fin L → ℕ) :=
  (prcPerBitFinset L r_m).filter fun r ↦ (∑ i : Fin L, r i) ≤ R_m

/-- Membership characterization for `prcCombinedFinset L r_m R_m`. -/
@[simp, grind =]
theorem mem_prcCombinedFinset_iff (L r_m R_m : ℕ) (r : Fin L → ℕ) :
    r ∈ prcCombinedFinset L r_m R_m ↔
      (∀ i : Fin L, r i ≤ r_m) ∧ (∑ i : Fin L, r i) ≤ R_m := by
  rw [prcCombinedFinset, Finset.mem_filter, mem_prcPerBitFinset_iff]

/-- The all-zero pattern `0` belongs to `prcCombinedFinset L r_m R_m`. -/
theorem zero_mem_prcCombinedFinset (L r_m R_m : ℕ) :
    (0 : Fin L → ℕ) ∈ prcCombinedFinset L r_m R_m := by
  rw [mem_prcCombinedFinset_iff]
  exact ⟨fun _ ↦ Nat.zero_le _, by simp⟩

/-- The probability $P(r \le r_m, R \le R_m)$ of the combined repetition event
`prcCombinedFinset L r_m R_m` under `prcPatternPMF lam L` (Section IV, Eqs. `\eqref{new3}`,
`\eqref{new60}`, `\eqref{new6}`; Section V, lines 509–519). -/
def prcCombinedProb (lam : ℝ≥0) (L r_m R_m : ℕ) : ℝ :=
  prcEventProb lam L (prcCombinedFinset L r_m R_m)

/-- Definitional unfolding of `prcCombinedProb`. -/
lemma prcCombinedProb_def (lam : ℝ≥0) (L r_m R_m : ℕ) :
    prcCombinedProb lam L r_m R_m = prcEventProb lam L (prcCombinedFinset L r_m R_m) := rfl

/-- Strict positivity $0 < P(r \le r_m, R \le R_m)$. -/
theorem prcCombinedProb_pos (lam : ℝ≥0) (L r_m R_m : ℕ) :
    0 < prcCombinedProb lam L r_m R_m :=
  prcEventProb_pos_of_zero_mem lam L (zero_mem_prcCombinedFinset L r_m R_m)

/-- Upper bound $P(r \le r_m, R \le R_m) \le F(r_m; \lambda)^L$. -/
theorem prcCombinedProb_le_perBitProb (lam : ℝ≥0) (L r_m R_m : ℕ) :
    prcCombinedProb lam L r_m R_m ≤ (poissonCDF r_m lam) ^ L := by
  rw [prcCombinedProb_def, ← prcPatternPMF_sum_perBitFinset lam L r_m,
    prcEventProb_def, prcEventProb_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)

/-- When $L r_m \le R_m$, the total length condition $\sum_i r_i \le R_m$ is redundant and
`prcCombinedFinset L r_m R_m = prcPerBitFinset L r_m`. -/
theorem prcCombinedFinset_eq_perBitFinset_of_le (L r_m R_m : ℕ) (hR : L * r_m ≤ R_m) :
    prcCombinedFinset L r_m R_m = prcPerBitFinset L r_m := by
  ext r
  rw [mem_prcCombinedFinset_iff, mem_prcPerBitFinset_iff, and_iff_left_iff_imp]
  intro hr
  exact (sum_le_of_mem_prcPerBitFinset ((mem_prcPerBitFinset_iff L r_m r).mpr hr)).trans hR

/-- The combined per-bit and output-length conditioned finite-output discrete memoryless channel
$Ch_\lambda(L, r \le r_m, R \le R_m)$ (Section IV, Eqs. `\eqref{new3}`–`\eqref{new6}`; Section V,
lines 509–519) with input alphabet `Fin L → Bool` and finite output alphabet `BoundedBitWord R_m`.
-/
def prcCombinedTruncatedChannel (lam : ℝ≥0) (L r_m R_m : ℕ) :
    DiscreteChannel (Fin L → Bool) (BoundedBitWord R_m) :=
  prcPatternConditionedChannel lam L R_m (prcCombinedFinset L r_m R_m)
    (prcCombinedProb_pos lam L r_m R_m)
    (fun r hr ↦ ((mem_prcCombinedFinset_iff L r_m R_m r).mp hr).2)

/-- Definitional unfolding of `prcCombinedTruncatedChannel`. -/
lemma prcCombinedTruncatedChannel_def (lam : ℝ≥0) (L r_m R_m : ℕ) :
    prcCombinedTruncatedChannel lam L r_m R_m =
      prcPatternConditionedChannel lam L R_m (prcCombinedFinset L r_m R_m)
        (prcCombinedProb_pos lam L r_m R_m)
        (fun r hr ↦ ((mem_prcCombinedFinset_iff L r_m R_m r).mp hr).2) := rfl

/-- **Section IV, Eq. `\eqref{new3}` (combined conditioning lower bound on $C_V$, lines 346–349 &
Section V, lines 509–519)**: for any positive block length `0 < L`, per-bit repetition cap
`r_m : ℕ`, and output length cap `R_m : ℕ`,
$$C_V \ge \frac{1}{L} P(r \le r_m, R \le R_m)\, f(Ch_\lambda(L, r \le r_m, R \le R_m)) -
  \frac{1}{L} H_b(P(r \le r_m, R \le R_m)).$$ -/
theorem prcAuxCapacity_ge_combinedTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (r_m R_m : ℕ) :
    (prcCombinedProb lam L r_m R_m *
        infoCapacity (prcCombinedTruncatedChannel lam L r_m R_m)) / (L : ℝ) -
      binEntropyBase2 (prcCombinedProb lam L r_m R_m) / (L : ℝ) ≤
      prcAuxCapacity lam L := by
  rw [prcCombinedProb_def, prcCombinedTruncatedChannel_def]
  exact prcAuxCapacity_ge_patternConditioned lam hL R_m (prcCombinedFinset L r_m R_m)
    (prcCombinedProb_pos lam L r_m R_m)
    (fun r hr ↦ ((mem_prcCombinedFinset_iff L r_m R_m r).mp hr).2)

/-- **Section IV, Eq. `\eqref{new60}` (combined conditioning upper bound on $C_V$ at a
capacity-achieving input distribution, lines 364–368)**: for any positive block length `0 < L`,
per-bit repetition cap `r_m : ℕ`, output length cap `R_m : ℕ`, and input distribution
`p' : PMF (Fin L → Bool)` achieving `prcAuxBlockCapacity lam L`,
$$C_V \le \frac{1}{L} P(r \le r_m, R \le R_m)\,
  R(Ch_\lambda(L, r \le r_m, R \le R_m), P'(X^L)) + 1 - P(r \le r_m, R \le R_m).$$ -/
theorem prcAuxCapacity_le_combinedTruncated_at_input (lam : ℝ≥0) {L : ℕ} (hL : 0 < L)
    (r_m R_m : ℕ) (p' : PMF (Fin L → Bool))
    (hp' : prcAuxBlockCapacity lam L ≤ countableChannelMutualInfo p' (prcBlockChannel lam L)) :
    prcAuxCapacity lam L ≤
      (prcCombinedProb lam L r_m R_m *
          channelMutualInfo p' (prcCombinedTruncatedChannel lam L r_m R_m)) / (L : ℝ) +
        1 - prcCombinedProb lam L r_m R_m := by
  rw [prcCombinedProb_def, prcCombinedTruncatedChannel_def]
  exact prcAuxCapacity_le_patternConditioned_at_input lam hL R_m (prcCombinedFinset L r_m R_m)
    (prcCombinedProb_pos lam L r_m R_m)
    (fun r hr ↦ ((mem_prcCombinedFinset_iff L r_m R_m r).mp hr).2) p' hp'

/-- **Section IV, Eq. `\eqref{new6}` (combined conditioning upper bound on $C_V$, lines 370–373)**:
for any positive block length `0 < L`, per-bit repetition cap `r_m : ℕ`, and output length cap
`R_m : ℕ`,
$$C_V \le \frac{1}{L} P(r \le r_m, R \le R_m)\, f(Ch_\lambda(L, r \le r_m, R \le R_m)) +
  1 - P(r \le r_m, R \le R_m).$$ -/
theorem prcAuxCapacity_le_combinedTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (r_m R_m : ℕ) :
    prcAuxCapacity lam L ≤
      (prcCombinedProb lam L r_m R_m *
          infoCapacity (prcCombinedTruncatedChannel lam L r_m R_m)) / (L : ℝ) +
        1 - prcCombinedProb lam L r_m R_m := by
  rw [prcCombinedProb_def, prcCombinedTruncatedChannel_def]
  exact prcAuxCapacity_le_patternConditioned lam hL R_m (prcCombinedFinset L r_m R_m)
    (prcCombinedProb_pos lam L r_m R_m)
    (fun r hr ↦ ((mem_prcCombinedFinset_iff L r_m R_m r).mp hr).2)

/-- **Section IV, Eq. `\eqref{new6}` (combined conditioning upper bound on the PRC capacity
$C_\lambda$, lines 370–374)**: for any positive block length `0 < L`, per-bit repetition cap
`r_m : ℕ`, and output length cap `R_m : ℕ`,
$$C_\lambda \le C_V \le \frac{1}{L} P(r \le r_m, R \le R_m)\,
  f(Ch_\lambda(L, r \le r_m, R \le R_m)) + 1 - P(r \le r_m, R \le R_m).$$ -/
theorem prcCapacity_le_combinedTruncated (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (r_m R_m : ℕ) :
    prcCapacity lam ≤
      (prcCombinedProb lam L r_m R_m *
          infoCapacity (prcCombinedTruncatedChannel lam L r_m R_m)) / (L : ℝ) +
        1 - prcCombinedProb lam L r_m R_m :=
  (prcCapacity_le_prcAuxCapacity lam hL).trans (prcAuxCapacity_le_combinedTruncated lam hL r_m R_m)

end CombinedConditioning

end Papers.arxiv_2410_02342
