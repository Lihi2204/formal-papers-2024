module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Sawicki, "Compactness in Lorentz
   sequence spaces", arXiv:2406.09565, https://arxiv.org/abs/2406.09565. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09565.TailEstimates

/-!
# Compactness Criteria in Lorentz Sequence Spaces

This module formalizes the remaining results of Section 4 of Paweł Sawicki's paper
*Compactness in Lorentz sequence spaces* (`arXiv:2406.09565`) under standard Lean axioms, covering
uniform tail decay for differences and weight tails, uniform decay of `tailNormPow`, the main
precompactness theorem (`totallyBounded_iff_isBounded_and_isEquinormed`), and the equivalent
norm-tail compactness criterion (`isEquinormed_iff_uniform_normTail`,
`totallyBounded_iff_isBounded_and_uniform_normTail`).

## Main declarations

* `uniform_tailNormPow_sub`: uniform decay of `tailNormPow` passes from `A` to `A - A`.
* `truncNormPow_le_weightHead` and `uniform_weightTail_of_isBounded_and_isEquinormed`:
  domination of truncation `p`-powers by `weightHead` and uniform decay of `weightTail` on bounded
  equinormed sets.
* `abs_optimalRearrangement_tailSeq_le`, `weightTail_tailSeqLorentz_le`, and
  `uniform_tailNormPow_of_isBounded_and_isEquinormed`: monotonicity of optimal rearrangements and
  `weightTail` under tail shifting, and uniform decay of `tailNormPow` on bounded equinormed sets.
* `totallyBounded_iff_isBounded_and_isEquinormed` and
  `isCompact_closure_iff_isBounded_and_isEquinormed`: a subset `A ⊆ LorentzSeq p hp w` is totally
  bounded (equivalently, has compact closure) if and only if it is bounded and equinormed with
  respect to `truncSeminorm p hp w`.
* `abs_embedding_trunc_le_antitone`, `isEquinormed_iff_uniform_normTailOf`,
  `isEquinormed_iff_uniform_normTail`, `isEquinormed_iff_tendstoUniformlyOn_normHead`,
  `totallyBounded_iff_isBounded_and_uniform_normTail`, and
  `isCompact_closure_iff_isBounded_and_uniform_normTail`: equivalence between equinormedness and
  uniform decay of `normTail` on bounded sets, together with the resulting precompactness and
  relative compactness characterizations.
-/

@[expose] public section

namespace Papers.arxiv_2406_09565

open Filter Finset
open scoped NNReal ENNReal Pointwise Topology

/-! ### Private combinatorial helpers -/

private lemma le_orderEmbOfFin_compact {s : Finset ℕ} {m : ℕ} (hcard : s.card = m) (r : Fin m) :
    (r : ℕ) ≤ s.orderEmbOfFin hcard r := by
  rcases r with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hlt : s.orderEmbOfFin hcard ⟨k, hk'⟩ < s.orderEmbOfFin hcard ⟨k + 1, hk⟩ :=
      (s.orderEmbOfFin hcard).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)

private lemma abs_le_abs_of_antitone_prefix {a : ℕ → ℝ} {f τ : ℕ ↪ ℕ} {m : ℕ}
    (hf : ∀ r ≤ m, |a (f m)| ≤ |a (f r)|)
    (hτ : Antitone (fun j : ℕ ↦ |a (τ j)|))
    (hcov : ∀ x : ℕ, a x ≠ 0 → x ∈ Set.range τ) :
    |a (f m)| ≤ |a (τ m)| := by
  classical
  by_cases ham : a (f m) = 0
  · simp [ham]
  · have hmem : ∀ r ∈ Finset.range (m + 1), f r ∈ Set.range τ := fun r hr ↦ by
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hne : a (f r) ≠ 0 := fun h0 ↦ by
        have hle := hf r hrm
        rw [h0, abs_zero] at hle
        exact ham (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
      exact hcov (f r) hne
    let pick : ℕ → ℕ := fun r ↦ if h : f r ∈ Set.range τ then Classical.choose h else 0
    have hpick_spec : ∀ r ∈ Finset.range (m + 1), τ (pick r) = f r := fun r hr ↦ by
      simp only [pick, hmem r hr, ↓reduceDIte]
      exact Classical.choose_spec (hmem r hr)
    have hpick_inj : Set.InjOn pick (Finset.range (m + 1) : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := hpick_spec r₁ (Finset.mem_coe.mp hr₁)
      have h2 := hpick_spec r₂ (Finset.mem_coe.mp hr₂)
      rw [heq] at h1
      exact f.injective (h1.symm.trans h2)
    let K : Finset ℕ := (Finset.range (m + 1)).image pick
    have hK_card : K.card = m + 1 := by
      rw [Finset.card_image_of_injOn hpick_inj, Finset.card_range]
    have hnot_sub : ¬ K ⊆ Finset.range m := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [hK_card, Finset.card_range] at hle
      omega
    obtain ⟨k, hkK, hk_not⟩ := Finset.not_subset.mp hnot_sub
    have hmk : m ≤ k := Nat.not_lt.mp (Finset.mem_range.not.mp hk_not)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hkK
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    calc
      |a (f m)| ≤ |a (f r)| := hf r hrm
      _ = |a (τ (pick r))| := by rw [hpick_spec r hr]
      _ ≤ |a (τ m)| := hτ hmk

/-! ### Uniform tail decay on differences and weight tails -/

/-- Uniform decay of `tailNormPow` passes from a set `A ⊆ LorentzSeq p hp w` to `A - A`. -/
theorem uniform_tailNormPow_sub {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)}
    (htail : ∀ ε > 0, ∃ N : ℕ, ∀ a ∈ A, ∀ i ≥ N, tailNormPow p hp w i a < ε) :
    ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A - A, ∀ i ≥ N, tailNormPow p hp w i x < ε := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  intro ε hε
  let δ : ℝ := ε / (2 : ℝ) ^ p
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := htail δ hδ_pos
  refine ⟨N, fun x hx i hi ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have hnorm_lt : ∀ y ∈ A, ‖tailSeqLorentz p hp w i y‖ < δ ^ (1 / p) := fun y hy ↦ by
    have hpow := hN y hy i hi
    rw [tailNormPow_apply] at hpow
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) p) hpow
      (one_div_pos.mpr hp_pos)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hlt
  have hsub_lt : ‖tailSeqLorentz p hp w i (a - b)‖ < 2 * δ ^ (1 / p) := by
    rw [map_sub]
    calc
      ‖tailSeqLorentz p hp w i a - tailSeqLorentz p hp w i b‖
        ≤ ‖tailSeqLorentz p hp w i a‖ + ‖tailSeqLorentz p hp w i b‖ := norm_sub_le _ _
      _ < δ ^ (1 / p) + δ ^ (1 / p) := add_lt_add (hnorm_lt a ha) (hnorm_lt b hb)
      _ = 2 * δ ^ (1 / p) := (two_mul _).symm
  have hrpow_lt : ‖tailSeqLorentz p hp w i (a - b)‖ ^ p < (2 * δ ^ (1 / p)) ^ p :=
    Real.rpow_lt_rpow (norm_nonneg _) hsub_lt hp_pos
  have hrhs : (2 * δ ^ (1 / p)) ^ p = ε := by
    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hδ_pos.le _),
      ← Real.rpow_mul hδ_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    dsimp only [δ]
    exact mul_div_cancel₀ ε (by positivity)
  rw [tailNormPow_apply]
  exact hrpow_lt.trans_eq hrhs

/-- For every `i : ℕ` and `a : LorentzSeq p hp w`, the `i`-th truncation norm power is bounded
above by the `i`-th weight head `weightHead p hp w i a`. -/
theorem truncNormPow_le_weightHead (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    truncNormPow p hp w i a ≤ weightHead p hp w i a := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨σk, _, _, hσk_eq⟩ := exists_embedding_truncSeminorm_rpow_eq p hp w i a
  rw [truncNormPow_apply, hσk_eq, weightHead_def]
  let s : Finset ℕ := (Finset.range i).filter (fun j ↦ a (σk j) ≠ 0)
  have hsum_s : ∑ j ∈ Finset.range i, |a (σk j)| ^ p * w j =
      ∑ j ∈ s, |a (σk j)| ^ p * w j := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range i) (fun j ↦ a (σk j) ≠ 0)]
    have hzero : ∑ j ∈ (Finset.range i).filter (fun j ↦ ¬ a (σk j) ≠ 0),
        |a (σk j)| ^ p * w j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have haj : a (σk j) = 0 := not_not.mp (Finset.mem_filter.mp hj).2
      simp [haj, Real.zero_rpow hp_pos.ne']
    rw [hzero, add_zero]
  let m : ℕ := s.card
  have hm_le : m ≤ i := (Finset.card_filter_le _ _).trans_eq (Finset.card_range i)
  let e : Fin m ↪o ℕ := s.orderEmbOfFin rfl
  have hsum_e : ∑ j ∈ s, |a (σk j)| ^ p * w j =
      ∑ r : Fin m, |a (σk (e r))| ^ p * w (e r) := by
    have himg : Finset.univ.image e = s := Finset.image_orderEmbOfFin_univ s rfl
    rw [← himg, Finset.sum_image]
    intro x _ y _ hxy
    exact e.injective hxy
  have hmem_range : ∀ r : Fin m, ∃ t : ℕ, optimalRearrangement a t = σk (e r) := fun r ↦ by
    have hr : e r ∈ s := Finset.orderEmbOfFin_mem s rfl r
    exact mem_range_optimalRearrangement_of_ne_zero a (Finset.mem_filter.mp hr).2
  let pick : Fin m → ℕ := fun r ↦ Classical.choose (hmem_range r)
  have hpick_spec : ∀ r : Fin m, optimalRearrangement a (pick r) = σk (e r) := fun r ↦
    Classical.choose_spec (hmem_range r)
  have hpick_inj : Function.Injective pick := fun r₁ r₂ h ↦ by
    have h1 := hpick_spec r₁
    have h2 := hpick_spec r₂
    rw [h] at h1
    exact e.injective (σk.injective (h1.symm.trans h2))
  let M : ℕ := (Finset.univ.image pick).sup id + 1
  let ξ : ℕ ↪ ℕ :=
    ⟨fun r ↦ if hr : r < m then pick ⟨r, hr⟩ else M + r, fun r₁ r₂ h ↦ by
      dsimp only at h
      by_cases h1 : r₁ < m <;> by_cases h2 : r₂ < m
      · simp only [h1, h2, ↓reduceDIte] at h
        exact congrArg Fin.val (hpick_inj h)
      · simp only [h1, h2, ↓reduceDIte] at h
        have hlt : pick ⟨r₁, h1⟩ < M := Nat.lt_succ_of_le
          (Finset.le_sup (f := id) (Finset.mem_image_of_mem pick
            (Finset.mem_univ (⟨r₁, h1⟩ : Fin m))))
        omega
      · simp only [h1, h2, ↓reduceDIte] at h
        have hlt : pick ⟨r₂, h2⟩ < M := Nat.lt_succ_of_le
          (Finset.le_sup (f := id) (Finset.mem_image_of_mem pick
            (Finset.mem_univ (⟨r₂, h2⟩ : Fin m))))
        omega
      · simp only [h1, h2, ↓reduceDIte] at h
        omega⟩
  have hξ_spec : ∀ r : Fin m, optimalRearrangement a (ξ r.1) = σk (e r) := fun r ↦ by
    have hξr : ξ r.1 = pick r := by
      change (if hr : r.1 < m then pick ⟨r.1, hr⟩ else M + r.1) = pick r
      simp [r.2]
    rw [hξr, hpick_spec r]
  have hc_anti : Antitone (fun r : ℕ ↦ |a (optimalRearrangement a r)| ^ p) := fun r₁ r₂ hrs ↦
    Real.rpow_le_rpow (abs_nonneg _) (optimalRearrangement_antitone a hrs) hp_pos.le
  calc
    ∑ j ∈ Finset.range i, |a (σk j)| ^ p * w j
      = ∑ r : Fin m, |a (σk (e r))| ^ p * w (e r) := hsum_s.trans hsum_e
    _ ≤ ∑ r : Fin m, |a (σk (e r))| ^ p * w r.1 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (w.antitone (le_orderEmbOfFin_compact rfl r))
          (by positivity)
    _ = ∑ r ∈ Finset.range m, |a (optimalRearrangement a (ξ r))| ^ p * w r := by
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hξ_spec r]
    _ ≤ ∑ r ∈ Finset.range m, |a (optimalRearrangement a r)| ^ p * w r :=
        sum_range_comp_le_sum_range_of_antitone hc_anti w.antitone w.nonneg m ξ
    _ ≤ ∑ r ∈ Finset.range i, |a (optimalRearrangement a r)| ^ p * w r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le)
          fun _ _ _ ↦ mul_nonneg (by positivity) (w.nonneg _)

/-- On any bounded equinormed subset `A ⊆ LorentzSeq p hp w`, the weight tails
`weightTail p hp w i a` converge to `0` uniformly on `A` as `i → ∞`. -/
theorem uniform_weightTail_of_isBounded_and_isEquinormed {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A)
    (heq : Seminorm.IsEquinormed (truncSeminorm p hp w) A) :
    ∀ ε > 0, ∃ N : ℕ, ∀ a ∈ A, ∀ i ≥ N, weightTail p hp w i a < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := (isEquinormed_truncSeminorm_iff_eventually_rpow p hp w hA).mp heq ε hε
  refine ⟨N, fun a ha i hi ↦ ?_⟩
  have hsum := weightHead_add_weightTail p hp w i a
  have hle := truncNormPow_le_weightHead p hp w i a
  have hlt := hN i hi a ha
  rw [← truncNormPow_apply] at hlt
  linarith

/-! ### Uniform tail decay of `tailNormPow` -/

/-- Under a tail shift `tailSeqLorentz p hp w i`, the `j`-th largest magnitude of the shifted
sequence is at most the `j`-th largest magnitude of `a`. -/
theorem abs_optimalRearrangement_tailSeq_le {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) (i j : ℕ) :
    |tailSeqLorentz p hp w i a (optimalRearrangement (tailSeqLorentz p hp w i a) j)| ≤
      |a (optimalRearrangement a j)| := by
  let b := tailSeqLorentz p hp w i a
  let f : ℕ ↪ ℕ :=
    ⟨fun r ↦ i + optimalRearrangement b r,
      fun _ _ h ↦ (optimalRearrangement b).injective (Nat.add_left_cancel h)⟩
  have hf_eq : ∀ r : ℕ, a (f r) = b (optimalRearrangement b r) := fun r ↦ by
    change a (i + optimalRearrangement b r) = b (optimalRearrangement b r)
    rw [tailSeqLorentz_apply]
  have hf : ∀ r ≤ j, |a (f j)| ≤ |a (f r)| := fun r hr ↦ by
    rw [hf_eq j, hf_eq r]
    exact optimalRearrangement_antitone b hr
  simpa only [hf_eq j] using abs_le_abs_of_antitone_prefix hf (optimalRearrangement_antitone a)
    fun _ hm ↦ mem_range_optimalRearrangement_of_ne_zero a hm

/-- Tail shifting does not increase `weightTail`. -/
theorem weightTail_tailSeqLorentz_le {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) (k i : ℕ) :
    weightTail p hp w k (tailSeqLorentz p hp w i a) ≤ weightTail p hp w k a := by
  have hp_nonneg : 0 ≤ p := zero_le_one.trans hp
  let b := tailSeqLorentz p hp w i a
  have hsb : Summable (fun j : ℕ ↦ |b (optimalRearrangement b (k + j))| ^ p * w (k + j)) :=
    ((summable_nat_add_iff k).mpr (b.summable_embedding (optimalRearrangement b))).congr fun j ↦ by
      simp only [add_comm j k]
  have hsa : Summable (fun j : ℕ ↦ |a (optimalRearrangement a (k + j))| ^ p * w (k + j)) :=
    ((summable_nat_add_iff k).mpr (a.summable_embedding (optimalRearrangement a))).congr fun j ↦ by
      simp only [add_comm j k]
  rw [weightTail_def, weightTail_def]
  refine hsb.tsum_le_tsum (fun j ↦ ?_) hsa
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (abs_optimalRearrangement_tailSeq_le a i (k + j)) hp_nonneg)
    (w.nonneg (k + j))

/-- On any bounded equinormed subset `A ⊆ LorentzSeq p hp w`, the tail norm powers
`tailNormPow p hp w i a` converge to `0` uniformly on `A` as `i → ∞`. -/
theorem uniform_tailNormPow_of_isBounded_and_isEquinormed {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A)
    (heq : Seminorm.IsEquinormed (truncSeminorm p hp w) A) :
    ∀ ε > 0, ∃ N : ℕ, ∀ a ∈ A, ∀ i ≥ N, tailNormPow p hp w i a < ε := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  intro ε hε
  obtain ⟨k, hk⟩ := uniform_weightTail_of_isBounded_and_isEquinormed hA heq (ε / 2) (half_pos hε)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨0, fun a ha i _ ↦ ?_⟩
    let b := tailSeqLorentz p hp w i a
    have hwt : weightTail p hp w 0 b ≤ weightTail p hp w 0 a := weightTail_tailSeqLorentz_le a 0 i
    have hwt_lt : weightTail p hp w 0 a < ε / 2 := hk a ha 0 le_rfl
    have hwh0 : weightHead p hp w 0 b = 0 := by
      rw [weightHead_def, Finset.range_zero, Finset.sum_empty]
    have hsplit := weightHead_add_weightTail p hp w 0 b
    rw [tailNormPow_apply]
    change ‖b‖ ^ p < ε
    linarith
  · let W : ℝ := ∑ j ∈ Finset.range k, w j
    have hW_pos : 0 < W := lt_of_lt_of_le (w.pos 0)
      (Finset.single_le_sum (fun j _ ↦ w.nonneg j) (Finset.mem_range.mpr hk_pos))
    let d : ℝ := (ε / (2 * W)) ^ (1 / p)
    have hd_pos : 0 < d := Real.rpow_pos_of_pos (div_pos hε (mul_pos two_pos hW_pos)) (1 / p)
    obtain ⟨N, hN⟩ := tendsto_zero_uniform_of_isBounded_and_isEquinormed hA heq d hd_pos
    refine ⟨N, fun a ha i hi ↦ ?_⟩
    let b := tailSeqLorentz p hp w i a
    have hwh_lt : weightHead p hp w k b < ε / 2 := by
      rw [weightHead_def]
      have hsum_lt : ∑ j ∈ Finset.range k, |b (optimalRearrangement b j)| ^ p * w j <
          ∑ j ∈ Finset.range k, d ^ p * w j := by
        refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hk_pos⟩ fun j _ ↦ ?_
        have hbj : |b (optimalRearrangement b j)| < d := by
          have hij : N ≤ i + optimalRearrangement b j := hi.trans (Nat.le_add_right _ _)
          simpa only [b, tailSeqLorentz_apply] using hN a ha (i + optimalRearrangement b j) hij
        have hpow : |b (optimalRearrangement b j)| ^ p < d ^ p :=
          Real.rpow_lt_rpow (abs_nonneg _) hbj hp_pos
        exact mul_lt_mul_of_pos_right hpow (w.pos j)
      have hdp : d ^ p = ε / (2 * W) := by
        dsimp only [d]
        rw [← Real.rpow_mul (div_pos hε (mul_pos two_pos hW_pos)).le,
          one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hrhs : ∑ j ∈ Finset.range k, d ^ p * w j = ε / 2 := by
        rw [← Finset.mul_sum, show ∑ j ∈ Finset.range k, w j = W from rfl, hdp]
        field_simp
      exact hsum_lt.trans_eq hrhs
    have hwt_lt : weightTail p hp w k b < ε / 2 :=
      (weightTail_tailSeqLorentz_le a k i).trans_lt (hk a ha k le_rfl)
    have hsplit := weightHead_add_weightTail p hp w k b
    rw [tailNormPow_apply]
    change ‖b‖ ^ p < ε
    linarith

/-! ### Main precompactness theorem on `LorentzSeq` -/

/-- Precompactness criterion on `LorentzSeq p hp w`: a subset `A` is totally bounded if and only
if `A` is bounded and equinormed with respect to `truncSeminorm p hp w`. -/
theorem totallyBounded_iff_isBounded_and_isEquinormed {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (A : Set (LorentzSeq p hp w)) :
    TotallyBounded A ↔
      Bornology.IsBounded A ∧ Seminorm.IsEquinormed (truncSeminorm p hp w) A := by
  constructor
  · intro hA
    exact ⟨hA.isBounded,
      Seminorm.isEquinormed_of_totallyBounded (isNormingDirected_truncSeminorm p hp w) hA⟩
  · rintro ⟨hA, heq⟩
    have hsub_eq : Seminorm.IsEquinormed (truncSeminorm p hp w) (A - A) :=
      isEquinormed_of_uniform_tailNormPow
        (uniform_tailNormPow_sub (uniform_tailNormPow_of_isBounded_and_isEquinormed hA heq))
    exact (totallyBounded_iff_isEquinormed_sub_and_isBounded p hp w A).mpr ⟨hsub_eq, hA⟩

/-- Relative compactness criterion on `LorentzSeq p hp w`: `closure A` is compact if and only if
`A` is bounded and equinormed with respect to `truncSeminorm p hp w`. -/
theorem isCompact_closure_iff_isBounded_and_isEquinormed {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (A : Set (LorentzSeq p hp w)) :
    IsCompact (closure A) ↔
      Bornology.IsBounded A ∧ Seminorm.IsEquinormed (truncSeminorm p hp w) A := by
  rw [← totallyBounded_iff_isBounded_and_isEquinormed A, isCompact_iff_totallyBounded_isComplete,
    totallyBounded_closure, and_iff_left isClosed_closure.isComplete]

/-! ### Norm-tail characterization of equinormedness and compactness -/

/-- Any finite prefix ordering `σk` that is nonincreasing on `Finset.range k` is pointwise dominated
in absolute value by any global nonincreasing rearrangement `τ` covering the support of `a`. -/
theorem abs_embedding_trunc_le_antitone {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) {k : ℕ} {σk τ : ℕ ↪ ℕ}
    (hσk_anti : ∀ i < k, ∀ j < k, i ≤ j → |a (σk j)| ≤ |a (σk i)|)
    (hτ_anti : Antitone (fun j : ℕ ↦ |a (τ j)|))
    (hτ_cov : ∀ m : ℕ, a m ≠ 0 → m ∈ Set.range τ)
    {m : ℕ} (hm : m < k) :
    |a (σk m)| ≤ |a (τ m)| :=
  abs_le_abs_of_antitone_prefix
    (fun r hr ↦ hσk_anti r (hr.trans_lt hm) m hm hr) hτ_anti hτ_cov

/-- Parametric norm-tail characterization of equinormedness: on a bounded subset
`A ⊆ LorentzSeq p hp w` equipped with nonincreasing support-covering rearrangements `σ a`, `A` is
equinormed with respect to `truncSeminorm p hp w` if and only if `normTailOf p hp w (σ a) i a`
converges to `0` uniformly on `A` as `i → ∞`. -/
theorem isEquinormed_iff_uniform_normTailOf {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A)
    (σ : LorentzSeq p hp w → ℕ ↪ ℕ)
    (hσ_anti : ∀ a ∈ A, Antitone (fun j : ℕ ↦ |a (σ a j)|))
    (hσ_cov : ∀ a ∈ A, ∀ m : ℕ, a m ≠ 0 → m ∈ Set.range (σ a)) :
    Seminorm.IsEquinormed (truncSeminorm p hp w) A ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ a ∈ A, ∀ i ≥ N, normTailOf p hp w (σ a) i a < ε := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  constructor
  · intro heq ε hε
    obtain ⟨k, hk⟩ := (isEquinormed_truncSeminorm_iff_eventually_rpow p hp w hA).mp heq
      (ε / 2) (half_pos hε)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · refine ⟨0, fun a ha i _ ↦ ?_⟩
      have hsem0 : truncSeminorm p hp w 0 a = 0 := truncSeminorm_zero_index p hp w a
      have hnorm_lt : ‖a‖ ^ p < ε / 2 := by
        have hlt := hk 0 le_rfl a ha
        rw [hsem0, Real.zero_rpow hp_pos.ne', sub_zero] at hlt
        exact hlt
      have hsplit := normHeadOf_add_normTailOf p hp w (σ a) i a
      rw [tsum_abs_rpow_mul_invWeight_of_antitone a (hσ_anti a ha) (hσ_cov a ha)] at hsplit
      have hhead_nonneg : 0 ≤ normHeadOf p hp w (σ a) i a := normHeadOf_nonneg p hp w (σ a) i a
      linarith
    · let W : ℝ := ∑ m ∈ Finset.range k, w m
      have hW_pos : 0 < W := lt_of_lt_of_le (w.pos 0)
        (Finset.single_le_sum (fun m _ ↦ w.nonneg m) (Finset.mem_range.mpr hk_pos))
      let d : ℝ := (ε / (2 * W)) ^ (1 / p)
      have hd_pos : 0 < d := Real.rpow_pos_of_pos (div_pos hε (mul_pos two_pos hW_pos)) (1 / p)
      obtain ⟨N, hN⟩ := tendsto_zero_uniform_of_isBounded_and_isEquinormed hA heq d hd_pos
      refine ⟨N, fun a ha i hi ↦ ?_⟩
      obtain ⟨σk, _, hσk_anti, hσk_eq⟩ := exists_embedding_truncSeminorm_rpow_eq p hp w k a
      have htrunc_le : truncNormPow p hp w k a ≤
          ∑ m ∈ Finset.range k, |a (σ a m)| ^ p * w m := by
        rw [truncNormPow_apply, hσk_eq]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hle := abs_embedding_trunc_le_antitone a hσk_anti (hσ_anti a ha) (hσ_cov a ha)
          (Finset.mem_range.mp hm)
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) hle hp_pos.le) (w.nonneg m)
      let S_lt : Finset ℕ := (Finset.range k).filter (fun m ↦ σ a m < i)
      let S_ge : Finset ℕ := (Finset.range k).filter (fun m ↦ ¬ σ a m < i)
      have hhead_ge : ∑ m ∈ S_lt, |a (σ a m)| ^ p * w m ≤ normHeadOf p hp w (σ a) i a := by
        have hcongr : ∑ m ∈ S_lt, |a (σ a m)| ^ p * w m =
            ∑ m ∈ S_lt, |a (σ a m)| ^ p * invWeight w (σ a) (σ a m) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [invWeight_apply_eq]
        have himg : ∑ m ∈ S_lt, |a (σ a m)| ^ p * invWeight w (σ a) (σ a m) =
            ∑ j ∈ S_lt.image (σ a), |a j| ^ p * invWeight w (σ a) j :=
          (Finset.sum_image (f := fun j : ℕ ↦ |a j| ^ p * invWeight w (σ a) j)
            fun _ _ _ _ heq ↦ (σ a).injective heq).symm
        have hsub : S_lt.image (σ a) ⊆ Finset.range i := by
          intro j hj
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
        rw [hcongr, himg, normHeadOf_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ mul_nonneg (by positivity) (invWeight_nonneg w (σ a) _)
      have htail_part : ∑ m ∈ S_ge, |a (σ a m)| ^ p * w m < ε / 2 := by
        have hrewrite : ∑ m ∈ S_ge, |a (σ a m)| ^ p * w m =
            ∑ m ∈ Finset.range k, if i ≤ σ a m then |a (σ a m)| ^ p * w m else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [not_lt]
        rw [hrewrite]
        have hsum_lt : ∑ m ∈ Finset.range k, (if i ≤ σ a m then |a (σ a m)| ^ p * w m else 0) <
            ∑ m ∈ Finset.range k, d ^ p * w m := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hk_pos⟩ fun m _ ↦ ?_
          by_cases him : i ≤ σ a m
          · simp only [him, ↓reduceIte]
            have hlt : |a (σ a m)| < d := hN a ha (σ a m) (hi.trans him)
            exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (abs_nonneg _) hlt hp_pos) (w.pos m)
          · simp only [him, ↓reduceIte]
            exact mul_pos (Real.rpow_pos_of_pos hd_pos p) (w.pos m)
        have hdp : d ^ p = ε / (2 * W) := by
          dsimp only [d]
          rw [← Real.rpow_mul (div_pos hε (mul_pos two_pos hW_pos)).le,
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hrhs : ∑ m ∈ Finset.range k, d ^ p * w m = ε / 2 := by
          rw [← Finset.mul_sum, show ∑ m ∈ Finset.range k, w m = W from rfl, hdp]
          field_simp
        exact hsum_lt.trans_eq hrhs
      have hsum_split : ∑ m ∈ Finset.range k, |a (σ a m)| ^ p * w m =
          (∑ m ∈ S_lt, |a (σ a m)| ^ p * w m) + ∑ m ∈ S_ge, |a (σ a m)| ^ p * w m :=
        (Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun m ↦ σ a m < i)
          (fun m ↦ |a (σ a m)| ^ p * w m)).symm
      have hnorm_split := normHeadOf_add_normTailOf p hp w (σ a) i a
      rw [tsum_abs_rpow_mul_invWeight_of_antitone a (hσ_anti a ha) (hσ_cov a ha)] at hnorm_split
      have hk_a := hk k le_rfl a ha
      rw [← truncNormPow_apply] at hk_a
      linarith
  · intro htail
    refine (isEquinormed_truncSeminorm_iff_eventually_rpow p hp w hA).mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := htail ε hε
    refine ⟨N, fun i hi a ha ↦ ?_⟩
    have hsplit := normHeadOf_add_normTailOf p hp w (σ a) i a
    rw [tsum_abs_rpow_mul_invWeight_of_antitone a (hσ_anti a ha) (hσ_cov a ha)] at hsplit
    have hle := normHeadOf_le_truncNormPow p hp w (σ a) i a
    have hlt := hN a ha i hi
    rw [truncNormPow_apply] at hle
    linarith

/-- On a bounded subset `A ⊆ LorentzSeq p hp w`, `A` is equinormed with respect to
`truncSeminorm p hp w` if and only if `normTail p hp w i a` converges to `0` uniformly on `A`
as `i → ∞`. -/
theorem isEquinormed_iff_uniform_normTail {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A) :
    Seminorm.IsEquinormed (truncSeminorm p hp w) A ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ a ∈ A, ∀ i ≥ N, normTail p hp w i a < ε := by
  simpa only [normTail_def] using
    isEquinormed_iff_uniform_normTailOf hA optimalRearrangement
      (fun a _ ↦ optimalRearrangement_antitone a)
      (fun a _ _ hm ↦ mem_range_optimalRearrangement_of_ne_zero a hm)

/-- On a bounded subset `A ⊆ LorentzSeq p hp w`, `A` is equinormed with respect to
`truncSeminorm p hp w` if and only if `normHead p hp w i a` converges uniformly to `‖a‖ ^ p`
on `A` as `i → ∞`. -/
theorem isEquinormed_iff_tendstoUniformlyOn_normHead {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A) :
    Seminorm.IsEquinormed (truncSeminorm p hp w) A ↔
      TendstoUniformlyOn (fun i a ↦ normHead p hp w i a) (fun a ↦ ‖a‖ ^ p) Filter.atTop A := by
  rw [isEquinormed_iff_uniform_normTail hA, Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    rw [Filter.eventually_atTop]
    refine ⟨N, fun i hi a ha ↦ ?_⟩
    have hsplit : ‖a‖ ^ p - normHead p hp w i a = normTail p hp w i a := by
      linarith [normHead_add_normTail p hp w i a]
    rw [Real.dist_eq, hsplit, abs_of_nonneg (normTail_nonneg p hp w i a)]
    exact hN a ha i hi
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h ε hε)
    refine ⟨N, fun a ha i hi ↦ ?_⟩
    have hsplit : ‖a‖ ^ p - normHead p hp w i a = normTail p hp w i a := by
      linarith [normHead_add_normTail p hp w i a]
    have hlt := hN i hi a ha
    rwa [Real.dist_eq, hsplit, abs_of_nonneg (normTail_nonneg p hp w i a)] at hlt

/-- Norm-tail precompactness criterion: a subset `A ⊆ LorentzSeq p hp w` is totally bounded if and
only if `A` is bounded and `normTail p hp w i a` converges to `0` uniformly on `A` as `i → ∞`. -/
theorem totallyBounded_iff_isBounded_and_uniform_normTail {p : ℝ} {hp : 1 ≤ p}
    {w : WeightSequence} (A : Set (LorentzSeq p hp w)) :
    TotallyBounded A ↔
      Bornology.IsBounded A ∧ ∀ ε > 0, ∃ N : ℕ, ∀ a ∈ A, ∀ i ≥ N, normTail p hp w i a < ε := by
  rw [totallyBounded_iff_isBounded_and_isEquinormed A]
  exact ⟨fun ⟨hA, heq⟩ ↦ ⟨hA, (isEquinormed_iff_uniform_normTail hA).mp heq⟩,
    fun ⟨hA, htail⟩ ↦ ⟨hA, (isEquinormed_iff_uniform_normTail hA).mpr htail⟩⟩

/-- Norm-tail relative compactness criterion: `closure A` is compact in `LorentzSeq p hp w` if
and only if `A` is bounded and `normTail p hp w i a` converges to `0` uniformly on `A` as
`i → ∞`. -/
theorem isCompact_closure_iff_isBounded_and_uniform_normTail {p : ℝ} {hp : 1 ≤ p}
    {w : WeightSequence} (A : Set (LorentzSeq p hp w)) :
    IsCompact (closure A) ↔
      Bornology.IsBounded A ∧ ∀ ε > 0, ∃ N : ℕ, ∀ a ∈ A, ∀ i ≥ N, normTail p hp w i a < ε := by
  rw [isCompact_closure_iff_isBounded_and_isEquinormed A]
  exact ⟨fun ⟨hA, heq⟩ ↦ ⟨hA, (isEquinormed_iff_uniform_normTail hA).mp heq⟩,
    fun ⟨hA, htail⟩ ↦ ⟨hA, (isEquinormed_iff_uniform_normTail hA).mpr htail⟩⟩

/-! ### Non-degenerate joint-hypothesis witness for the main compactness criteria -/

/-- The infinite scaled basis `{invSqrtBasis k | k : ℕ}` in `L_{1, invSqrtWeight}` satisfies
uniform decay of `normTail` (and hence all joint hypotheses of Theorems 4.1, 4.2, and
Corollary 4.1). -/
theorem uniform_normTail_range_invSqrtBasis :
    ∀ ε > 0, ∃ N : ℕ, ∀ a ∈ Set.range invSqrtBasis,
      ∀ i ≥ N, normTail 1 le_rfl invSqrtWeight i a < ε :=
  (isEquinormed_iff_uniform_normTail isBounded_range_invSqrtBasis).mp
    isEquinormed_range_invSqrtBasis

/-- Direct application of `totallyBounded_iff_isBounded_and_uniform_normTail` to the non-degenerate
infinite family `{invSqrtBasis k | k : ℕ}`. -/
theorem totallyBounded_range_invSqrtBasis_via_normTail :
    TotallyBounded (Set.range invSqrtBasis) :=
  (totallyBounded_iff_isBounded_and_uniform_normTail (Set.range invSqrtBasis)).mpr
    ⟨isBounded_range_invSqrtBasis, uniform_normTail_range_invSqrtBasis⟩

end Papers.arxiv_2406_09565
