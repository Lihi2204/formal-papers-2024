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

public import Papers.arxiv_2406_09565.Basic
public import Papers.arxiv_2406_09565.Rearrangement
public import Papers.arxiv_2406_09565.RegularTruncation

/-!
# Uniform Decay and Majorizing Witnesses in Lorentz Sequence Spaces

This module formalizes Lemmas 4.1–4.3 (`mainlem1`–`mainlem3`) and Remark 4.1 (the `gamma` /
`gammaInv` majorizing sequence and compact non-`L_{1, w}` witness `invSqrtBasis`) from Section 4
of Paweł Sawicki's paper *Compactness in Lorentz sequence spaces* (`arXiv:2406.09565`) under
standard Lean axioms.

## Main declarations

* `exists_nat_abs_lt_of_antitone`, `exists_nat_abs_optimalRearrangement_lt`,
  `exists_nat_abs_optimalRearrangement_lt_forall`, and `exists_nat_card_le_abs`: bounded number of
  large-coordinate repetitions on bounded sets (`mainlem1`).
* `truncNormPow`, `minEquinormIndex`, `eq_zero_ge_of_bddAbove_minEquinormIndex`, and
  `isEquinormed_sub_of_bddAbove_minEquinormIndex`: the minimal equinormedness cutoff `n(ε)` and
  the finite-support dichotomy (`mainlem2`).
* `tendsto_zero_uniform_of_isBounded_and_isEquinormed`: uniform convergence to `0` on bounded
  equinormed sets (`mainlem3`).
* `gamma`, `gammaInv`, `abs_le_gammaInv`, `invSqrtBasis`, `isCompact_closure_range_invSqrtBasis`,
  and `not_memLorentzSeq_gammaInv_range_invSqrtBasis`: the majorizing sequence `γ⁻¹` and compact
  witness showing `γ⁻¹` need not lie in `L_{p, w}`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09565

open Filter Finset
open scoped NNReal ENNReal Pointwise Topology

/-! ### Bounded coordinate repetitions (`mainlem1`) -/

/-- For any bounded subset `A ⊆ LorentzSeq p hp w` and threshold `d > 0`, there is a uniform index
`L : ℕ` such that every nonincreasing rearrangement of any `a ∈ A` drops strictly below `d` at
index `L`. -/
theorem exists_nat_abs_lt_of_antitone {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A) {d : ℝ} (hd : 0 < d) :
    ∃ L : ℕ, ∀ a ∈ A, ∀ σ : ℕ ↪ ℕ, Antitone (fun i : ℕ ↦ |a (σ i)|) → |a (σ L)| < d := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA
  let M : ℝ := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  have hM : ∀ a ∈ A, ‖a‖ ≤ M := fun a ha ↦ (hC a ha).trans (le_max_left C 0)
  have hdp : 0 < d ^ p := Real.rpow_pos_of_pos hd p
  obtain ⟨L, hL⟩ := w.exists_sum_gt (M ^ p / d ^ p)
  have hL_mul : M ^ p < d ^ p * ∑ i ∈ Finset.range L, w i := (div_lt_iff₀' hdp).mp hL
  refine ⟨L, fun a ha σ hσ ↦ ?_⟩
  by_contra! hd_le
  have hsum_ge : d ^ p * ∑ i ∈ Finset.range L, w i ≤ ∑ i ∈ Finset.range L, |a (σ i)| ^ p * w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ L := (Finset.mem_range.mp hi).le
    have hdi : d ≤ |a (σ i)| := hd_le.trans (hσ hi_le)
    have hrpow : d ^ p ≤ |a (σ i)| ^ p := Real.rpow_le_rpow hd.le hdi hp_pos.le
    exact mul_le_mul_of_nonneg_right hrpow (w.nonneg i)
  have hsum_le : ∑ i ∈ Finset.range L, |a (σ i)| ^ p * w i ≤ ‖a‖ ^ p :=
    ((a.summable_embedding σ).sum_le_tsum (Finset.range L) fun i _ ↦
      mul_nonneg (by positivity) (w.nonneg i)).trans (a.tsum_embedding_le_norm_rpow σ)
  have hnorm_le : ‖a‖ ^ p ≤ M ^ p := Real.rpow_le_rpow (norm_nonneg a) (hM a ha) hp_pos.le
  linarith

/-- For a fixed threshold `d > 0` and any bounded set `A ⊆ LorentzSeq p hp w`, there exists
`L : ℕ` such that `|a (optimalRearrangement a L)| < d` for all `a ∈ A`. -/
theorem exists_nat_abs_optimalRearrangement_lt {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A) {d : ℝ} (hd : 0 < d) :
    ∃ L : ℕ, ∀ a ∈ A, |a (optimalRearrangement a L)| < d := by
  obtain ⟨L, hL⟩ := exists_nat_abs_lt_of_antitone hA hd
  exact ⟨L, fun a ha ↦ hL a ha (optimalRearrangement a) (optimalRearrangement_antitone a)⟩

/-- If `A ⊆ LorentzSeq p hp w` is bounded, then for every `d > 0` there exists `L : ℕ` such
that `|a (optimalRearrangement a L)| < d` for all `a ∈ A`. -/
theorem exists_nat_abs_optimalRearrangement_lt_forall {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A) :
    ∀ d > 0, ∃ L : ℕ, ∀ a ∈ A, |a (optimalRearrangement a L)| < d :=
  fun _ hd ↦ exists_nat_abs_optimalRearrangement_lt hA hd

/-- On any bounded set `A ⊆ LorentzSeq p hp w`, for every `d > 0` there is a uniform bound
`L : ℕ` on the number of indices `j` with `d ≤ |a j|`. -/
theorem exists_nat_card_le_abs {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A) {d : ℝ} (hd : 0 < d) :
    ∃ L : ℕ, ∀ a ∈ A, {j : ℕ | d ≤ |a j|}.Finite ∧ {j : ℕ | d ≤ |a j|}.ncard ≤ L := by
  obtain ⟨L, hL⟩ := exists_nat_abs_optimalRearrangement_lt hA hd
  refine ⟨L, fun a ha ↦ ⟨finite_setOf_le_abs a hd, ?_⟩⟩
  let s : Finset ℕ := (Finset.range L).image (optimalRearrangement a)
  have hsub : {j : ℕ | d ≤ |a j|} ⊆ (s : Set ℕ) := by
    intro j hj
    have haj_ne : a j ≠ 0 := fun h0 ↦ by
      have : d ≤ 0 := by simpa [h0] using hj
      linarith
    obtain ⟨k, rfl⟩ := mem_range_optimalRearrangement_of_ne_zero a haj_ne
    have hk_lt : k < L := by
      by_contra! hLk
      have hle : |a (optimalRearrangement a k)| ≤ |a (optimalRearrangement a L)| :=
        optimalRearrangement_antitone a hLk
      have hdj : d ≤ |a (optimalRearrangement a k)| := hj
      linarith [hdj, hL a ha]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (optimalRearrangement a)
      (Finset.mem_range.mpr hk_lt))
  calc
    {j : ℕ | d ≤ |a j|}.ncard ≤ (s : Set ℕ).ncard := Set.ncard_le_ncard hsub s.finite_toSet
    _ = s.card := Set.ncard_coe_finset s
    _ ≤ (Finset.range L).card := Finset.card_image_le
    _ = L := Finset.card_range L

/-! ### Truncation `p`-th power `S_i`, minimal cutoff `n(ε)`, and `mainlem2` -/

/-- The `p`-th power `S_i(a) = (truncSeminorm p hp w i a) ^ p` of the `i`-th truncation
seminorm. -/
noncomputable def truncNormPow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) : ℝ :=
  (truncSeminorm p hp w i a) ^ p

/-- Definitional unfolding of `truncNormPow`. -/
theorem truncNormPow_def (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    truncNormPow p hp w i a = (truncSeminorm p hp w i a) ^ p :=
  rfl

/-- Evaluation of `truncNormPow`. -/
@[simp, grind =]
theorem truncNormPow_apply (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    truncNormPow p hp w i a = (truncSeminorm p hp w i a) ^ p :=
  rfl

/-- `truncNormPow` is always nonnegative. -/
theorem truncNormPow_nonneg (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    0 ≤ truncNormPow p hp w i a :=
  Real.rpow_nonneg (apply_nonneg (truncSeminorm p hp w i) a) p

/-- `truncNormPow` is monotone in the truncation index `i`. -/
theorem monotone_truncNormPow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence)
    (a : LorentzSeq p hp w) :
    Monotone (fun i : ℕ ↦ truncNormPow p hp w i a) := fun i j hij ↦ by
  dsimp only
  rw [truncNormPow_apply, truncNormPow_apply]
  exact Real.rpow_le_rpow (apply_nonneg (truncSeminorm p hp w i) a)
    (monotone_truncSeminorm p hp w hij a) (zero_le_one.trans hp)

/-- `truncNormPow p hp w i a` is bounded above by `‖a‖ ^ p`. -/
theorem truncNormPow_le_norm_rpow (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (i : ℕ)
    (a : LorentzSeq p hp w) :
    truncNormPow p hp w i a ≤ ‖a‖ ^ p := by
  rw [truncNormPow_apply]
  exact Real.rpow_le_rpow (apply_nonneg (truncSeminorm p hp w i) a)
    (truncSeminorm_le_norm p hp w i a) (zero_le_one.trans hp)

/-- `truncNormPow p hp w n a = ‖a‖ ^ p` if and only if `a` vanishes at all indices `k ≥ n`. -/
theorem truncNormPow_eq_norm_rpow_iff (p : ℝ) (hp : 1 ≤ p) (w : WeightSequence) (n : ℕ)
    (a : LorentzSeq p hp w) :
    truncNormPow p hp w n a = ‖a‖ ^ p ↔ ∀ k ≥ n, a k = 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [← truncSeminorm_eq_norm_iff_eq_zero_ge p hp w n a, truncNormPow_apply]
  exact Real.rpow_left_injOn hp_pos.ne' |>.eq_iff (apply_nonneg (truncSeminorm p hp w n) a)
    (norm_nonneg a)

/-- The minimal truncation cutoff `n(ε)` witnessing `‖a‖ ^ p - S_n(a) < ε` for all `a ∈ A`. -/
noncomputable def minEquinormIndex {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (A : Set (LorentzSeq p hp w)) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ∀ a ∈ A, ‖a‖ ^ p - truncNormPow p hp w n a < ε then Nat.find h else 0

private lemma exists_minEquinormIndex_cutoff {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A)
    (heq : Seminorm.IsEquinormed (truncSeminorm p hp w) A) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ a ∈ A, ‖a‖ ^ p - truncNormPow p hp w n a < ε := by
  obtain ⟨n, hn⟩ := (isEquinormed_truncSeminorm_iff_rpow p hp w hA).mp heq (ε / 2) (half_pos hε)
  refine ⟨n, fun a ha ↦ ?_⟩
  have hle := hn a ha
  rw [← truncNormPow_apply] at hle
  linarith

/-- On a bounded equinormed set `A`, `minEquinormIndex A ε` satisfies the defining uniform
approximation bound for `ε > 0`. -/
theorem minEquinormIndex_spec {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A)
    (heq : Seminorm.IsEquinormed (truncSeminorm p hp w) A) {ε : ℝ} (hε : 0 < ε) :
    ∀ a ∈ A, ‖a‖ ^ p - truncNormPow p hp w (minEquinormIndex A ε) a < ε := by
  classical
  have hex := exists_minEquinormIndex_cutoff hA heq hε
  change ∀ a ∈ A, ‖a‖ ^ p - truncNormPow p hp w
    (if h : ∃ n : ℕ, ∀ a ∈ A, ‖a‖ ^ p - truncNormPow p hp w n a < ε then Nat.find h else 0) a < ε
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- Minimality of `minEquinormIndex A ε`: any cutoff `m` satisfying the bound for `ε` is at least
`minEquinormIndex A ε`. -/
theorem minEquinormIndex_le {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} {ε : ℝ} {m : ℕ}
    (hm : ∀ a ∈ A, ‖a‖ ^ p - truncNormPow p hp w m a < ε) :
    minEquinormIndex A ε ≤ m := by
  classical
  have hex : ∃ n : ℕ, ∀ a ∈ A, ‖a‖ ^ p - truncNormPow p hp w n a < ε := ⟨m, hm⟩
  change (if h : ∃ n : ℕ, ∀ a ∈ A, ‖a‖ ^ p - truncNormPow p hp w n a < ε
    then Nat.find h else 0) ≤ m
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex hm

/-- Antitonicity of `minEquinormIndex A` in `ε > 0` on bounded equinormed sets. -/
theorem minEquinormIndex_antitone {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A)
    (heq : Seminorm.IsEquinormed (truncSeminorm p hp w) A) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hε : ε₁ ≤ ε₂) :
    minEquinormIndex A ε₂ ≤ minEquinormIndex A ε₁ :=
  minEquinormIndex_le fun a ha ↦ (minEquinormIndex_spec hA heq hε₁ a ha).trans_le hε

/-- If `minEquinormIndex A ε` is uniformly bounded above as `ε` varies over positive reals, then
all elements of `A` vanish outside a single finite prefix. -/
theorem eq_zero_ge_of_bddAbove_minEquinormIndex {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A)
    (heq : Seminorm.IsEquinormed (truncSeminorm p hp w) A)
    (hm : ∃ m : ℕ, ∀ ε > 0, minEquinormIndex A ε ≤ m) :
    ∃ m : ℕ, ∀ a ∈ A, ∀ i ≥ m, a i = 0 := by
  obtain ⟨m, hm⟩ := hm
  refine ⟨m, fun a ha ↦ (truncNormPow_eq_norm_rpow_iff p hp w m a).mp ?_⟩
  have hle : truncNormPow p hp w m a ≤ ‖a‖ ^ p := truncNormPow_le_norm_rpow p hp w m a
  have hge : ‖a‖ ^ p ≤ truncNormPow p hp w m a := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hm_le := hm ε hε
    have hmono := monotone_truncNormPow p hp w a hm_le
    have hspec := minEquinormIndex_spec hA heq hε a ha
    linarith
  exact le_antisymm hle hge

/-- If `minEquinormIndex A ε` is bounded above independently of `ε > 0` on a bounded
equinormed set `A`, then `A - A` is equinormed with respect to `truncSeminorm p hp w`. -/
theorem isEquinormed_sub_of_bddAbove_minEquinormIndex {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A)
    (heq : Seminorm.IsEquinormed (truncSeminorm p hp w) A)
    (hm : ∃ m : ℕ, ∀ ε > 0, minEquinormIndex A ε ≤ m) :
    Seminorm.IsEquinormed (truncSeminorm p hp w) (A - A) := by
  obtain ⟨m, hm_zero⟩ := eq_zero_ge_of_bddAbove_minEquinormIndex hA heq hm
  rw [Seminorm.isEquinormed_def]
  intro ε hε
  refine ⟨m, fun z hz ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  have hzero : ∀ k ≥ m, (a - b) k = 0 := fun k hk ↦ by
    rw [LorentzSeq.sub_apply, hm_zero a ha k hk, hm_zero b hb k hk, sub_zero]
  have hnorm_eq : truncSeminorm p hp w m (a - b) = ‖a - b‖ :=
    (truncSeminorm_eq_norm_iff_eq_zero_ge p hp w m (a - b)).mpr hzero
  linarith

/-! ### Uniform convergence to `0` (`mainlem3`) -/

/-- Every bounded equinormed subset `A ⊆ LorentzSeq p hp w` converges to `0` uniformly in the
coordinate index. -/
theorem tendsto_zero_uniform_of_isBounded_and_isEquinormed {p : ℝ} {hp : 1 ≤ p}
    {w : WeightSequence} {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A)
    (heq : Seminorm.IsEquinormed (truncSeminorm p hp w) A) :
    ∀ d > 0, ∃ N : ℕ, ∀ a ∈ A, ∀ n ≥ N, |a n| < d := by
  by_cases hm : ∃ m : ℕ, ∀ ε > 0, minEquinormIndex A ε ≤ m
  · obtain ⟨m, hm_zero⟩ := eq_zero_ge_of_bddAbove_minEquinormIndex hA heq hm
    intro d hd
    refine ⟨m, fun a ha n hn ↦ ?_⟩
    rw [hm_zero a ha n hn, abs_zero]
    exact hd
  · push Not at hm
    by_contra! hcontra
    obtain ⟨d, hd, hcontra⟩ := hcontra
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    obtain ⟨L, hL⟩ := exists_nat_card_le_abs hA (half_pos hd)
    have hL_pos : 1 ≤ L := by
      obtain ⟨a₀, ha₀, n₀, _, hdn₀⟩ := hcontra 0
      obtain ⟨hfin₀, hcard₀⟩ := hL a₀ ha₀
      have hmem₀ : n₀ ∈ {j : ℕ | d / 2 ≤ |a₀ j|} := show d / 2 ≤ |a₀ n₀| by linarith
      have hpos₀ : 0 < {j : ℕ | d / 2 ≤ |a₀ j|}.ncard :=
        (Set.ncard_pos hfin₀).mpr ⟨n₀, hmem₀⟩
      omega
    let δ : ℝ := (d ^ p - (d / 2) ^ p) * w L
    have hd_pow_lt : (d / 2) ^ p < d ^ p :=
      Real.rpow_lt_rpow (by positivity) (half_lt_self hd) hp_pos
    have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hd_pow_lt) (w.pos L)
    obtain ⟨ε₁, hε₁_pos, hL_lt_ε₁⟩ := hm L
    let ε : ℝ := min ε₁ (δ / 2)
    have hε_pos : 0 < ε := lt_min hε₁_pos (half_pos hδ_pos)
    have hL_lt_k : L < minEquinormIndex A ε :=
      hL_lt_ε₁.trans_le (minEquinormIndex_antitone hA heq hε_pos (min_le_left _ _))
    let k : ℕ := minEquinormIndex A ε
    have hk_spec := minEquinormIndex_spec hA heq hε_pos
    obtain ⟨a, ha, n, hkn, hdn⟩ := hcontra k
    obtain ⟨σk, hσk_lt, hσk_anti, hσk_eq⟩ := exists_embedding_truncSeminorm_rpow_eq p hp w k a
    let S₁ : Finset ℕ := (Finset.range k).filter (fun i ↦ d / 2 ≤ |a (σk i)|)
    have hS₁_card : S₁.card + 1 ≤ L := by
      obtain ⟨hfin, hcard_le⟩ := hL a ha
      have hn_notMem : n ∉ S₁.image σk := by
        intro hmem
        obtain ⟨i, hiS, hieq⟩ := Finset.mem_image.mp hmem
        have hik : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
        have hlt := hσk_lt i hik
        omega
      have hsub : insert n (S₁.image σk) ⊆ hfin.toFinset := by
        intro j hj
        rw [Finset.mem_insert] at hj
        refine hfin.mem_toFinset.mpr ?_
        rcases hj with rfl | hj
        · exact le_trans (half_lt_self hd).le hdn
        · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hj
          exact (Finset.mem_filter.mp hiS).2
      have hcard_insert : (insert n (S₁.image σk)).card = S₁.card + 1 := by
        rw [Finset.card_insert_of_notMem hn_notMem,
          Finset.card_image_of_injective S₁ σk.injective]
      have hle_fin : (insert n (S₁.image σk)).card ≤ hfin.toFinset.card :=
        Finset.card_le_card hsub
      have htoFinset_eq : hfin.toFinset.card = {j : ℕ | d / 2 ≤ |a j|}.ncard := by
        rw [← Set.ncard_coe_finset hfin.toFinset, Set.Finite.coe_toFinset]
      omega
    have hLm1_lt_k : L - 1 < k := by omega
    have hLm1_abs_lt : |a (σk (L - 1))| < d / 2 := by
      by_contra! hge
      have hsub : Finset.range L ⊆ S₁ := by
        intro i hi
        have hiL : i < L := Finset.mem_range.mp hi
        have hik : i < k := hiL.trans hL_lt_k
        have hi_le : i ≤ L - 1 := Nat.le_sub_one_of_lt hiL
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik,
          hge.trans (hσk_anti i hik (L - 1) hLm1_lt_k hi_le)⟩
      have hcard_ge := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard_ge
      omega
    let S₂ : Finset ℕ := (Finset.range k).filter (fun i ↦ d ≤ |a (σk i)|)
    let k' : ℕ := S₂.card
    have hS₂_sub : S₂ ⊆ S₁ := by
      intro i hi
      obtain ⟨hir, hid⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hir, (half_lt_self hd).le.trans hid⟩
    have hk'_le : k' ≤ L - 1 := by
      have := Finset.card_le_card hS₂_sub
      omega
    have hk'_lt_k : k' < k := hk'_le.trans_lt hLm1_lt_k
    have hk'_abs_lt : |a (σk k')| < d := by
      by_contra! hge
      have hsub : Finset.range (k' + 1) ⊆ S₂ := by
        intro i hi
        have hik' : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hik : i < k := hik'.trans_lt hk'_lt_k
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik,
          hge.trans (hσk_anti i hik k' hk'_lt_k hik')⟩
      have hcard_ge := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard_ge
      omega
    let τfun : ℕ → ℕ := fun i ↦
      if i < k' then σk i
      else if i = k' then n
      else if i < k then σk (i - 1)
      else max k (n + 1) + i
    have hτ_lt : ∀ x < k', τfun x = σk x := fun x hx ↦ by simp [τfun, hx]
    have hτ_k' : τfun k' = n := by simp [τfun]
    have hτ_mid : ∀ x, k' < x → x < k → τfun x = σk (x - 1) := fun x h1 h2 ↦ by
      simp [τfun, show ¬ x < k' by omega, show x ≠ k' by omega, h2]
    have hτ_ge : ∀ x, k ≤ x → τfun x = max k (n + 1) + x := fun x hx ↦ by
      simp [τfun, show ¬ x < k' by omega, show x ≠ k' by omega, show ¬ x < k by omega]
    have hτ_inj : Function.Injective τfun := by
      intro i j hij
      by_contra hne
      wlog hij_lt : i < j generalizing i j
      · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hij_lt) (Ne.symm hne))
      rcases lt_trichotomy i k' with hi1 | rfl | hi1
      · have hσi : σk i < k := hσk_lt i (hi1.trans hk'_lt_k)
        rw [hτ_lt i hi1] at hij
        rcases lt_trichotomy j k' with hj1 | rfl | hj1
        · rw [hτ_lt j hj1] at hij; exact hne (σk.injective hij)
        · rw [hτ_k'] at hij; omega
        · by_cases hj2 : j < k
          · rw [hτ_mid j hj1 hj2] at hij
            have heq := σk.injective hij; omega
          · rw [hτ_ge j (Nat.not_lt.mp hj2)] at hij; omega
      · rw [hτ_k'] at hij
        by_cases hj2 : j < k
        · have hσj : σk (j - 1) < k := hσk_lt (j - 1) (by omega)
          rw [hτ_mid j hij_lt hj2] at hij; omega
        · rw [hτ_ge j (Nat.not_lt.mp hj2)] at hij; omega
      · by_cases hi2 : i < k
        · have hσi : σk (i - 1) < k := hσk_lt (i - 1) (by omega)
          rw [hτ_mid i hi1 hi2] at hij
          by_cases hj2 : j < k
          · rw [hτ_mid j (hi1.trans hij_lt) hj2] at hij
            have heq := σk.injective hij; omega
          · rw [hτ_ge j (Nat.not_lt.mp hj2)] at hij; omega
        · rw [hτ_ge i (Nat.not_lt.mp hi2), hτ_ge j (by omega)] at hij; omega
    let τ : ℕ ↪ ℕ := ⟨τfun, hτ_inj⟩
    let c : ℕ → ℝ := fun j ↦ |a (σk j)| ^ p
    have hc_anti : ∀ i j : ℕ, i ≤ j → j < k → c j ≤ c i := fun i j hij hjk ↦
      Real.rpow_le_rpow (abs_nonneg _) (hσk_anti i (hij.trans_lt hjk) j hjk hij) hp_pos.le
    have hsplit : Finset.range k = Finset.range k' ∪ Finset.Ico k' k := by
      rw [← Nat.Ico_zero_eq_range k, ← Nat.Ico_zero_eq_range k']
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le k') hk'_lt_k.le).symm
    have hdisj : Disjoint (Finset.range k') (Finset.Ico k' k) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        rw [Finset.mem_range] at hx₁; rw [Finset.mem_Ico] at hx₂; omega
    have hτ_sum : ∑ i ∈ Finset.range k, |a (τ i)| ^ p * w i =
        (∑ i ∈ Finset.range k', c i * w i) + |a n| ^ p * w k' +
          ∑ j ∈ Finset.Ico k' (k - 1), c j * w (j + 1) := by
      rw [hsplit, Finset.sum_union hdisj]
      have hpref : ∑ i ∈ Finset.range k', |a (τ i)| ^ p * w i =
          ∑ i ∈ Finset.range k', c i * w i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hτi : τ i = σk i := hτ_lt i (Finset.mem_range.mp hi); rw [hτi]
      have hico : ∑ i ∈ Finset.Ico k' k, |a (τ i)| ^ p * w i =
          |a n| ^ p * w k' + ∑ j ∈ Finset.Ico k' (k - 1), c j * w (j + 1) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hk'_lt_k, show τ k' = n from hτ_k']
        congr 1
        refine (Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_).symm
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro _ _ _ _ h; omega
        · intro i hi; rw [Finset.mem_Ico] at hi
          exact ⟨i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj
          have hτj : τ (j + 1) = σk j := by
            change τfun (j + 1) = σk j
            simpa only [Nat.add_sub_cancel] using hτ_mid (j + 1) (by omega) (by omega)
          rw [hτj]
      rw [hpref, hico, add_assoc]
    have hσk_sum : truncNormPow p hp w k a =
        (∑ i ∈ Finset.range k', c i * w i) + c k' * w k' +
          ∑ j ∈ Finset.Ico k' (k - 1), c (j + 1) * w (j + 1) := by
      rw [truncNormPow_apply, hσk_eq, hsplit, Finset.sum_union hdisj,
        Finset.sum_eq_sum_Ico_succ_bot hk'_lt_k]
      have hshift : ∑ i ∈ Finset.Ico (k' + 1) k, |a (σk i)| ^ p * w i =
          ∑ j ∈ Finset.Ico k' (k - 1), c (j + 1) * w (j + 1) := by
        refine (Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_).symm
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro _ _ _ _ h; omega
        · intro i hi; rw [Finset.mem_Ico] at hi
          exact ⟨i - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hshift, add_assoc]
    have hdiff_eq : ∑ i ∈ Finset.range k, |a (τ i)| ^ p * w i - truncNormPow p hp w k a =
        (|a n| ^ p - c k') * w k' +
          ∑ j ∈ Finset.Ico k' (k - 1), (c j - c (j + 1)) * w (j + 1) := by
      rw [hτ_sum, hσk_sum]
      have hsub_sum : (∑ j ∈ Finset.Ico k' (k - 1), c j * w (j + 1)) -
          (∑ j ∈ Finset.Ico k' (k - 1), c (j + 1) * w (j + 1)) =
          ∑ j ∈ Finset.Ico k' (k - 1), (c j - c (j + 1)) * w (j + 1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hLm1_le : L - 1 ≤ k - 1 := by omega
    have hico_split :
        ∑ j ∈ Finset.Ico k' (k - 1), (c j - c (j + 1)) * w (j + 1) =
          (∑ j ∈ Finset.Ico k' (L - 1), (c j - c (j + 1)) * w (j + 1)) +
            ∑ j ∈ Finset.Ico (L - 1) (k - 1), (c j - c (j + 1)) * w (j + 1) :=
      (Finset.sum_Ico_consecutive (fun j ↦ (c j - c (j + 1)) * w (j + 1)) hk'_le hLm1_le).symm
    have htail_nonneg :
        0 ≤ ∑ j ∈ Finset.Ico (L - 1) (k - 1), (c j - c (j + 1)) * w (j + 1) := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      exact mul_nonneg (sub_nonneg.mpr (hc_anti j (j + 1) (Nat.le_succ j) (by omega)))
        (w.nonneg _)
    have hhead_ge :
        (∑ j ∈ Finset.Ico k' (L - 1), (c j - c (j + 1))) * w L ≤
          ∑ j ∈ Finset.Ico k' (L - 1), (c j - c (j + 1)) * w (j + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hcj : 0 ≤ c j - c (j + 1) :=
        sub_nonneg.mpr (hc_anti j (j + 1) (Nat.le_succ j) (by omega))
      exact mul_le_mul_of_nonneg_left (w.antitone (by omega)) hcj
    have htele : ∀ b : ℕ, k' ≤ b →
        ∑ j ∈ Finset.Ico k' b, (c j - c (j + 1)) = c k' - c b := by
      intro b hb
      induction b with
      | zero => rw [Nat.le_zero.mp hb, Finset.Ico_self, Finset.sum_empty, sub_self]
      | succ b ih =>
        rcases eq_or_lt_of_le hb with heq | hlt
        · rw [heq, Finset.Ico_self, Finset.sum_empty, sub_self]
        · have hb' : k' ≤ b := Nat.lt_succ_iff.mp hlt
          rw [Finset.sum_Ico_succ_top hb', ih hb']; ring
    have hck'_le : c k' ≤ |a n| ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) (hk'_abs_lt.le.trans hdn) hp_pos.le
    have hfirst_ge : (|a n| ^ p - c k') * w L ≤ (|a n| ^ p - c k') * w k' :=
      mul_le_mul_of_nonneg_left (w.antitone (by omega)) (sub_nonneg.mpr hck'_le)
    have hsum_τ_le : ∑ i ∈ Finset.range k, |a (τ i)| ^ p * w i ≤ ‖a‖ ^ p :=
      ((a.summable_embedding τ).sum_le_tsum (Finset.range k) fun i _ ↦
        mul_nonneg (by positivity) (w.nonneg i)).trans (a.tsum_embedding_le_norm_rpow τ)
    have hδ_le : δ ≤ (|a n| ^ p - c (L - 1)) * w L :=
      mul_le_mul_of_nonneg_right (sub_le_sub (Real.rpow_le_rpow hd.le hdn hp_pos.le)
        (Real.rpow_le_rpow (abs_nonneg _) hLm1_abs_lt.le hp_pos.le)) (w.nonneg L)
    have hhead_ge' : (c k' - c (L - 1)) * w L ≤
        ∑ j ∈ Finset.Ico k' (L - 1), (c j - c (j + 1)) * w (j + 1) := by
      rwa [htele (L - 1) hk'_le] at hhead_ge
    have hdiff_ge : δ ≤ ∑ i ∈ Finset.range k, |a (τ i)| ^ p * w i - truncNormPow p hp w k a := by
      have h1 : (|a n| ^ p - c (L - 1)) * w L =
          (|a n| ^ p - c k') * w L + (c k' - c (L - 1)) * w L := by ring
      linarith [hdiff_eq, hico_split, htail_nonneg, hhead_ge', hfirst_ge, hδ_le]
    have hspec_a := hk_spec a ha
    have hε_lt_δ : ε < δ := (min_le_right ε₁ (δ / 2)).trans_lt (half_lt_self hδ_pos)
    linarith

/-! ### Section 4 Notice: `gamma`, `gammaInv`, majorizing sequence, and compact witness -/

/-- The uniform decay modulus `γ(d)` on a set `A ⊆ LorentzSeq p hp w`: the least `N : ℕ` such
that `|a n| < d` for all `a ∈ A` and `n ≥ N` (defaulting to `0` if none exists). -/
noncomputable def gamma {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (A : Set (LorentzSeq p hp w)) (d : ℝ) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, ∀ a ∈ A, ∀ n ≥ N, |a n| < d then Nat.find h else 0

/-- On a bounded equinormed set `A`, `gamma A d` witnesses uniform coordinate decay below
`d > 0`. -/
theorem gamma_spec {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence} {A : Set (LorentzSeq p hp w)}
    (hA : Bornology.IsBounded A)
    (heq : Seminorm.IsEquinormed (truncSeminorm p hp w) A) {d : ℝ} (hd : 0 < d) :
    ∀ a ∈ A, ∀ n ≥ gamma A d, |a n| < d := by
  classical
  have hex := tendsto_zero_uniform_of_isBounded_and_isEquinormed hA heq d hd
  change ∀ a ∈ A, ∀ n ≥ (if h : ∃ N : ℕ, ∀ a ∈ A, ∀ n ≥ N, |a n| < d
    then Nat.find h else 0), |a n| < d
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- Minimality of `gamma A d`: any `N` witnessing uniform decay below `d` satisfies
`gamma A d ≤ N`. -/
theorem gamma_le {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence} {A : Set (LorentzSeq p hp w)}
    {d : ℝ} {N : ℕ} (hN : ∀ a ∈ A, ∀ n ≥ N, |a n| < d) :
    gamma A d ≤ N := by
  classical
  have hex : ∃ M : ℕ, ∀ a ∈ A, ∀ n ≥ M, |a n| < d := ⟨N, hN⟩
  change (if h : ∃ M : ℕ, ∀ a ∈ A, ∀ n ≥ M, |a n| < d then Nat.find h else 0) ≤ N
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex hN

/-- Antitonicity of `gamma A` in `d > 0` on bounded equinormed sets. -/
theorem gamma_antitone {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence} {A : Set (LorentzSeq p hp w)}
    (hA : Bornology.IsBounded A)
    (heq : Seminorm.IsEquinormed (truncSeminorm p hp w) A) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁)
    (hd : d₁ ≤ d₂) :
    gamma A d₂ ≤ gamma A d₁ :=
  gamma_le fun a ha n hn ↦ (gamma_spec hA heq hd₁ a ha n hn).trans_le hd

/-- The reverse sequence `γ⁻¹(n) = sSup {d > 0 | n < gamma A d}` majorizing every element of `A`. -/
noncomputable def gammaInv {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (A : Set (LorentzSeq p hp w)) (n : ℕ) : ℝ :=
  sSup {d : ℝ | 0 < d ∧ n < gamma A d}

/-- For a bounded set `A`, the threshold set `{d : ℝ | 0 < d ∧ n < gamma A d}` is bounded above. -/
theorem bddAbove_gammaInv_set {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A) (n : ℕ) :
    BddAbove {d : ℝ | 0 < d ∧ n < gamma A d} := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA
  let M : ℝ := max C 0 + 1
  refine ⟨M, ?_⟩
  rintro d ⟨_, hlt⟩
  by_contra! hMd
  have hN0 : ∀ a ∈ A, ∀ m ≥ 0, |a m| < d := fun a ha m _ ↦
    ((a.abs_apply_le_norm m).trans (hC a ha)).trans_lt (by linarith [le_max_left C 0])
  have h0 : gamma A d = 0 := Nat.le_zero.mp (gamma_le hN0)
  omega

/-- Every entry of `gammaInv A` is nonnegative. -/
theorem gammaInv_nonneg {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (A : Set (LorentzSeq p hp w)) (n : ℕ) :
    0 ≤ gammaInv A n :=
  Real.sSup_nonneg fun _ hd ↦ hd.1.le

/-- On a bounded set `A`, the reverse sequence `gammaInv A` is antitone. -/
theorem gammaInv_antitone {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A) :
    Antitone (gammaInv A) := by
  intro m n hmn
  rcases Set.eq_empty_or_nonempty {d : ℝ | 0 < d ∧ n < gamma A d} with hempty | hne
  · rw [gammaInv, hempty, Real.sSup_empty]
    exact gammaInv_nonneg A m
  · exact csSup_le_csSup (bddAbove_gammaInv_set hA m) hne
      fun d ⟨hd, hn⟩ ↦ ⟨hd, lt_of_le_of_lt hmn hn⟩

/-- On a bounded equinormed set `A`, `gammaInv A` uniformly majorizes every `a ∈ A`
coordinatewise. -/
theorem abs_le_gammaInv {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    {A : Set (LorentzSeq p hp w)} (hA : Bornology.IsBounded A)
    (heq : Seminorm.IsEquinormed (truncSeminorm p hp w) A) :
    ∀ a ∈ A, ∀ n : ℕ, |a n| ≤ gammaInv A n := by
  intro a ha n
  by_cases ha0 : a n = 0
  · rw [ha0, abs_zero]
    exact gammaInv_nonneg A n
  · have hpos : 0 < |a n| := abs_pos.mpr ha0
    have hlt : n < gamma A |a n| := by
      by_contra! hle
      exact lt_irrefl |a n| (gamma_spec hA heq hpos a ha n hle)
    exact le_csSup (bddAbove_gammaInv_set hA n) ⟨hpos, hlt⟩

/-- The `k`-th scaled standard basis vector `k ↦ 1 / √(k + 1)` in `L_{1, invSqrtWeight}`. -/
noncomputable def invSqrtBasis (k : ℕ) : LorentzSeq 1 le_rfl invSqrtWeight :=
  ⟨fun i ↦ if i = k then 1 / Real.sqrt (k + 1 : ℝ) else 0, by
    refine (memLorentzSeq_iff_exists_finset_le zero_lt_one invSqrtWeight.nonneg).mpr
      ⟨1 / Real.sqrt (k + 1 : ℝ), fun σ s ↦ ?_⟩
    let f : ℕ → ℝ := fun i ↦ if i = k then 1 / Real.sqrt (k + 1 : ℝ) else 0
    have hle_single : ∀ i : ℕ, i ≠ σ.symm k → |f (σ i)| ^ (1 : ℝ) * invSqrtWeight i = 0 :=
      fun i hi ↦ by
        have hne : σ i ≠ k := fun h ↦ hi (by simpa [h] using (σ.symm_apply_apply i).symm)
        simp [f, hne]
    by_cases hmem : σ.symm k ∈ s
    · rw [Finset.sum_eq_single (σ.symm k) (fun i _ hi ↦ hle_single i hi)
        (fun h ↦ absurd hmem h)]
      simp only [Equiv.apply_symm_apply, ↓reduceIte, f]
      rw [abs_of_pos (by positivity), Real.rpow_one]
      exact mul_le_of_le_one_right (by positivity) (invSqrtWeight.le_one _)
    · have hzero : ∑ i ∈ s, |f (σ i)| ^ (1 : ℝ) * invSqrtWeight i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hle_single i (fun heq ↦ hmem (heq ▸ hi))
      rw [hzero]
      positivity⟩

/-- Pointwise evaluation of `invSqrtBasis`. -/
@[simp, grind =]
theorem invSqrtBasis_apply (k i : ℕ) :
    invSqrtBasis k i = if i = k then 1 / Real.sqrt (k + 1 : ℝ) else 0 :=
  rfl

/-- The `L_{1, invSqrtWeight}`-norm of `invSqrtBasis k` equals `1 / Real.sqrt (k + 1 : ℝ)`. -/
theorem norm_invSqrtBasis (k : ℕ) :
    ‖invSqrtBasis k‖ = 1 / Real.sqrt (k + 1 : ℝ) := by
  have hle : ‖invSqrtBasis k‖ ≤ 1 / Real.sqrt (k + 1 : ℝ) := by
    rw [← Real.rpow_one ‖invSqrtBasis k‖, (invSqrtBasis k).norm_rpow_eq_iSup_perm]
    refine ciSup_le fun σ ↦ ?_
    have hzero : ∀ i : ℕ, i ≠ σ.symm k →
        |(invSqrtBasis k) (σ i)| ^ (1 : ℝ) * invSqrtWeight i = 0 := fun i hi ↦ by
      have hne : σ i ≠ k := fun h ↦ hi (by simpa [h] using (σ.symm_apply_apply i).symm)
      simp [invSqrtBasis_apply, hne]
    rw [tsum_eq_single (σ.symm k) hzero]
    simp only [invSqrtBasis_apply, Equiv.apply_symm_apply, ↓reduceIte]
    rw [abs_of_pos (by positivity), Real.rpow_one]
    exact mul_le_of_le_one_right (by positivity) (invSqrtWeight.le_one _)
  have hge : 1 / Real.sqrt (k + 1 : ℝ) ≤ ‖invSqrtBasis k‖ := by
    let τ : Equiv.Perm ℕ := Equiv.swap 0 k
    have hτ0 : τ 0 = k := Equiv.swap_apply_left 0 k
    have hterm : 1 / Real.sqrt (k + 1 : ℝ) =
        |(invSqrtBasis k) (τ 0)| ^ (1 : ℝ) * invSqrtWeight 0 := by
      rw [hτ0, invSqrtBasis_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        abs_of_pos (show 0 < 1 / Real.sqrt (k + 1 : ℝ) by positivity), Real.rpow_one,
        invSqrtWeight.zero_eq_one, mul_one]
    rw [hterm, ← Real.rpow_one ‖invSqrtBasis k‖]
    exact ((invSqrtBasis k).summable_perm τ |>.le_tsum 0 fun i _ ↦
      mul_nonneg (by positivity) (invSqrtWeight.nonneg i)).trans
      ((invSqrtBasis k).tsum_perm_le_norm_rpow τ)
  exact le_antisymm hle hge

/-- The range `{invSqrtBasis k | k : ℕ}` is bounded in `L_{1, invSqrtWeight}`. -/
theorem isBounded_range_invSqrtBasis :
    Bornology.IsBounded (Set.range invSqrtBasis) := by
  refine (Metric.isBounded_closedBall
    (x := (0 : LorentzSeq 1 le_rfl invSqrtWeight)) (r := 1)).subset ?_
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_invSqrtBasis]
  exact div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    (by positivity)

/-- The range `{invSqrtBasis k | k : ℕ}` is equinormed with respect to `truncSeminorm`. -/
theorem isEquinormed_range_invSqrtBasis :
    Seminorm.IsEquinormed (truncSeminorm 1 le_rfl invSqrtWeight)
      (Set.range invSqrtBasis) := by
  rw [Seminorm.isEquinormed_def]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp invSqrtWeight.tendsto_zero) ε hε
  have hN_lt : 1 / Real.sqrt (N + 1 : ℝ) < ε := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, invSqrtWeight_apply,
      abs_of_pos (show 0 < 1 / Real.sqrt (N + 1 : ℝ) by positivity)] at h
  refine ⟨N, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k < N
  · have hzero : ∀ j ≥ N, invSqrtBasis k j = 0 := fun j hj ↦ by
      simp [invSqrtBasis_apply, (hk.trans_le hj).ne']
    have heq := (truncSeminorm_eq_norm_iff_eq_zero_ge 1 le_rfl invSqrtWeight N
      (invSqrtBasis k)).mpr hzero
    linarith
  · have hkN : N ≤ k := Nat.not_lt.mp hk
    have hnorm_le : ‖invSqrtBasis k‖ ≤ 1 / Real.sqrt (N + 1 : ℝ) := by
      rw [norm_invSqrtBasis]
      exact one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hkN 1))
    have hsem_nonneg : 0 ≤ truncSeminorm 1 le_rfl invSqrtWeight N (invSqrtBasis k) :=
      apply_nonneg _ _
    linarith

private lemma isEquinormed_sub_range_invSqrtBasis :
    Seminorm.IsEquinormed (truncSeminorm 1 le_rfl invSqrtWeight)
      (Set.range invSqrtBasis - Set.range invSqrtBasis) := by
  rw [Seminorm.isEquinormed_def]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp invSqrtWeight.tendsto_zero) (ε / 2) (half_pos hε)
  have hN_lt : 1 / Real.sqrt (N + 1 : ℝ) < ε / 2 := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, invSqrtWeight_apply,
      abs_of_pos (show 0 < 1 / Real.sqrt (N + 1 : ℝ) by positivity)] at h
  have hrem : ∀ m : ℕ, ‖invSqrtBasis m - truncProj 1 le_rfl invSqrtWeight N (invSqrtBasis m)‖ ≤
      1 / Real.sqrt (N + 1 : ℝ) := by
    intro m
    by_cases hm : m < N
    · have hzero : ∀ j ≥ N, invSqrtBasis m j = 0 := fun j hj ↦ by
        simp [invSqrtBasis_apply, (hm.trans_le hj).ne']
      have heq : truncProj 1 le_rfl invSqrtWeight N (invSqrtBasis m) = invSqrtBasis m := by
        ext j
        by_cases hj : j < N
        · rw [truncProj_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
        · rw [truncProj_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
            hzero j (Nat.not_lt.mp hj)]
      rw [heq, sub_self, norm_zero]; positivity
    · have hmN : N ≤ m := Nat.not_lt.mp hm
      have htr : truncProj 1 le_rfl invSqrtWeight N (invSqrtBasis m) = 0 := by
        ext j
        by_cases hj : j < N
        · rw [truncProj_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hj h), invSqrtBasis_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (hj.trans_le hmN).ne), LorentzSeq.zero_apply]
        · rw [truncProj_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), LorentzSeq.zero_apply]
      rw [htr, sub_zero, norm_invSqrtBasis]
      exact one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hmN 1))
  refine ⟨N, ?_⟩
  rintro z ⟨x, ⟨m, rfl⟩, y, ⟨k, rfl⟩, rfl⟩
  have hdecomp := norm_add_le (truncProj 1 le_rfl invSqrtWeight N (invSqrtBasis m - invSqrtBasis k))
    ((invSqrtBasis m - invSqrtBasis k) -
      truncProj 1 le_rfl invSqrtWeight N (invSqrtBasis m - invSqrtBasis k))
  rw [add_sub_cancel, ← truncSeminorm_apply] at hdecomp
  have hsub_lin : (invSqrtBasis m - invSqrtBasis k) -
      truncProj 1 le_rfl invSqrtWeight N (invSqrtBasis m - invSqrtBasis k) =
      (invSqrtBasis m - truncProj 1 le_rfl invSqrtWeight N (invSqrtBasis m)) -
        (invSqrtBasis k - truncProj 1 le_rfl invSqrtWeight N (invSqrtBasis k)) := by
    rw [map_sub]; abel
  have hdiff : ‖(invSqrtBasis m - invSqrtBasis k) -
      truncProj 1 le_rfl invSqrtWeight N (invSqrtBasis m - invSqrtBasis k)‖ ≤
        2 * (1 / Real.sqrt (N + 1 : ℝ)) := by
    rw [hsub_lin]
    linarith [norm_sub_le (invSqrtBasis m - truncProj 1 le_rfl invSqrtWeight N (invSqrtBasis m))
      (invSqrtBasis k - truncProj 1 le_rfl invSqrtWeight N (invSqrtBasis k)), hrem m, hrem k]
  linarith

/-- The range `{invSqrtBasis k | k : ℕ}` is totally bounded in `L_{1, invSqrtWeight}`. -/
theorem totallyBounded_range_invSqrtBasis :
    TotallyBounded (Set.range invSqrtBasis) :=
  (totallyBounded_iff_isEquinormed_sub_and_isBounded 1 le_rfl invSqrtWeight
    (Set.range invSqrtBasis)).mpr
    ⟨isEquinormed_sub_range_invSqrtBasis, isBounded_range_invSqrtBasis⟩

/-- The closure of `{invSqrtBasis k | k : ℕ}` is compact in `L_{1, invSqrtWeight}`. -/
theorem isCompact_closure_range_invSqrtBasis :
    IsCompact (closure (Set.range invSqrtBasis)) :=
  (isCompact_closure_iff_isEquinormed_sub_and_isBounded 1 le_rfl invSqrtWeight
    (Set.range invSqrtBasis)).mpr
    ⟨isEquinormed_sub_range_invSqrtBasis, isBounded_range_invSqrtBasis⟩

/-- Lower bound on `gammaInv` for `{invSqrtBasis k | k : ℕ}`:
`1 / Real.sqrt (n + 1 : ℝ) ≤ gammaInv (Set.range invSqrtBasis) n` for all `n`. -/
theorem invSqrt_le_gammaInv_range_invSqrtBasis (n : ℕ) :
    1 / Real.sqrt (n + 1 : ℝ) ≤ gammaInv (Set.range invSqrtBasis) n := by
  have h := abs_le_gammaInv isBounded_range_invSqrtBasis isEquinormed_range_invSqrtBasis
    (invSqrtBasis n) ⟨n, rfl⟩ n
  rw [invSqrtBasis_apply, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne),
    abs_of_pos (show 0 < 1 / Real.sqrt (n + 1 : ℝ) by positivity)] at h
  exact h

/-- The majorizing sequence `gammaInv (Set.range invSqrtBasis)` does not belong to
`L_{1, invSqrtWeight}`, even though `closure (Set.range invSqrtBasis)` is compact. -/
theorem not_memLorentzSeq_gammaInv_range_invSqrtBasis :
    ¬ MemLorentzSeq 1 invSqrtWeight (gammaInv (Set.range invSqrtBasis)) := by
  intro hmem
  apply case2_invSqrt_not_memLorentzSeq
  refine hmem.mono zero_lt_one invSqrtWeight.nonneg (fun n ↦ ?_) (fun _ ↦ le_rfl)
  rw [abs_of_pos (by positivity), abs_of_nonneg (gammaInv_nonneg _ n)]
  exact invSqrt_le_gammaInv_range_invSqrtBasis n

end Papers.arxiv_2406_09565
