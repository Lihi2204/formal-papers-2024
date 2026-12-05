module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto M. Campos, "First order of the
   renewal covering of the natural numbers", arXiv:2405.05793 (v1),
   https://arxiv.org/abs/2405.05793. Original paper copyright (c) 2024 Alberto M. Campos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2405_05793.Domination
public import Papers.arxiv_2405_05793.SlowlyVaryingSequences

/-!
# Tightness of $\lambda_n$ in the Class of Slowly Varying Sequences

This module formalizes Section 4 of `arXiv:2405.05793v1` alongside the
deterministic sequence theory in `SlowlyVaryingSequences.lean`:

1. **Almost-sure slow variation and ratio tightness of $\lambda(x)$**: the random sequence
$(\lambda_n)_{n \ge 1}$ belongs to
   $\mathrm{SV}_0$ almost surely (`isSlowlyVaryingSeq_lamReal_ae`), and for every $\varepsilon > 0$,
   $\delta > 0$, and $t > 0$ there exists $x_0 > 0$ such that
   $\mathbb{P}(\forall x > x_0,\, 1 - \delta \le \lambda(xt)/\lambda(x) \le 1 + \delta) >
   1 - \varepsilon$ (`tightness_lamCeil_ratio`).
2. **Reciprocal and inverse-square slow variation and tightness**:
   almost-sure membership in $\mathrm{SV}_0$ (`isSlowlyVaryingSeq_inv_lamReal_ae`,
   `isSlowlyVaryingSeq_inv_sq_lamReal_ae`) and high-probability ratio tightness
   (`tightness_inv_lamCeil_ratio`, `tightness_inv_sq_lamCeil_ratio`) for $(\lambda_n^{-1})$ and
   $(\lambda_n^{-2})$.
3. **High-probability Karamata summation and polynomial growth control**: continuous- and
   discrete-parameter high-probability bounds for
   $\sum_{k=1}^{\lfloor x \rfloor} \lambda_k^{-1} / (x / \lambda(x))$,
   $x^{-\alpha} \lambda(x)^{-1}$,
   $\sum_{k=1}^{\lfloor x \rfloor} \lambda_k^{-2} / (x / \lambda(x)^2)$, and
   $x^{-\alpha} \lambda(x)^{-2}$, derived via shared transfer theorems from ratio tightness and
   almost-sure upper bounds.

## Main declarations

* `isSlowlyVaryingSeq_lamReal_ae`, `tightness_lamCeil_ratio`, `measurableSet_lamCeil_ratio`
* `isSlowlyVaryingSeq_inv_lamReal_ae`, `isSlowlyVaryingSeq_inv_sq_lamReal_ae`,
  `tightness_inv_lamCeil_ratio`, `tightness_inv_sq_lamCeil_ratio`
* `tightness_karamata_of_seqCeil_ratio`, `tightness_karamata_nat_of_seqCeil_ratio`,
  `tightness_rpow_neg_of_seqCeil_ratio`, `tightness_rpow_neg_nat_of_seqCeil_ratio`
* `tightness_karamata_inv_lamCeil`, `tightness_karamata_inv_lamReal_nat`,
  `tightness_rpow_neg_inv_lamCeil`, `tightness_rpow_neg_inv_lamReal_nat`
* `tightness_karamata_inv_sq_lamCeil`, `tightness_karamata_inv_sq_lamReal_nat`,
  `tightness_rpow_neg_inv_sq_lamCeil`, `tightness_rpow_neg_inv_sq_lamReal_nat`

## Source correspondence

* `arXiv:2405.05793v1`, `\label{Lem:lambdaslowv}` and `\label{eq:quantitativelambdaslow}`
  (`main.tex`, lines 301–344): `isSlowlyVaryingSeq_lamReal_ae`, `tightness_lamCeil_ratio`.
* `arXiv:2405.05793v1`, `\label{Cor:lambdaslowv}` (`main.tex`, lines 347–353):
  `isSlowlyVaryingSeq_inv_lamReal_ae`, `isSlowlyVaryingSeq_inv_sq_lamReal_ae`,
  `tightness_inv_lamCeil_ratio`, `tightness_inv_sq_lamCeil_ratio`.
* `arXiv:2405.05793v1`,
  `\label{eq:highprobdonotgrowfasterthanpoly}` (`main.tex`, lines 400–434):
  `tightness_karamata_inv_lamCeil`, `tightness_karamata_inv_lamReal_nat`,
  `tightness_rpow_neg_inv_lamCeil`, `tightness_rpow_neg_inv_lamReal_nat`.
* `arXiv:2405.05793v1`, `\label{Cor:highprobkaramatharate}` (`main.tex`, lines 437–445):
  `tightness_karamata_inv_sq_lamCeil`, `tightness_karamata_inv_sq_lamReal_nat`,
  `tightness_rpow_neg_inv_sq_lamCeil`, `tightness_rpow_neg_inv_sq_lamReal_nat`.

## Formalization Notes

* All lemma, proposition, and corollary statements in Section 4 hold as stated under standard Lean
  axioms. Within the proofs in `main.tex`, line 315 writes floor indices $\lfloor xt \rfloor$,
  $\lfloor x \rfloor$ instead of the ceiling indices $\lceil xt \rceil$, $\lceil x \rceil$ of
  $\lambda(x) = \lambda_{\lceil x \rceil}$ and line 319 writes
  $\exp(-x(t-1)/(2 P_{\lceil x \rceil}))$ as a lower bound (the Bernoulli bound
  $(1 - 1/a_m)^{M - m} \ge 1 - (M - m)/a_m$ gives the desired ratio control directly);
  lines 427–432 write $\lambda(y)/y^\alpha$ and $\lambda(x)/x^\alpha$ in two display formulas in
  place of $1/(y^\alpha \lambda(y))$ and $1/(x^\alpha \lambda(x))$ and invoke Markov's inequality
  on $\lambda(2x_1')^{-1}$, whereas $\lambda_n \ge 2^{-n}$ (`two_pow_neg_le_lamReal_ae`) bounds
  $\lambda(2x_1')^{-1} \le 2^{\lceil 2x_1' \rceil}$ directly without losing probability mass.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_05793

/-! ### 1. Deterministic Step-Product Ratio and Slow-Variation Helpers -/

section DeterministicRatio

private lemma one_sub_nsmul_le_pow {u : ℝ} (hu1 : u ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * u ≤ (1 - u) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hmul : (1 - (d : ℝ) * u) * (1 - u) ≤ (1 - u) ^ (d + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hstep : 1 - ((d + 1 : ℕ) : ℝ) * u ≤ (1 - (d : ℝ) * u) * (1 - u) := by
      push_cast
      have hsq : 0 ≤ (d : ℝ) * u ^ 2 := by positivity
      nlinarith
    exact hstep.trans hmul

private lemma lamPrefix_coe_add_eq_mul_prod_Ioc (a : ℕ → ℕ) (m d : ℕ) :
    (lamPrefix (m + d) a : ℝ) =
      (lamPrefix m a : ℝ) * ∏ k ∈ Finset.Ioc m (m + d), (oneSubInvUnit (a k) : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have htop : m ≤ m + d := Nat.le_add_right m d
    rw [← Nat.add_assoc, lamPrefix_succ, Set.Icc.coe_mul, ih,
      Finset.prod_Ioc_succ_top htop, mul_assoc]

private lemma lamPrefix_div_bounds {a : ℕ → ℕ}
    (ha2 : ∀ k ≥ 1, 2 ≤ a k)
    (hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → a i ≤ a j)
    {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) :
    1 - ((M - m : ℕ) : ℝ) / (a m : ℝ) ≤ (lamPrefix M a : ℝ) / (lamPrefix m a : ℝ) ∧
      (lamPrefix M a : ℝ) / (lamPrefix m a : ℝ) ≤ 1 := by
  have hm_pos : 0 < (lamPrefix m a : ℝ) :=
    lamPrefix_pos fun k hk ↦ ha2 k (Finset.mem_Icc.mp hk).1
  have hM_eq : M = m + (M - m) := (Nat.add_sub_of_le hmM).symm
  have hdiv : (lamPrefix M a : ℝ) / (lamPrefix m a : ℝ) =
      ∏ k ∈ Finset.Ioc m M, (1 - 1 / (a k : ℝ)) := by
    conv_lhs => rw [hM_eq, lamPrefix_coe_add_eq_mul_prod_Ioc, ← hM_eq]
    rw [mul_div_cancel_left₀ _ hm_pos.ne']
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := hm.trans (Finset.mem_Ioc.mp hk).1.le
    exact oneSubInvUnit_coe_of_pos ((by omega : 1 ≤ 2).trans (ha2 k hk1))
  rw [hdiv]
  have ham2 : (2 : ℝ) ≤ a m := by exact_mod_cast ha2 m hm
  have ham_pos : (0 : ℝ) < a m := by linarith
  have hu1 : 1 / (a m : ℝ) ≤ 1 := (div_le_one ham_pos).mpr (by linarith)
  refine ⟨?_, ?_⟩
  · have hbern := one_sub_nsmul_le_pow hu1 (M - m)
    rw [mul_one_div] at hbern
    refine hbern.trans ?_
    have hconst : (1 - 1 / (a m : ℝ)) ^ (M - m) =
        ∏ _k ∈ Finset.Ioc m M, (1 - 1 / (a m : ℝ)) := by
      rw [Finset.prod_const, Nat.card_Ioc]
    rw [hconst]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun k hk ↦ ?_
    have hk_gt : m < k := (Finset.mem_Ioc.mp hk).1
    have hle_a : (a m : ℝ) ≤ a k := by exact_mod_cast hmono hm hk_gt.le
    have hinv_le : 1 / (a k : ℝ) ≤ 1 / (a m : ℝ) :=
      one_div_le_one_div_of_le ham_pos hle_a
    linarith
  · conv_rhs => rw [← Finset.prod_const_one (s := Finset.Ioc m M)]
    refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · have hk1 : 1 ≤ k := hm.trans (Finset.mem_Ioc.mp hk).1.le
      have hak2 : (2 : ℝ) ≤ a k := by exact_mod_cast ha2 k hk1
      have hak_pos : (0 : ℝ) < a k := by linarith
      have hlt : 1 / (a k : ℝ) ≤ 1 := (div_le_one hak_pos).mpr (by linarith)
      linarith
    · have hk1 : 1 ≤ k := hm.trans (Finset.mem_Ioc.mp hk).1.le
      have hak_pos : (0 : ℝ) < a k := by exact_mod_cast (by omega : 1 ≤ 2).trans (ha2 k hk1)
      linarith [one_div_pos.mpr hak_pos]

private lemma lamPrefix_seqCeil_ratio_of_ge_one {a : ℕ → ℕ}
    (ha2 : ∀ k ≥ 1, 2 ≤ a k)
    (hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → a i ≤ a j)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 1 ≤ t) {n₁ : ℕ}
    (hlin : ∀ n > n₁, (t / δ) * (n : ℝ) < (a n : ℝ))
    {x : ℝ} (hx : max (n₁ : ℝ) 1 < x) :
    1 - δ ≤ seqCeil (fun n ↦ (lamPrefix n a : ℝ)) (x * t) /
        seqCeil (fun n ↦ (lamPrefix n a : ℝ)) x ∧
      seqCeil (fun n ↦ (lamPrefix n a : ℝ)) (x * t) /
        seqCeil (fun n ↦ (lamPrefix n a : ℝ)) x ≤ 1 := by
  let m : ℕ := ⌈x⌉₊
  let M : ℕ := ⌈x * t⌉₊
  have hx1 : 1 < x := (le_max_right (n₁ : ℝ) 1).trans_lt hx
  have hxn₁ : (n₁ : ℝ) < x := (le_max_left (n₁ : ℝ) 1).trans_lt hx
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hm1 : 1 ≤ m := Nat.ceil_pos.mpr hx_pos
  have hmM : m ≤ M := Nat.ceil_mono (le_mul_of_one_le_right hx_pos.le ht)
  have hm_gt : n₁ < m := Nat.lt_ceil.mpr hxn₁
  have hbounds := lamPrefix_div_bounds ha2 hmono hm1 hmM
  simp only [seqCeil_apply]
  refine ⟨?_, hbounds.2⟩
  have hC_pos : 0 < t / δ := div_pos (zero_lt_one.trans_le ht) hδ
  have ham_gt : (t / δ) * x < (a m : ℝ) :=
    calc (t / δ) * x ≤ (t / δ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil x) hC_pos.le
      _ < (a m : ℝ) := hlin m hm_gt
  have ham_pos : 0 < (a m : ℝ) := (mul_pos hC_pos hx_pos).trans ham_gt
  have hdiff_lt : ((M - m : ℕ) : ℝ) < x * t := by
    have hM_lt : (M : ℝ) < x * t + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hx_pos.le (zero_le_one.trans ht))
    have hm_ge : x ≤ (m : ℝ) := Nat.le_ceil x
    rw [Nat.cast_sub hmM]
    linarith
  have hfrac_le : ((M - m : ℕ) : ℝ) / (a m : ℝ) ≤ δ := by
    rw [div_le_iff₀ ham_pos]
    have h1 : (t / δ) * x * δ = x * t := by field_simp [hδ.ne']
    nlinarith
  linarith [hbounds.1]

private noncomputable def ratioSlope (δ t : ℝ) : ℝ :=
  if 1 ≤ t then t / δ else (1 / t) / min (δ / (1 + δ)) (1 / 2)

private noncomputable def ratioThreshold (n₁ : ℕ) (t : ℝ) : ℝ :=
  if 1 ≤ t then max (n₁ : ℝ) 1 else max (n₁ : ℝ) 1 / t

private lemma ratioSlope_pos {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    0 < ratioSlope δ t := by
  dsimp [ratioSlope]
  split_ifs with ht1
  · exact div_pos ht hδ
  · have hδ' : 0 < min (δ / (1 + δ)) (1 / 2) := lt_min (by positivity) (by norm_num)
    exact div_pos (one_div_pos.mpr ht) hδ'

private lemma ratioThreshold_pos (n₁ : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < ratioThreshold n₁ t := by
  dsimp [ratioThreshold]
  have hmax : (0 : ℝ) < max (n₁ : ℝ) 1 := zero_lt_one.trans_le (le_max_right _ _)
  split_ifs
  · exact hmax
  · exact div_pos hmax ht

private lemma lamPrefix_seqCeil_ratio_mem_Icc {a : ℕ → ℕ}
    (ha2 : ∀ k ≥ 1, 2 ≤ a k) (hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → a i ≤ a j)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) {n₁ : ℕ}
    (hlin : ∀ n > n₁, ratioSlope δ t * (n : ℝ) < (a n : ℝ))
    {x : ℝ} (hx : ratioThreshold n₁ t < x) :
    1 - δ ≤ seqCeil (fun n ↦ (lamPrefix n a : ℝ)) (x * t) /
        seqCeil (fun n ↦ (lamPrefix n a : ℝ)) x ∧
      seqCeil (fun n ↦ (lamPrefix n a : ℝ)) (x * t) /
        seqCeil (fun n ↦ (lamPrefix n a : ℝ)) x ≤ 1 + δ := by
  by_cases ht1 : 1 ≤ t
  · have hb := lamPrefix_seqCeil_ratio_of_ge_one ha2 hmono hδ ht1
      (by simpa [ratioSlope, ht1] using hlin) (by simpa [ratioThreshold, ht1] using hx)
    exact ⟨hb.1, hb.2.trans (by linarith)⟩
  · let δ' : ℝ := min (δ / (1 + δ)) (1 / 2)
    have hδ'_pos : 0 < δ' := lt_min (by positivity) (by norm_num)
    have ht_inv : 1 ≤ 1 / t := (one_le_div ht).mpr (le_of_not_ge ht1)
    have hy : max (n₁ : ℝ) 1 < x * t :=
      (div_lt_iff₀ ht).mp (by simpa [ratioThreshold, ht1] using hx)
    have hb := lamPrefix_seqCeil_ratio_of_ge_one ha2 hmono hδ'_pos ht_inv
      (by simpa [ratioSlope, ht1, δ'] using hlin) hy
    rw [show x * t * (1 / t) = x by field_simp [ht.ne']] at hb
    have hux_pos : 0 < seqCeil (fun n ↦ (lamPrefix n a : ℝ)) x := by
      rw [seqCeil_apply]
      exact lamPrefix_pos fun k hk ↦ ha2 k (Finset.mem_Icc.mp hk).1
    have huxt_pos : 0 < seqCeil (fun n ↦ (lamPrefix n a : ℝ)) (x * t) := by
      rw [seqCeil_apply]
      exact lamPrefix_pos fun k hk ↦ ha2 k (Finset.mem_Icc.mp hk).1
    refine ⟨by linarith [(one_le_div hux_pos).mpr ((div_le_one huxt_pos).mp hb.2)], ?_⟩
    rw [div_le_iff₀ hux_pos]
    have hlo := (le_div_iff₀ huxt_pos).mp hb.1
    have hmul_δ : δ' * (1 + δ) ≤ δ := (le_div_iff₀ (by linarith)).mp (min_le_left _ _)
    exact (by nlinarith : _ ≤ (1 + δ) * ((1 - δ') * _)).trans
      (mul_le_mul_of_nonneg_left hlo (by linarith))

private lemma isSlowlyVaryingSeq_lamPrefix_of_superlinear {a : ℕ → ℕ}
    (ha2 : ∀ k ≥ 1, 2 ≤ a k)
    (hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → a i ≤ a j)
    (hlin : ∀ k : ℕ, ∃ n₁ : ℕ, ∀ n > n₁, ((k + 1 : ℕ) : ℝ) * (n : ℝ) < (a n : ℝ)) :
    IsSlowlyVaryingSeq (fun n ↦ (lamPrefix n a : ℝ)) := by
  refine isSlowlyVaryingSeq_of_pos (fun x _ ↦ by
    rw [seqCeil_apply]
    exact lamPrefix_pos fun k hk ↦ ha2 k (Finset.mem_Icc.mp hk).1) fun t ht ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  let k : ℕ := ⌈ratioSlope (ε / 2) t⌉₊
  obtain ⟨n₁, hn₁⟩ := hlin k
  have hslope_le : ratioSlope (ε / 2) t ≤ ((k + 1 : ℕ) : ℝ) := by
    have hk_ge : ratioSlope (ε / 2) t ≤ (k : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hlin' : ∀ n > n₁, ratioSlope (ε / 2) t * (n : ℝ) < (a n : ℝ) := fun n hn ↦
    (mul_le_mul_of_nonneg_right hslope_le (Nat.cast_nonneg n)).trans_lt (hn₁ n hn)
  refine ⟨ratioThreshold n₁ t + 1, fun x hx ↦ ?_⟩
  have hb := lamPrefix_seqCeil_ratio_mem_Icc ha2 hmono hδ ht hlin' (by linarith)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

end DeterministicRatio

/-! ### 2. Measure-Theoretic Intersection and Countable-Pair Measurability Helpers -/

section MeasureHelpers

private lemma measureReal_le_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B) :
    μ.real A ≤ μ.real B := by
  let W : Set Ω := {ω | ω ∈ A → ω ∈ B}
  have hWc : μ Wᶜ = 0 := ae_iff.mp h
  have hsub : A ⊆ B ∪ Wᶜ := fun ω hωA ↦ by
    by_cases hωW : ω ∈ W
    · exact Or.inl (hωW hωA)
    · exact Or.inr hωW
  have hμ : μ A ≤ μ B :=
    calc μ A ≤ μ (B ∪ Wᶜ) := measure_mono hsub
      _ ≤ μ B + μ Wᶜ := measure_union_le B Wᶜ
      _ = μ B := by rw [hWc, add_zero]
  exact ENNReal.toReal_mono (measure_ne_top μ B) hμ

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, Finset.sum_insert ha]
    have hμ : μ (f a ∪ ⋃ i ∈ s, f i) ≤ μ (f a) + μ (⋃ i ∈ s, f i) :=
      measure_union_le _ _
    have hreal : μ.real (f a ∪ ⋃ i ∈ s, f i) ≤
        μ.real (f a) + μ.real (⋃ i ∈ s, f i) := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      exact ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hμ
    linarith

private lemma measureReal_compl_eq_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Set Ω} (hD : MeasurableSet D) :
    μ.real Dᶜ = 1 - μ.real D := by
  have hsum : μ.real D + μ.real Dᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hD.compl, union_compl_self, probReal_univ]
  linarith

private lemma measureReal_biInter_finset_gt {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} (hs : s.Nonempty)
    {D : ι → Set Ω} (hD : ∀ i ∈ s, MeasurableSet (D i)) {ε : ℝ}
    (hgt : ∀ i ∈ s, 1 - ε / (s.card : ℝ) < μ.real (D i)) :
    1 - ε < μ.real (⋂ i ∈ s, D i) := by
  have hcard_pos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  let I : Set Ω := ⋂ i ∈ s, D i
  have hI_meas : MeasurableSet I := Finset.measurableSet_biInter s hD
  have hIc_eq : Iᶜ = ⋃ i ∈ s, (D i)ᶜ := by
    ext ω
    simp [I]
  have hIc_lt : μ.real Iᶜ < ε := by
    rw [hIc_eq]
    calc μ.real (⋃ i ∈ s, (D i)ᶜ)
        ≤ ∑ i ∈ s, μ.real (D i)ᶜ := measureReal_biUnion_finset_le μ s _
      _ < ∑ _i ∈ s, (ε / (s.card : ℝ)) := by
          refine Finset.sum_lt_sum_of_nonempty hs fun i hi ↦ ?_
          rw [measureReal_compl_eq_one_sub (hD i hi)]
          linarith [hgt i hi]
      _ = ε := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  have hI_compl : μ.real Iᶜ = 1 - μ.real I := measureReal_compl_eq_one_sub hI_meas
  linarith

/-- Countable-pair measurability for ceiling-interpolated ratio events over an uncountable
half-line $x > x_0$. Since $(\lceil x \rceil, \lceil x t \rceil)$ takes values in the countable
type $\mathbb{N} \times \mathbb{N}$, the event reduces to a countable intersection of measurable
sets. -/
theorem measurableSet_forall_gt_seqCeil_ratio {Ω : Type*} [MeasurableSpace Ω]
    {u : ℕ → Ω → ℝ} (hu : ∀ n : ℕ, Measurable (u n)) (x₀ t a b : ℝ) :
    MeasurableSet {ω | ∀ x > x₀,
      a ≤ seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ∧
        seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ≤ b} := by
  let Pairs : Set (ℕ × ℕ) := {p | ∃ x > x₀, ⌈x⌉₊ = p.1 ∧ ⌈x * t⌉₊ = p.2}
  have heq : {ω | ∀ x > x₀,
      a ≤ seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ∧
        seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ≤ b} =
      ⋂ p ∈ Pairs, {ω | a ≤ u p.2 ω / u p.1 ω ∧ u p.2 ω / u p.1 ω ≤ b} := by
    ext ω
    simp only [seqCeil_apply, mem_ofPred_eq, mem_iInter, Pairs]
    refine ⟨fun h p ⟨x, hx, hp1, hp2⟩ ↦ hp1 ▸ hp2 ▸ h x hx,
      fun h x hx ↦ h (⌈x⌉₊, ⌈x * t⌉₊) ⟨x, hx, rfl, rfl⟩⟩
  rw [heq]
  refine MeasurableSet.biInter (Set.to_countable Pairs) fun p _ ↦ ?_
  have hm : Measurable (fun ω ↦ u p.2 ω / u p.1 ω) := (hu p.2).div (hu p.1)
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

end MeasureHelpers

/-! ### 3. Slow Variation and Ratio Tightness of $\lambda$, $\lambda^{-1}$, and $\lambda^{-2}$ -/

section LambdaSlowVariation

/-- Measurability of the continuous-parameter ratio tightness event for `lamCeil`. -/
theorem measurableSet_lamCeil_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    (x₀ t δ : ℝ) :
    MeasurableSet {ω | ∀ x > x₀,
      1 - δ ≤ lamCeil P ω (x * t) / lamCeil P ω x ∧
        lamCeil P ω (x * t) / lamCeil P ω x ≤ 1 + δ} := by
  simpa only [lamCeil_def] using
    measurableSet_forall_gt_seqCeil_ratio hP.measurable_lamReal x₀ t (1 - δ) (1 + δ)

/-- For any renewal covering process $(P_n)_{n \ge 1}$, the random parameter sequence
$(\lambda_n)_{n \ge 1}$ is slowly varying at $+\infty$ almost surely. -/
theorem isSlowlyVaryingSeq_lamReal_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, IsSlowlyVaryingSeq (fun n ↦ lamReal P n ω) := by
  have hall_lin : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ n₁ : ℕ, ∀ n > n₁,
      ((k + 1 : ℕ) : ℝ) * (n : ℝ) < (P n ω : ℝ) :=
    ae_all_iff.mpr fun k ↦ eventually_linear_lt_P_ae hP (by positivity)
  filter_upwards [hP.two_le_ae, hP.strictMonoOn_ae, hall_lin] with ω h2 hstrict hlin
  have hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → P i ω ≤ P j ω := fun i j hi hij ↦
    (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hstrict hi hlt).le
  simpa only [lamReal_def, lam_def] using
    isSlowlyVaryingSeq_lamPrefix_of_superlinear h2 hmono hlin

/-- Quantitative slow-variation tightness for `lamCeil`: for every $\varepsilon > 0$,
$\delta > 0$, and $t > 0$, there exists $x_0 > 0$ such that with probability strictly exceeding
$1 - \varepsilon$, $1 - \delta \le \lambda(xt)/\lambda(x) \le 1 + \delta$ holds simultaneously
for all $x > x_0$. -/
theorem tightness_lamCeil_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 < t) :
    ∃ x₀ : ℝ, 0 < x₀ ∧
      1 - ε < μ.real {ω | ∀ x > x₀,
        1 - δ ≤ lamCeil P ω (x * t) / lamCeil P ω x ∧
          lamCeil P ω (x * t) / lamCeil P ω x ≤ 1 + δ} := by
  have := hP.isProbabilityMeasure
  let C : ℝ := ratioSlope δ t
  have hC : 0 < C := ratioSlope_pos hδ ht
  let A : ℕ → Set Ω := fun m ↦ {ω | ∀ n > m, C * (n : ℝ) < (P n ω : ℝ)}
  have hA_mono : Monotone A := fun m₁ m₂ hm _ hω n hn ↦ hω n (hm.trans_lt hn)
  have hA_union : μ (⋃ m : ℕ, A m) = 1 := by
    have heq : (⋃ m : ℕ, A m) = {ω | ∃ n₀ : ℕ, ∀ n > n₀, C * (n : ℝ) < (P n ω : ℝ)} := by
      ext ω; simp [A]
    rw [heq]
    exact prob_eventually_linear_lt_P_eq_one hP hC
  have hA_tend : Tendsto (fun m ↦ μ.real (A m)) atTop (𝓝 1) := by
    have ht_μ : Tendsto (fun m ↦ μ (A m)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, hA_union] using
        tendsto_measure_iUnion_atTop (μ := μ) hA_mono
    simpa only [Function.comp_def, ENNReal.toReal_one, ← measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht_μ
  obtain ⟨n₁, hn₁⟩ := (Metric.tendsto_atTop.mp hA_tend) ε hε
  have hAn₁ : 1 - ε < μ.real (A n₁) := by
    have hd := hn₁ n₁ le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hd
    linarith [(abs_lt.mp hd).2]
  refine ⟨ratioThreshold n₁ t, ratioThreshold_pos n₁ ht,
    hAn₁.trans_le (measureReal_le_of_ae_imp ?_)⟩
  filter_upwards [hP.two_le_ae, hP.strictMonoOn_ae] with ω h2 hstrict hωA x hx
  have hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → P i ω ≤ P j ω := fun i j hi hij ↦
    (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hstrict hi hlt).le
  simpa only [lamCeil_def, lamReal_def, lam_def] using
    lamPrefix_seqCeil_ratio_mem_Icc h2 hmono hδ ht hωA hx

/-- For any renewal covering process, the reciprocal sequence $(\lambda_n^{-1})_{n \ge 1}$ is
slowly varying at $+\infty$ almost surely. -/
theorem isSlowlyVaryingSeq_inv_lamReal_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, IsSlowlyVaryingSeq (fun n ↦ (lamReal P n ω)⁻¹) :=
  (isSlowlyVaryingSeq_lamReal_ae hP).mono fun _ hω ↦ hω.inv

/-- For any renewal covering process, the inverse-square sequence $(\lambda_n^{-2})_{n \ge 1}$ is
slowly varying at $+\infty$ almost surely. -/
theorem isSlowlyVaryingSeq_inv_sq_lamReal_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    ∀ᵐ ω ∂μ, IsSlowlyVaryingSeq (fun n ↦ ((lamReal P n ω) ^ 2)⁻¹) :=
  (isSlowlyVaryingSeq_lamReal_ae hP).mono fun _ hω ↦ hω.sq.inv

private lemma inv_div_inv_mem_Icc {a b δ : ℝ} (hδ : 0 < δ)
    (hlo : 1 - min δ (min (δ / (1 + δ)) (1 / 2)) ≤ a / b)
    (hhi : a / b ≤ 1 + min δ (min (δ / (1 + δ)) (1 / 2))) :
    1 - δ ≤ a⁻¹ / b⁻¹ ∧ a⁻¹ / b⁻¹ ≤ 1 + δ := by
  let δ' : ℝ := min δ (min (δ / (1 + δ)) (1 / 2))
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hδ'_le_half : δ' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ'_le_div : δ' ≤ δ / (1 + δ) := (min_le_right _ _).trans (min_le_left _ _)
  have h1δ'_pos : 0 < 1 - δ' := by linarith
  have hr_pos : 0 < a / b := h1δ'_pos.trans_le hlo
  have ha_ne : a ≠ 0 := fun ha0 ↦ by simp [ha0] at hr_pos
  have hb_ne : b ≠ 0 := fun hb0 ↦ by simp [hb0] at hr_pos
  rw [show a⁻¹ / b⁻¹ = 1 / (a / b) by field_simp [ha_ne, hb_ne]]
  refine ⟨?_, ?_⟩
  · have h1 : 1 / (1 + δ') ≤ 1 / (a / b) := one_div_le_one_div_of_le hr_pos hhi
    have h2 : 1 - δ' ≤ 1 / (1 + δ') :=
      (le_div_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg δ'])
    linarith
  · refine (one_div_le_one_div_of_le h1δ'_pos hlo).trans ((div_le_iff₀ h1δ'_pos).mpr ?_)
    have hmul : δ' * (1 + δ) ≤ δ := (le_div_iff₀ (by linarith)).mp hδ'_le_div
    nlinarith

/-- Quantitative slow-variation tightness for the reciprocal ceiling interpolation
$x \mapsto \lambda(x)^{-1}$: for every $\varepsilon > 0$, $\delta > 0$, and $t > 0$, there exists
$x_0 > 0$ such that $\mathbb{P}(\forall x > x_0,\, 1 - \delta \le \lambda(xt)^{-1}/\lambda(x)^{-1}
\le 1 + \delta) > 1 - \varepsilon$. -/
theorem tightness_inv_lamCeil_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 < t) :
    ∃ x₀ : ℝ, 0 < x₀ ∧
      1 - ε < μ.real {ω | ∀ x > x₀,
        1 - δ ≤ (lamCeil P ω (x * t))⁻¹ / (lamCeil P ω x)⁻¹ ∧
          (lamCeil P ω (x * t))⁻¹ / (lamCeil P ω x)⁻¹ ≤ 1 + δ} := by
  have := hP.isProbabilityMeasure
  have hδ' : 0 < min δ (min (δ / (1 + δ)) (1 / 2)) :=
    lt_min hδ (lt_min (by positivity) (by norm_num))
  obtain ⟨x₀, hx₀, hprob⟩ := tightness_lamCeil_ratio hP hε hδ' ht
  exact ⟨x₀, hx₀, hprob.trans_le (measureReal_mono
    (fun _ hω x hx ↦ inv_div_inv_mem_Icc hδ (hω x hx).1 (hω x hx).2) (measure_ne_top μ _))⟩

/-- Quantitative slow-variation tightness for the inverse-square ceiling interpolation
$x \mapsto \lambda(x)^{-2}$: for every $\varepsilon > 0$, $\delta > 0$, and $t > 0$, there exists
$x_0 > 0$ such that $\mathbb{P}(\forall x > x_0,\, 1 - \delta \le \lambda(xt)^{-2}/\lambda(x)^{-2}
\le 1 + \delta) > 1 - \varepsilon$. -/
theorem tightness_inv_sq_lamCeil_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 < t) :
    ∃ x₀ : ℝ, 0 < x₀ ∧
      1 - ε < μ.real {ω | ∀ x > x₀,
        1 - δ ≤ ((lamCeil P ω (x * t)) ^ 2)⁻¹ / ((lamCeil P ω x) ^ 2)⁻¹ ∧
          ((lamCeil P ω (x * t)) ^ 2)⁻¹ / ((lamCeil P ω x) ^ 2)⁻¹ ≤ 1 + δ} := by
  have := hP.isProbabilityMeasure
  let δ₁ : ℝ := min (δ / 3) (1 / 2)
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by norm_num)
  obtain ⟨x₀, hx₀, hprob⟩ := tightness_inv_lamCeil_ratio hP hε hδ₁ ht
  refine ⟨x₀, hx₀, hprob.trans_le (measureReal_mono (fun ω hω x hx ↦ ?_) (measure_ne_top μ _))⟩
  obtain ⟨hlo, hhi⟩ := hω x hx
  rw [← inv_pow, ← inv_pow, ← div_pow]
  have hδ₁_le_third : δ₁ ≤ δ / 3 := min_le_left _ _
  have hδ₁_le_half : δ₁ ≤ 1 / 2 := min_le_right _ _
  have h1δ₁_nonneg : 0 ≤ 1 - δ₁ := by linarith
  have hsq_lo := pow_le_pow_left₀ h1δ₁_nonneg hlo 2
  have hsq_hi := pow_le_pow_left₀ (h1δ₁_nonneg.trans hlo) hhi 2
  exact ⟨by nlinarith [sq_nonneg δ₁], by nlinarith⟩

end LambdaSlowVariation

/-! ### 4. High-Probability Karamata Summation and Polynomial Growth Control -/

section KaramataTightness

private lemma exists_grid_ratio_tightness {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : ℕ → Ω → ℝ}
    (hmeas : ∀ n : ℕ, Measurable (u n))
    (hratio : ∀ {ε δ t : ℝ}, 0 < ε → 0 < δ → 0 < t →
      ∃ x₀ : ℝ, 0 < x₀ ∧ 1 - ε < μ.real {ω | ∀ x > x₀,
        1 - δ ≤ seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ∧
          seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ≤ 1 + δ})
    {ε δ' : ℝ} (hε : 0 < ε) (hδ' : 0 < δ') {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      1 - ε < μ.real {ω | ∀ j ∈ Finset.Icc 1 ℓ, ∀ n > n₀,
        1 - δ' ≤ u ⌈(n : ℝ) * (j : ℝ) / (ℓ : ℝ)⌉₊ ω / u n ω ∧
          u ⌈(n : ℝ) * (j : ℝ) / (ℓ : ℝ)⌉₊ ω / u n ω ≤ 1 + δ'} := by
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hex : ∀ j : Finset.Icc 1 ℓ, ∃ m : ℕ, 1 ≤ m ∧
      1 - ε / (ℓ : ℝ) < μ.real {ω | ∀ n > m,
        1 - δ' ≤ u ⌈(n : ℝ) * (j.1 : ℝ) / (ℓ : ℝ)⌉₊ ω / u n ω ∧
          u ⌈(n : ℝ) * (j.1 : ℝ) / (ℓ : ℝ)⌉₊ ω / u n ω ≤ 1 + δ'} := by
    intro ⟨j, hj⟩
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
    obtain ⟨x₀, _, hprob⟩ := hratio (div_pos hε hℓ_pos) hδ' (div_pos hj_pos hℓ_pos)
    let m : ℕ := max 1 ⌈x₀⌉₊
    refine ⟨m, le_max_left 1 _, hprob.trans_le
      (measureReal_mono (fun ω hω n hn ↦ ?_) (measure_ne_top μ _))⟩
    have hn_gt : x₀ < (n : ℝ) :=
      (Nat.le_ceil x₀).trans_lt (by exact_mod_cast (le_max_right 1 ⌈x₀⌉₊).trans_lt hn)
    simpa only [seqCeil_apply, Nat.ceil_natCast, mul_div_assoc'] using hω (n : ℝ) hn_gt
  choose m_fn hm1 hm_prob using hex
  let s : Finset (Finset.Icc 1 ℓ) := Finset.univ
  have hs_nonempty : s.Nonempty := ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩⟩, Finset.mem_univ _⟩
  have hcard : s.card = ℓ := by simp [s, Nat.card_Icc]
  let n₀ : ℕ := max 1 (s.sup m_fn)
  let D : Finset.Icc 1 ℓ → Set Ω := fun j ↦ {ω | ∀ n > n₀,
    1 - δ' ≤ u ⌈(n : ℝ) * (j.1 : ℝ) / (ℓ : ℝ)⌉₊ ω / u n ω ∧
      u ⌈(n : ℝ) * (j.1 : ℝ) / (ℓ : ℝ)⌉₊ ω / u n ω ≤ 1 + δ'}
  have hD_meas : ∀ j ∈ s, MeasurableSet (D j) := fun j _ ↦ by
    have heq : D j = ⋂ n : ℕ, ⋂ (_ : n₀ < n), {ω |
        1 - δ' ≤ u ⌈(n : ℝ) * (j.1 : ℝ) / (ℓ : ℝ)⌉₊ ω / u n ω ∧
          u ⌈(n : ℝ) * (j.1 : ℝ) / (ℓ : ℝ)⌉₊ ω / u n ω ≤ 1 + δ'} := by ext ω; simp [D]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hm : Measurable (fun ω ↦ u ⌈(n : ℝ) * (j.1 : ℝ) / (ℓ : ℝ)⌉₊ ω / u n ω) :=
      (hmeas _).div (hmeas n)
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have hD_gt : ∀ j ∈ s, 1 - ε / (s.card : ℝ) < μ.real (D j) := fun j hj ↦ by
    rw [hcard]
    refine (hm_prob j).trans_le (measureReal_mono (fun ω hω n hn ↦ ?_) (measure_ne_top μ _))
    exact hω n (((Finset.le_sup hj).trans (le_max_right 1 _)).trans_lt hn)
  have hInter := measureReal_biInter_finset_gt hs_nonempty hD_meas hD_gt
  refine ⟨n₀, le_max_left 1 _, hInter.trans_le
    (measureReal_mono (fun ω hω j hj n hn ↦ ?_) (measure_ne_top μ _))⟩
  simp only [mem_iInter, s, Finset.mem_univ, true_implies, D, mem_ofPred_eq] at hω
  exact hω ⟨j, hj⟩ n hn

/-- General transfer from ratio tightness to continuous-parameter discrete Karamata summation
tightness for any almost-surely positive monotone random sequence. -/
theorem tightness_karamata_of_seqCeil_ratio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : ℕ → Ω → ℝ}
    (hmeas : ∀ n : ℕ, Measurable (u n))
    (hpos : ∀ᵐ ω ∂μ, ∀ k ≥ 1, 0 < u k ω)
    (hmono : ∀ᵐ ω ∂μ, ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → u i ω ≤ u j ω)
    (hratio : ∀ {ε δ t : ℝ}, 0 < ε → 0 < δ → 0 < t →
      ∃ x₀ : ℝ, 0 < x₀ ∧ 1 - ε < μ.real {ω | ∀ x > x₀,
        1 - δ ≤ seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ∧
          seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ≤ 1 + δ})
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ x₀ : ℝ, 0 < x₀ ∧
      1 - ε < μ.real {ω | ∀ x > x₀,
        1 - δ ≤ (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, u k ω) / (x * seqCeil (fun n ↦ u n ω) x) ∧
          (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, u k ω) / (x * seqCeil (fun n ↦ u n ω) x) ≤ 1 + δ} := by
  let δ' : ℝ := min (δ / 4) (1 / 2)
  have hδ'0 : 0 < δ' := lt_min (by positivity) (by norm_num)
  have hδ'1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ℓ : ℕ := max 2 (⌈4 / δ⌉₊ + 1)
  have hℓ1 : 1 ≤ ℓ := (by omega : 1 ≤ 2).trans (le_max_left _ _)
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hℓ_gt : 4 / δ < (ℓ : ℝ) :=
    (show 4 / δ < (⌈4 / δ⌉₊ : ℝ) + 1 by linarith [Nat.le_ceil (4 / δ)]).trans_le
      (by exact_mod_cast le_max_right 2 (⌈4 / δ⌉₊ + 1))
  obtain ⟨n₀, hn₀1, hgrid⟩ := exists_grid_ratio_tightness hmeas hratio hε hδ'0 hℓ1
  let x₀ : ℝ := max (max (n₀ : ℝ) (ℓ : ℝ)) (4 * ((ℓ : ℝ) + 1) / δ)
  have hx₀_pos : 0 < x₀ :=
    (hℓ_pos.trans_le (le_max_right (n₀ : ℝ) (ℓ : ℝ))).trans_le (le_max_left _ _)
  refine ⟨x₀, hx₀_pos, hgrid.trans_le (measureReal_le_of_ae_imp ?_)⟩
  filter_upwards [hpos, hmono] with ω hposω hmonoω hgridω x hx
  have hx_max : (max n₀ ℓ : ℝ) < x := (le_max_left _ _).trans_lt hx
  have hx_rem : 4 * ((ℓ : ℝ) + 1) / δ < x := (le_max_right _ _).trans_lt hx
  have hx_pos : 0 < x := hx₀_pos.trans hx
  have hrat_mul : ∀ n > n₀, ∀ j ∈ Finset.Icc 1 ℓ,
      (1 - δ') * u n ω ≤ u ⌈(n : ℝ) * (j : ℝ) / (ℓ : ℝ)⌉₊ ω ∧
        u ⌈(n : ℝ) * (j : ℝ) / (ℓ : ℝ)⌉₊ ω ≤ (1 + δ') * u n ω := fun n hn j hj ↦ by
    have hun : 0 < u n ω := hposω n (hn₀1.trans hn.le)
    obtain ⟨h1, h2⟩ := hgridω j hj n hn
    exact ⟨(le_div_iff₀ hun).mp h1, (div_le_iff₀ hun).mp h2⟩
  have hb := karamata_sum_Icc_floor_bounds_of_ratio_mem_Icc
    hmonoω hposω hℓ1 hδ'0 hδ'1 hn₀1 hrat_mul x hx_max
  have h_rem_lt : ((ℓ : ℝ) + 1) / x < δ / 4 := by
    rw [div_lt_div_iff₀ hx_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [(div_lt_iff₀ hδ).mp hx_rem]
  have h_inv_ℓ : 1 / (ℓ : ℝ) < δ / 4 := by
    rw [div_lt_div_iff₀ hℓ_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [(div_lt_iff₀ hδ).mp hℓ_gt]
  have hδ'_le : δ' ≤ δ / 4 := min_le_left _ _
  have h_lo_eq : ((ℓ : ℝ) - 1) / (ℓ : ℝ) * (1 - δ') = 1 - δ' - (1 - δ') / (ℓ : ℝ) := by
    field_simp [hℓ_pos.ne']
  have h_1d_div : (1 - δ') / (ℓ : ℝ) ≤ 1 / (ℓ : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hℓ_pos.le
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- General transfer from ratio tightness to integer-parameter discrete Karamata summation
tightness for any almost-surely positive monotone random sequence. -/
theorem tightness_karamata_nat_of_seqCeil_ratio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : ℕ → Ω → ℝ}
    (hmeas : ∀ n : ℕ, Measurable (u n))
    (hpos : ∀ᵐ ω ∂μ, ∀ k ≥ 1, 0 < u k ω)
    (hmono : ∀ᵐ ω ∂μ, ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → u i ω ≤ u j ω)
    (hratio : ∀ {ε δ t : ℝ}, 0 < ε → 0 < δ → 0 < t →
      ∃ x₀ : ℝ, 0 < x₀ ∧ 1 - ε < μ.real {ω | ∀ x > x₀,
        1 - δ ≤ seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ∧
          seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ≤ 1 + δ})
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ,
      1 - ε < μ.real {ω | ∀ n > n₀,
        1 - δ ≤ (∑ k ∈ Finset.Icc 1 n, u k ω) / ((n : ℝ) * u n ω) ∧
          (∑ k ∈ Finset.Icc 1 n, u k ω) / ((n : ℝ) * u n ω) ≤ 1 + δ} := by
  obtain ⟨x₀, _, hprob⟩ :=
    tightness_karamata_of_seqCeil_ratio hmeas hpos hmono hratio hε hδ
  refine ⟨⌈x₀⌉₊, hprob.trans_le ?_⟩
  refine measureReal_mono (fun ω hω n hn ↦ ?_) (measure_ne_top μ _)
  have hn_gt : x₀ < (n : ℝ) := (Nat.le_ceil x₀).trans_lt (by exact_mod_cast hn)
  simpa only [Nat.floor_natCast, seqCeil_natCast] using hω (n : ℝ) hn_gt

/-- General transfer from ratio tightness and pointwise almost-sure upper bounds to
continuous-parameter polynomial growth control
$x^{-\alpha} u_{\lceil x \rceil}(\omega) \le \eta$. -/
theorem tightness_rpow_neg_of_seqCeil_ratio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {u : ℕ → Ω → ℝ}
    (hpos : ∀ᵐ ω ∂μ, ∀ k ≥ 1, 0 < u k ω)
    (hmono : ∀ᵐ ω ∂μ, ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → u i ω ≤ u j ω)
    (hbound : ∀ n : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂μ, u n ω ≤ B)
    (hratio : ∀ {ε δ t : ℝ}, 0 < ε → 0 < δ → 0 < t →
      ∃ x₀ : ℝ, 0 < x₀ ∧ 1 - ε < μ.real {ω | ∀ x > x₀,
        1 - δ ≤ seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ∧
          seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ≤ 1 + δ})
    {ε α η : ℝ} (hε : 0 < ε) (hα : 0 < α) (hη : 0 < η) :
    ∃ x₁ : ℝ, 0 < x₁ ∧
      1 - ε < μ.real {ω | ∀ x > x₁, x ^ (-α) * seqCeil (fun n ↦ u n ω) x ≤ η} := by
  have h1_lt_2α : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα
  let δ : ℝ := ((2 : ℝ) ^ α - 1) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : 1 + δ < (2 : ℝ) ^ α := by dsimp [δ]; linarith
  obtain ⟨x₀, _, hprob⟩ := hratio hε hδ0 two_pos
  let x₁' : ℝ := max 1 x₀
  have hx₁'_ge1 : 1 ≤ x₁' := le_max_left 1 x₀
  have hx₁'_pos : 0 < x₁' := zero_lt_one.trans_le hx₁'_ge1
  obtain ⟨B, hB_pos, hB_ae⟩ := hbound ⌈2 * x₁'⌉₊
  let M : ℝ := x₁' ^ (-α) * B
  have hM_pos : 0 < M := mul_pos (Real.rpow_pos_of_pos hx₁'_pos (-α)) hB_pos
  obtain ⟨x₂, hx₂_ge, hdyadic⟩ :=
    dyadic_rpow_neg_mul_seqCeil_le hα hδ0 hδ_lt hx₁'_ge1 hM_pos hη
  refine ⟨x₂, hx₁'_pos.trans_le hx₂_ge, hprob.trans_le ?_⟩
  refine measureReal_le_of_ae_imp ?_
  filter_upwards [hpos, hmono, hB_ae] with ω hposω hmonoω hBω hω x hx
  refine hdyadic (fun n ↦ u n ω) (fun z hz ↦ ?_) (fun y hy ↦ ?_) x hx
  · have hz_x₀ : x₀ < z := (le_max_right 1 x₀).trans_lt hz
    have hz_pos : 0 < z := hx₁'_pos.trans hz
    have huz_pos : 0 < seqCeil (fun n ↦ u n ω) z := by
      rw [seqCeil_apply]
      exact hposω ⌈z⌉₊ (Nat.ceil_pos.mpr hz_pos)
    have hhi := (hω z hz_x₀).2
    rw [mul_comm z 2] at hhi
    exact (div_le_iff₀ huz_pos).mp hhi
  · have hIoc := rpow_neg_mul_seqCeil_le_on_Ioc_of_monotone hmonoω hposω hα hx₁'_ge1 hy
    refine hIoc.trans ?_
    rw [seqCeil_apply]
    exact mul_le_mul_of_nonneg_left hBω (Real.rpow_nonneg hx₁'_pos.le (-α))

/-- General transfer from ratio tightness and pointwise almost-sure upper bounds to
integer-parameter polynomial growth control $n^{-\alpha} u_n(\omega) \le \eta$. -/
theorem tightness_rpow_neg_nat_of_seqCeil_ratio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {u : ℕ → Ω → ℝ}
    (hpos : ∀ᵐ ω ∂μ, ∀ k ≥ 1, 0 < u k ω)
    (hmono : ∀ᵐ ω ∂μ, ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → u i ω ≤ u j ω)
    (hbound : ∀ n : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂μ, u n ω ≤ B)
    (hratio : ∀ {ε δ t : ℝ}, 0 < ε → 0 < δ → 0 < t →
      ∃ x₀ : ℝ, 0 < x₀ ∧ 1 - ε < μ.real {ω | ∀ x > x₀,
        1 - δ ≤ seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ∧
          seqCeil (fun n ↦ u n ω) (x * t) / seqCeil (fun n ↦ u n ω) x ≤ 1 + δ})
    {ε α η : ℝ} (hε : 0 < ε) (hα : 0 < α) (hη : 0 < η) :
    ∃ n₁ : ℕ,
      1 - ε < μ.real {ω | ∀ n > n₁, (n : ℝ) ^ (-α) * u n ω ≤ η} := by
  obtain ⟨x₁, _, hprob⟩ :=
    tightness_rpow_neg_of_seqCeil_ratio hpos hmono hbound hratio hε hα hη
  refine ⟨⌈x₁⌉₊, hprob.trans_le ?_⟩
  refine measureReal_mono (fun ω hω n hn ↦ ?_) (measure_ne_top μ _)
  have hn_gt : x₁ < (n : ℝ) := (Nat.le_ceil x₁).trans_lt (by exact_mod_cast hn)
  simpa only [seqCeil_natCast] using hω (n : ℝ) hn_gt

private lemma lamReal_ceil_eq_lamCeil {Ω : Type*} (P : ℕ → Ω → ℕ) (ω : Ω) (x : ℝ) :
    lamReal P ⌈x⌉₊ ω = lamCeil P ω x := by
  rw [lamCeil_def, seqCeil_apply]

private lemma inv_lamReal_props {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    (∀ n : ℕ, Measurable (fun ω ↦ 1 / lamReal P n ω)) ∧
      (∀ᵐ ω ∂μ, ∀ k ≥ 1, 0 < 1 / lamReal P k ω) ∧
      (∀ᵐ ω ∂μ, ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → 1 / lamReal P i ω ≤ 1 / lamReal P j ω) ∧
      (∀ n : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂μ, 1 / lamReal P n ω ≤ B) ∧
      ∀ {ε δ t : ℝ}, 0 < ε → 0 < δ → 0 < t →
        ∃ x₀ : ℝ, 0 < x₀ ∧ 1 - ε < μ.real {ω | ∀ x > x₀,
          1 - δ ≤ seqCeil (fun n ↦ 1 / lamReal P n ω) (x * t) /
              seqCeil (fun n ↦ 1 / lamReal P n ω) x ∧
            seqCeil (fun n ↦ 1 / lamReal P n ω) (x * t) /
              seqCeil (fun n ↦ 1 / lamReal P n ω) x ≤ 1 + δ} := by
  refine ⟨fun n ↦ measurable_const.div (hP.measurable_lamReal n), ?_, ?_, fun n ↦ ?_,
    fun hε hδ ht ↦ ?_⟩
  · filter_upwards [hP.lamReal_pos_ae] with ω hω k _
    exact one_div_pos.mpr (hω k)
  · filter_upwards [hP.lamReal_pos_ae] with ω hω i j _ hij
    exact one_div_le_one_div_of_le (hω j) (lamReal_antitone P ω hij)
  · refine ⟨(2 : ℝ) ^ n, pow_pos two_pos n, ?_⟩
    filter_upwards [hP.two_pow_neg_le_lamReal_ae] with ω hω
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos two_pos _
    have hinv : 1 / ((2 : ℝ) ^ (-(n : ℤ))) = (2 : ℝ) ^ n := by
      rw [one_div, ← zpow_neg, neg_neg, zpow_natCast]
    exact (one_div_le_one_div_of_le hpow_pos (hω n)).trans_eq hinv
  · simpa only [seqCeil_apply, lamReal_ceil_eq_lamCeil, one_div] using
      tightness_inv_lamCeil_ratio hP hε hδ ht

private lemma inv_sq_lamReal_props {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    (∀ n : ℕ, Measurable (fun ω ↦ 1 / (lamReal P n ω) ^ 2)) ∧
      (∀ᵐ ω ∂μ, ∀ k ≥ 1, 0 < 1 / (lamReal P k ω) ^ 2) ∧
      (∀ᵐ ω ∂μ, ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j →
        1 / (lamReal P i ω) ^ 2 ≤ 1 / (lamReal P j ω) ^ 2) ∧
      (∀ n : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂μ, 1 / (lamReal P n ω) ^ 2 ≤ B) ∧
      ∀ {ε δ t : ℝ}, 0 < ε → 0 < δ → 0 < t →
        ∃ x₀ : ℝ, 0 < x₀ ∧ 1 - ε < μ.real {ω | ∀ x > x₀,
          1 - δ ≤ seqCeil (fun n ↦ 1 / (lamReal P n ω) ^ 2) (x * t) /
              seqCeil (fun n ↦ 1 / (lamReal P n ω) ^ 2) x ∧
            seqCeil (fun n ↦ 1 / (lamReal P n ω) ^ 2) (x * t) /
              seqCeil (fun n ↦ 1 / (lamReal P n ω) ^ 2) x ≤ 1 + δ} := by
  obtain ⟨_, hpos1, hmono1, hbound1, _⟩ := inv_lamReal_props hP
  refine ⟨fun n ↦ measurable_const.div ((hP.measurable_lamReal n).pow_const 2),
    ?_, ?_, fun n ↦ ?_, fun hε hδ ht ↦ ?_⟩
  · filter_upwards [hP.lamReal_pos_ae] with ω hω k _
    exact one_div_pos.mpr (pow_pos (hω k) 2)
  · filter_upwards [hpos1, hmono1] with ω hp hm i j hi hij
    simpa only [one_div, inv_pow] using pow_le_pow_left₀ (hp i hi).le (hm hi hij) 2
  · obtain ⟨B, hB_pos, hB_ae⟩ := hbound1 n
    refine ⟨B ^ 2, pow_pos hB_pos 2, ?_⟩
    filter_upwards [hP.lamReal_pos_ae, hB_ae] with ω hposω hBω
    simpa only [one_div, inv_pow] using
      pow_le_pow_left₀ (one_div_pos.mpr (hposω n)).le hBω 2
  · simpa only [seqCeil_apply, lamReal_ceil_eq_lamCeil, one_div] using
      tightness_inv_sq_lamCeil_ratio hP hε hδ ht

/-- High-probability continuous-parameter Karamata summation tightness for $\lambda(k)^{-1}$:
for every $\varepsilon > 0$ and $\delta > 0$, there exists $x_0 > 0$ such that
$(\sum_{k=1}^{\lfloor x \rfloor} 1/\lambda_k) / (x / \lambda(x)) \in [1 - \delta, 1 + \delta]$
simultaneously for all $x > x_0$ with probability strictly exceeding $1 - \varepsilon$. -/
theorem tightness_karamata_inv_lamCeil {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ x₀ : ℝ, 0 < x₀ ∧
      1 - ε < μ.real {ω | ∀ x > x₀,
        1 - δ ≤ (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, 1 / lamReal P k ω) / (x / lamCeil P ω x) ∧
          (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, 1 / lamReal P k ω) / (x / lamCeil P ω x) ≤ 1 + δ} := by
  have := hP.isProbabilityMeasure
  obtain ⟨hmeas, hpos, hmono, _, hrat⟩ := inv_lamReal_props hP
  simpa only [seqCeil_apply, lamReal_ceil_eq_lamCeil, mul_one_div] using
    tightness_karamata_of_seqCeil_ratio hmeas hpos hmono hrat hε hδ

/-- High-probability integer-parameter Karamata summation tightness for $\lambda_k^{-1}$:
for every $\varepsilon > 0$ and $\delta > 0$, there exists $n_0 \in \mathbb{N}$ such that
$(\sum_{k=1}^n 1/\lambda_k) / (n / \lambda_n) \in [1 - \delta, 1 + \delta]$ simultaneously for all
$n > n_0$ with probability strictly exceeding $1 - \varepsilon$. -/
theorem tightness_karamata_inv_lamReal_nat {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ,
      1 - ε < μ.real {ω | ∀ n > n₀,
        1 - δ ≤ (∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) / ((n : ℝ) / lamReal P n ω) ∧
          (∑ k ∈ Finset.Icc 1 n, 1 / lamReal P k ω) / ((n : ℝ) / lamReal P n ω) ≤ 1 + δ} := by
  have := hP.isProbabilityMeasure
  obtain ⟨hmeas, hpos, hmono, _, hrat⟩ := inv_lamReal_props hP
  simpa only [mul_one_div] using
    tightness_karamata_nat_of_seqCeil_ratio hmeas hpos hmono hrat hε hδ

/-- High-probability continuous-parameter polynomial growth bound for $\lambda(x)^{-1}$: for every
$\varepsilon > 0$, $\alpha > 0$, and $\eta > 0$, there exists $x_1 > 0$ such that
$x^{-\alpha} (1 / \lambda(x)) \le \eta$ holds for all $x > x_1$ with probability strictly
exceeding $1 - \varepsilon$. -/
theorem tightness_rpow_neg_inv_lamCeil {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε α η : ℝ} (hε : 0 < ε) (hα : 0 < α) (hη : 0 < η) :
    ∃ x₁ : ℝ, 0 < x₁ ∧
      1 - ε < μ.real {ω | ∀ x > x₁, x ^ (-α) * (1 / lamCeil P ω x) ≤ η} := by
  have := hP.isProbabilityMeasure
  obtain ⟨_, hpos, hmono, hbound, hrat⟩ := inv_lamReal_props hP
  simpa only [seqCeil_apply, lamReal_ceil_eq_lamCeil] using
    tightness_rpow_neg_of_seqCeil_ratio hpos hmono hbound hrat hε hα hη

/-- High-probability integer-parameter polynomial growth bound for $\lambda_n^{-1}$: for every
$\varepsilon > 0$, $\alpha > 0$, and $\eta > 0$, there exists $n_1 \in \mathbb{N}$ such that
$n^{-\alpha} (1 / \lambda_n) \le \eta$ holds for all $n > n_1$ with probability strictly exceeding
$1 - \varepsilon$. -/
theorem tightness_rpow_neg_inv_lamReal_nat {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε α η : ℝ} (hε : 0 < ε) (hα : 0 < α) (hη : 0 < η) :
    ∃ n₁ : ℕ,
      1 - ε < μ.real {ω | ∀ n > n₁, (n : ℝ) ^ (-α) * (1 / lamReal P n ω) ≤ η} := by
  have := hP.isProbabilityMeasure
  obtain ⟨_, hpos, hmono, hbound, hrat⟩ := inv_lamReal_props hP
  exact tightness_rpow_neg_nat_of_seqCeil_ratio hpos hmono hbound hrat hε hα hη

/-- High-probability continuous-parameter Karamata summation tightness for $\lambda(k)^{-2}$:
for every $\varepsilon > 0$ and $\delta > 0$, there exists $x_0 > 0$ such that
$(\sum_{k=1}^{\lfloor x \rfloor} 1/\lambda_k^2) / (x / \lambda(x)^2) \in [1 - \delta, 1 + \delta]$
simultaneously for all $x > x_0$ with probability strictly exceeding $1 - \varepsilon$. -/
theorem tightness_karamata_inv_sq_lamCeil {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ x₀ : ℝ, 0 < x₀ ∧
      1 - ε < μ.real {ω | ∀ x > x₀,
        1 - δ ≤ (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (lamReal P k ω) ^ 2) /
            (x / (lamCeil P ω x) ^ 2) ∧
          (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (lamReal P k ω) ^ 2) /
            (x / (lamCeil P ω x) ^ 2) ≤ 1 + δ} := by
  have := hP.isProbabilityMeasure
  obtain ⟨hmeas, hpos, hmono, _, hrat⟩ := inv_sq_lamReal_props hP
  simpa only [seqCeil_apply, lamReal_ceil_eq_lamCeil, mul_one_div] using
    tightness_karamata_of_seqCeil_ratio hmeas hpos hmono hrat hε hδ

/-- High-probability integer-parameter Karamata summation tightness for $\lambda_k^{-2}$:
for every $\varepsilon > 0$ and $\delta > 0$, there exists $n_0 \in \mathbb{N}$ such that
$(\sum_{k=1}^n 1/\lambda_k^2) / (n / \lambda_n^2) \in [1 - \delta, 1 + \delta]$ simultaneously for
all $n > n_0$ with probability strictly exceeding $1 - \varepsilon$. -/
theorem tightness_karamata_inv_sq_lamReal_nat {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ,
      1 - ε < μ.real {ω | ∀ n > n₀,
        1 - δ ≤ (∑ k ∈ Finset.Icc 1 n, 1 / (lamReal P k ω) ^ 2) /
            ((n : ℝ) / (lamReal P n ω) ^ 2) ∧
          (∑ k ∈ Finset.Icc 1 n, 1 / (lamReal P k ω) ^ 2) /
            ((n : ℝ) / (lamReal P n ω) ^ 2) ≤ 1 + δ} := by
  have := hP.isProbabilityMeasure
  obtain ⟨hmeas, hpos, hmono, _, hrat⟩ := inv_sq_lamReal_props hP
  simpa only [mul_one_div] using
    tightness_karamata_nat_of_seqCeil_ratio hmeas hpos hmono hrat hε hδ

/-- High-probability continuous-parameter polynomial growth bound for $\lambda(x)^{-2}$: for every
$\varepsilon > 0$, $\alpha > 0$, and $\eta > 0$, there exists $x_1 > 0$ such that
$x^{-\alpha} (1 / \lambda(x)^2) \le \eta$ holds for all $x > x_1$ with probability strictly
exceeding $1 - \varepsilon$. -/
theorem tightness_rpow_neg_inv_sq_lamCeil {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε α η : ℝ} (hε : 0 < ε) (hα : 0 < α) (hη : 0 < η) :
    ∃ x₁ : ℝ, 0 < x₁ ∧
      1 - ε < μ.real {ω | ∀ x > x₁, x ^ (-α) * (1 / (lamCeil P ω x) ^ 2) ≤ η} := by
  have := hP.isProbabilityMeasure
  obtain ⟨_, hpos, hmono, hbound, hrat⟩ := inv_sq_lamReal_props hP
  simpa only [seqCeil_apply, lamReal_ceil_eq_lamCeil] using
    tightness_rpow_neg_of_seqCeil_ratio hpos hmono hbound hrat hε hα hη

/-- High-probability integer-parameter polynomial growth bound for $\lambda_n^{-2}$: for every
$\varepsilon > 0$, $\alpha > 0$, and $\eta > 0$, there exists $n_1 \in \mathbb{N}$ such that
$n^{-\alpha} (1 / \lambda_n^2) \le \eta$ holds for all $n > n_1$ with probability strictly
exceeding $1 - \varepsilon$. -/
theorem tightness_rpow_neg_inv_sq_lamReal_nat {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {ε α η : ℝ} (hε : 0 < ε) (hα : 0 < α) (hη : 0 < η) :
    ∃ n₁ : ℕ,
      1 - ε < μ.real {ω | ∀ n > n₁, (n : ℝ) ^ (-α) * (1 / (lamReal P n ω) ^ 2) ≤ η} := by
  have := hP.isProbabilityMeasure
  obtain ⟨_, hpos, hmono, hbound, hrat⟩ := inv_sq_lamReal_props hP
  exact tightness_rpow_neg_nat_of_seqCeil_ratio hpos hmono hbound hrat hε hα hη

end KaramataTightness

end Papers.arxiv_2405_05793
