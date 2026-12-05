module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Legendre theorems for certain overpartitions and overpartition pairs", arXiv:2412.11508,
   https://arxiv.org/abs/2412.11508. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11508.TupleEvaluations

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Formal and Analytic Generating Series for Overpartition Pairs

Master `PowerSeries ℤ` and `tsum` generating-series bridge and proofs of Equations `(2.1)`–`(2.7)`
for `F'`, `G'`, `A'`, `A''`, `B'`, `C'`, and `D'` in Section 2 of George E. Andrews and Mohamed El
Bachraoui, *"Legendre theorems for certain overpartitions and overpartition pairs"*
(`arXiv:2412.11508v1`).

## Main declarations

- `Papers.arxiv_2412_11508.powerSeries_F'`, `powerSeries_G'`, `powerSeries_A'`,
  `powerSeries_A''`, `powerSeries_B'`, `powerSeries_C'`, `powerSeries_D'`: formal `PowerSeries ℤ`
  generating series identities `(2.1)`–`(2.7)` (and `coeff_powerSeries_*` forms).
- `Papers.arxiv_2412_11508.tsum_F'`, `tsum_G'`, `tsum_A'`, `tsum_A''`, `tsum_B'`, `tsum_C'`,
  `tsum_D'`: analytic `tsum` generating series identities over any complete normed field `𝕜` with
  `‖q‖ < 1`.

## Source correspondence

Corresponds to Section 2 (`\label{sec combinatorial}`, Equations `(2.1)`–`(2.7)`) of
`main.tex` (`arXiv:2412.11508v1`).

## Formalization Notes

Equations `(2.3)` and `(2.4)` hold for the repaired family `A` (requiring overlined parts of
`\lambda_2` to be `> s(\pi)`) rather than the literal prose of Definition 2; see `erratum1_witness`
in `TupleEvaluations.lean`. Otherwise None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11508

open TauCeti (qPochhammer qPochhammerInf)
open PowerSeries (X)
open scoped PowerSeries.WithPiTopology

private def distinctPartsCount (d : ℕ) : ℕ :=
  ((Finset.Icc 1 d).powerset.filter (fun S ↦ S.sum id = d)).card

private theorem natAbs_coeff_toPowerSeries_le (s : FactorSpec) (d : ℕ) :
    ((s.toPowerSeries).coeff d).natAbs ≤ distinctPartsCount d := by
  rw [coeff_toPowerSeries]
  have hsub : (s.finset d).filter (fun S ↦ S.sum id = d) ⊆
      (Finset.Icc 1 d).powerset.filter (fun S ↦ S.sum id = d) := by
    intro S hS
    rw [Finset.mem_filter, mem_factorSpec_finset_iff] at hS
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
    refine ⟨fun x hx ↦ Finset.mem_Icc.mpr ⟨?_, hS.1.2 x hx⟩, hS.2⟩
    cases s with
    | inf a ha _ => exact ha.trans (hS.1.1 x hx)
    | fin a L ha _ => exact ha.trans (hS.1.1 x hx).1
  have hle : (∑ S ∈ (s.finset d).filter (fun S ↦ S.sum id = d), s.weight S).natAbs ≤
      ((s.finset d).filter (fun S ↦ S.sum id = d)).card := by
    calc (∑ S ∈ (s.finset d).filter (fun S ↦ S.sum id = d), s.weight S).natAbs
        ≤ ∑ S ∈ (s.finset d).filter (fun S ↦ S.sum id = d), (s.weight S).natAbs :=
          Int.natAbs_sum_le _ _
      _ = ∑ _S ∈ (s.finset d).filter (fun S ↦ S.sum id = d), 1 :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [FactorSpec.weight_def]
            cases s.neg <;> simp
      _ = ((s.finset d).filter (fun S ↦ S.sum id = d)).card := by simp
  exact hle.trans (Finset.card_le_card hsub)

private theorem prod_pow_const_eq_pow_sum {ι M : Type*} [CommMonoid M]
    (s : Finset ι) (c : M) (e : ι → ℕ) :
    (∏ i ∈ s, c ^ e i) = c ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]

private theorem summable_distinctPartsCount {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun d : ℕ ↦ (distinctPartsCount d : ℝ) * q ^ d := by
  refine summable_of_sum_range_le (c := Real.exp (∑' x : ℕ, q ^ x))
    (fun _ ↦ by positivity) fun N ↦ ?_
  have h1 : (∑ d ∈ Finset.range N, (distinctPartsCount d : ℝ) * q ^ d) =
      ∑ d ∈ Finset.range N,
        ∑ S ∈ (Finset.Icc 1 d).powerset.filter (fun S ↦ S.sum id = d), q ^ S.sum id := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [distinctPartsCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Nat.cast_one, one_mul, (Finset.mem_filter.mp hS).2]
  have hbu := Finset.sum_biUnion (s := Finset.range N)
    (t := fun d ↦ (Finset.Icc 1 d).powerset.filter (fun S ↦ S.sum id = d))
    (f := fun S ↦ q ^ S.sum id)
    (by
      intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S hS₁ hS₂
      exact hne ((Finset.mem_filter.mp hS₁).2.symm.trans (Finset.mem_filter.mp hS₂).2))
  have h2 : (∑ d ∈ Finset.range N,
        ∑ S ∈ (Finset.Icc 1 d).powerset.filter (fun S ↦ S.sum id = d), q ^ S.sum id) ≤
      ∑ S ∈ (Finset.Icc 1 N).powerset, q ^ S.sum id := by
    rw [← hbu]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ pow_nonneg hq0 _)
    intro S hS
    rw [Finset.mem_biUnion] at hS
    obtain ⟨d, hd, hSd⟩ := hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hSd
    exact Finset.mem_powerset.mpr
      (hSd.1.trans (Finset.Icc_subset_Icc_right (Finset.mem_range.mp hd).le))
  have h3 : (∑ S ∈ (Finset.Icc 1 N).powerset, q ^ S.sum id) =
      ∏ x ∈ Finset.Icc 1 N, (1 + q ^ x) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun S _ ↦ (prod_pow_const_eq_pow_sum S q id).symm
  have h4 : (∏ x ∈ Finset.Icc 1 N, (1 + q ^ x)) ≤ Real.exp (∑' x : ℕ, q ^ x) := by
    have hle : (∏ x ∈ Finset.Icc 1 N, (1 + q ^ x)) ≤
        ∏ x ∈ Finset.Icc 1 N, Real.exp (q ^ x) := by
      induction (Finset.Icc 1 N) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul ((add_comm 1 (q ^ a)).le.trans (Real.add_one_le_exp (q ^ a))) ih
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (Real.exp_pos _).le
    rw [← Real.exp_sum] at hle
    have hsub_r : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun x hx ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hx).2; omega)
    exact hle.trans (Real.exp_le_exp.mpr
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub_r (fun _ _ _ ↦ pow_nonneg hq0 _)).trans
        ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (Finset.range (N + 1))
          (fun _ _ ↦ pow_nonneg hq0 _))))
  exact h1.le.trans (h2.trans (h3.le.trans h4))

private theorem sum_finset_filter_sum_eq {α : Type*} [CommSemiring α]
    (U : Finset (Finset ℕ)) (w : Finset ℕ → α) (N : ℕ) (hN : ∀ S ∈ U, S.sum id < N) :
    (∑ d ∈ Finset.range N, ∑ S ∈ U.filter (fun S ↦ S.sum id = d), w S) = ∑ S ∈ U, w S := by
  have hbu := Finset.sum_biUnion (s := Finset.range N)
    (t := fun d ↦ U.filter (fun S ↦ S.sum id = d)) (f := w)
    (by
      intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))
  rw [← hbu]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext S; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨S.sum id, hN S h, h, rfl⟩⟩

private theorem tsum_factorSpec_fin {𝕜 : Type*} [NormedField 𝕜]
    (a L : ℕ) (ha : 1 ≤ a) (neg : Bool) (q : 𝕜) :
    (∑' d : ℕ, (((FactorSpec.fin a L ha neg).toPowerSeries.coeff d : ℤ) : 𝕜) * q ^ d) =
      (FactorSpec.fin a L ha neg).toAnalytic 𝕜 q := by
  let s := FactorSpec.fin a L ha neg
  let N := L * (a + L) + 1
  have hzero : ∀ d, N ≤ d → (s.toPowerSeries).coeff d = 0 := fun d hd ↦ by
    rw [coeff_toPowerSeries]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [Finset.mem_filter, mem_factorSpec_finset_iff] at hS
    exfalso
    have hcard : S.card ≤ L := (Finset.card_le_card fun x hx ↦
      Finset.mem_Ico.mpr (hS.1.1 x hx)).trans (by simp)
    have hsum : S.sum id ≤ S.card * (a + L) :=
      (Finset.sum_le_sum fun x hx ↦ (hS.1.1 x hx).2.le).trans
        (by rw [Finset.sum_const, smul_eq_mul])
    have hmul : S.card * (a + L) ≤ L * (a + L) := Nat.mul_le_mul_right _ hcard
    omega
  rw [tsum_eq_sum (s := Finset.range N) (fun d hd ↦ by
    rw [hzero d (Nat.le_of_not_lt (Finset.mem_range.not.mp hd)), Int.cast_zero, zero_mul])]
  have hterm : ∀ d ∈ Finset.range N,
      (((s.toPowerSeries).coeff d : ℤ) : 𝕜) * q ^ d =
        ∑ S ∈ ((Finset.Ico a (a + L)).powerset).filter (fun S ↦ S.sum id = d),
          ((FactorSpec.sign neg : 𝕜) ^ S.card) * q ^ S.sum id := fun d _ ↦ by
    rw [coeff_toPowerSeries, Int.cast_sum, Finset.sum_mul]
    have hfilt : (s.finset d).filter (fun S ↦ S.sum id = d) =
        ((Finset.Ico a (a + L)).powerset).filter (fun S ↦ S.sum id = d) := by
      ext S
      simp only [Finset.mem_filter, mem_factorSpec_finset_iff, Finset.mem_powerset,
        Finset.subset_iff, Finset.mem_Ico, s, FactorSpec.memPred_fin]
      exact ⟨fun ⟨⟨h1, _⟩, hsum⟩ ↦ ⟨h1, hsum⟩, fun ⟨h1, hsum⟩ ↦
        ⟨⟨h1, fun x hx ↦ hsum ▸ Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx⟩, hsum⟩⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    simp only [s, FactorSpec.weight_def, FactorSpec.neg_fin]
    rw [Int.cast_pow, (Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hterm, sum_finset_filter_sum_eq]
  · rw [FactorSpec.toAnalytic_fin, TauCeti.qPochhammer_def]
    have hprod : (∏ k ∈ Finset.range L, (1 - ((if neg then (1 : 𝕜) else -1) * q ^ a) * q ^ k)) =
        ∏ k ∈ Finset.range L, (1 + (FactorSpec.sign neg : 𝕜) * q ^ (a + k)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [sub_eq_add_neg, pow_add]
      cases neg <;> simp
    rw [hprod, Finset.prod_one_add]
    refine Finset.sum_bij (fun S _ ↦ S.image (· - a)) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset, Finset.subset_iff] at hS ⊢
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have hxI := Finset.mem_Ico.mp (hS hx)
      rw [Finset.mem_range]; omega
    · intro S₁ hS₁ S₂ hS₂ h
      ext x
      have hin : ∀ {S : Finset ℕ}, S ∈ (Finset.Ico a (a + L)).powerset →
          (x ∈ S ↔ a ≤ x ∧ x - a ∈ S.image (· - a)) := fun hS ↦ by
        rw [Finset.mem_powerset, Finset.subset_iff] at hS
        constructor
        · intro hx; exact ⟨(Finset.mem_Ico.mp (hS hx)).1, Finset.mem_image_of_mem _ hx⟩
        · rintro ⟨hax, hx⟩
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
          have hay := (Finset.mem_Ico.mp (hS hy)).1
          have : x = y := by omega
          exact this ▸ hy
      rw [hin hS₁, hin hS₂, h]
    · intro I hI
      refine ⟨I.image (a + ·), Finset.mem_powerset.mpr fun x hx ↦ ?_, ?_⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        have hkL := Finset.mem_range.mp (Finset.mem_powerset.mp hI hk)
        rw [Finset.mem_Ico]; omega
      · ext k; simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨y, hy, hxy⟩, hxk⟩
          rw [← hxy, Nat.add_sub_cancel_left] at hxk
          exact hxk ▸ hy
        · intro hk
          exact ⟨a + k, ⟨k, hk, rfl⟩, Nat.add_sub_cancel_left a k⟩
    · intro S hS
      have hinj : Set.InjOn (· - a) S := fun x hx y hy h ↦ by
        have hxI := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hS hx)).1
        have hyI := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hS hy)).1
        dsimp only at h
        omega
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_image_of_injOn hinj]
      have hprod_eq : (∏ i ∈ S, q ^ id i) = ∏ x ∈ S.image (· - a), q ^ (a + x) := by
        rw [Finset.prod_image fun x hx y hy h ↦ hinj hx hy h]
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxI := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hS hx)).1
        dsimp only [Function.comp_def, id_eq]
        rw [Nat.add_sub_cancel' hxI]
      rw [← prod_pow_const_eq_pow_sum, hprod_eq]
  · intro S hS
    have hcard : S.card ≤ L := (Finset.card_le_card (Finset.mem_powerset.mp hS)).trans (by simp)
    have hsum : S.sum id ≤ S.card * (a + L) :=
      (Finset.sum_le_sum fun x hx ↦ (Finset.mem_Ico.mp (Finset.mem_powerset.mp hS hx)).2.le).trans
        (by rw [Finset.sum_const, smul_eq_mul])
    have hmul : S.card * (a + L) ≤ L * (a + L) := Nat.mul_le_mul_right _ hcard
    omega

private theorem norm_intCast_le {𝕜 : Type*} [NormedField 𝕜] (z : ℤ) :
    ‖(z : 𝕜)‖ ≤ (z.natAbs : ℝ) := by
  have hnat : ∀ m : ℕ, ‖(m : 𝕜)‖ ≤ (m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (norm_add_le (m : 𝕜) 1).trans (by simpa using add_le_add_right ih 1)
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h, Int.cast_natCast]
    exact hnat z.natAbs
  · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
    exact hnat z.natAbs

private theorem summable_and_tsum_factorSpec (s : FactorSpec)
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun d : ℕ ↦ ‖((s.toPowerSeries.coeff d : ℤ) : 𝕜) * q ^ d‖) ∧
      (∑' d : ℕ, ((s.toPowerSeries.coeff d : ℤ) : 𝕜) * q ^ d) = s.toAnalytic 𝕜 q ∧
      (∑' d : ℕ, ‖((s.toPowerSeries.coeff d : ℤ) : 𝕜) * q ^ d‖) ≤
        ∑' d : ℕ, (distinctPartsCount d : ℝ) * ‖q‖ ^ d := by
  have hdom := summable_distinctPartsCount (norm_nonneg q) hq
  have hbd : ∀ d : ℕ, ‖((s.toPowerSeries.coeff d : ℤ) : 𝕜) * q ^ d‖ ≤
      (distinctPartsCount d : ℝ) * ‖q‖ ^ d := fun d ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((norm_intCast_le _).trans
      (Nat.cast_le.mpr (natAbs_coeff_toPowerSeries_le s d))) (pow_nonneg (norm_nonneg q) d)
  have hsum_norm : Summable fun d : ℕ ↦ ‖((s.toPowerSeries.coeff d : ℤ) : 𝕜) * q ^ d‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hdom
  refine ⟨hsum_norm, ?_, hsum_norm.tsum_le_tsum hbd hdom⟩
  cases s with
  | fin a L ha neg => exact tsum_factorSpec_fin a L ha neg q
  | inf a ha neg =>
    let u : 𝕜 := (if neg then (1 : 𝕜) else -1) * q ^ a
    have hlim1 : Filter.Tendsto (fun N : ℕ ↦ (FactorSpec.fin a N ha neg).toAnalytic 𝕜 q)
        Filter.atTop (nhds (qPochhammerInf u q)) := TauCeti.tendsto_qPochhammer hq u
    have htail_lim : Filter.Tendsto
        (fun N : ℕ ↦ 2 * ((∑' d : ℕ, (distinctPartsCount d : ℝ) * ‖q‖ ^ d) -
          ∑ d ∈ Finset.range N, (distinctPartsCount d : ℝ) * ‖q‖ ^ d))
        Filter.atTop (nhds 0) := by
      have ht0 : Filter.Tendsto
          (fun N : ℕ ↦ 2 * ((∑' d : ℕ, (distinctPartsCount d : ℝ) * ‖q‖ ^ d) -
            ∑ d ∈ Finset.range N, (distinctPartsCount d : ℝ) * ‖q‖ ^ d))
          Filter.atTop (nhds (2 * ((∑' d : ℕ, (distinctPartsCount d : ℝ) * ‖q‖ ^ d) -
            ∑' d : ℕ, (distinctPartsCount d : ℝ) * ‖q‖ ^ d))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hdom.hasSum.tendsto_sum_nat)
      simpa using ht0
    have hlim2 : Filter.Tendsto (fun N : ℕ ↦ (FactorSpec.fin a N ha neg).toAnalytic 𝕜 q)
        Filter.atTop (nhds (∑' d : ℕ, ((FactorSpec.inf a ha neg).toPowerSeries.coeff d : 𝕜) *
          q ^ d)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htail_lim
      rw [norm_sub_rev, ← tsum_factorSpec_fin a N ha neg q]
      have hsumN : Summable fun d : ℕ ↦
          ‖((FactorSpec.fin a N ha neg).toPowerSeries.coeff d : 𝕜) * q ^ d‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun d ↦ by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_right ((norm_intCast_le _).trans
              (Nat.cast_le.mpr (natAbs_coeff_toPowerSeries_le (FactorSpec.fin a N ha neg) d)))
              (pow_nonneg (norm_nonneg q) d))
          hdom
      rw [← hsum_norm.of_norm.tsum_sub hsumN.of_norm]
      have hdiff_bd : ∀ d : ℕ,
          ‖((FactorSpec.inf a ha neg).toPowerSeries.coeff d : 𝕜) * q ^ d -
            ((FactorSpec.fin a N ha neg).toPowerSeries.coeff d : 𝕜) * q ^ d‖ ≤
          if d < N then 0 else 2 * ((distinctPartsCount d : ℝ) * ‖q‖ ^ d) := fun d ↦ by
        split_ifs with hd
        · have heq : (FactorSpec.inf a ha neg).toPowerSeries.coeff d =
              (FactorSpec.fin a N ha neg).toPowerSeries.coeff d := by
            rw [coeff_toPowerSeries, coeff_toPowerSeries]
            have hmin : min (a + N - 1) d = d := by omega
            simp only [FactorSpec.finset_inf, FactorSpec.finset_fin, hmin]
            rfl
          rw [heq, sub_self, norm_zero]
        · calc ‖((FactorSpec.inf a ha neg).toPowerSeries.coeff d : 𝕜) * q ^ d -
                  ((FactorSpec.fin a N ha neg).toPowerSeries.coeff d : 𝕜) * q ^ d‖
              ≤ ‖((FactorSpec.inf a ha neg).toPowerSeries.coeff d : 𝕜) * q ^ d‖ +
                  ‖((FactorSpec.fin a N ha neg).toPowerSeries.coeff d : 𝕜) * q ^ d‖ :=
                norm_sub_le _ _
            _ ≤ (distinctPartsCount d : ℝ) * ‖q‖ ^ d +
                  (distinctPartsCount d : ℝ) * ‖q‖ ^ d := by
                refine add_le_add ?_ ?_ <;>
                · rw [norm_mul, norm_pow]
                  exact mul_le_mul_of_nonneg_right ((norm_intCast_le _).trans
                    (Nat.cast_le.mpr (natAbs_coeff_toPowerSeries_le _ d)))
                    (pow_nonneg (norm_nonneg q) d)
            _ = 2 * ((distinctPartsCount d : ℝ) * ‖q‖ ^ d) := by ring
      have hite_sum : Summable fun d : ℕ ↦
          if d < N then (0 : ℝ) else 2 * ((distinctPartsCount d : ℝ) * ‖q‖ ^ d) :=
        Summable.of_nonneg_of_le (fun d ↦ by split_ifs <;> positivity)
          (fun d ↦ by split_ifs <;> [positivity; exact le_rfl]) (hdom.mul_left 2)
      have hsub_norm : Summable fun d : ℕ ↦
          ‖((FactorSpec.inf a ha neg).toPowerSeries.coeff d : 𝕜) * q ^ d -
            ((FactorSpec.fin a N ha neg).toPowerSeries.coeff d : 𝕜) * q ^ d‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun d ↦ norm_sub_le _ _) (hsum_norm.add hsumN)
      refine (norm_tsum_le_tsum_norm hsub_norm).trans ?_
      refine (hsub_norm.tsum_le_tsum hdiff_bd hite_sum).trans ?_
      have hsplit := (hdom.sum_add_tsum_nat_add N).symm
      have hshift : (∑' d : ℕ,
          if d < N then (0 : ℝ) else 2 * ((distinctPartsCount d : ℝ) * ‖q‖ ^ d)) =
          2 * ∑' k : ℕ, (distinctPartsCount (k + N) : ℝ) * ‖q‖ ^ (k + N) := by
        rw [← tsum_mul_left]
        let g : ℕ → ℝ := fun d ↦
          if d < N then 0 else 2 * ((distinctPartsCount d : ℝ) * ‖q‖ ^ d)
        have hsupp : Function.support g ⊆ Set.range (fun k : ℕ ↦ k + N) := fun d hd ↦ by
          by_contra hnr
          have hlt : d < N := by
            by_contra hge
            exact hnr ⟨d - N, Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩
          have hg0 : g d = 0 := ite_eq_left hlt
          exact hd hg0
        have hinj : Function.Injective (fun k : ℕ ↦ k + N) := add_left_injective N
        have heq1 : (∑' k : ℕ, g (k + N)) = ∑' d : ℕ, g d := hinj.tsum_eq hsupp
        refine heq1.symm.trans (tsum_congr fun k ↦ ?_)
        dsimp only [g]
        split_ifs <;> [omega; rfl]
      rw [hshift]
      linarith
    exact tendsto_nhds_unique hlim2 hlim1

private theorem coeff_mul_eq_sum_range {R : Type*} [CommRing R] (f g : PowerSeries R) (n : ℕ) :
    (f * g).coeff n = ∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ f.coeff x * g.coeff y) n]

private theorem sum_range_ite_le {R : Type*} [AddCommMonoid R]
    (a d : ℕ) (had : a ≤ d) (g : ℕ → R) :
    (∑ k ∈ Finset.range (d + 1), if a + k ≤ d then g k else 0) =
      ∑ k ∈ Finset.range (d - a + 1), g k := by
  have hsub : Finset.range (d - a + 1) ⊆ Finset.range (d + 1) :=
    fun x hx ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    split_ifs <;> [rfl; omega]
  · intro k _ hk
    have hk' : ¬ k < d - a + 1 := fun h ↦ hk (Finset.mem_range.mpr h)
    split_ifs <;> [omega; rfl]

private theorem coeff_mul4 {R : Type*} [CommRing R] (f₁ f₂ f₃ f₄ : PowerSeries R) (d : ℕ) :
    (f₁ * f₂ * f₃ * f₄).coeff d =
      ∑ q ∈ ((Finset.range (d + 1) ×ˢ Finset.range (d + 1) ×ˢ
          Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter
          fun q ↦ q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = d),
        f₁.coeff q.1 * f₂.coeff q.2.1 * f₃.coeff q.2.2.1 * f₄.coeff q.2.2.2 := by
  rw [mul_assoc f₁ f₂ f₃, mul_assoc f₁ (f₂ * f₃) f₄, mul_assoc f₂ f₃ f₄]
  simp_rw [coeff_mul_eq_sum_range, Finset.mul_sum]
  symm
  simp_rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hj : ∀ j ∈ Finset.range (d + 1),
      (∑ k ∈ Finset.range (d + 1), ∑ l ∈ Finset.range (d + 1),
        if i + j + k + l = d then
          f₁.coeff i * f₂.coeff j * f₃.coeff k * f₄.coeff l else 0) =
      if i + j ≤ d then
        ∑ k ∈ Finset.range (d - i - j + 1),
          f₁.coeff i * (f₂.coeff j * (f₃.coeff k * f₄.coeff (d - i - j - k)))
      else 0 := fun j _ ↦ by
    split_ifs with hij
    · have hk : ∀ k ∈ Finset.range (d + 1),
          (∑ l ∈ Finset.range (d + 1),
            if i + j + k + l = d then
              f₁.coeff i * f₂.coeff j * f₃.coeff k * f₄.coeff l else 0) =
          if (i + j) + k ≤ d then
            f₁.coeff i * (f₂.coeff j * (f₃.coeff k * f₄.coeff (d - i - j - k))) else 0 :=
          fun k _ ↦ by
        split_ifs with hijk
        · rw [Finset.sum_eq_single (d - i - j - k)]
          · simp only [show i + j + k + (d - i - j - k) = d by omega, ↓reduceIte]
            ring
          · intro l _ hl
            simp only [show ¬ (i + j + k + l = d) by omega, ↓reduceIte]
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · refine Finset.sum_eq_zero fun l _ ↦ ?_
          simp only [show ¬ (i + j + k + l = d) by omega, ↓reduceIte]
      rw [Finset.sum_congr rfl hk, sum_range_ite_le (i + j) d hij]
      simp only [Nat.sub_sub]
    · refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      simp only [show ¬ (i + j + k + l = d) by omega, ↓reduceIte]
  rw [Finset.sum_congr rfl hj, sum_range_ite_le i d hid]

private theorem coeff_X_pow_mul_prod4 (b : ℕ) (s : Fin 4 → FactorSpec) (d : ℕ) :
    ((X : PowerSeries ℤ) ^ b *
        ((s 0).toPowerSeries * (s 1).toPowerSeries *
          (s 2).toPowerSeries * (s 3).toPowerSeries)).coeff d =
      ∑ q ∈ (((s 0).finset (d - b) ×ˢ (s 1).finset (d - b) ×ˢ
          (s 2).finset (d - b) ×ˢ (s 3).finset (d - b)).filter
          fun q ↦ b + q.1.sum id + q.2.1.sum id + q.2.2.1.sum id + q.2.2.2.sum id = d),
        (s 0).weight q.1 * (s 1).weight q.2.1 * (s 2).weight q.2.2.1 * (s 3).weight q.2.2.2 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hbd
  · rw [coeff_mul4]
    simp_rw [coeff_toPowerSeries]
    set R := Finset.range (d - b + 1)
    set U₀ := (s 0).finset (d - b)
    set U₁ := (s 1).finset (d - b)
    set U₂ := (s 2).finset (d - b)
    set U₃ := (s 3).finset (d - b)
    have hfib : ∀ a ∈ (R ×ˢ R ×ˢ R ×ˢ R).filter (fun a ↦ a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = d - b),
        (∑ S₁ ∈ ((s 0).finset a.1).filter (fun S ↦ S.sum id = a.1), (s 0).weight S₁) *
          (∑ S₂ ∈ ((s 1).finset a.2.1).filter (fun S ↦ S.sum id = a.2.1), (s 1).weight S₂) *
          (∑ S₃ ∈ ((s 2).finset a.2.2.1).filter (fun S ↦ S.sum id = a.2.2.1), (s 2).weight S₃) *
          (∑ S₄ ∈ ((s 3).finset a.2.2.2).filter (fun S ↦ S.sum id = a.2.2.2), (s 3).weight S₄) =
        ∑ q ∈ (U₀ ×ˢ U₁ ×ˢ U₂ ×ˢ U₃).filter
            (fun q ↦ q.1.sum id = a.1 ∧ q.2.1.sum id = a.2.1 ∧
              q.2.2.1.sum id = a.2.2.1 ∧ q.2.2.2.sum id = a.2.2.2),
          (s 0).weight q.1 * (s 1).weight q.2.1 *
            (s 2).weight q.2.2.1 * (s 3).weight q.2.2.2 := by
      rintro ⟨a₁, a₂, a₃, a₄⟩ ha
      simp only [Finset.mem_filter, Finset.mem_product] at ha
      have hsub_f : ∀ (i : Fin 4) (ai : ℕ), ai ≤ d - b →
          ((s i).finset ai).filter (fun S ↦ S.sum id = ai) =
            ((s i).finset (d - b)).filter (fun S ↦ S.sum id = ai) := fun i ai hai ↦ by
        ext S; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hS, hs⟩ ↦ ⟨(mem_factorSpec_finset_of_sum_le (hs.le.trans hai)).mpr
            ((mem_factorSpec_finset_of_sum_le hs.le).mp hS), hs⟩,
          fun ⟨hS, hs⟩ ↦ ⟨(mem_factorSpec_finset_of_sum_le hs.le).mpr
            ((mem_factorSpec_finset_of_sum_le (hs.le.trans hai)).mp hS), hs⟩⟩
      rw [hsub_f 0 a₁ (by omega), hsub_f 1 a₂ (by omega),
        hsub_f 2 a₃ (by omega), hsub_f 3 a₄ (by omega)]
      set K₀ := U₀.filter (fun S ↦ S.sum id = a₁)
      set K₁ := U₁.filter (fun S ↦ S.sum id = a₂)
      set K₂ := U₂.filter (fun S ↦ S.sum id = a₃)
      set K₃ := U₃.filter (fun S ↦ S.sum id = a₄)
      have h12 : (∑ S₁ ∈ K₀, (s 0).weight S₁) * (∑ S₂ ∈ K₁, (s 1).weight S₂) =
          ∑ p ∈ K₀ ×ˢ K₁, (s 0).weight p.1 * (s 1).weight p.2 := by
        rw [Finset.sum_product]; exact Finset.sum_mul_sum K₀ K₁ _ _
      have h34 : (∑ S₃ ∈ K₂, (s 2).weight S₃) * (∑ S₄ ∈ K₃, (s 3).weight S₄) =
          ∑ p ∈ K₂ ×ˢ K₃, (s 2).weight p.1 * (s 3).weight p.2 := by
        rw [Finset.sum_product]; exact Finset.sum_mul_sum K₂ K₃ _ _
      have h1234 : (∑ p ∈ K₀ ×ˢ K₁, (s 0).weight p.1 * (s 1).weight p.2) *
          (∑ p ∈ K₂ ×ˢ K₃, (s 2).weight p.1 * (s 3).weight p.2) =
          ∑ p ∈ (K₀ ×ˢ K₁) ×ˢ (K₂ ×ˢ K₃),
            ((s 0).weight p.1.1 * (s 1).weight p.1.2) *
              ((s 2).weight p.2.1 * (s 3).weight p.2.2) :=
        (Finset.sum_mul_sum (K₀ ×ˢ K₁) (K₂ ×ˢ K₃)
          (fun p ↦ (s 0).weight p.1 * (s 1).weight p.2)
          (fun p ↦ (s 2).weight p.1 * (s 3).weight p.2)).trans
          (Finset.sum_product (K₀ ×ˢ K₁) (K₂ ×ˢ K₃)
            (fun p ↦ ((s 0).weight p.1.1 * (s 1).weight p.1.2) *
              ((s 2).weight p.2.1 * (s 3).weight p.2.2))).symm
      rw [h12, mul_assoc, h34, h1234]
      refine Finset.sum_bij (fun p _ ↦ (p.1.1, p.1.2, p.2.1, p.2.2)) ?_ ?_ ?_ ?_
      · rintro ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩ hp
        simp only [Finset.mem_product, Finset.mem_filter, K₀, K₁, K₂, K₃] at hp ⊢
        exact ⟨⟨hp.1.1.1, hp.1.2.1, hp.2.1.1, hp.2.2.1⟩,
          hp.1.1.2, hp.1.2.2, hp.2.1.2, hp.2.2.2⟩
      · rintro ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩ _ ⟨⟨y₁, y₂⟩, ⟨y₃, y₄⟩⟩ _ h
        have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2; have h3 := Prod.mk.inj h2.2
        exact Prod.ext (Prod.ext h1.1 h2.1) (Prod.ext h3.1 h3.2)
      · rintro ⟨q₁, q₂, q₃, q₄⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        refine ⟨((q₁, q₂), (q₃, q₄)), ?_, rfl⟩
        simp only [Finset.mem_product, Finset.mem_filter, K₀, K₁, K₂, K₃]
        exact ⟨⟨⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2.1, hq.2.2.1⟩⟩,
          ⟨⟨hq.1.2.2.1, hq.2.2.2.1⟩, ⟨hq.1.2.2.2, hq.2.2.2.2⟩⟩⟩
      · rintro ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩ _
        dsimp only
        ring
    have hbu := Finset.sum_biUnion
      (s := (R ×ˢ R ×ˢ R ×ˢ R).filter (fun a ↦ a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = d - b))
      (t := fun a ↦ (U₀ ×ˢ U₁ ×ˢ U₂ ×ˢ U₃).filter
        (fun q ↦ q.1.sum id = a.1 ∧ q.2.1.sum id = a.2.1 ∧
          q.2.2.1.sum id = a.2.2.1 ∧ q.2.2.2.sum id = a.2.2.2))
      (f := fun q ↦ (s 0).weight q.1 * (s 1).weight q.2.1 *
        (s 2).weight q.2.2.1 * (s 3).weight q.2.2.2)
      (by
        rintro ⟨a₁, a₂, a₃, a₄⟩ _ ⟨b₁, b₂, b₃, b₄⟩ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        rintro ⟨q₁, q₂, q₃, q₄⟩ h₁ h₂
        simp only [Finset.mem_filter] at h₁ h₂
        apply hne; ext <;> dsimp <;> omega)
    rw [Finset.sum_congr rfl hfib, ← hbu]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext ⟨q₁, q₂, q₃, q₄⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨a₁, a₂, a₃, a₄⟩, ⟨_, hsum⟩, hU, hq₁, hq₂, hq₃, hq₄⟩
      exact ⟨hU, by omega⟩
    · rintro ⟨hU, hsum⟩
      have hbd' : b ≤ d := hbd
      obtain ⟨s₁, hs₁⟩ : ∃ s₁, q₁.sum id = s₁ := ⟨_, rfl⟩
      obtain ⟨s₂, hs₂⟩ : ∃ s₂, q₂.sum id = s₂ := ⟨_, rfl⟩
      obtain ⟨s₃, hs₃⟩ : ∃ s₃, q₃.sum id = s₃ := ⟨_, rfl⟩
      obtain ⟨s₄, hs₄⟩ : ∃ s₄, q₄.sum id = s₄ := ⟨_, rfl⟩
      have hsum' : b + s₁ + s₂ + s₃ + s₄ = d := by
        rw [← hs₁, ← hs₂, ← hs₃, ← hs₄]; exact hsum
      refine ⟨(s₁, s₂, s₃, s₄), ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, hU, hs₁, hs₂, hs₃, hs₄⟩ <;>
        dsimp only <;>
        [exact Finset.mem_range.mpr (by omega); exact Finset.mem_range.mpr (by omega);
         exact Finset.mem_range.mpr (by omega); exact Finset.mem_range.mpr (by omega); omega]
  · rw [Finset.sum_eq_zero]
    intro q hq; exfalso; have heq := (Finset.mem_filter.mp hq).2; omega

private theorem cauchy_prod_norm_bound {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {u v : ℕ → 𝕜} {Mu Mv : ℝ}
    (hu : Summable fun n ↦ ‖u n‖) (hv : Summable fun n ↦ ‖v n‖)
    (hMu : (∑' n, ‖u n‖) ≤ Mu) (hMv : (∑' n, ‖v n‖) ≤ Mv) :
    Summable (fun n ↦ ‖∑ ij ∈ Finset.antidiagonal n, u ij.1 * v ij.2‖) ∧
      (∑' n, ∑ ij ∈ Finset.antidiagonal n, u ij.1 * v ij.2) = (∑' n, u n) * (∑' n, v n) ∧
      (∑' n, ‖∑ ij ∈ Finset.antidiagonal n, u ij.1 * v ij.2‖) ≤ Mu * Mv := by
  have hsum := summable_norm_sum_mul_antidiagonal_of_summable_norm hu hv
  have htsum := (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hu hv).symm
  refine ⟨hsum, htsum, ?_⟩
  have hrange : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal n, ‖u ij.1‖ * ‖v ij.2‖) ≤ Mu * Mv :=
    fun N ↦ by
      have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) Finset.antidiagonal := by
        intro m _ n _ hmn
        rw [Function.onFun, Finset.disjoint_left]
        intro ij hm hn
        rw [Finset.mem_antidiagonal] at hm hn
        exact hmn (hm.symm.trans hn)
      have hsub : (Finset.range N).biUnion Finset.antidiagonal ⊆
          Finset.range N ×ˢ Finset.range N := by
        intro ij hij
        rw [Finset.mem_biUnion] at hij
        obtain ⟨n, hn, hijn⟩ := hij
        rw [Finset.mem_range] at hn
        rw [Finset.mem_antidiagonal] at hijn
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      calc (∑ n ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal n, ‖u ij.1‖ * ‖v ij.2‖)
          = ∑ ij ∈ (Finset.range N).biUnion Finset.antidiagonal, ‖u ij.1‖ * ‖v ij.2‖ :=
            (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ ij ∈ Finset.range N ×ˢ Finset.range N, ‖u ij.1‖ * ‖v ij.2‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (∑ i ∈ Finset.range N, ‖u i‖) * (∑ j ∈ Finset.range N, ‖v j‖) := by
            rw [Finset.sum_product]
            dsimp only
            rw [← Finset.sum_mul_sum]
        _ ≤ Mu * Mv :=
            mul_le_mul
              ((hu.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)).trans hMu)
              ((hv.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)).trans hMv)
              (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              ((tsum_nonneg fun _ ↦ norm_nonneg _).trans hMu)
  have hprod_sum : Summable fun n ↦ ∑ ij ∈ Finset.antidiagonal n, ‖u ij.1‖ * ‖v ij.2‖ :=
    summable_of_sum_range_le
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hrange
  have hle : ∀ n : ℕ, ‖∑ ij ∈ Finset.antidiagonal n, u ij.1 * v ij.2‖ ≤
      ∑ ij ∈ Finset.antidiagonal n, ‖u ij.1‖ * ‖v ij.2‖ := fun n ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ ↦ (norm_mul _ _).le)
  exact (hsum.tsum_le_tsum hle hprod_sum).trans (hprod_sum.tsum_le_of_sum_range_le hrange)


private noncomputable def term4 (base : ℕ → ℕ) (s : ℕ → Fin 4 → FactorSpec) (m : ℕ) :
    PowerSeries ℤ :=
  (X : PowerSeries ℤ) ^ (base m) *
    ((s m 0).toPowerSeries * (s m 1).toPowerSeries *
      (s m 2).toPowerSeries * (s m 3).toPowerSeries)

private theorem sum_range_coeff_term4 (f : ℕ → ℤ) (base : ℕ → ℕ) (s : ℕ → Fin 4 → FactorSpec)
    (hf : ∀ n, f n = ∑ t ∈ TupleFinset4 base s n,
      (s t.1 0).weight t.2.1 * (s t.1 1).weight t.2.2.1 *
        (s t.1 2).weight t.2.2.2.1 * (s t.1 3).weight t.2.2.2.2) (d : ℕ) :
    (∑ m ∈ Finset.range d, (term4 base s m).coeff d) = f d := by
  rw [hf d, TupleFinset4_def]
  have hbu := Finset.sum_biUnion (s := Finset.range d)
    (t := fun m ↦ (((s m 0).finset (d - base m) ×ˢ (s m 1).finset (d - base m) ×ˢ
      (s m 2).finset (d - base m) ×ˢ (s m 3).finset (d - base m)).filter
      (fun q ↦ base m + q.1.sum id + q.2.1.sum id + q.2.2.1.sum id + q.2.2.2.sum id = d)).map
      ⟨fun q ↦ (m, q), fun _ _ h ↦ (Prod.mk.inj h).2⟩)
    (f := fun t ↦ (s t.1 0).weight t.2.1 * (s t.1 1).weight t.2.2.1 *
      (s t.1 2).weight t.2.2.2.1 * (s t.1 3).weight t.2.2.2.2)
    (by
      intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨m, q⟩ h₁ h₂
      simp only [Finset.mem_map, Finset.mem_filter] at h₁ h₂
      obtain ⟨q₁, _, hmk₁⟩ := h₁
      obtain ⟨q₂, _, hmk₂⟩ := h₂
      exact hne ((congrArg Prod.fst hmk₁).trans (congrArg Prod.fst hmk₂).symm))
  rw [hbu]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_map]
  dsimp only [term4]
  rw [coeff_X_pow_mul_prod4]
  rfl

private theorem coeff_term4_eq_zero_of_le (base : ℕ → ℕ) (hbase : ∀ m, m + 1 ≤ base m)
    (s : ℕ → Fin 4 → FactorSpec) (m d : ℕ) (hdm : d ≤ m) :
    (term4 base s m).coeff d = 0 := by
  rw [term4, PowerSeries.coeff_X_pow_mul']
  exact ite_eq_right fun hle ↦ absurd (hle.trans hdm) (by have := hbase m; omega)

private theorem powerSeries_master (f : ℕ → ℤ) (base : ℕ → ℕ)
    (hbase : ∀ m, m + 1 ≤ base m) (s : ℕ → Fin 4 → FactorSpec)
    (hf : ∀ n, f n = ∑ t ∈ TupleFinset4 base s n,
      (s t.1 0).weight t.2.1 * (s t.1 1).weight t.2.2.1 *
        (s t.1 2).weight t.2.2.2.1 * (s t.1 3).weight t.2.2.2.2) :
    PowerSeries.mk f = ∑' m : ℕ, term4 base s m := by
  have hhasSum : HasSum (term4 base s) (PowerSeries.mk f) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro d
    rw [PowerSeries.coeff_mk, ← sum_range_coeff_term4 f base s hf d]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦
      coeff_term4_eq_zero_of_le base hbase s m d (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))
  exact hhasSum.tsum_eq.symm

private theorem tsum_master {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (f : ℕ → ℤ) (base : ℕ → ℕ) (hbase : ∀ m, m + 1 ≤ base m) (s : ℕ → Fin 4 → FactorSpec)
    (hf : ∀ n, f n = ∑ t ∈ TupleFinset4 base s n,
      (s t.1 0).weight t.2.1 * (s t.1 1).weight t.2.2.1 *
        (s t.1 2).weight t.2.2.2.1 * (s t.1 3).weight t.2.2.2.2)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (f (n + 1) : 𝕜) * q ^ (n + 1)) ∧
    (∑' n : ℕ, (f (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' m : ℕ, q ^ (base m) * ((s m 0).toAnalytic 𝕜 q * (s m 1).toAnalytic 𝕜 q *
        (s m 2).toAnalytic 𝕜 q * (s m 3).toAnalytic 𝕜 q) := by
  set Mq := ∑' d : ℕ, (distinctPartsCount d : ℝ) * ‖q‖ ^ d
  have hMq0 : 0 ≤ Mq := tsum_nonneg fun _ ↦ by positivity
  have hterm_eval : ∀ m : ℕ,
      Summable (fun n : ℕ ↦ ‖(((term4 base s m).coeff n : ℤ) : 𝕜) * q ^ n‖) ∧
      (∑' n : ℕ, (((term4 base s m).coeff n : ℤ) : 𝕜) * q ^ n) =
        q ^ (base m) * ((s m 0).toAnalytic 𝕜 q * (s m 1).toAnalytic 𝕜 q *
          (s m 2).toAnalytic 𝕜 q * (s m 3).toAnalytic 𝕜 q) ∧
      (∑' n : ℕ, ‖(((term4 base s m).coeff n : ℤ) : 𝕜) * q ^ n‖) ≤
        ‖q‖ ^ (m + 1) * Mq ^ 4 := fun m ↦ by
    obtain ⟨h0, ht0, hb0⟩ := summable_and_tsum_factorSpec (s m 0) hq
    obtain ⟨h1, ht1, hb1⟩ := summable_and_tsum_factorSpec (s m 1) hq
    obtain ⟨h2, ht2, hb2⟩ := summable_and_tsum_factorSpec (s m 2) hq
    obtain ⟨h3, ht3, hb3⟩ := summable_and_tsum_factorSpec (s m 3) hq
    obtain ⟨h01, ht01, hb01⟩ := cauchy_prod_norm_bound h0 h1 hb0 hb1
    obtain ⟨h012, ht012, hb012⟩ := cauchy_prod_norm_bound h01 h2 hb01 hb2
    obtain ⟨h0123, ht0123, hb0123⟩ := cauchy_prod_norm_bound h012 h3 hb012 hb3
    let P : PowerSeries ℤ := (s m 0).toPowerSeries * (s m 1).toPowerSeries *
      (s m 2).toPowerSeries * (s m 3).toPowerSeries
    have hP_eq : ∀ n : ℕ,
        (((P.coeff n : ℤ) : 𝕜) * q ^ n) =
          ∑ ij ∈ Finset.antidiagonal n,
            (∑ kl ∈ Finset.antidiagonal ij.1,
              (∑ ab ∈ Finset.antidiagonal kl.1,
                (((s m 0).toPowerSeries.coeff ab.1 : ℤ) : 𝕜) * q ^ ab.1 *
                ((((s m 1).toPowerSeries.coeff ab.2 : ℤ) : 𝕜) * q ^ ab.2)) *
              ((((s m 2).toPowerSeries.coeff kl.2 : ℤ) : 𝕜) * q ^ kl.2)) *
            ((((s m 3).toPowerSeries.coeff ij.2 : ℤ) : 𝕜) * q ^ ij.2) := fun n ↦ by
      simp only [P, PowerSeries.coeff_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ Finset.sum_congr rfl fun kl hkl ↦
        Finset.sum_congr rfl fun ab hab ↦ ?_
      have h1' := Finset.mem_antidiagonal.mp hij
      have h2' := Finset.mem_antidiagonal.mp hkl
      have h3' := Finset.mem_antidiagonal.mp hab
      rw [show q ^ n = q ^ ab.1 * q ^ ab.2 * q ^ kl.2 * q ^ ij.2 by
        rw [← pow_add, ← pow_add, ← pow_add, h3', h2', h1']]
      ring
    have hP_norm : Summable fun n : ℕ ↦ ‖((P.coeff n : ℤ) : 𝕜) * q ^ n‖ :=
      h0123.congr fun n ↦ by rw [hP_eq n]
    have hP_tsum : (∑' n : ℕ, ((P.coeff n : ℤ) : 𝕜) * q ^ n) =
        (s m 0).toAnalytic 𝕜 q * (s m 1).toAnalytic 𝕜 q *
          (s m 2).toAnalytic 𝕜 q * (s m 3).toAnalytic 𝕜 q := by
      rw [tsum_congr hP_eq, ht0123, ht012, ht01, ht0, ht1, ht2, ht3]
    have hP_bd : (∑' n : ℕ, ‖((P.coeff n : ℤ) : 𝕜) * q ^ n‖) ≤ Mq ^ 4 := by
      rw [tsum_congr fun n ↦ by rw [hP_eq n]]
      exact hb0123.trans (le_of_eq (by ring))
    have hshift_eq : ∀ n : ℕ,
        (((term4 base s m).coeff n : ℤ) : 𝕜) * q ^ n =
          if base m ≤ n then q ^ (base m) * (((P.coeff (n - base m) : ℤ) : 𝕜) *
            q ^ (n - base m)) else 0 := fun n ↦ by
      rw [term4, PowerSeries.coeff_X_pow_mul']
      split_ifs with hbn
      · change (((P.coeff (n - base m) : ℤ) : 𝕜) * q ^ n) =
          q ^ (base m) * (((P.coeff (n - base m) : ℤ) : 𝕜) * q ^ (n - base m))
        rw [mul_comm (q ^ (base m)), mul_assoc, ← pow_add, Nat.sub_add_cancel hbn]
      · simp
    have hinj : Function.Injective (fun x : ℕ ↦ base m + x) := fun _ _ h ↦ Nat.add_left_cancel h
    have hsupp1 : ∀ n, n ∉ Set.range (fun x : ℕ ↦ base m + x) →
        ‖(((term4 base s m).coeff n : ℤ) : 𝕜) * q ^ n‖ = 0 := fun n hn ↦ by
      have hlt : ¬ base m ≤ n := fun hle ↦ hn ⟨n - base m, Nat.add_sub_of_le hle⟩
      rw [hshift_eq n, ite_eq_right fun h ↦ absurd h hlt, norm_zero]
    have hsupp2 : ∀ n, n ∉ Set.range (fun x : ℕ ↦ base m + x) →
        (((term4 base s m).coeff n : ℤ) : 𝕜) * q ^ n = 0 := fun n hn ↦ by
      have hlt : ¬ base m ≤ n := fun hle ↦ hn ⟨n - base m, Nat.add_sub_of_le hle⟩
      rw [hshift_eq n, ite_eq_right fun h ↦ absurd h hlt]
    have hcomp_norm : ∀ k : ℕ, ‖(((term4 base s m).coeff (base m + k) : ℤ) : 𝕜) *
        q ^ (base m + k)‖ = ‖q‖ ^ (base m) * ‖((P.coeff k : ℤ) : 𝕜) * q ^ k‖ := fun k ↦ by
      rw [hshift_eq (base m + k)]
      split_ifs with hle
      · rw [Nat.add_sub_cancel_left, norm_mul, norm_pow]
      · exact absurd (Nat.le_add_right (base m) k) hle
    have hcomp_val : ∀ k : ℕ, (((term4 base s m).coeff (base m + k) : ℤ) : 𝕜) *
        q ^ (base m + k) = q ^ (base m) * (((P.coeff k : ℤ) : 𝕜) * q ^ k) := fun k ↦ by
      rw [hshift_eq (base m + k)]
      split_ifs with hle
      · rw [Nat.add_sub_cancel_left]
      · exact absurd (Nat.le_add_right (base m) k) hle
    have hsupp1_sub : Function.support
        (fun n ↦ ‖(((term4 base s m).coeff n : ℤ) : 𝕜) * q ^ n‖) ⊆
        Set.range (fun x : ℕ ↦ base m + x) := fun n hn ↦ by
      by_contra hnr
      exact hn (hsupp1 n hnr)
    have hsupp2_sub : Function.support
        (fun n ↦ (((term4 base s m).coeff n : ℤ) : 𝕜) * q ^ n) ⊆
        Set.range (fun x : ℕ ↦ base m + x) := fun n hn ↦ by
      by_contra hnr
      exact hn (hsupp2 n hnr)
    have hval_tsum : (∑' n : ℕ, (((term4 base s m).coeff n : ℤ) : 𝕜) * q ^ n) =
        q ^ (base m) * ((s m 0).toAnalytic 𝕜 q * (s m 1).toAnalytic 𝕜 q *
          (s m 2).toAnalytic 𝕜 q * (s m 3).toAnalytic 𝕜 q) := by
      rw [← hinj.tsum_eq hsupp2_sub]
      change (∑' k : ℕ, (((term4 base s m).coeff (base m + k) : ℤ) : 𝕜) * q ^ (base m + k)) = _
      rw [tsum_congr hcomp_val, tsum_mul_left, hP_tsum]
    have hnorm_tsum : (∑' n : ℕ, ‖(((term4 base s m).coeff n : ℤ) : 𝕜) * q ^ n‖) =
        ‖q‖ ^ (base m) * ∑' k, ‖((P.coeff k : ℤ) : 𝕜) * q ^ k‖ := by
      rw [← hinj.tsum_eq hsupp1_sub]
      change (∑' k : ℕ, ‖(((term4 base s m).coeff (base m + k) : ℤ) : 𝕜) * q ^ (base m + k)‖) = _
      rw [tsum_congr hcomp_norm, tsum_mul_left]
    refine ⟨(hinj.summable_iff hsupp1).mp
        ((hP_norm.mul_left (‖q‖ ^ base m)).congr fun k ↦ (hcomp_norm k).symm),
      hval_tsum, ?_⟩
    rw [hnorm_tsum]
    calc ‖q‖ ^ (base m) * ∑' k, ‖((P.coeff k : ℤ) : 𝕜) * q ^ k‖
        ≤ ‖q‖ ^ (base m) * Mq ^ 4 :=
          mul_le_mul_of_nonneg_left hP_bd (pow_nonneg (norm_nonneg q) _)
      _ ≤ ‖q‖ ^ (m + 1) * Mq ^ 4 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (norm_nonneg q) hq.le (hbase m)) (pow_nonneg hMq0 4)
  let a : ℕ → ℕ → 𝕜 := fun m n ↦ (((term4 base s m).coeff n : ℤ) : 𝕜) * q ^ n
  have hgeom : Summable fun m : ℕ ↦ ‖q‖ ^ (m + 1) * Mq ^ 4 := by
    have h1 : (fun m : ℕ ↦ ‖q‖ ^ (m + 1) * Mq ^ 4) = fun m : ℕ ↦ (‖q‖ * Mq ^ 4) * ‖q‖ ^ m := by
      ext m; rw [pow_succ']; ring
    rw [h1]
    exact (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
  have hN_prod : Summable fun p : ℕ × ℕ ↦ ‖a p.1 p.2‖ :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun m ↦ (hterm_eval m).1, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
        norm_nonneg _) (fun m ↦ (hterm_eval m).2.2) hgeom⟩
  have hN_swap : Summable fun p : ℕ × ℕ ↦ ‖a p.2 p.1‖ :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hN_prod
  obtain ⟨hN_col, hN_outer⟩ := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hN_swap
  have ha_prod : Summable fun p : ℕ × ℕ ↦ a p.1 p.2 := hN_prod.of_norm
  have ha_row : ∀ m, Summable fun n ↦ a m n := fun m ↦ (hterm_eval m).1.of_norm
  have ha_col : ∀ n, Summable fun m ↦ a m n := fun n ↦ (hN_col n).of_norm
  have ha_outer : Summable fun n ↦ ∑' m, a m n :=
    Summable.of_norm_bounded hN_outer fun n ↦ norm_tsum_le_tsum_norm (hN_col n)
  have hcomm := Summable.tsum_comm' ha_prod ha_row ha_col
  have hcol_eq : ∀ n : ℕ, (∑' m : ℕ, a m n) = (f n : 𝕜) * q ^ n := fun n ↦ by
    have hsupp : ∀ m ∉ Finset.range n, a m n = 0 := fun m hm ↦ by
      simp [a, coeff_term4_eq_zero_of_le base hbase s m n
        (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))]
    rw [tsum_eq_sum hsupp]
    simp only [a, ← Finset.sum_mul, ← Int.cast_sum, sum_range_coeff_term4 f base s hf n]
  have ha_outer' : Summable fun n : ℕ ↦ (f n : 𝕜) * q ^ n := ha_outer.congr hcol_eq
  refine ⟨ha_outer'.comp_injective Nat.succ_injective, ?_⟩
  have hf0_eq : f 0 = 0 := by simpa [TupleFinset4_def] using hf 0
  have hL : (∑' n : ℕ, (f (n + 1) : 𝕜) * q ^ (n + 1)) = ∑' n : ℕ, ∑' m : ℕ, a m n := by
    rw [tsum_congr hcol_eq, ha_outer'.tsum_eq_zero_add, hf0_eq, Int.cast_zero, zero_mul, zero_add]
  have hR : (∑' m : ℕ, q ^ (base m) * ((s m 0).toAnalytic 𝕜 q * (s m 1).toAnalytic 𝕜 q *
      (s m 2).toAnalytic 𝕜 q * (s m 3).toAnalytic 𝕜 q)) = ∑' m : ℕ, ∑' n : ℕ, a m n :=
    tsum_congr fun m ↦ (hterm_eval m).2.1.symm
  rw [hL, hcomm, ← hR]

/-! ### Formal and Analytic Generating Series Identities (Equations (2.1)–(2.7)) -/

private theorem factorSpec_inf_true (a : ℕ) (ha : 1 ≤ a) :
    (FactorSpec.inf a ha true).toPowerSeries = ∏' k : ℕ, (1 - (X : PowerSeries ℤ) ^ (a + k)) := by
  simp [sub_eq_add_neg]

private theorem factorSpec_inf_false (a : ℕ) (ha : 1 ≤ a) :
    (FactorSpec.inf a ha false).toPowerSeries = ∏' k : ℕ, (1 + (X : PowerSeries ℤ) ^ (a + k)) := by
  simp

private theorem factorSpec_fin_true (a L : ℕ) (ha : 1 ≤ a) :
    (FactorSpec.fin a L ha true).toPowerSeries =
      ∏ k ∈ Finset.range L, (1 - (X : PowerSeries ℤ) ^ (a + k)) := by
  simp [sub_eq_add_neg]

private theorem factorSpec_fin_false (a L : ℕ) (ha : 1 ≤ a) :
    (FactorSpec.fin a L ha false).toPowerSeries =
      ∏ k ∈ Finset.range L, (1 + (X : PowerSeries ℤ) ^ (a + k)) := by
  simp

/-- Formal power series identity for `F'`. -/
theorem powerSeries_F' :
    PowerSeries.mk (fun n ↦ (F' n : ℤ)) =
      ∑' m : ℕ, X ^ (m + 1) * (∏' k : ℕ, (1 - X ^ (m + 2 + k))) *
        (∏ k ∈ Finset.range (m + 1), (1 - X ^ (m + 1 + k))) := by
  let s : ℕ → Fin 4 → FactorSpec := fun m i ↦ match i with
    | ⟨0, _⟩ => (FSpecs true true m).1
    | ⟨1, _⟩ => (FSpecs true true m).2
    | ⟨2, _⟩ => emptyFactorSpec
    | ⟨3, _⟩ => emptyFactorSpec
  have hf : ∀ n, F' n = ∑ t ∈ TupleFinset4 (fun m ↦ m + 1) s n,
      (s t.1 0).weight t.2.1 * (s t.1 1).weight t.2.2.1 *
        (s t.1 2).weight t.2.2.2.1 * (s t.1 3).weight t.2.2.2.2 := fun n ↦ by
    dsimp only [s]
    exact (F'_eq_sum_tuple n).trans (sum_tupleFinset2_eq_sum_tupleFinset4
      (fun m ↦ m + 1) (fun m ↦ (FSpecs true true m).1) (fun m ↦ (FSpecs true true m).2) n)
  rw [powerSeries_master F' (fun m ↦ m + 1) (fun _ ↦ le_rfl) s hf]
  refine tsum_congr fun m ↦ ?_
  simp only [term4, s, FSpecs_def, emptyFactorSpec_toPowerSeries,
    factorSpec_inf_true, factorSpec_fin_true]
  ring

/-- Coefficient-wise generating series identity for `F' n`. -/
theorem coeff_powerSeries_F' (n : ℕ) :
    (F' n : ℤ) = PowerSeries.coeff n
      (∑' m : ℕ, X ^ (m + 1) * (∏' k : ℕ, (1 - X ^ (m + 2 + k))) *
        (∏ k ∈ Finset.range (m + 1), (1 - X ^ (m + 1 + k)))) := by
  rw [← powerSeries_F', PowerSeries.coeff_mk]

/-- Analytic generating series identity for `F' n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem tsum_F' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (F' (n + 1) : 𝕜) * q ^ (n + 1)) ∧
    (∑' n : ℕ, (F' (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (q ^ (m + 2)) q *
        qPochhammer (q ^ (m + 1)) q (m + 1) := by
  let s : ℕ → Fin 4 → FactorSpec := fun m i ↦ match i with
    | ⟨0, _⟩ => (FSpecs true true m).1
    | ⟨1, _⟩ => (FSpecs true true m).2
    | ⟨2, _⟩ => emptyFactorSpec
    | ⟨3, _⟩ => emptyFactorSpec
  have hf : ∀ n, F' n = ∑ t ∈ TupleFinset4 (fun m ↦ m + 1) s n,
      (s t.1 0).weight t.2.1 * (s t.1 1).weight t.2.2.1 *
        (s t.1 2).weight t.2.2.2.1 * (s t.1 3).weight t.2.2.2.2 := fun n ↦ by
    dsimp only [s]
    exact (F'_eq_sum_tuple n).trans (sum_tupleFinset2_eq_sum_tupleFinset4
      (fun m ↦ m + 1) (fun m ↦ (FSpecs true true m).1) (fun m ↦ (FSpecs true true m).2) n)
  obtain ⟨hsum, htsum⟩ := tsum_master F' (fun m ↦ m + 1) (fun _ ↦ le_rfl) s hf hq
  refine ⟨hsum, htsum.trans (tsum_congr fun m ↦ ?_)⟩
  dsimp only [s]
  rw [FSpecs_def, emptyFactorSpec_toAnalytic]
  simp only [FactorSpec.toAnalytic_inf, FactorSpec.toAnalytic_fin, ↓reduceIte, one_mul, mul_one]
  ring

/-- Formal power series identity for `G'`. -/
theorem powerSeries_G' :
    PowerSeries.mk (fun n ↦ (G' n : ℤ)) =
      ∑' m : ℕ, X ^ (m + 1) * (∏' k : ℕ, (1 - X ^ (m + 2 + k))) *
        (∏ k ∈ Finset.range (m + 1), (1 + X ^ (m + 1 + k))) := by
  let s : ℕ → Fin 4 → FactorSpec := fun m i ↦ match i with
    | ⟨0, _⟩ => (FSpecs true false m).1
    | ⟨1, _⟩ => (FSpecs true false m).2
    | ⟨2, _⟩ => emptyFactorSpec
    | ⟨3, _⟩ => emptyFactorSpec
  have hf : ∀ n, G' n = ∑ t ∈ TupleFinset4 (fun m ↦ m + 1) s n,
      (s t.1 0).weight t.2.1 * (s t.1 1).weight t.2.2.1 *
        (s t.1 2).weight t.2.2.2.1 * (s t.1 3).weight t.2.2.2.2 := fun n ↦ by
    dsimp only [s]
    exact (G'_eq_sum_tuple n).trans (sum_tupleFinset2_eq_sum_tupleFinset4
      (fun m ↦ m + 1) (fun m ↦ (FSpecs true false m).1) (fun m ↦ (FSpecs true false m).2) n)
  rw [powerSeries_master G' (fun m ↦ m + 1) (fun _ ↦ le_rfl) s hf]
  refine tsum_congr fun m ↦ ?_
  simp only [term4, s, FSpecs_def, emptyFactorSpec_toPowerSeries,
    factorSpec_inf_true, factorSpec_fin_false]
  ring

/-- Coefficient-wise generating series identity for `G' n`. -/
theorem coeff_powerSeries_G' (n : ℕ) :
    (G' n : ℤ) = PowerSeries.coeff n
      (∑' m : ℕ, X ^ (m + 1) * (∏' k : ℕ, (1 - X ^ (m + 2 + k))) *
        (∏ k ∈ Finset.range (m + 1), (1 + X ^ (m + 1 + k)))) := by
  rw [← powerSeries_G', PowerSeries.coeff_mk]

/-- Analytic generating series identity for `G' n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem tsum_G' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (G' (n + 1) : 𝕜) * q ^ (n + 1)) ∧
    (∑' n : ℕ, (G' (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (q ^ (m + 2)) q *
        qPochhammer (-q ^ (m + 1)) q (m + 1) := by
  let s : ℕ → Fin 4 → FactorSpec := fun m i ↦ match i with
    | ⟨0, _⟩ => (FSpecs true false m).1
    | ⟨1, _⟩ => (FSpecs true false m).2
    | ⟨2, _⟩ => emptyFactorSpec
    | ⟨3, _⟩ => emptyFactorSpec
  have hf : ∀ n, G' n = ∑ t ∈ TupleFinset4 (fun m ↦ m + 1) s n,
      (s t.1 0).weight t.2.1 * (s t.1 1).weight t.2.2.1 *
        (s t.1 2).weight t.2.2.2.1 * (s t.1 3).weight t.2.2.2.2 := fun n ↦ by
    dsimp only [s]
    exact (G'_eq_sum_tuple n).trans (sum_tupleFinset2_eq_sum_tupleFinset4
      (fun m ↦ m + 1) (fun m ↦ (FSpecs true false m).1) (fun m ↦ (FSpecs true false m).2) n)
  obtain ⟨hsum, htsum⟩ := tsum_master G' (fun m ↦ m + 1) (fun _ ↦ le_rfl) s hf hq
  refine ⟨hsum, htsum.trans (tsum_congr fun m ↦ ?_)⟩
  dsimp only [s]
  rw [FSpecs_def, emptyFactorSpec_toAnalytic]
  simp only [FactorSpec.toAnalytic_inf, FactorSpec.toAnalytic_fin,
    Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, mul_one]
  ring

/-- Formal power series identity for `A'`. -/
theorem powerSeries_A' :
    PowerSeries.mk (fun n ↦ (A' n : ℤ)) =
      ∑' m : ℕ, X ^ (m + 1) * (∏' k : ℕ, (1 - X ^ (m + 2 + k))) ^ 3 *
        (∏ k ∈ Finset.range (m + 1), (1 - X ^ (m + 1 + k))) := by
  rw [powerSeries_master A' (fun m ↦ m + 1) (fun _ ↦ le_rfl)
    (specsA true true) A'_eq_sum_tuple]
  refine tsum_congr fun m ↦ ?_
  simp only [term4, specsA_def, factorSpec_inf_true, factorSpec_fin_true]
  ring

/-- Coefficient-wise generating series identity for `A' n`. -/
theorem coeff_powerSeries_A' (n : ℕ) :
    (A' n : ℤ) = PowerSeries.coeff n
      (∑' m : ℕ, X ^ (m + 1) * (∏' k : ℕ, (1 - X ^ (m + 2 + k))) ^ 3 *
        (∏ k ∈ Finset.range (m + 1), (1 - X ^ (m + 1 + k)))) := by
  rw [← powerSeries_A', PowerSeries.coeff_mk]

/-- Analytic generating series identity for `A' n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem tsum_A' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (A' (n + 1) : 𝕜) * q ^ (n + 1)) ∧
    (∑' n : ℕ, (A' (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (q ^ (m + 2)) q ^ 3 *
        qPochhammer (q ^ (m + 1)) q (m + 1) := by
  obtain ⟨hsum, htsum⟩ := tsum_master A' (fun m ↦ m + 1) (fun _ ↦ le_rfl)
    (specsA true true) A'_eq_sum_tuple hq
  refine ⟨hsum, htsum.trans (tsum_congr fun m ↦ ?_)⟩
  simp only [specsA_def, FactorSpec.toAnalytic_inf, FactorSpec.toAnalytic_fin, ↓reduceIte, one_mul]
  ring

/-- Formal power series identity for `A''`. -/
theorem powerSeries_A'' :
    PowerSeries.mk (fun n ↦ (A'' n : ℤ)) =
      ∑' m : ℕ, X ^ (m + 1) * (∏' k : ℕ, (1 + X ^ (m + 2 + k))) ^ 2 *
        (∏' k : ℕ, (1 - X ^ (m + 2 + k))) *
        (∏ k ∈ Finset.range (m + 1), (1 - X ^ (m + 1 + k))) := by
  rw [powerSeries_master A'' (fun m ↦ m + 1) (fun _ ↦ le_rfl)
    (specsA false true) A''_eq_sum_tuple]
  refine tsum_congr fun m ↦ ?_
  simp only [term4, specsA_def, factorSpec_inf_false, factorSpec_inf_true, factorSpec_fin_true]
  ring

/-- Coefficient-wise generating series identity for `A'' n`. -/
theorem coeff_powerSeries_A'' (n : ℕ) :
    (A'' n : ℤ) = PowerSeries.coeff n
      (∑' m : ℕ, X ^ (m + 1) * (∏' k : ℕ, (1 + X ^ (m + 2 + k))) ^ 2 *
        (∏' k : ℕ, (1 - X ^ (m + 2 + k))) *
        (∏ k ∈ Finset.range (m + 1), (1 - X ^ (m + 1 + k)))) := by
  rw [← powerSeries_A'', PowerSeries.coeff_mk]

/-- Analytic generating series identity for `A'' n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem tsum_A'' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (A'' (n + 1) : 𝕜) * q ^ (n + 1)) ∧
    (∑' n : ℕ, (A'' (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (-q ^ (m + 2)) q ^ 2 *
        qPochhammerInf (q ^ (m + 2)) q * qPochhammer (q ^ (m + 1)) q (m + 1) := by
  obtain ⟨hsum, htsum⟩ := tsum_master A'' (fun m ↦ m + 1) (fun _ ↦ le_rfl)
    (specsA false true) A''_eq_sum_tuple hq
  refine ⟨hsum, htsum.trans (tsum_congr fun m ↦ ?_)⟩
  simp only [specsA_def, FactorSpec.toAnalytic_inf, FactorSpec.toAnalytic_fin,
    Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
  ring

/-- Formal power series identity for `B'`. -/
theorem powerSeries_B' :
    PowerSeries.mk (fun n ↦ (B' n : ℤ)) =
      ∑' m : ℕ, X ^ (m + 1) * (∏' k : ℕ, (1 + X ^ (m + 2 + k))) ^ 2 *
        (∏' k : ℕ, (1 - X ^ (m + 2 + k))) *
        (∏ k ∈ Finset.range (m + 1), (1 - X ^ (m + 2 + k))) := by
  rw [powerSeries_master B' (fun m ↦ m + 1) (fun _ ↦ le_rfl)
    specsB B'_eq_sum_tuple]
  refine tsum_congr fun m ↦ ?_
  simp only [term4, specsB_def, factorSpec_inf_false, factorSpec_inf_true, factorSpec_fin_true]
  ring

/-- Coefficient-wise generating series identity for `B' n`. -/
theorem coeff_powerSeries_B' (n : ℕ) :
    (B' n : ℤ) = PowerSeries.coeff n
      (∑' m : ℕ, X ^ (m + 1) * (∏' k : ℕ, (1 + X ^ (m + 2 + k))) ^ 2 *
        (∏' k : ℕ, (1 - X ^ (m + 2 + k))) *
        (∏ k ∈ Finset.range (m + 1), (1 - X ^ (m + 2 + k)))) := by
  rw [← powerSeries_B', PowerSeries.coeff_mk]

/-- Analytic generating series identity for `B' n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem tsum_B' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (B' (n + 1) : 𝕜) * q ^ (n + 1)) ∧
    (∑' n : ℕ, (B' (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (-q ^ (m + 2)) q ^ 2 *
        qPochhammerInf (q ^ (m + 2)) q * qPochhammer (q ^ (m + 2)) q (m + 1) := by
  obtain ⟨hsum, htsum⟩ := tsum_master B' (fun m ↦ m + 1) (fun _ ↦ le_rfl)
    specsB B'_eq_sum_tuple hq
  refine ⟨hsum, htsum.trans (tsum_congr fun m ↦ ?_)⟩
  simp only [specsB_def, FactorSpec.toAnalytic_inf, FactorSpec.toAnalytic_fin,
    Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
  ring

/-- Formal power series identity for `C'`. -/
theorem powerSeries_C' :
    PowerSeries.mk (fun n ↦ (C' n : ℤ)) =
      ∑' m : ℕ, X ^ (m + 1) * (∏' k : ℕ, (1 - X ^ (m + 2 + k))) ^ 2 *
        (∏' k : ℕ, (1 - X ^ (m + 1 + k))) *
        (∏ k ∈ Finset.range (m + 1), (1 - X ^ (m + 1 + k))) := by
  rw [powerSeries_master C' (fun m ↦ m + 1) (fun _ ↦ le_rfl)
    specsC C'_eq_sum_tuple]
  refine tsum_congr fun m ↦ ?_
  simp only [term4, specsC_def, factorSpec_inf_true, factorSpec_fin_true]
  ring

/-- Coefficient-wise generating series identity for `C' n`. -/
theorem coeff_powerSeries_C' (n : ℕ) :
    (C' n : ℤ) = PowerSeries.coeff n
      (∑' m : ℕ, X ^ (m + 1) * (∏' k : ℕ, (1 - X ^ (m + 2 + k))) ^ 2 *
        (∏' k : ℕ, (1 - X ^ (m + 1 + k))) *
        (∏ k ∈ Finset.range (m + 1), (1 - X ^ (m + 1 + k)))) := by
  rw [← powerSeries_C', PowerSeries.coeff_mk]

/-- Analytic generating series identity for `C' n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem tsum_C' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (C' (n + 1) : 𝕜) * q ^ (n + 1)) ∧
    (∑' n : ℕ, (C' (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (q ^ (m + 2)) q ^ 2 *
        qPochhammerInf (q ^ (m + 1)) q * qPochhammer (q ^ (m + 1)) q (m + 1) := by
  obtain ⟨hsum, htsum⟩ := tsum_master C' (fun m ↦ m + 1) (fun _ ↦ le_rfl)
    specsC C'_eq_sum_tuple hq
  refine ⟨hsum, htsum.trans (tsum_congr fun m ↦ ?_)⟩
  simp only [specsC_def, FactorSpec.toAnalytic_inf, FactorSpec.toAnalytic_fin, ↓reduceIte, one_mul]
  ring

/-- Formal power series identity for `D'`. -/
theorem powerSeries_D' :
    PowerSeries.mk (fun n ↦ (D' n : ℤ)) =
      ∑' m : ℕ, X ^ (2 * (m + 1)) * (∏' k : ℕ, (1 - X ^ (m + 2 + k))) ^ 3 *
        (∏ k ∈ Finset.range (m + 1), (1 - X ^ (m + 1 + k))) := by
  rw [powerSeries_master D' (fun m ↦ 2 * (m + 1)) (fun m ↦ by omega)
    (specsA true true) D'_eq_sum_tuple]
  refine tsum_congr fun m ↦ ?_
  simp only [term4, specsA_def, factorSpec_inf_true, factorSpec_fin_true]
  ring

/-- Coefficient-wise generating series identity for `D' n`. -/
theorem coeff_powerSeries_D' (n : ℕ) :
    (D' n : ℤ) = PowerSeries.coeff n
      (∑' m : ℕ, X ^ (2 * (m + 1)) * (∏' k : ℕ, (1 - X ^ (m + 2 + k))) ^ 3 *
        (∏ k ∈ Finset.range (m + 1), (1 - X ^ (m + 1 + k)))) := by
  rw [← powerSeries_D', PowerSeries.coeff_mk]

/-- Analytic generating series identity for `D' n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem tsum_D' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (D' (n + 1) : 𝕜) * q ^ (n + 1)) ∧
    (∑' n : ℕ, (D' (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' m : ℕ, q ^ (2 * (m + 1)) * qPochhammerInf (q ^ (m + 2)) q ^ 3 *
        qPochhammer (q ^ (m + 1)) q (m + 1) := by
  obtain ⟨hsum, htsum⟩ := tsum_master D' (fun m ↦ 2 * (m + 1)) (fun m ↦ by omega)
    (specsA true true) D'_eq_sum_tuple hq
  refine ⟨hsum, htsum.trans (tsum_congr fun m ↦ ?_)⟩
  simp only [specsA_def, FactorSpec.toAnalytic_inf, FactorSpec.toAnalytic_fin, ↓reduceIte, one_mul]
  ring

end Papers.arxiv_2412_11508


