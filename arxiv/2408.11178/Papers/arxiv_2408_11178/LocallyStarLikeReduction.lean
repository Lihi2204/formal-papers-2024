module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Bian, Jeroen S. W. Lamb, Tiago
   Pereira, "Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks",
   arXiv:2408.11178, https://arxiv.org/abs/2408.11178, DOI:
   https://doi.org/10.1007/s00220-025-05335-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11178.LocallyStarLikeDecomposition

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Low-Mode Bad-Set Control and Mean-Field Reduction on Locally Star-Like Networks

Proves the simultaneous low-Fourier-mode bad-set visit frequency bound (`lemma:zeta_i4`) across all
hubs of a $(\Delta, \delta, \nu)$-locally star-like network, the abstract locally star-like
reduction theorem (`thm:loc_star`), its sharp single-mode specialization for `exampleCoupling`, and
the corresponding finite-time window probability bound across all hubs.

## Main declarations

* **Low-mode & finite-window bounds**: `lslZetaL_badFreq_le` (`lemma:zeta_i4`),
  `locallyStarLike_singleMode_window_measureReal_le`.
* **Reduction theorems**: `locallyStarLike_reduction_theorem` (`thm:loc_star`),
  `locallyStarLike_reduction_theorem_sSup`,
  `locallyStarLike_singleMode_reduction_theorem`.

## Source correspondence

Formalizes Section 2.2 (`lemma:zeta_i4`, `thm:loc_star`) and the locally star-like reduction
estimates in Appendix A (`sec:proof_theorem_C`) of
`reduction_CMP_f2.tex`.
-/

public section

open scoped Real NNReal Topology

namespace Papers.arxiv_2408_11178

open MeasureTheory Filter Complex SimpleGraph

/-! ## Section 1: Low-Frequency Shell Estimates and `lemma:zeta_i4` -/

section LowModeControl

variable {V Ω : Type*} [Fintype V] [DecidableEq V]

private lemma lowDegFilter_card_eq (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) (i : V) :
    (Finset.univ.filter fun j : ↥(lowDegSet G δ) ↦ j.1 ∈ G.neighborFinset i).card =
      (G.neighborFinset i ∩ lowDegSet G δ).card :=
  Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2,
    j.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, (Finset.mem_inter.mp hj).2⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hj).1⟩, rfl⟩)

private lemma lowDegFilter_sum_eq (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) (i : V)
    (φ : UnitAddCircle → ℝ) (u : V → UnitAddCircle) :
    ∑ j ∈ Finset.univ.filter (fun j : ↥(lowDegSet G δ) ↦ j.1 ∈ G.neighborFinset i), φ (u j.1) =
      ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, φ (u j) :=
  Finset.sum_bij (fun j _ ↦ j.1) (fun j hj ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2,
    j.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, (Finset.mem_inter.mp hj).2⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hj).1⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma mem_badSet_lowDegFilter_iff (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ)
    (m : Measure UnitAddCircle) (εb : ℝ) (φ : UnitAddCircle → ℝ) (i : V) (u : V → UnitAddCircle) :
    (fun j : ↥(lowDegSet G δ) ↦ u j.1) ∈
        badSet (Finset.univ.filter fun j : ↥(lowDegSet G δ) ↦ j.1 ∈ G.neighborFinset i) m εb φ ↔
      u ∈ badSet (G.neighborFinset i ∩ lowDegSet G δ) m εb φ := by
  simp only [mem_badSet, lowDegFilter_card_eq, lowDegFilter_sum_eq]

private lemma limsup_visitFreq_lowDeg_badSet_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ δ : ℕ} {ν : ℝ} (hG : IsLocallyStarLike G Δ δ ν) (hΔ : 1 ≤ Δ) (hν : 0 < ν)
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m] (φ : C(UnitAddCircle, ℝ))
    (hφ : ‖φ‖ = 1) {εb : ℝ} (hεb : 0 < εb) {xs : ℕ → V → UnitAddCircle}
    (hxs_typ : ∀ f : C(↥(lowDegSet G δ) → UnitAddCircle, ℝ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (fun j ↦ xs t j.1)) atTop
        (𝓝 (∫ y, f y ∂(Measure.pi fun _ : ↥(lowDegSet G δ) ↦ m))))
    {i : V} (hi : i ∈ hubSet G Δ) :
    limsup (fun T ↦ visitFreq
        (badSet (Finset.univ.filter fun j : ↥(lowDegSet G δ) ↦ j.1 ∈ G.neighborFinset i) m εb φ)
        (fun t j ↦ xs t j.1) T) atTop ≤
      2 * Real.exp (-ν * (Δ : ℝ) * (2⁻¹ * εb ^ 2)) := by
  let Slow : Finset ↥(lowDegSet G δ) :=
    Finset.univ.filter fun j : ↥(lowDegSet G δ) ↦ j.1 ∈ G.neighborFinset i
  have hSlow_ne : Slow.Nonempty :=
    Finset.card_pos.mp ((lowDegFilter_card_eq G δ i).symm ▸
      (inter_lowDegSet_nonempty hG hΔ hν hi).card_pos)
  have hlim := limsup_visitFreq_badSet_le hSlow_ne φ (by rw [hφ]; norm_num) hεb hxs_typ
  have hcard : ν * (Δ : ℝ) ≤ (Slow.card : ℝ) := by
    rw [lowDegFilter_card_eq]; exact card_inter_lowDegSet_ge hG hΔ hν.le hi
  have hexp : -(Slow.card : ℝ) * 2⁻¹ * ‖φ‖⁻¹ ^ 2 * εb ^ 2 ≤ -ν * (Δ : ℝ) * (2⁻¹ * εb ^ 2) := by
    rw [hφ, inv_one, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2⁻¹ * εb ^ 2 by positivity)
    linarith
  exact hlim.trans <| mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) zero_le_two

private lemma norm_fourier_apply (n : ℤ) (x : UnitAddCircle) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

omit [Fintype V] [DecidableEq V] in
private lemma norm_modeDiff_le_two {S : Finset V} (hS : S.Nonempty)
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m] (u : V → UnitAddCircle) (n : ℤ) :
    ‖((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier n (u j) - ∫ y : UnitAddCircle, fourier n y ∂m)‖ ≤ 2 := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h1 : ‖(S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier n (u j)‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (S.card : ℝ)⁻¹ * ‖∑ j ∈ S, fourier n (u j)‖
        ≤ (S.card : ℝ)⁻¹ * ∑ j ∈ S, ‖fourier n (u j)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (S.card : ℝ)⁻¹ * (S.card : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ hSpos.ne'
  have h2 : ‖∫ y : UnitAddCircle, fourier n y ∂m‖ ≤ 1 :=
    (norm_integral_le_integral_norm _).trans_eq (by simp)
  exact (norm_sub_le _ _).trans (by linarith)


private lemma visitFreq_preimage {α : Type*} (B : Set α) (u : ℕ → α) (T : ℕ) :
    visitFreq {t : ℕ | u t ∈ B} id T = visitFreq B u T := by
  rw [visitFreq_def, visitFreq_def]; congr 1

private lemma real_abs_int_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma sum_Icc_inv_cube_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, ((k : ℝ) ^ 3)⁻¹ ≤ 47 / 216 := by
  by_cases hN : 3 ≤ N
  · suffices h : ∑ k ∈ Finset.Icc 2 N, ((k : ℝ) ^ 3)⁻¹ ≤ 47 / 216 - (2 * (N : ℝ) ^ 2)⁻¹ from
      h.trans (sub_le_self _ (by positivity))
    induction N, hN using Nat.le_induction with
    | base =>
      have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]; norm_num
    | succ m _ ih =>
      have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤
          (2 * (m : ℝ) ^ 2)⁻¹ - (2 * ((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        push_cast
        rw [inv_sub_inv (by positivity) (by positivity), inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  · interval_cases N <;> norm_num

private def intShell (k : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(k : ℤ)) k) ×ˢ (Finset.Icc (-(k : ℤ)) k)).filter
    fun p ↦ max p.1.natAbs p.2.natAbs = k ∧ p.2 ≠ 0

private lemma card_intShell_le {k : ℕ} (hk : 2 ≤ k) : (intShell k).card ≤ 8 * k := by
  let A : Finset (ℤ × ℤ) := ({(k : ℤ), -(k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) k
  let B : Finset (ℤ × ℤ) := Finset.Icc (-((k - 1 : ℕ) : ℤ)) (k - 1 : ℕ) ×ˢ
    ({(k : ℤ), -(k : ℤ)} : Finset ℤ)
  have hsub : intShell k ⊆ A ∪ B := by
    intro p hp
    simp only [intShell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rw [Finset.mem_union]
    by_cases h1 : p.1.natAbs = k
    · left
      simp only [A, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
      exact ⟨by rcases Int.natAbs_eq p.1 with h | h <;> [left; right] <;> omega, hp.1.2⟩
    · right
      have h2 : p.2.natAbs = k := by omega
      simp only [B, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩,
        by rcases Int.natAbs_eq p.2 with h | h <;> [left; right] <;> omega⟩
  have hA : A.card ≤ 2 * (2 * k + 1) := by
    rw [Finset.card_product, Int.card_Icc,
      show ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 by omega]
    exact Nat.mul_le_mul_right _ Finset.card_le_two
  have hB : B.card ≤ (2 * k - 1) * 2 := by
    rw [Finset.card_product, Int.card_Icc,
      show (((k - 1 : ℕ) : ℤ) + 1 - -((k - 1 : ℕ) : ℤ)).toNat = 2 * k - 1 by omega]
    exact Nat.mul_le_mul_left _ Finset.card_le_two
  calc (intShell k).card ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ 2 * (2 * k + 1) + (2 * k - 1) * 2 := Nat.add_le_add hA hB
    _ = 8 * k := by omega

private lemma sum_inv_max_pow_four_le (s : Finset {p : ℤ × ℤ // p.2 ≠ 0}) :
    ∑ p ∈ s, ((max p.1.1.natAbs p.1.2.natAbs : ℕ) ^ 4 : ℝ)⁻¹ ≤ 8 * (263 / 216 : ℝ) - 2 := by
  let N : ℕ := max 1 (s.sup fun p ↦ max p.1.1.natAbs p.1.2.natAbs)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) intShell := fun k₁ _ k₂ _ hne ↦ by
    change Disjoint (intShell k₁) (intShell k₂)
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.1.symm.trans (Finset.mem_filter.mp hp₂).2.1)
  have hsub : s.image Subtype.val ⊆ (Finset.Icc 1 N).biUnion intShell := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨⟨q, hq⟩, hqs, rfl⟩
    let k : ℕ := max q.1.natAbs q.2.natAbs
    have hk1 : 1 ≤ k := by have : 1 ≤ q.2.natAbs := Int.natAbs_pos.mpr hq; omega
    have hkN : k ≤ N := le_trans (Finset.le_sup (f := fun r : {r : ℤ × ℤ // r.2 ≠ 0} ↦
      max r.1.1.natAbs r.1.2.natAbs) hqs) (le_max_right _ _)
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkN⟩, ?_⟩
    simp only [intShell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl, hq⟩
  have hshell_sum : ∀ k ∈ Finset.Icc 1 N,
      ∑ p ∈ intShell k, ((max p.1.natAbs p.2.natAbs : ℕ) ^ 4 : ℝ)⁻¹ =
        ((intShell k).card : ℝ) * ((k : ℝ) ^ 4)⁻¹ := fun k _ ↦ by
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2.1]),
      Finset.sum_const, nsmul_eq_mul]
  have hIcc_split : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hcard1 : (intShell 1).card = 6 := by decide
  have hstep_sum : ∑ k ∈ Finset.Icc 2 N, ((intShell k).card : ℝ) * ((k : ℝ) ^ 4)⁻¹ ≤
      ∑ k ∈ Finset.Icc 2 N, 8 * ((k : ℝ) ^ 3)⁻¹ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hcard : ((intShell k).card : ℝ) ≤ 8 * (k : ℝ) := by exact_mod_cast card_intShell_le hk2
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ((intShell k).card : ℝ) * ((k : ℝ) ^ 4)⁻¹
        ≤ (8 * (k : ℝ)) * ((k : ℝ) ^ 4)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 8 * ((k : ℝ) ^ 3)⁻¹ := by field_simp
  calc ∑ p ∈ s, ((max p.1.1.natAbs p.1.2.natAbs : ℕ) ^ 4 : ℝ)⁻¹
      = ∑ p ∈ s.image Subtype.val, ((max p.1.natAbs p.2.natAbs : ℕ) ^ 4 : ℝ)⁻¹ := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    _ ≤ ∑ p ∈ (Finset.Icc 1 N).biUnion intShell,
          ((max p.1.natAbs p.2.natAbs : ℕ) ^ 4 : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.Icc 1 N, ((intShell k).card : ℝ) * ((k : ℝ) ^ 4)⁻¹ := by
        rw [Finset.sum_biUnion hdisj]; exact Finset.sum_congr rfl hshell_sum
    _ = 6 + ∑ k ∈ Finset.Icc 2 N, ((intShell k).card : ℝ) * ((k : ℝ) ^ 4)⁻¹ := by
        rw [hIcc_split, Finset.sum_insert (by simp), hcard1]; norm_num
    _ ≤ 6 + ∑ k ∈ Finset.Icc 2 N, 8 * ((k : ℝ) ^ 3)⁻¹ := by linarith
    _ = 6 + 8 * ∑ k ∈ Finset.Icc 2 N, ((k : ℝ) ^ 3)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ 6 + 8 * (47 / 216 : ℝ) := by linarith [sum_Icc_inv_cube_le N]
    _ = 8 * (263 / 216 : ℝ) - 2 := by norm_num

private lemma norm_lslZetaL_le_of_not_badSets (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (m : Measure UnitAddCircle) [IsProbabilityMeasure m]
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) {α K ε : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) (ω : Ω) (x xs : ℕ → V → UnitAddCircle)
    (D : ℕ) {i : V} (hS : (G.neighborFinset i ∩ lowDegSet G δ).Nonempty) (t : ℕ)
    (hC4 : IsTorusC4 fun q ↦ h (θ^[t] ω) q.1 q.2)
    (hK_bd : torusC4Norm (fun q ↦ h (θ^[t] ω) q.1 q.2) ≤ K)
    (hgood : ∀ n ∈ Finset.Icc 1 D,
      xs t ∉ badSet (G.neighborFinset i ∩ lowDegSet G δ) m (30 * ε / (α * K)) (fourierCos n) ∧
      xs t ∉ badSet (G.neighborFinset i ∩ lowDegSet G δ) m (30 * ε / (α * K)) (fourierSin n)) :
    ‖lslZetaL G δ m h θ α ω x xs D i t‖ ≤ ε / 4 := by
  let S : Finset V := G.neighborFinset i ∩ lowDegSet G δ
  let f : UnitAddCircle × UnitAddCircle → ℝ := fun q ↦ h (θ^[t] ω) q.1 q.2
  let εb : ℝ := 30 * ε / (α * K)
  have hεb : 0 < εb := by positivity
  have hsum_norm : Summable fun p : {p : ℤ × ℤ // 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ D} ↦
      ‖torusFourierCoeff f p.1.1 p.1.2 * fourier p.1.1 (x t i) *
        ((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier p.1.2 (xs t j) -
          ∫ y : UnitAddCircle, fourier p.1.2 y ∂m)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ by
      rw [norm_mul, norm_mul, norm_fourier_apply, mul_one]
      exact mul_le_mul_of_nonneg_left (norm_modeDiff_le_two hS (xs t) p.1.2) (norm_nonneg _))
      ((hC4.summable_norm_torusFourierCoeff.subtype _).mul_right 2)
  have hcoeff_sum : ∑' p : {p : ℤ × ℤ // 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ D},
      ‖torusFourierCoeff f p.1.1 p.1.2‖ ≤
      (K / (2 * Real.pi) ^ 4) * (8 * (263 / 216 : ℝ) - 2) := by
    let emb : {p : ℤ × ℤ // 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ D} ↪ {p : ℤ × ℤ // p.2 ≠ 0} :=
      ⟨fun p ↦ ⟨p.1, Int.natAbs_pos.mp (by have := p.2.1; omega)⟩, fun _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : {p : ℤ × ℤ // p.2 ≠ 0} → ℤ × ℤ) h)⟩
    have hpt : ∀ p : {p : ℤ × ℤ // 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ D},
        ‖torusFourierCoeff f p.1.1 p.1.2‖ ≤
          (K / (2 * Real.pi) ^ 4) * ((max p.1.1.natAbs p.1.2.natAbs : ℕ) ^ 4 : ℝ)⁻¹ := fun p ↦ by
      have hsup := hC4.decay_sup p.1.1 p.1.2
      rw [show max |(p.1.1 : ℝ)| |(p.1.2 : ℝ)| = ((max p.1.1.natAbs p.1.2.natAbs : ℕ) : ℝ) by
        rw [Nat.cast_max, real_abs_int_eq_natAbs, real_abs_int_eq_natAbs]] at hsup
      have hmax_pos : (0 : ℝ) < ((max p.1.1.natAbs p.1.2.natAbs : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans p.2.1 (le_max_right _ _)))
      have hle : ‖torusFourierCoeff f p.1.1 p.1.2‖ ≤
          torusC4Norm f / ((2 * Real.pi) ^ 4 * ((max p.1.1.natAbs p.1.2.natAbs : ℕ) : ℝ) ^ 4) := by
        rw [le_div_iff₀ (by positivity)]; simpa [mul_comm, mul_left_comm, mul_assoc] using hsup
      exact hle.trans <| (div_le_div_of_nonneg_right hK_bd (by positivity)).trans_eq <| by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    calc ∑ p ∈ s, ‖torusFourierCoeff f p.1.1 p.1.2‖
        ≤ ∑ p ∈ s, (K / (2 * Real.pi) ^ 4) * ((max p.1.1.natAbs p.1.2.natAbs : ℕ) ^ 4 : ℝ)⁻¹ :=
          Finset.sum_le_sum fun p _ ↦ hpt p
      _ = (K / (2 * Real.pi) ^ 4) *
            ∑ q ∈ s.map emb, ((max q.1.1.natAbs q.1.2.natAbs : ℕ) ^ 4 : ℝ)⁻¹ := by
          rw [← Finset.mul_sum, Finset.sum_map]; rfl
      _ ≤ (K / (2 * Real.pi) ^ 4) * (8 * (263 / 216 : ℝ) - 2) :=
          mul_le_mul_of_nonneg_left (sum_inv_max_pow_four_le (s.map emb)) (by positivity)
  have htsum : ‖∑' p : {p : ℤ × ℤ // 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ D},
      torusFourierCoeff f p.1.1 p.1.2 * fourier p.1.1 (x t i) *
        ((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier p.1.2 (xs t j) -
          ∫ y : UnitAddCircle, fourier p.1.2 y ∂m)‖ ≤
      (Real.sqrt 2 * εb) * ((K / (2 * Real.pi) ^ 4) * (8 * (263 / 216 : ℝ) - 2)) :=
    (norm_tsum_le_tsum_norm hsum_norm).trans <|
      (hsum_norm.tsum_le_tsum (fun p ↦ by
        rw [norm_mul, norm_mul, norm_fourier_apply, mul_one, mul_comm]
        have hpair := hgood p.1.2.natAbs (Finset.mem_Icc.mpr p.2)
        exact mul_le_mul_of_nonneg_right
          (norm_fourierModeDiff_le_of_not_badSets hεb.le hpair.1 hpair.2) (norm_nonneg _))
        ((hC4.summable_norm_torusFourierCoeff.subtype _).mul_left (Real.sqrt 2 * εb))).trans <| by
          rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hcoeff_sum (by positivity)
  have hconst : 30 * Real.sqrt 2 * (8 * (263 / 216 : ℝ) - 2) / (2 * Real.pi) ^ 4 ≤ 1 / 4 := by
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hpi4 : (2 * (3.14 : ℝ)) ^ 4 ≤ (2 * Real.pi) ^ 4 := by gcongr; exact Real.pi_gt_d2.le
    rw [div_le_iff₀ (by positivity)]
    have hnum : 30 * Real.sqrt 2 * (8 * (263 / 216 : ℝ) - 2) ≤
        30 * (3 / 2) * (8 * (263 / 216 : ℝ) - 2) := by
      have : (0 : ℝ) ≤ 8 * (263 / 216 : ℝ) - 2 := by norm_num
      nlinarith
    have hden : (1 / 4 : ℝ) * (2 * (3.14 : ℝ)) ^ 4 ≤ (1 / 4 : ℝ) * (2 * Real.pi) ^ 4 := by gcongr
    have hgap : (30 : ℝ) * (3 / 2) * (8 * (263 / 216 : ℝ) - 2) ≤
        (1 / 4 : ℝ) * (2 * (3.14 : ℝ)) ^ 4 := by norm_num
    linarith
  rw [lslZetaL_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (effCoupling_nonneg δ hα.le i)]
  calc effCoupling G δ α i * ‖∑' p : {p : ℤ × ℤ // 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ D},
          torusFourierCoeff f p.1.1 p.1.2 * fourier p.1.1 (x t i) *
            ((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier p.1.2 (xs t j) -
              ∫ y : UnitAddCircle, fourier p.1.2 y ∂m)‖
      ≤ α * ((Real.sqrt 2 * εb) * ((K / (2 * Real.pi) ^ 4) * (8 * (263 / 216 : ℝ) - 2))) :=
        mul_le_mul (effCoupling_le δ hα.le i) htsum (norm_nonneg _) hα.le
    _ = (30 * Real.sqrt 2 * (8 * (263 / 216 : ℝ) - 2) / (2 * Real.pi) ^ 4) * ε := by
        simp only [εb]; field_simp
    _ ≤ (1 / 4 : ℝ) * ε := mul_le_mul_of_nonneg_right hconst hε.le
    _ = ε / 4 := by ring

/-- Simultaneous low-Fourier-mode frequency bound across all hubs `i ∈ hubSet G Δ`
(`lemma:zeta_i4`). -/
theorem lslZetaL_badFreq_le (G : SimpleGraph V) [DecidableRel G.Adj] {Δ δ : ℕ} {ν : ℝ}
    (hG : IsLocallyStarLike G Δ δ ν) (hΔ : 1 ≤ Δ) (hν : 0 < ν)
    (m : Measure UnitAddCircle) [IsProbabilityMeasure m]
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) {α K ε : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) (ω : Ω) (x xs : ℕ → V → UnitAddCircle) (D : ℕ)
    (hC4 : ∀ t, IsTorusC4 fun q ↦ h (θ^[t] ω) q.1 q.2)
    (hK_bd : ∀ t, torusC4Norm (fun q ↦ h (θ^[t] ω) q.1 q.2) ≤ K)
    (hxs_typ : ∀ f : C(↥(lowDegSet G δ) → UnitAddCircle, ℝ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (fun j ↦ xs t j.1)) atTop
        (𝓝 (∫ y, f y ∂(Measure.pi fun _ : ↥(lowDegSet G δ) ↦ m)))) :
    limsup
        (fun T ↦ visitFreq
          {t : ℕ | ∃ i ∈ hubSet G Δ, ε / 4 < ‖lslZetaL G δ m h θ α ω x xs D i t‖} id T)
        atTop ≤
      4 * ((hubSet G Δ).card : ℝ) * (D : ℝ) *
        Real.exp (-ν * (Δ : ℝ) * (450 * ε ^ 2 / (α ^ 2 * K ^ 2))) := by
  let εb : ℝ := 30 * ε / (α * K)
  have hεb : 0 < εb := by positivity
  let u : ℕ → ↥(lowDegSet G δ) → UnitAddCircle := fun t j ↦ xs t j.1
  let Slow : V → Finset ↥(lowDegSet G δ) :=
    fun i ↦ Finset.univ.filter fun j : ↥(lowDegSet G δ) ↦ j.1 ∈ G.neighborFinset i
  let idx : Finset (V × ℕ × Bool) := hubSet G Δ ×ˢ Finset.Icc 1 D ×ˢ Finset.univ
  let φMode : ℕ × Bool → C(UnitAddCircle, ℝ) :=
    fun p ↦ if p.2 then fourierCos p.1 else fourierSin p.1
  let B : V × ℕ × Bool → Set (↥(lowDegSet G δ) → UnitAddCircle) := fun k ↦
    badSet (Slow k.1) m εb (φMode k.2)
  have hsub : {t : ℕ | ∃ i ∈ hubSet G Δ, ε / 4 < ‖lslZetaL G δ m h θ α ω x xs D i t‖} ⊆
      {t : ℕ | u t ∈ ⋃ k ∈ idx, B k} := by
    intro t ⟨i, hi, hgt⟩
    by_contra hnot
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, not_exists] at hnot
    have hgood : ∀ n ∈ Finset.Icc 1 D,
        xs t ∉ badSet (G.neighborFinset i ∩ lowDegSet G δ) m εb (fourierCos n) ∧
        xs t ∉ badSet (G.neighborFinset i ∩ lowDegSet G δ) m εb (fourierSin n) := fun n hn ↦
      ⟨fun hm ↦ hnot (i, n, true) (Finset.mem_product.mpr ⟨hi,
          Finset.mem_product.mpr ⟨hn, Finset.mem_univ _⟩⟩)
          ((mem_badSet_lowDegFilter_iff G δ m εb (fourierCos n) i (xs t)).mpr hm),
        fun hm ↦ hnot (i, n, false) (Finset.mem_product.mpr ⟨hi,
          Finset.mem_product.mpr ⟨hn, Finset.mem_univ _⟩⟩)
          ((mem_badSet_lowDegFilter_iff G δ m εb (fourierSin n) i (xs t)).mpr hm)⟩
    linarith [norm_lslZetaL_le_of_not_badSets G δ m h θ hα hK hε ω x xs D
      (inter_lowDegSet_nonempty hG hΔ hν hi) t (hC4 t) (hK_bd t) hgood]
  have hlim1 : limsup (fun T ↦ visitFreq
        {t : ℕ | ∃ i ∈ hubSet G Δ, ε / 4 < ‖lslZetaL G δ m h θ α ω x xs D i t‖} id T) atTop ≤
      limsup (fun T ↦ visitFreq (⋃ k ∈ idx, B k) u T) atTop :=
    limsup_le_limsup
      (Eventually.of_forall fun T ↦ (visitFreq_mono hsub id T).trans_eq (visitFreq_preimage _ u T))
      (isCoboundedUnder_le_of_le atTop (visitFreq_nonneg _ id))
      (isBoundedUnder_of ⟨1, visitFreq_le_one _ u⟩)
  have hrate : 2⁻¹ * εb ^ 2 = 450 * ε ^ 2 / (α ^ 2 * K ^ 2) := by
    simp only [εb]; field_simp; ring
  have heach : ∀ k ∈ idx, limsup (fun T ↦ visitFreq (B k) u T) atTop ≤
      2 * Real.exp (-ν * (Δ : ℝ) * (450 * ε ^ 2 / (α ^ 2 * K ^ 2))) := fun k hk ↦ by
    rcases Finset.mem_product.mp hk with ⟨hi, hk2⟩
    rcases Finset.mem_product.mp hk2 with ⟨hn, _⟩
    have hφnorm : ‖φMode k.2‖ = 1 := by
      cases hb : k.2.2
      · simp [φMode, hb, norm_fourierSin_eq_one (Finset.mem_Icc.mp hn).1]
      · simp [φMode, hb, norm_fourierCos_eq_one]
    simpa only [B, u, Slow, hrate] using
      limsup_visitFreq_lowDeg_badSet_le hG hΔ hν (φMode k.2) hφnorm hεb hxs_typ hi
  have hcard_idx : (idx.card : ℝ) = 2 * ((hubSet G Δ).card : ℝ) * (D : ℝ) := by
    simp only [idx, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.card_Icc,
      Nat.add_sub_cancel]
    push_cast; ring
  calc limsup
        (fun T ↦ visitFreq
          {t : ℕ | ∃ i ∈ hubSet G Δ, ε / 4 < ‖lslZetaL G δ m h θ α ω x xs D i t‖} id T) atTop
      ≤ limsup (fun T ↦ visitFreq (⋃ k ∈ idx, B k) u T) atTop := hlim1
    _ ≤ ∑ k ∈ idx, limsup (fun T ↦ visitFreq (B k) u T) atTop :=
        limsup_visitFreq_biUnion_le idx B u
    _ ≤ ∑ _k ∈ idx, 2 * Real.exp (-ν * (Δ : ℝ) * (450 * ε ^ 2 / (α ^ 2 * K ^ 2))) :=
        Finset.sum_le_sum heach
    _ = 4 * ((hubSet G Δ).card : ℝ) * (D : ℝ) *
          Real.exp (-ν * (Δ : ℝ) * (450 * ε ^ 2 / (α ^ 2 * K ^ 2))) := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcard_idx]; ring

end LowModeControl

/-! ## Section 2: Locally Star-Like Reduction Theorems and Finite-Window Bound -/

section ReductionTheorems

variable {V Ω : Type*} [Fintype V] [DecidableEq V]

/-- Mean-field reduction theorem on a `(Δ, δ, ν)`-locally star-like network (`thm:loc_star`):
under uniform `C⁴`, `C⁰`, and Lipschitz bounds on `h (θ^[t] ω)`, uniform low-degree shadowing,
and `m^{\otimes L}`-typicality of the shadowing orbit on `lowDegSet G δ`, all hubs simultaneously
admit `(ε + α * (1 - ν) * C0)`-reduction with exponentially small exceptional asymptotic
frequency. -/
theorem locallyStarLike_reduction_theorem (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ δ : ℕ} {ν : ℝ} (hG : IsLocallyStarLike G Δ δ ν) (hHub : (hubSet G Δ).Nonempty)
    (hΔ : 1 ≤ Δ) (hν : 0 < ν) (m : Measure UnitAddCircle) [IsProbabilityMeasure m]
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) {α K C0 Lh δs ε : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hC0 : 0 ≤ C0) (hLh : 0 ≤ Lh) (hδs : 0 ≤ δs) (hε : 0 < ε)
    (ω : Ω) (x xs : ℕ → V → UnitAddCircle)
    (hC4 : ∀ t, IsTorusC4 fun q ↦ h (θ^[t] ω) q.1 q.2)
    (hK_bd : ∀ t, torusC4Norm (fun q ↦ h (θ^[t] ω) q.1 q.2) ≤ K)
    (hC0_bd : ∀ t z y, |h (θ^[t] ω) z y| ≤ C0)
    (hLip : ∀ t z y₁ y₂, |h (θ^[t] ω) z y₁ - h (θ^[t] ω) z y₂| ≤ Lh * dist y₁ y₂)
    (hshad : ∀ t, ∀ j ∈ lowDegSet G δ, dist (x t j) (xs t j) ≤ δs)
    (hε_shad : 4 * α * Lh * δs ≤ ε)
    (hxs_typ : ∀ f : C(↥(lowDegSet G δ) → UnitAddCircle, ℝ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (fun j ↦ xs t j.1)) atTop
        (𝓝 (∫ y, f y ∂(Measure.pi fun _ : ↥(lowDegSet G δ) ↦ m)))) :
    AdmitsEpsReductionWithFreq
      (fun t ↦ (hubSet G Δ).sup' hHub fun i ↦ |hubFluctuation G δ m h α (θ^[t] ω) (x t) i|)
      (ε + α * (1 - ν) * C0)
      (4 * ((hubSet G Δ).card : ℝ) * (fourierCutoff α K ε : ℝ) *
        Real.exp (-ν * (Δ : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2))) := by
  let D : ℕ := fourierCutoff α K ε
  let maxFluct : ℕ → ℝ := fun t ↦
    (hubSet G Δ).sup' hHub fun i ↦ |hubFluctuation G δ m h α (θ^[t] ω) (x t) i|
  rw [admitsEpsReductionWithFreq_iff]
  have hsub : {t : ℕ | ε + α * (1 - ν) * C0 < |maxFluct t|} ⊆
      {t : ℕ | ∃ i ∈ hubSet G Δ, ε / 4 < ‖lslZetaL G δ m h θ α ω x xs D i t‖} := by
    intro t ht
    have hnonneg : 0 ≤ maxFluct t := by
      rcases hHub with ⟨i0, hi0⟩
      exact (abs_nonneg _).trans (Finset.le_sup' (fun i ↦
        |hubFluctuation G δ m h α (θ^[t] ω) (x t) i|) hi0)
    rw [Set.mem_ofPred_eq, abs_of_nonneg hnonneg, Finset.lt_sup'_iff] at ht
    rcases ht with ⟨i, hi, hgt⟩
    refine ⟨i, hi, ?_⟩
    by_contra hle
    have hL : ‖lslZetaL G δ m h θ α ω x xs D i t‖ ≤ ε / 4 := not_lt.mp hle
    have hD := abs_lslZetaD_le G δ h θ hα.le hLh hδs ω x xs hLip hshad hε_shad i t
    have hC := abs_lslZetaC_le G hG h θ hα.le hC0 ω x hC0_bd hi t
    have hH := norm_lslZetaH_le G δ m h θ hα hK hε ω x xs le_rfl hC4 hK_bd i t
    have hdecomp := hubFluctuation_eq_zetaD_add_zetaC_add_zetaH_add_zetaL G hG hΔ hν m h θ α ω
      x xs D hi t (hC4 t)
    have htri1 := norm_add_le
      ((lslZetaD G δ h θ α ω x xs i t : ℂ) + (lslZetaC G δ h θ α ω x i t : ℂ) +
        lslZetaH G δ m h θ α ω x xs D i t)
      (lslZetaL G δ m h θ α ω x xs D i t)
    have htri2 := norm_add_le
      ((lslZetaD G δ h θ α ω x xs i t : ℂ) + (lslZetaC G δ h θ α ω x i t : ℂ))
      (lslZetaH G δ m h θ α ω x xs D i t)
    have htri3 := norm_add_le
      (lslZetaD G δ h θ α ω x xs i t : ℂ) (lslZetaC G δ h θ α ω x i t : ℂ)
    have hnormF : |hubFluctuation G δ m h α (θ^[t] ω) (x t) i| =
        ‖(lslZetaD G δ h θ α ω x xs i t : ℂ) + (lslZetaC G δ h θ α ω x i t : ℂ) +
          lslZetaH G δ m h θ α ω x xs D i t + lslZetaL G δ m h θ α ω x xs D i t‖ := by
      rw [← hdecomp, Complex.norm_real, Real.norm_eq_abs]
    have hnormD : ‖(lslZetaD G δ h θ α ω x xs i t : ℂ)‖ = |lslZetaD G δ h θ α ω x xs i t| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hnormC : ‖(lslZetaC G δ h θ α ω x i t : ℂ)‖ = |lslZetaC G δ h θ α ω x i t| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hlim := limsup_le_limsup (Eventually.of_forall (visitFreq_mono hsub id))
    (isCoboundedUnder_le_of_le atTop (visitFreq_nonneg _ id))
    (isBoundedUnder_of ⟨1, visitFreq_le_one _ id⟩)
  have hexp : -ν * (Δ : ℝ) * (450 * ε ^ 2 / (α ^ 2 * K ^ 2)) =
      -ν * (Δ : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2) := by field_simp
  exact hlim.trans <| (lslZetaL_badFreq_le G hG hΔ hν m h θ hα hK hε ω x xs D hC4 hK_bd
    hxs_typ).trans_eq (by rw [hexp])

/-- Specialization of `locallyStarLike_reduction_theorem` with explicit orbit supremum
`K = sSup (Set.range fun t ↦ torusC4Norm (Function.uncurry (h (θ^[t] ω))))` (`thm:loc_star`). -/
theorem locallyStarLike_reduction_theorem_sSup (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ δ : ℕ} {ν : ℝ} (hG : IsLocallyStarLike G Δ δ ν) (hHub : (hubSet G Δ).Nonempty)
    (hΔ : 1 ≤ Δ) (hν : 0 < ν) (m : Measure UnitAddCircle) [IsProbabilityMeasure m]
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) {α δs ε : ℝ}
    (hα : 0 < α) (hδs : 0 ≤ δs) (hε : 0 < ε)
    (ω : Ω) (x xs : ℕ → V → UnitAddCircle)
    (hC4 : ∀ t, IsTorusC4 (Function.uncurry (h (θ^[t] ω))))
    (hbdd : BddAbove (Set.range fun t ↦ torusC4Norm (Function.uncurry (h (θ^[t] ω)))))
    (hKpos : 0 < sSup (Set.range fun t ↦ torusC4Norm (Function.uncurry (h (θ^[t] ω)))))
    (hshad : ∀ t, ∀ j ∈ lowDegSet G δ, dist (x t j) (xs t j) ≤ δs)
    (hε_shad : 4 * α * sSup (Set.range fun t ↦ torusC4Norm (Function.uncurry (h (θ^[t] ω)))) *
      δs ≤ ε)
    (hxs_typ : ∀ f : C(↥(lowDegSet G δ) → UnitAddCircle, ℝ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (fun j ↦ xs t j.1)) atTop
        (𝓝 (∫ y, f y ∂(Measure.pi fun _ : ↥(lowDegSet G δ) ↦ m)))) :
    let K := sSup (Set.range fun t ↦ torusC4Norm (Function.uncurry (h (θ^[t] ω))))
    AdmitsEpsReductionWithFreq
      (fun t ↦ (hubSet G Δ).sup' hHub fun i ↦ |hubFluctuation G δ m h α (θ^[t] ω) (x t) i|)
      (ε + α * (1 - ν) * K)
      (4 * ((hubSet G Δ).card : ℝ) * (fourierCutoff α K ε : ℝ) *
        Real.exp (-ν * (Δ : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2))) := by
  intro K
  have hle : ∀ t, torusC4Norm (Function.uncurry (h (θ^[t] ω))) ≤ K := fun t ↦
    le_csSup hbdd ⟨t, rfl⟩
  exact locallyStarLike_reduction_theorem G hG hHub hΔ hν m h θ hα hKpos hKpos.le hKpos.le hδs hε
    ω x xs hC4 hle (fun t z y ↦ ((hC4 t).abs_le_torusC4Norm z y).trans (hle t))
    (fun t z y₁ y₂ ↦
      ((hC4 t).lipschitz_snd z y₁ y₂).trans (mul_le_mul_of_nonneg_right (hle t) dist_nonneg))
    hshad hε_shad hxs_typ

/-- Sharp single-Fourier-mode mean-field reduction theorem on a `(Δ, δ, ν)`-locally star-like
network for the four-contraction coupling `exampleCoupling` (`sec:proof_theorem_C`). Splitting the
tolerance as `ε = ε / 3 + ε / 3 + ε / 3` across decoupling, non-low-degree neighbors, and a single
sine bad set per hub eliminates the Fourier cutoff factor `D` and gives exceptional frequency at
most `2 * M * exp (-ν * Δ * ε ^ 2 / (18 * α ^ 2))`. -/
theorem locallyStarLike_singleMode_reduction_theorem (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ δ : ℕ} {ν : ℝ} (hG : IsLocallyStarLike G Δ δ ν) (hHub : (hubSet G Δ).Nonempty)
    (hΔ : 1 ≤ Δ) (hν : 0 < ν) (m : Measure UnitAddCircle) [IsProbabilityMeasure m]
    (θ : Ω → Ω) (sym : Ω → Fin 4) {α δs ε : ℝ}
    (hα : 0 < α) (hδs : 0 ≤ δs) (hε : 0 < ε) (ω : Ω) (x xs : ℕ → V → UnitAddCircle)
    (hshad : ∀ t, ∀ j ∈ lowDegSet G δ, dist (x t j) (xs t j) ≤ δs)
    (hε_shad : 2 * Real.pi * α * δs ≤ ε / 3)
    (hε_nonldn : (17 / 6 : ℝ) * α * (1 - ν) ≤ ε / 3)
    (hxs_typ : ∀ f : C(↥(lowDegSet G δ) → UnitAddCircle, ℝ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (fun j ↦ xs t j.1)) atTop
        (𝓝 (∫ y, f y ∂(Measure.pi fun _ : ↥(lowDegSet G δ) ↦ m)))) :
    AdmitsEpsReductionWithFreq
      (fun t ↦ (hubSet G Δ).sup' hHub fun i ↦
        |hubFluctuation G δ m (fun ω' ↦ exampleCoupling (sym ω')) α (θ^[t] ω) (x t) i|)
      ε
      (2 * ((hubSet G Δ).card : ℝ) * Real.exp (-ν * (Δ : ℝ) * ε ^ 2 / (18 * α ^ 2))) := by
  let h : Ω → UnitAddCircle → UnitAddCircle → ℝ := fun ω' ↦ exampleCoupling (sym ω')
  let maxFluct : ℕ → ℝ := fun t ↦
    (hubSet G Δ).sup' hHub fun i ↦ |hubFluctuation G δ m h α (θ^[t] ω) (x t) i|
  let εb : ℝ := ε / (3 * α)
  have hεb : 0 < εb := by positivity
  let u : ℕ → ↥(lowDegSet G δ) → UnitAddCircle := fun t j ↦ xs t j.1
  let Slow : V → Finset ↥(lowDegSet G δ) :=
    fun i ↦ Finset.univ.filter fun j : ↥(lowDegSet G δ) ↦ j.1 ∈ G.neighborFinset i
  let B : V → Set (↥(lowDegSet G δ) → UnitAddCircle) :=
    fun i ↦ badSet (Slow i) m εb (fourierSin 1)
  rw [admitsEpsReductionWithFreq_iff]
  have hsin1 : ∀ y : UnitAddCircle, fourierSin 1 y = circleSin y := fun y ↦ by
    rw [fourierSin_apply, circleSin_def]; norm_cast
  have hsub : {t : ℕ | ε < |maxFluct t|} ⊆ {t : ℕ | u t ∈ ⋃ i ∈ hubSet G Δ, B i} := by
    intro t ht
    have hnonneg : 0 ≤ maxFluct t := by
      rcases hHub with ⟨i0, hi0⟩
      exact (abs_nonneg _).trans (Finset.le_sup' (fun i ↦
        |hubFluctuation G δ m h α (θ^[t] ω) (x t) i|) hi0)
    rw [Set.mem_ofPred_eq, abs_of_nonneg hnonneg, Finset.lt_sup'_iff] at ht
    rcases ht with ⟨i, hi, hgt⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨i, hi, ?_⟩
    by_contra hnot
    have hsin_bd : |((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)⁻¹ *
        ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, circleSin (xs t j) -
        ∫ y : UnitAddCircle, circleSin y ∂m| ≤ εb := by
      have hnot' : xs t ∉ badSet (G.neighborFinset i ∩ lowDegSet G δ) m εb (fourierSin 1) :=
        fun hm ↦ hnot ((mem_badSet_lowDegFilter_iff G δ m εb (fourierSin 1) i (xs t)).mpr hm)
      rw [mem_badSet, not_lt] at hnot'
      simpa only [hsin1] using hnot'
    have hS := inter_lowDegSet_nonempty hG hΔ hν hi
    have hS0 : ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hS.card_pos.ne'
    have hdecomp := hubFluctuation_eq_zetaD_add_zetaC_add_shadow G δ m h θ α ω x xs hS t
    have hcancel :
        ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)⁻¹ *
            ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, h (θ^[t] ω) (x t i) (xs t j) -
          ∫ y : UnitAddCircle, h (θ^[t] ω) (x t i) y ∂m =
        ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)⁻¹ *
            ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, circleSin (xs t j) -
          ∫ y : UnitAddCircle, circleSin y ∂m := by
      simp only [h, exampleCoupling_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hint_sin : Integrable circleSin m :=
        continuous_circleSin.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hint1 : Integrable (fun y : UnitAddCircle ↦ circleSin y - circleSin (x t i)) m :=
        hint_sin.sub (integrable_const _)
      rw [integral_sub hint1 (integrable_const _), integral_sub hint_sin (integrable_const _),
        integral_const, integral_const, probReal_univ, one_smul, one_smul]
      field_simp; ring
    have hD : |lslZetaD G δ h θ α ω x xs i t| ≤ ε / 3 :=
      (abs_lslZetaD_le_mul G δ h θ hα.le (by positivity) hδs ω x xs
        (fun t' z y₁ y₂ ↦ abs_exampleCoupling_sub_le (sym (θ^[t'] ω)) z y₁ y₂) hshad i t).trans
        (by linarith)
    have hC : |lslZetaC G δ h θ α ω x i t| ≤ ε / 3 :=
      (abs_lslZetaC_le G hG h θ hα.le (by norm_num : (0 : ℝ) ≤ 17 / 6) ω x
        (fun t' z y ↦ abs_exampleCoupling_le (sym (θ^[t'] ω)) z y) hi t).trans (by linarith)
    have hM : |effCoupling G δ α i *
        (((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)⁻¹ *
            ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, circleSin (xs t j) -
          ∫ y : UnitAddCircle, circleSin y ∂m)| ≤ ε / 3 := by
      rw [abs_mul, abs_of_nonneg (effCoupling_nonneg δ hα.le i)]
      exact (mul_le_mul (effCoupling_le δ hα.le i) hsin_bd (abs_nonneg _) hα.le).trans_eq
        (by simp only [εb]; field_simp)
    have htri1 := abs_add_le (lslZetaD G δ h θ α ω x xs i t + lslZetaC G δ h θ α ω x i t)
      (effCoupling G δ α i * (((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)⁻¹ *
        ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, circleSin (xs t j) -
        ∫ y : UnitAddCircle, circleSin y ∂m))
    have htri2 := abs_add_le (lslZetaD G δ h θ α ω x xs i t) (lslZetaC G δ h θ α ω x i t)
    rw [hdecomp, hcancel] at hgt; linarith
  have hlim1 : limsup (fun T ↦ visitFreq {t : ℕ | ε < |maxFluct t|} id T) atTop ≤
      limsup (fun T ↦ visitFreq (⋃ i ∈ hubSet G Δ, B i) u T) atTop :=
    limsup_le_limsup
      (Eventually.of_forall fun T ↦ (visitFreq_mono hsub id T).trans_eq (visitFreq_preimage _ u T))
      (isCoboundedUnder_le_of_le atTop (visitFreq_nonneg _ id))
      (isBoundedUnder_of ⟨1, visitFreq_le_one _ u⟩)
  have hexp : -ν * (Δ : ℝ) * (2⁻¹ * εb ^ 2) = -ν * (Δ : ℝ) * ε ^ 2 / (18 * α ^ 2) := by
    simp only [εb]; field_simp; ring
  have heach : ∀ i ∈ hubSet G Δ, limsup (fun T ↦ visitFreq (B i) u T) atTop ≤
      2 * Real.exp (-ν * (Δ : ℝ) * ε ^ 2 / (18 * α ^ 2)) := fun i hi ↦ by
    simpa only [B, u, Slow, hexp] using
      limsup_visitFreq_lowDeg_badSet_le hG hΔ hν (fourierSin 1)
        (norm_fourierSin_eq_one le_rfl) hεb hxs_typ hi
  calc limsup (fun T ↦ visitFreq {t : ℕ | ε < |maxFluct t|} id T) atTop
      ≤ limsup (fun T ↦ visitFreq (⋃ i ∈ hubSet G Δ, B i) u T) atTop := hlim1
    _ ≤ ∑ i ∈ hubSet G Δ, limsup (fun T ↦ visitFreq (B i) u T) atTop :=
        limsup_visitFreq_biUnion_le (hubSet G Δ) B u
    _ ≤ ∑ _i ∈ hubSet G Δ, 2 * Real.exp (-ν * (Δ : ℝ) * ε ^ 2 / (18 * α ^ 2)) :=
        Finset.sum_le_sum heach
    _ = 2 * ((hubSet G Δ).card : ℝ) * Real.exp (-ν * (Δ : ℝ) * ε ^ 2 / (18 * α ^ 2)) := by
        simp [nsmul_eq_mul]; ring

/-- **Single-mode finite-time window union bound across all hubs of a `(Δ, δ, ν)`-locally star-like
graph** (`sec:proof_theorem_C` item (ii)): if the low-degree shadowing error is at most `δs` on
`[t₀, t₀ + T)`, each time-`t` low-degree marginal pushes `μ` forward to
`AddCircle.haarAddCircle^{\otimes lowDegSet G δ}`, and
`2 * π * α * δs + (17 / 6) * α * (1 - ν) + α * εb ≤ ε`, then the probability that some hub
`i ∈ hubSet G Δ` experiences `|hubFluctuation ... i| > ε` at some `t ∈ [t₀, t₀ + T)` is at most
`2 * #(hubSet G Δ) * T * exp (-ν * Δ * 2⁻¹ * εb^2)`. -/
theorem locallyStarLike_singleMode_window_measureReal_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ δ : ℕ} {ν : ℝ}
    (hG : IsLocallyStarLike G Δ δ ν) (hΔ : 1 ≤ Δ) (hν : 0 < ν)
    {ωof : X → Ω} {sym : Ω → V → Fin 4} {θ : Ω → Ω}
    {α δs εb ε : ℝ} (hα : 0 < α) (hδs : 0 ≤ δs) (hεb : 0 ≤ εb)
    {x xs : X → ℕ → V → UnitAddCircle} (t₀ T : ℕ)
    (hshad : ∀ s, ∀ t ∈ Finset.Ico t₀ (t₀ + T), ∀ j ∈ lowDegSet G δ, dist (x s t j) (xs s t j) ≤ δs)
    (hmp : ∀ t ∈ Finset.Ico t₀ (t₀ + T),
      MeasurePreserving (fun s : X ↦ fun j : ↥(lowDegSet G δ) ↦ xs s t j.1) μ
        (Measure.pi fun _ : ↥(lowDegSet G δ) ↦ AddCircle.haarAddCircle))
    (hε : 2 * Real.pi * α * δs + (17 / 6 : ℝ) * α * (1 - ν) + α * εb ≤ ε) :
    μ.real {s : X | ∃ t ∈ Finset.Ico t₀ (t₀ + T), ∃ i ∈ hubSet G Δ,
        ε < |hubFluctuation G δ AddCircle.haarAddCircle
          (fun ω' ↦ exampleCoupling (sym ω' i)) α (θ^[t] (ωof s)) (x s t) i|} ≤
      2 * ((hubSet G Δ).card : ℝ) * (T : ℝ) * Real.exp (-ν * (Δ : ℝ) * 2⁻¹ * εb ^ 2) := by
  let Slow : V → Finset ↥(lowDegSet G δ) :=
    fun i ↦ Finset.univ.filter fun j : ↥(lowDegSet G δ) ↦ j.1 ∈ G.neighborFinset i
  let idx : Finset (ℕ × V) := Finset.Ico t₀ (t₀ + T) ×ˢ hubSet G Δ
  let Q : ℕ × V → Set X := fun q ↦
    (fun s : X ↦ fun j : ↥(lowDegSet G δ) ↦ xs s q.1 j.1) ⁻¹'
      badSet (Slow q.2) AddCircle.haarAddCircle εb (fourierSin 1)
  have hsin1 : ∀ y : UnitAddCircle, fourierSin 1 y = circleSin y := fun y ↦ by
    rw [fourierSin_apply, circleSin_def]; norm_cast
  have hsub : {s : X | ∃ t ∈ Finset.Ico t₀ (t₀ + T), ∃ i ∈ hubSet G Δ,
        ε < |hubFluctuation G δ AddCircle.haarAddCircle
          (fun ω' ↦ exampleCoupling (sym ω' i)) α (θ^[t] (ωof s)) (x s t) i|} ⊆
      ⋃ q ∈ idx, Q q := by
    intro s ⟨t, ht, i, hi, hgt⟩
    refine Set.mem_iUnion₂.mpr ⟨(t, i), Finset.mem_product.mpr ⟨ht, hi⟩, ?_⟩
    by_contra hnot
    let hi_coup : Ω → UnitAddCircle → UnitAddCircle → ℝ := fun ω' ↦ exampleCoupling (sym ω' i)
    have hsin_bd : |((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)⁻¹ *
        ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, circleSin (xs s t j) -
        ∫ y : UnitAddCircle, circleSin y ∂AddCircle.haarAddCircle| ≤ εb := by
      have hnot' : xs s t ∉
          badSet (G.neighborFinset i ∩ lowDegSet G δ) AddCircle.haarAddCircle εb (fourierSin 1) :=
        fun hm ↦ hnot
          ((mem_badSet_lowDegFilter_iff G δ AddCircle.haarAddCircle εb (fourierSin 1) i
            (xs s t)).mpr hm)
      rw [mem_badSet, not_lt] at hnot'
      simpa only [hsin1] using hnot'
    have hS := inter_lowDegSet_nonempty hG hΔ hν hi
    have hS0 : ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hS.card_pos.ne'
    let xs_trunc : ℕ → V → UnitAddCircle := fun t' j ↦
      if t' ∈ Finset.Ico t₀ (t₀ + T) then xs s t' j else x s t' j
    have hxs_t : xs_trunc t = xs s t := by ext j; simp only [xs_trunc, ht, ↓reduceIte]
    have hdecomp := hubFluctuation_eq_zetaD_add_zetaC_add_shadow G δ AddCircle.haarAddCircle
      hi_coup θ α (ωof s) (x s) xs_trunc hS t
    rw [hxs_t] at hdecomp
    have hcancel :
        ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)⁻¹ *
            ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, hi_coup (θ^[t] (ωof s)) (x s t i) (xs s t j) -
          ∫ y : UnitAddCircle, hi_coup (θ^[t] (ωof s)) (x s t i) y ∂AddCircle.haarAddCircle =
        ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)⁻¹ *
            ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, circleSin (xs s t j) -
          ∫ y : UnitAddCircle, circleSin y ∂AddCircle.haarAddCircle := by
      rw [integral_exampleCoupling_haarAddCircle]
      simp only [hi_coup, exampleCoupling_def, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, integral_circleSin_haarAddCircle, sub_zero]
      field_simp; ring
    have hshad_all : ∀ t', ∀ j ∈ lowDegSet G δ, dist (x s t' j) (xs_trunc t' j) ≤ δs :=
      fun t' j hj ↦ by
        dsimp only [xs_trunc]
        split_ifs with ht'
        · exact hshad s t' ht' j hj
        · simpa using hδs
    have hD : |lslZetaD G δ hi_coup θ α (ωof s) (x s) xs_trunc i t| ≤ 2 * Real.pi * α * δs :=
      (abs_lslZetaD_le_mul G δ hi_coup θ hα.le (by positivity) hδs (ωof s) (x s) xs_trunc
        (fun t' z y₁ y₂ ↦ abs_exampleCoupling_sub_le (sym (θ^[t'] (ωof s)) i) z y₁ y₂)
        hshad_all i t).trans_eq (by ring)
    have hC : |lslZetaC G δ hi_coup θ α (ωof s) (x s) i t| ≤ (17 / 6 : ℝ) * α * (1 - ν) :=
      (abs_lslZetaC_le G hG hi_coup θ hα.le (by norm_num : (0 : ℝ) ≤ 17 / 6) (ωof s) (x s)
        (fun t' z y ↦ abs_exampleCoupling_le (sym (θ^[t'] (ωof s)) i) z y) hi t).trans_eq (by ring)
    have hM : |effCoupling G δ α i *
        (((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)⁻¹ *
            ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, circleSin (xs s t j) -
          ∫ y : UnitAddCircle, circleSin y ∂AddCircle.haarAddCircle)| ≤ α * εb := by
      rw [abs_mul, abs_of_nonneg (effCoupling_nonneg δ hα.le i)]
      exact mul_le_mul (effCoupling_le δ hα.le i) hsin_bd (abs_nonneg _) hα.le
    have htri1 := abs_add_le
      (lslZetaD G δ hi_coup θ α (ωof s) (x s) xs_trunc i t +
        lslZetaC G δ hi_coup θ α (ωof s) (x s) i t)
      (effCoupling G δ α i * (((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)⁻¹ *
        ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, circleSin (xs s t j) -
        ∫ y : UnitAddCircle, circleSin y ∂AddCircle.haarAddCircle))
    have htri2 := abs_add_le
      (lslZetaD G δ hi_coup θ α (ωof s) (x s) xs_trunc i t)
      (lslZetaC G δ hi_coup θ α (ωof s) (x s) i t)
    change ε < |hubFluctuation G δ AddCircle.haarAddCircle hi_coup α (θ^[t] (ωof s)) (x s t) i|
      at hgt
    rw [hdecomp, hcancel] at hgt; linarith
  have hnorm1 : ‖fourierSin 1‖ = 1 := norm_fourierSin_eq_one le_rfl
  have heach : ∀ q ∈ idx, μ.real (Q q) ≤ 2 * Real.exp (-ν * (Δ : ℝ) * 2⁻¹ * εb ^ 2) :=
    fun q hq ↦ by
      rcases Finset.mem_product.mp hq with ⟨ht, hi⟩
      have hSlow_ne : (Slow q.2).Nonempty :=
        Finset.card_pos.mp ((lowDegFilter_card_eq G δ q.2).symm ▸
          (inter_lowDegSet_nonempty hG hΔ hν hi).card_pos)
      have hmeas : MeasurableSet (badSet (Slow q.2) AddCircle.haarAddCircle εb (fourierSin 1)) := by
        rw [badSet_def]
        have hg : Continuous fun y : ↥(lowDegSet G δ) → UnitAddCircle ↦
            |((Slow q.2).card : ℝ)⁻¹ * ∑ j ∈ Slow q.2, fourierSin 1 (y j) -
              ∫ u, fourierSin 1 u ∂AddCircle.haarAddCircle| := by fun_prop
        exact (isOpen_lt continuous_const hg).measurableSet
      have hpre : μ.real (Q q) =
          (Measure.pi fun _ : ↥(lowDegSet G δ) ↦ AddCircle.haarAddCircle).real
            (badSet (Slow q.2) AddCircle.haarAddCircle εb (fourierSin 1)) := by
        simp only [Measure.real, Q, (hmp q.1 ht).measure_preimage hmeas.nullMeasurableSet]
      rw [hpre]
      have h1 := measureReal_badSet_le (m := AddCircle.haarAddCircle) hSlow_ne (fourierSin 1)
        (by rw [hnorm1]; exact zero_lt_one) hεb
      have hcard : ν * (Δ : ℝ) ≤ ((Slow q.2).card : ℝ) := by
        rw [lowDegFilter_card_eq]; exact card_inter_lowDegSet_ge hG hΔ hν.le hi
      have hexp : -((Slow q.2).card : ℝ) * 2⁻¹ * ‖fourierSin 1‖⁻¹ ^ 2 * εb ^ 2 ≤
          -ν * (Δ : ℝ) * 2⁻¹ * εb ^ 2 := by
        rw [hnorm1, inv_one, one_pow, mul_one]
        have := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2⁻¹ * εb ^ 2 by positivity)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) zero_le_two)
  calc μ.real {s : X | ∃ t ∈ Finset.Ico t₀ (t₀ + T), ∃ i ∈ hubSet G Δ,
          ε < |hubFluctuation G δ AddCircle.haarAddCircle
            (fun ω' ↦ exampleCoupling (sym ω' i)) α (θ^[t] (ωof s)) (x s t) i|}
      ≤ μ.real (⋃ q ∈ idx, Q q) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ q ∈ idx, μ.real (Q q) := measureReal_biUnion_finset_le idx Q
    _ ≤ ∑ _q ∈ idx, (2 * Real.exp (-ν * (Δ : ℝ) * 2⁻¹ * εb ^ 2)) := Finset.sum_le_sum heach
    _ = 2 * ((hubSet G Δ).card : ℝ) * (T : ℝ) * Real.exp (-ν * (Δ : ℝ) * 2⁻¹ * εb ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul, idx, Finset.card_product, Nat.card_Ico,
          add_tsub_cancel_left]
        push_cast; ring

end ReductionTheorems

end Papers.arxiv_2408_11178
