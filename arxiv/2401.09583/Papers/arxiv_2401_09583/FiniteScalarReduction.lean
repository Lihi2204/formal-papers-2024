module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09583.FiniteHaarCompl
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.Combination
import Mathlib.Combinatorics.Pigeonhole

/-!
# Finite-Dimensional Scalar Reduction for Haar-Diagonal Operators

This module formalizes the finite-dimensional block stabilization and scalar reduction theorem
(Section 6, Notation `\label{notation for memonomeno theorem }` and Theorem
`\label{memonomeno theorem}`) of `arXiv:2401.09583` on `L_p^{m,0}` (`1 < p < ∞`).

## Main declarations

* `Papers.arxiv_2401_09583.BRS.distributionalEmbedding_of_block_identDistrib`: constructs a
  distributional embedding `L_p^{m,0} → L_p^{M,0}` from block `IdentDistrib`.
* `Papers.arxiv_2401_09583.BRS.lpFinZero_mono`: `L_p^{m,0} ≤ L_p^{M,0}` (`1 ≤ m ≤ M`).
* `Papers.arxiv_2401_09583.BRS.exists_stabilized_blocks_of_lpFinZero`: stabilized
  random Haar blocks `(B I, σ I)` with eigenvalues within `3ε/4` of `lam₀`.
* `Papers.arxiv_2401_09583.BRS.memonomeno_theorem`: Theorem `\label{memonomeno theorem}` with
  explicit `m ≤ M` and binary logarithm `Real.logb 2`.

## Source correspondence

Formalizes Section 6
of `arXiv:2401.09583` (`R_omega_p.tex`, lines 1235–1512).

## Formalization Notes

See `memonomeno_counterexample` in `FiniteHaarCompl` for the omitted `m ≤ M` hypothesis.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset ProbabilityTheory TauCeti.unitInterval
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2401_09583.BRS

/-! ### Part 4: Finite-dimensional scalar reduction theorem -/

private theorem strictMono_add_le {m : ℕ} {n : Fin m → ℕ} (hn : StrictMono n) {i : ℕ}
    (hi : i < m) : n ⟨0, by omega⟩ + i ≤ n ⟨i, hi⟩ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := ih (by omega)
    have := hn (Fin.mk_lt_mk.2 (Nat.lt_succ_self i) : (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩); omega

private theorem toSet_subset_of_inter {I K : DyadicIdx} (hIK : K.level ≤ I.level)
    {t : unitInterval} (htI : t ∈ I.toSet) (htK : t ∈ K.toSet) : I.toSet ⊆ K.toSet := by
  rw [DyadicIdx.toSet_subset_iff]; refine ⟨hIK, ?_⟩
  have hdiv := cellIdx_mul_div (m := 2 ^ K.level) (n := 2 ^ (I.level - K.level))
    (Nat.two_pow_pos _) t
  rwa [← pow_add, Nat.add_sub_cancel' hIK, DyadicIdx.mem_toSet_iff_cellIdx.1 htI,
    DyadicIdx.mem_toSet_iff_cellIdx.1 htK] at hdiv

private theorem eq_left_or_right_parent {L : DyadicIdx} (hL : L ≠ DyadicIdx.root) :
    let P := L.parent hL; P.level = L.level - 1 ∧
      (L.pos % 2 = 0 ∧ L = P.left ∨ L.pos % 2 ≠ 0 ∧ L = P.right) := by
  have hl : 0 < L.level := by
    by_contra h0; push Not at h0; have hlv : L.level = 0 := Nat.eq_zero_of_le_zero h0
    have hp0 : L.pos = 0 := by have := L.pos_lt; rw [hlv, pow_zero] at this; omega
    exact hL (DyadicIdx.ext hlv hp0)
  refine ⟨rfl, ?_⟩; rcases Nat.even_or_odd L.pos with ⟨r, hr⟩ | ⟨r, hr⟩
  · left; exact ⟨by omega, DyadicIdx.ext (by change L.level = L.level - 1 + 1; omega)
      (by change L.pos = 2 * (L.pos / 2); omega)⟩
  · right; exact ⟨by omega, DyadicIdx.ext (by change L.level = L.level - 1 + 1; omega)
      (by change L.pos = 2 * (L.pos / 2) + 1; omega)⟩

private theorem exists_strictMono_close_levels {m M x : ℕ} (hm : 2 ≤ m) {Γ ε : ℝ}
    (hε : 0 < ε) (hM_ineq : x + (Nat.floor (4 * Γ / ε) + 1) * (m - 1) < M)
    (f : ℕ → ℝ) (hf : ∀ k ∈ Finset.Ico x M, |f k| ≤ Γ) :
    ∃ n : Fin m → ℕ, StrictMono n ∧ (∀ i, x ≤ n i ∧ n i < M) ∧
      ∀ i j : Fin m, |f (n i) - f (n j)| < ε / 2 := by
  let s : Finset ℕ := Finset.Ico x M; let bin : ℕ → ℕ := fun k ↦ Nat.floor ((f k + Γ) / (ε / 2))
  have hmaps : ∀ k ∈ s, bin k ∈ Finset.range (Nat.floor (4 * Γ / ε) + 1) := fun k hk ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono (by
      rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hε]; linarith [(abs_le.1 (hf k hk)).2])))
  obtain ⟨y, _, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (by rw [Finset.card_range, Nat.card_Ico, Nat.lt_sub_iff_add_lt, add_comm]; exact hM_ineq)
  let fib := {k ∈ s | bin k = y}
  have hfib_card : m ≤ fib.card := by change m - 1 < fib.card at hy; omega
  let emb : Fin m ↪o ℕ := (Fin.castLEOrderEmb hfib_card).trans
    (((fib.orderIsoOfFin rfl).toOrderEmbedding).trans (OrderEmbedding.subtype _))
  refine ⟨emb, emb.strictMono, fun i ↦ Finset.mem_Ico.mp (Finset.mem_filter.mp
      (fib.orderIsoOfFin rfl (Fin.castLE hfib_card i)).2).1, fun i j ↦ ?_⟩
  have hbounds (u : Fin m) : (y : ℝ) ≤ (f (emb u) + Γ) / (ε / 2) ∧
      (f (emb u) + Γ) / (ε / 2) < (y : ℝ) + 1 := by
    have hu := Finset.mem_filter.mp (fib.orderIsoOfFin rfl (Fin.castLE hfib_card u)).2
    rw [show (fib.orderIsoOfFin rfl (Fin.castLE hfib_card u)).1 = emb u from rfl] at hu
    rw [← hu.2]; exact ⟨Nat.floor_le (div_nonneg (by linarith [(abs_le.1 (hf _ hu.1)).1])
      (by positivity)), Nat.lt_floor_add_one _⟩
  have hdiff : |(f (emb i) + Γ) / (ε / 2) - (f (emb j) + Γ) / (ε / 2)| < 1 :=
    abs_lt.mpr ⟨by linarith [(hbounds i).1, (hbounds j).2],
      by linarith [(hbounds i).2, (hbounds j).1]⟩
  rwa [show (f (emb i) + Γ) / (ε / 2) - (f (emb j) + Γ) / (ε / 2) =
      (f (emb i) - f (emb j)) / (ε / 2) by ring,
    abs_div, abs_of_pos (by positivity : 0 < ε / 2), div_lt_one (by positivity)] at hdiff

private theorem randHaarBlock_eq_const_on_strict_level {l k : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel l) (θ : SignCube B) (hlk : l < k) {J : DyadicIdx}
    (hJ : J ∈ dyadicLevel k) :
    ∃ c : ℝ, ∀ t ∈ J.toSet, randHaarBlock B θ t = c := by
  obtain ⟨t₀, ht₀⟩ := J.toSet_nonempty; have hJk : J.level = k := mem_dyadicLevel.1 hJ
  by_cases hex : ∃ K ∈ B, t₀ ∈ K.toSet
  · obtain ⟨K, hKB, ht₀K⟩ := hex; have hKl : K.level = l := mem_dyadicLevel.1 (hB hKB)
    obtain ⟨c, hc⟩ := DyadicIdx.haarFun_eq_const_on_strict_level (by omega : K.level < J.level)
    exact ⟨radSign (θ ⟨K, hKB⟩) * c, fun t ht ↦ by
      rw [randHaarBlock_eq_of_mem hB θ (K := ⟨K, hKB⟩)
        (toSet_subset_of_inter (by omega) ht₀ ht₀K ht), hc t ht]⟩
  · push Not at hex
    refine ⟨0, fun t ht ↦ randHaarBlock_eq_zero_of_notMem θ fun K hKB htK ↦ hex K hKB ?_⟩
    exact toSet_subset_of_inter (by rw [mem_dyadicLevel.1 (hB hKB)]; omega) ht htK ht₀

private theorem gamma_eq_biUnion_subLevel {l k : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel l) (hlk : l < k) (θ : SignCube B) (s : Bool) :
    (if s then gammaPos B θ else gammaNeg B θ) =
      ⋃ J ∈ (if s then subLevelPos B k θ else subLevelNeg B k θ), J.toSet := by
  ext t; simp only [Set.mem_iUnion, exists_prop]; refine ⟨fun ht ↦ ?_, fun ⟨J, hJ, htJ⟩ ↦ ?_⟩
  · have hval : randHaarBlock B θ t = radSign s := by
      cases s <;> [exact (ht : randHaarBlock B θ t = -1); exact (ht : randHaarBlock B θ t = 1)]
    let J : DyadicIdx := ⟨k, cellIdx (2 ^ k) t, cellIdx_lt (Nat.two_pow_pos k) t⟩
    have hJk : J ∈ dyadicLevel k := mem_dyadicLevel.2 rfl
    have htJ : t ∈ J.toSet := DyadicIdx.mem_toSet_iff_cellIdx.2 rfl
    obtain ⟨c, hc⟩ := randHaarBlock_eq_const_on_strict_level hB θ hlk hJk
    refine ⟨J, ?_, htJ⟩
    have hsub : ∀ x ∈ J.toSet, randHaarBlock B θ x = radSign s :=
      fun x hx ↦ (hc x hx).trans ((hc t htJ).symm.trans hval)
    cases s <;> [exact mem_subLevelNeg.2 ⟨hJk, hsub⟩; exact mem_subLevelPos.2 ⟨hJk, hsub⟩]
  · cases s <;> [exact (mem_subLevelNeg.1 hJ).2 htJ; exact (mem_subLevelPos.1 hJ).2 htJ]

private theorem subLevelUnion_subLevelHalf_eq {l k j : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel l) (hlk : l < k) (hkj : k ≤ j) (θ : SignCube B) (s : Bool) :
    subLevelUnion (if s then subLevelPos B k θ else subLevelNeg B k θ) j =
      if s then subLevelPos B j θ else subLevelNeg B j θ := by
  ext L; rw [mem_subLevelUnion]; refine ⟨?_, fun hL ↦ ?_⟩
  · rintro ⟨hLj, X, hX, hLX⟩
    cases s <;> [exact mem_subLevelNeg.2 ⟨hLj, hLX.trans (mem_subLevelNeg.1 hX).2⟩;
      exact mem_subLevelPos.2 ⟨hLj, hLX.trans (mem_subLevelPos.1 hX).2⟩]
  · obtain ⟨hLj, hLsub⟩ : L ∈ dyadicLevel j ∧ L.toSet ⊆ if s then gammaPos B θ else gammaNeg B θ :=
      by cases s <;> [exact mem_subLevelNeg.1 hL; exact mem_subLevelPos.1 hL]
    refine ⟨hLj, ?_⟩; obtain ⟨t₀, ht₀⟩ := L.toSet_nonempty
    obtain ⟨X, hXmem, ht₀X⟩ := Set.mem_iUnion₂.1
      ((gamma_eq_biUnion_subLevel (k := k) hB hlk θ s).symm ▸ hLsub ht₀)
    have hXk : X.level = k := mem_dyadicLevel.1
      (by cases s <;> [exact (mem_subLevelNeg.1 hXmem).1; exact (mem_subLevelPos.1 hXmem).1])
    exact ⟨X, hXmem, toSet_subset_of_inter (by rw [mem_dyadicLevel.1 hLj, hXk]; exact hkj)
      ht₀ ht₀X⟩

private theorem subLevelUnion_self_of_subset {k : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel k) : subLevelUnion B k = B := by
  ext J; rw [mem_subLevelUnion]; refine ⟨?_, fun hJ ↦ ⟨hB hJ, J, hJ, Set.Subset.rfl⟩⟩
  rintro ⟨hJk, K, hKB, hsub⟩; obtain ⟨t, ht⟩ := J.toSet_nonempty; by_contra hne
  exact Set.disjoint_left.1 (DyadicIdx.disjoint_toSet_of_level_eq
    ((mem_dyadicLevel.1 hJk).trans (mem_dyadicLevel.1 (hB hKB)).symm)
    fun h ↦ hne (h ▸ hKB)) ht (hsub ht)

private theorem vol_biUnion_eq_two_neg {l k : ℕ} {B₀ : Finset DyadicIdx}
    (hB₀ : B₀ ⊆ dyadicLevel l) (hcard : B₀.card = 2 ^ (l - k)) (hkl : k ≤ l) :
    volume.real (⋃ J ∈ B₀, J.toSet) = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [measureReal_biUnion_toSet hB₀, hcard, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast,
    zpow_neg, zpow_natCast, show (2 : ℝ) ^ l = (2 : ℝ) ^ (l - k) * (2 : ℝ) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hkl],
    mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private theorem meas_signCube_ge_le {B₀ : Finset DyadicIdx} (f : SignCube B₀ → ℝ)
    {avg δ bound : ℝ} (hδ : 0 < δ) (hfE : signExpect f = avg) (hfV : signVariance f ≤ bound) :
    signMeasure B₀ {θ | δ ≤ |f θ - avg|} ≤ ENNReal.ofReal (bound / δ ^ 2) := by
  let _ : MeasurableSpace (SignCube B₀) := ⊤
  have _ : IsProbabilityMeasure (signMeasure B₀) := isProbabilityMeasure_signMeasure B₀
  have hmem : MemLp f 2 (signMeasure B₀) := MemLp.of_bound
    (show Measurable f from fun _ _ ↦ trivial).aestronglyMeasurable (∑ θ : SignCube B₀, ‖f θ‖)
    (ae_of_all _ fun θ ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ θ))
  have hc := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := signMeasure B₀) hmem hδ
  rw [← signExpect_eq_integral, ← signVariance_eq_variance, hfE] at hc
  exact hc.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hfV (sq_nonneg δ)))

private theorem exists_signCube_avoid_bad {B₀ : Finset DyadicIdx} {m : ℕ}
    (Sidx : Finset (Fin m)) (badPos badNeg : Fin m → Set (SignCube B₀)) {Mbad : ℝ}
    (hcard : (Sidx.card : ℝ) * 2 * Mbad < 1)
    (hbad : ∀ j ∈ Sidx, signMeasure B₀ (badPos j) ≤ ENNReal.ofReal Mbad ∧
      signMeasure B₀ (badNeg j) ≤ ENNReal.ofReal Mbad) :
    ∃ θ₀ : SignCube B₀, ∀ j ∈ Sidx, θ₀ ∉ badPos j ∧ θ₀ ∉ badNeg j := by
  let _ : MeasurableSpace (SignCube B₀) := ⊤
  have _ : IsProbabilityMeasure (signMeasure B₀) := isProbabilityMeasure_signMeasure B₀
  have hbad_lt : signMeasure B₀ (⋃ j ∈ Sidx, (badPos j ∪ badNeg j)) < 1 := by
    refine ((measure_biUnion_finset_le Sidx _).trans ((Finset.sum_le_sum fun j hj ↦
      (measure_union_le _ _).trans ((add_le_add (hbad j hj).1 (hbad j hj).2).trans_eq
        (two_mul _).symm)).trans ?_)).trans_lt
      (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hcard)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) zero_le_two)]
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : SignCube B₀, θ₀ ∉ ⋃ j ∈ Sidx, (badPos j ∪ badNeg j) := by
    by_contra hnone; push Not at hnone
    exact not_lt.mpr ((measure_univ (μ := signMeasure B₀)) ▸ measure_mono fun θ _ ↦ hnone θ)
      hbad_lt
  exact ⟨θ₀, fun j hj ↦ ⟨fun h ↦ hθ₀ (Set.mem_biUnion hj (Or.inl h)),
    fun h ↦ hθ₀ (Set.mem_biUnion hj (Or.inr h))⟩⟩

private theorem good_sign_half_bad_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {m M x k : ℕ} (hM : 1 ≤ M) {Γ ε : ℝ} (hε : 0 < ε) {n : Fin m → ℕ} (hn_mono : StrictMono n)
    (hn_lt : ∀ i, n i < M) {T : lpFinZero p M →L[ℝ] lpFinZero p M}
    (hT_diag : IsHaarDiagonalFin p hM T) (hT_norm : ‖T‖ ≤ Γ) {B₀ : Finset DyadicIdx}
    (hkm : k < m)
    (hB₀_sub : B₀ ⊆ dyadicLevel (n ⟨k, hkm⟩))
    (hB₀_card : B₀.card = 2 ^ (n ⟨k, hkm⟩ - k)) (hx_nk : x + k ≤ n ⟨k, hkm⟩)
    {j : Fin m} (hjk : k + 1 ≤ j.1) :
    let δ := ε / (4 * m)
    let Mbad := (2 : ℝ) ^ (-(x : ℤ)) * Γ ^ 2 / δ ^ 2
    signMeasure B₀ {θ | δ ≤ |lambdaPosFin hM T B₀ (n j) θ -
      levelUnionAvgSeq (haarDiagEntryFinTotal hM T) B₀ (n j)|} ≤ ENNReal.ofReal Mbad ∧
    signMeasure B₀ {θ | δ ≤ |lambdaNegFin hM T B₀ (n j) θ -
      levelUnionAvgSeq (haarDiagEntryFinTotal hM T) B₀ (n j)|} ≤ ENNReal.ofReal Mbad := by
  have hB₀_ne : B₀.Nonempty := Finset.card_pos.mp (hB₀_card.symm ▸ Nat.two_pow_pos _)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hδ_pos : 0 < ε / (4 * m) := by positivity
  have hvol := vol_biUnion_eq_two_neg hB₀_sub hB₀_card (by omega)
  have hstab := lemma_future_level_stabilization_fin hM hB₀_sub hB₀_ne
    (hn_mono (Fin.lt_def.2 (by omega : k < j.1))) (hn_lt j) hp hT_diag
  have hvar : ((2 : ℝ) ^ (-(n ⟨k, hkm⟩ : ℤ)) / volume.real (⋃ J ∈ B₀, J.toSet)) *
      ‖T‖ ^ 2 ≤ (2 : ℝ) ^ (-(x : ℤ)) * Γ ^ 2 := by
    rw [hvol, div_eq_mul_inv, ← zpow_neg, neg_neg, ← zpow_add₀ two_ne_zero]
    exact mul_le_mul (zpow_le_zpow_right₀ one_le_two (by omega))
      (pow_le_pow_left₀ (norm_nonneg T) hT_norm 2) (sq_nonneg _) (by positivity)
  exact ⟨meas_signCube_ge_le _ hδ_pos hstab.1 (hstab.2.2.1.trans hvar),
    meas_signCube_ge_le _ hδ_pos hstab.2.1 (hstab.2.2.2.trans hvar)⟩

private theorem good_sign_card_lt {m x : ℕ} {Γ ε : ℝ} (hΓ : 0 < Γ) (hε : 0 < ε)
    (hx_pow : 32 * (m : ℝ) ^ 3 * (Γ / ε) ^ 2 * (2 : ℝ) ^ (-(x : ℤ)) < 1)
    (Sidx : Finset (Fin m)) (hm : 0 < m) :
    (Sidx.card : ℝ) * 2 * ((2 : ℝ) ^ (-(x : ℤ)) * Γ ^ 2 / (ε / (4 * m)) ^ 2) < 1 := by
  have hcard_le : (Sidx.card : ℝ) ≤ m := by
    exact_mod_cast (Sidx.card_le_univ).trans_eq (Fintype.card_fin m)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hnn : 0 ≤ (2 : ℝ) ^ (-(x : ℤ)) * Γ ^ 2 / (ε / (4 * m)) ^ 2 := by positivity
  calc (Sidx.card : ℝ) * 2 * ((2 : ℝ) ^ (-(x : ℤ)) * Γ ^ 2 / (ε / (4 * m)) ^ 2)
      ≤ (m : ℝ) * 2 * ((2 : ℝ) ^ (-(x : ℤ)) * Γ ^ 2 / (ε / (4 * m)) ^ 2) := by gcongr
    _ = 32 * (m : ℝ) ^ 3 * (Γ / ε) ^ 2 * (2 : ℝ) ^ (-(x : ℤ)) := by field_simp; ring
    _ < 1 := hx_pow

private theorem exists_good_sign_step {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {m M x k : ℕ} (hM : 1 ≤ M) (hk : k + 1 < m) {Γ ε : ℝ} (hΓ : 0 < Γ) (hε : 0 < ε)
    (hx_pow : 32 * (m : ℝ) ^ 3 * (Γ / ε) ^ 2 * (2 : ℝ) ^ (-(x : ℤ)) < 1)
    {n : Fin m → ℕ} (hn_mono : StrictMono n) (hx_n0 : x ≤ n ⟨0, by omega⟩) (hn_lt : ∀ i, n i < M)
    {T : lpFinZero p M →L[ℝ] lpFinZero p M} (hT_diag : IsHaarDiagonalFin p hM T)
    (hT_norm : ‖T‖ ≤ Γ) {B₀ : Finset DyadicIdx} (hB₀_sub : B₀ ⊆ dyadicLevel (n ⟨k, by omega⟩))
    (hB₀_card : B₀.card = 2 ^ (n ⟨k, by omega⟩ - k)) :
    ∃ θ₀ : SignCube B₀,
      let B_L := subLevelPos B₀ (n ⟨k + 1, hk⟩) θ₀; let B_R := subLevelNeg B₀ (n ⟨k + 1, hk⟩) θ₀
      B_L ⊆ dyadicLevel (n ⟨k + 1, hk⟩) ∧ B_R ⊆ dyadicLevel (n ⟨k + 1, hk⟩) ∧
      B_L.card = 2 ^ (n ⟨k + 1, hk⟩ - (k + 1)) ∧ B_R.card = 2 ^ (n ⟨k + 1, hk⟩ - (k + 1)) ∧
      (∀ (j : ℕ) (hj : k + 1 ≤ j ∧ j < m),
        |levelUnionAvgSeq (haarDiagEntryFinTotal hM T) B_L (n ⟨j, hj.2⟩) -
          levelUnionAvgSeq (haarDiagEntryFinTotal hM T) B₀ (n ⟨j, hj.2⟩)| < ε / (4 * m) ∧
        |levelUnionAvgSeq (haarDiagEntryFinTotal hM T) B_R (n ⟨j, hj.2⟩) -
          levelUnionAvgSeq (haarDiagEntryFinTotal hM T) B₀ (n ⟨j, hj.2⟩)| < ε / (4 * m)) := by
  have hnk_ge : x + k ≤ n ⟨k, by omega⟩ := by
    have := strictMono_add_le hn_mono (by omega : k < m); omega
  let Sidx : Finset (Fin m) := Finset.univ.filter fun j ↦ k + 1 ≤ j.1
  let badPos (j : Fin m) : Set (SignCube B₀) :=
    {θ | ε / (4 * m) ≤ |lambdaPosFin hM T B₀ (n j) θ -
      levelUnionAvgSeq (haarDiagEntryFinTotal hM T) B₀ (n j)|}
  let badNeg (j : Fin m) : Set (SignCube B₀) :=
    {θ | ε / (4 * m) ≤ |lambdaNegFin hM T B₀ (n j) θ -
      levelUnionAvgSeq (haarDiagEntryFinTotal hM T) B₀ (n j)|}
  obtain ⟨θ₀, hθ₀⟩ := exists_signCube_avoid_bad Sidx badPos badNeg
    (good_sign_card_lt hΓ hε hx_pow Sidx (by omega))
    fun j hj ↦ good_sign_half_bad_le hp hM hε hn_mono hn_lt hT_diag hT_norm (by omega) hB₀_sub
      hB₀_card hnk_ge (Finset.mem_filter.mp hj).2
  have hnk_lt : n ⟨k, by omega⟩ < n ⟨k + 1, hk⟩ := hn_mono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
  refine ⟨θ₀, fun J hJ ↦ (mem_subLevelPos.1 hJ).1, fun J hJ ↦ (mem_subLevelNeg.1 hJ).1,
    by rw [card_subLevelPos hB₀_sub hnk_lt θ₀, hB₀_card, ← pow_add]; congr 1; omega,
    by rw [card_subLevelNeg hB₀_sub hnk_lt θ₀, hB₀_card, ← pow_add]; congr 1; omega, fun j hj ↦ ?_⟩
  have hj_mem : (⟨j, hj.2⟩ : Fin m) ∈ Sidx := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.1⟩
  have hjk : (⟨k + 1, hk⟩ : Fin m) ≤ ⟨j, hj.2⟩ := Fin.mk_le_mk.2 hj.1
  have hsubP := subLevelUnion_subLevelHalf_eq hB₀_sub hnk_lt (hn_mono.monotone hjk) θ₀ true
  have hsubN := subLevelUnion_subLevelHalf_eq hB₀_sub hnk_lt (hn_mono.monotone hjk) θ₀ false
  simp only [↓reduceIte, Bool.false_eq_true] at hsubP hsubN
  have hP : levelUnionAvgSeq (haarDiagEntryFinTotal hM T) (subLevelPos B₀ (n ⟨k + 1, hk⟩) θ₀)
      (n ⟨j, hj.2⟩) = lambdaPosFin hM T B₀ (n ⟨j, hj.2⟩) θ₀ :=
    congrArg (fun s : Finset DyadicIdx ↦ (s.card : ℝ)⁻¹ * ∑ J ∈ s,
      haarDiagEntryFinTotal hM T J) hsubP
  have hN : levelUnionAvgSeq (haarDiagEntryFinTotal hM T) (subLevelNeg B₀ (n ⟨k + 1, hk⟩) θ₀)
      (n ⟨j, hj.2⟩) = lambdaNegFin hM T B₀ (n ⟨j, hj.2⟩) θ₀ :=
    congrArg (fun s : Finset DyadicIdx ↦ (s.card : ℝ)⁻¹ * ∑ J ∈ s,
      haarDiagEntryFinTotal hM T J) hsubN
  rw [hP, hN]; exact ⟨not_le.1 (hθ₀ _ hj_mem).1, not_le.1 (hθ₀ _ hj_mem).2⟩

private theorem levelUnionAvgSeq_dyadicLevel {d : DyadicIdx → ℝ} {a b : ℕ} (hab : a ≤ b) :
    levelUnionAvgSeq d (dyadicLevel a) b =
      ((dyadicLevel b).card : ℝ)⁻¹ * ∑ J ∈ dyadicLevel b, d J :=
  congrArg (fun s : Finset DyadicIdx ↦ (s.card : ℝ)⁻¹ * ∑ J ∈ s, d J) <| by
    ext J; rw [mem_subLevelUnion]; refine ⟨fun h ↦ h.1, fun hJb ↦ ⟨hJb, ?_⟩⟩
    obtain ⟨t, ht⟩ := J.toSet_nonempty
    exact ⟨⟨a, cellIdx (2 ^ a) t, cellIdx_lt (Nat.two_pow_pos a) t⟩, mem_dyadicLevel.2 rfl,
      toSet_subset_of_inter (by rw [mem_dyadicLevel.1 hJb]; exact hab) ht
        (DyadicIdx.mem_toSet_iff_cellIdx.2 rfl)⟩

private theorem build_stabilized_tree {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {m M x : ℕ} (hM : 1 ≤ M) (hm : 2 ≤ m) {Γ ε : ℝ} (hΓ : 0 < Γ) (hε : 0 < ε)
    (hx_pow : 32 * (m : ℝ) ^ 3 * (Γ / ε) ^ 2 * (2 : ℝ) ^ (-(x : ℤ)) < 1)
    {n : Fin m → ℕ} (hn_mono : StrictMono n) (hx_n0 : x ≤ n ⟨0, by omega⟩) (hn_lt : ∀ i, n i < M)
    {T : lpFinZero p M →L[ℝ] lpFinZero p M} (hT_diag : IsHaarDiagonalFin p hM T)
    (hT_norm : ‖T‖ ≤ Γ) :
    ∃ (B : DyadicIdx → Finset DyadicIdx) (σ : DyadicIdx → DyadicIdx → Bool),
      B DyadicIdx.root = dyadicLevel (n ⟨0, by omega⟩) ∧
      (∀ (I : DyadicIdx) (hI : I.level < m),
        B I ⊆ dyadicLevel (n ⟨I.level, hI⟩) ∧ (B I).card = 2 ^ (n ⟨I.level, hI⟩ - I.level) ∧
        |levelUnionAvgSeq (haarDiagEntryFinTotal hM T) (B I) (n ⟨I.level, hI⟩) -
          ((dyadicLevel (n ⟨I.level, hI⟩)).card : ℝ)⁻¹ *
            ∑ J ∈ dyadicLevel (n ⟨I.level, hI⟩), haarDiagEntryFinTotal hM T J| ≤
          (I.level : ℝ) * (ε / (4 * m))) ∧
      (∀ (I : DyadicIdx) (hI : I.level + 1 < m),
        B I.left = subLevelPos (B I) (n ⟨I.level + 1, hI⟩) (fun J ↦ σ I J.1) ∧
        B I.right = subLevelNeg (B I) (n ⟨I.level + 1, hI⟩) (fun J ↦ σ I J.1)) := by
  let d := haarDiagEntryFinTotal hM T
  let lvlAvg (k : ℕ) : ℝ := ((dyadicLevel k).card : ℝ)⁻¹ * ∑ J ∈ dyadicLevel k, d J
  let Inv (k : ℕ) (B : DyadicIdx → Finset DyadicIdx) (σ : DyadicIdx → DyadicIdx → Bool) : Prop :=
    B DyadicIdx.root = dyadicLevel (n ⟨0, by omega⟩) ∧
    (∀ (I : DyadicIdx) (_ : I.level ≤ k) (hIm : I.level < m), B I ⊆ dyadicLevel (n ⟨I.level, hIm⟩) ∧
      (B I).card = 2 ^ (n ⟨I.level, hIm⟩ - I.level) ∧ ∀ (j : ℕ) (hj : I.level ≤ j ∧ j < m),
        |levelUnionAvgSeq d (B I) (n ⟨j, hj.2⟩) - lvlAvg (n ⟨j, hj.2⟩)| ≤
          (I.level : ℝ) * (ε / (4 * m))) ∧
    (∀ (I : DyadicIdx) (_ : I.level < k) (hIm : I.level + 1 < m),
      B I.left = subLevelPos (B I) (n ⟨I.level + 1, hIm⟩) (fun J ↦ σ I J.1) ∧
      B I.right = subLevelNeg (B I) (n ⟨I.level + 1, hIm⟩) (fun J ↦ σ I J.1))
  have hstep : ∀ k : ℕ, ∃ B σ, Inv k B σ := by
    intro k; induction k with
    | zero =>
      refine ⟨fun _ ↦ dyadicLevel (n ⟨0, by omega⟩), fun _ _ ↦ true, rfl, ?_, fun _ h _ ↦ by omega⟩
      intro I hI0 hIm; have hl : I.level = 0 := Nat.eq_zero_of_le_zero hI0
      refine ⟨by simp [hl], by simp [hl, card_dyadicLevel], fun j hj ↦ ?_⟩
      have heq := levelUnionAvgSeq_dyadicLevel (d := d)
        (hn_mono.monotone (Fin.mk_le_mk.2 (Nat.zero_le j) : (⟨0, by omega⟩ : Fin m) ≤ ⟨j, hj.2⟩))
      simp only [hl, Nat.cast_zero, zero_mul] at heq ⊢; rw [heq, sub_self, abs_zero]
    | succ k ih =>
      obtain ⟨B, σ, hroot, hinv, hch⟩ := ih
      by_cases hk : k + 1 < m
      · let h_choice (I : DyadicIdx) (hI : I ∈ dyadicLevel k) :=
          have hIl : I.level = k := mem_dyadicLevel.1 hI
          have hBinv := hinv I (by omega) (by omega)
          exists_good_sign_step hp hM hk hΓ hε hx_pow hn_mono hx_n0 hn_lt hT_diag hT_norm
            (by simpa [hIl] using hBinv.1) (by simpa [hIl] using hBinv.2.1)
        let θ_map : ∀ I : DyadicIdx, SignCube (B I) := fun I ↦
          if hI : I ∈ dyadicLevel k then (h_choice I hI).choose else fun _ ↦ true
        let σ' : DyadicIdx → DyadicIdx → Bool := fun I J ↦
          if I.level = k then (if hJ : J ∈ B I then θ_map I ⟨J, hJ⟩ else false) else σ I J
        let B' : DyadicIdx → Finset DyadicIdx := fun L ↦
          if hL : L.level = k + 1 then let P := L.parent (fun h ↦ by rw [h] at hL; simp at hL)
            if L.pos % 2 = 0 then subLevelPos (B P) (n ⟨k + 1, hk⟩) (fun J ↦ σ' P J.1)
            else subLevelNeg (B P) (n ⟨k + 1, hk⟩) (fun J ↦ σ' P J.1)
          else B L
        have hσ'_eq {I : DyadicIdx} (hI : I ∈ dyadicLevel k) :
            (fun J : B I ↦ σ' I J.1) = θ_map I := funext fun J ↦ by
          dsimp only [σ']; rw [ite_eq_left (mem_dyadicLevel.1 hI), dite_eq_left J.2]
        have hB'_old {I : DyadicIdx} (hI : I.level ≤ k) : B' I = B I := dite_eq_right (by omega)
        have hB'_left {I : DyadicIdx} (hI : I.level = k) :
            B' I.left = subLevelPos (B I) (n ⟨k + 1, hk⟩) (θ_map I) := by
          dsimp only [B']; rw [dite_eq_left (by simp [hI]),
            ite_eq_left (by simp [DyadicIdx.left_pos]), DyadicIdx.parent_left,
            hσ'_eq (mem_dyadicLevel.2 hI)]
        have hB'_right {I : DyadicIdx} (hI : I.level = k) :
            B' I.right = subLevelNeg (B I) (n ⟨k + 1, hk⟩) (θ_map I) := by
          dsimp only [B']; rw [dite_eq_left (by simp [hI]),
            ite_eq_right (by simp [DyadicIdx.right_pos]), DyadicIdx.parent_right,
            hσ'_eq (mem_dyadicLevel.2 hI)]
        refine ⟨B', σ', @hB'_old DyadicIdx.root (Nat.zero_le k) ▸ hroot, fun L hLk1 hLm ↦ ?_, ?_⟩
        · rcases lt_or_eq_of_le hLk1 with hLk | hLk
          · rw [@hB'_old L (Nat.le_of_lt_succ hLk)]; exact hinv L (Nat.le_of_lt_succ hLk) hLm
          · have hL_ne : L ≠ DyadicIdx.root := fun h ↦ by rw [h] at hLk; simp at hLk
            let P := L.parent hL_ne; obtain ⟨hPk, hLR⟩ := eq_left_or_right_parent hL_ne
            have hPk' : P.level = k := by change (L.parent hL_ne).level = k; rw [hPk, hLk]; simp
            have hPmem : P ∈ dyadicLevel k := mem_dyadicLevel.2 hPk'
            have hspec := (h_choice P hPmem).choose_spec
            have hθ : θ_map P = (h_choice P hPmem).choose := dite_eq_left hPmem
            have hidx : (⟨L.level, hLm⟩ : Fin m) = ⟨k + 1, hk⟩ := Fin.ext hLk
            have htri {B_next : Finset DyadicIdx}
                (hnext : ∀ (j : ℕ) (hj : k + 1 ≤ j ∧ j < m),
                  |levelUnionAvgSeq d B_next (n ⟨j, hj.2⟩) -
                    levelUnionAvgSeq d (B P) (n ⟨j, hj.2⟩)| < ε / (4 * m))
                (j : ℕ) (hj : L.level ≤ j ∧ j < m) :
                |levelUnionAvgSeq d B_next (n ⟨j, hj.2⟩) - lvlAvg (n ⟨j, hj.2⟩)| ≤
                  (L.level : ℝ) * (ε / (4 * m)) := by
              have hprev : |levelUnionAvgSeq d (B P) (n ⟨j, hj.2⟩) - lvlAvg (n ⟨j, hj.2⟩)| ≤
                  (k : ℝ) * (ε / (4 * m)) :=
                (hinv P (le_of_eq hPk') (by omega)).2.2 j (by omega) |>.trans_eq (by rw [hPk'])
              exact (abs_sub_le _ (levelUnionAvgSeq d (B P) (n ⟨j, hj.2⟩)) _).trans
                ((add_le_add (hnext j (by omega)).le hprev).trans_eq
                  (by rw [show (L.level : ℝ) = (k : ℝ) + 1 from by exact_mod_cast hLk]; ring))
            rcases hLR with ⟨_, hLeq⟩ | ⟨_, hLeq⟩
            · rw [show B' L = subLevelPos (B P) (n ⟨k + 1, hk⟩) (h_choice P hPmem).choose by
                rw [hLeq, hB'_left hPk', hθ]]
              exact ⟨by rw [hidx]; exact hspec.1, by rw [hidx, hLk]; exact hspec.2.2.1,
                fun j hj ↦ htri (fun j' hj' ↦ (hspec.2.2.2.2 j' hj').1) j hj⟩
            · rw [show B' L = subLevelNeg (B P) (n ⟨k + 1, hk⟩) (h_choice P hPmem).choose by
                rw [hLeq, hB'_right hPk', hθ]]
              exact ⟨by rw [hidx]; exact hspec.2.1, by rw [hidx, hLk]; exact hspec.2.2.2.1,
                fun j hj ↦ htri (fun j' hj' ↦ (hspec.2.2.2.2 j' hj').2) j hj⟩
        · intro I hIk hIm
          rcases Nat.lt_succ_iff.1 hIk |> lt_or_eq_of_le with hIlt | hIeq
          · have hσ_eq : (fun J : B I ↦ σ' I J.1) = fun J : B I ↦ σ I J.1 := funext fun J ↦ by
              dsimp only [σ']; exact ite_eq_right (Nat.ne_of_lt hIlt)
            rw [@hB'_old I.left (by simp; omega), @hB'_old I.right (by simp; omega),
              @hB'_old I (by omega), hσ_eq]; exact hch I hIlt hIm
          · have hk_eq : (⟨I.level + 1, hIm⟩ : Fin m) = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
            rw [hB'_left hIeq, hB'_right hIeq, hk_eq, @hB'_old I (by omega),
              hσ'_eq (mem_dyadicLevel.2 hIeq)]; exact ⟨rfl, rfl⟩
      · exact ⟨B, σ, hroot, fun I _ hIm ↦ hinv I (by omega) hIm, fun I _ hIm ↦ hch I (by omega) hIm⟩
  obtain ⟨B, σ, hroot, hinv, hch⟩ := hstep (m - 1)
  exact ⟨B, σ, hroot, fun I hIm ↦ let h := hinv I (by omega) hIm
    ⟨h.1, h.2.1, h.2.2 I.level ⟨le_rfl, hIm⟩⟩, fun I hIm ↦ hch I (by omega) hIm⟩

private theorem iUnion_dyadicLevel_toSet (k : ℕ) : (⋃ J ∈ dyadicLevel k, J.toSet) = Set.univ := by
  ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨⟨k, cellIdx (2 ^ k) t, cellIdx_lt (Nat.two_pow_pos k) t⟩, mem_dyadicLevel.2 rfl,
    DyadicIdx.mem_toSet_iff_cellIdx.2 rfl⟩

private theorem disjoint_gamma_and_union {l : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel l) (θ : SignCube B) :
    Disjoint (gammaPos B θ) (gammaNeg B θ) ∧ gammaPos B θ ∪ gammaNeg B θ = ⋃ K ∈ B, K.toSet := by
  refine ⟨Set.disjoint_left.2 fun t h1 h2 ↦ by
      change randHaarBlock B θ t = 1 at h1; change randHaarBlock B θ t = -1 at h2; linarith, ?_⟩
  ext t; simp only [Set.mem_union, Set.mem_iUnion, exists_prop]; refine ⟨?_, ?_⟩
  · rintro (h | h) <;>
    · by_contra hnone; push Not at hnone
      have hz := randHaarBlock_eq_zero_of_notMem θ hnone
      change randHaarBlock B θ t = _ at h; linarith
  · rintro ⟨K, hKB, htK⟩
    change randHaarBlock B θ t = 1 ∨ randHaarBlock B θ t = -1
    rw [randHaarBlock_eq_of_mem hB θ (K := ⟨K, hKB⟩) htK]; rw [DyadicIdx.toSet_eq_union] at htK
    rcases htK with htL | htR
    · rw [DyadicIdx.haarFun_eq_one_of_mem_left htL, mul_one]; cases θ ⟨K, hKB⟩ <;> simp
    · rw [DyadicIdx.haarFun_eq_neg_one_of_mem_right htR]; cases θ ⟨K, hKB⟩ <;> simp

private theorem volume_gamma_half {l k : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel l)
    (hBcard : B.card = 2 ^ (l - k)) (hkl : k ≤ l) (θ : SignCube B) (s : Bool) :
    volume (if s then gammaPos B θ else gammaNeg B θ) = ((2 ^ (k + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsub : (if s then subLevelPos B (l + 1) θ else subLevelNeg B (l + 1) θ) ⊆
      dyadicLevel (l + 1) := by
    cases s <;> intro J hJ <;> [exact (mem_subLevelNeg.1 hJ).1; exact (mem_subLevelPos.1 hJ).1]
  have hcard : (if s then subLevelPos B (l + 1) θ else subLevelNeg B (l + 1) θ).card =
      2 ^ (l - k) := by
    cases s <;> simp [card_subLevelNeg hB (Nat.lt_succ_self l) θ,
      card_subLevelPos hB (Nat.lt_succ_self l) θ, hBcard]
  have hreal : volume.real (if s then gammaPos B θ else gammaNeg B θ) =
      ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
    rw [gamma_eq_biUnion_subLevel hB (Nat.lt_succ_self l) θ s, measureReal_biUnion_toSet hsub,
      hcard, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ) ^ (l + 1) = (2 : ℝ) ^ (l - k) * (2 : ℝ) ^ (k + 1) by
        rw [← pow_add]; congr 1; omega,
      mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [← ENNReal.ofReal_toReal (measure_ne_top volume _), ← measureReal_def, hreal,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

private theorem identDistrib_stabilized_tree {m : ℕ} (hm : 2 ≤ m)
    {n : Fin m → ℕ} (hn_mono : StrictMono n)
    {B : DyadicIdx → Finset DyadicIdx} {σ : DyadicIdx → DyadicIdx → Bool}
    (hroot : B DyadicIdx.root = dyadicLevel (n ⟨0, by omega⟩))
    (hB_sub : ∀ (I : DyadicIdx) (hI : I.level < m), B I ⊆ dyadicLevel (n ⟨I.level, hI⟩))
    (hB_card : ∀ (I : DyadicIdx) (hI : I.level < m), (B I).card = 2 ^ (n ⟨I.level, hI⟩ - I.level))
    (hch : ∀ (I : DyadicIdx) (hI : I.level + 1 < m),
      B I.left = subLevelPos (B I) (n ⟨I.level + 1, hI⟩) (fun J ↦ σ I J.1) ∧
      B I.right = subLevelNeg (B I) (n ⟨I.level + 1, hI⟩) (fun J ↦ σ I J.1)) :
    IdentDistrib (fun (t : unitInterval) (I : dyadicUpTo (m - 1)) ↦ I.1.haarFun t)
      (fun (t : unitInterval) (I : dyadicUpTo (m - 1)) ↦
        randHaarBlock (B I.1) (fun J ↦ σ I.1 J.1) t) volume volume ∧
    (∀ I₁ ∈ dyadicUpTo (m - 1), ∀ I₂ ∈ dyadicUpTo (m - 1),
      I₁ ≠ I₂ → Disjoint (B I₁) (B I₂)) := by
  let θ : ∀ I : DyadicIdx, SignCube (B I) := fun I J ↦ σ I J.1
  let S : DyadicIdx → Set unitInterval := fun I ↦ if I.level < m then ⋃ J ∈ B I, J.toSet
    else if hIm : I.level = m then let P := I.parent (fun h ↦ by simp [h] at hIm; omega)
      if I.pos % 2 = 0 then gammaPos (B P) (θ P) else gammaNeg (B P) (θ P)
    else ∅
  have hS_lt {I : DyadicIdx} (hI : I.level < m) : S I = ⋃ J ∈ B I, J.toSet := ite_eq_left hI
  have hS_left {I : DyadicIdx} (hI : I.level < m) : S I.left = gammaPos (B I) (θ I) := by
    by_cases hI1 : I.level + 1 < m
    · rw [hS_lt (by rw [DyadicIdx.left_level]; exact hI1), (hch I hI1).1]
      exact (gamma_eq_biUnion_subLevel (hB_sub I hI) (hn_mono (by simp)) (θ I) true).symm
    · dsimp only [S]; rw [ite_eq_right (by simp; omega), dite_eq_left (by simp; omega),
        ite_eq_left (by simp [DyadicIdx.left_pos]), DyadicIdx.parent_left]
  have hS_right {I : DyadicIdx} (hI : I.level < m) : S I.right = gammaNeg (B I) (θ I) := by
    by_cases hI1 : I.level + 1 < m
    · rw [hS_lt (by rw [DyadicIdx.right_level]; exact hI1), (hch I hI1).2]
      exact (gamma_eq_biUnion_subLevel (hB_sub I hI) (hn_mono (by simp)) (θ I) false).symm
    · dsimp only [S]; rw [ite_eq_right (by simp; omega), dite_eq_left (by simp; omega),
        ite_eq_right (by simp [DyadicIdx.right_pos]), DyadicIdx.parent_right]
  have hS_split {I : DyadicIdx} (hI : I.level < m) :
      Disjoint (S I.left) (S I.right) ∧ S I.left ∪ S I.right = S I := by
    rw [hS_left hI, hS_right hI, hS_lt hI]; exact disjoint_gamma_and_union (hB_sub I hI) (θ I)
  have hS_lvl : ∀ k ≤ m, (dyadicLevel k : Set DyadicIdx).PairwiseDisjoint S ∧
      (⋃ K ∈ dyadicLevel k, S K) = Set.univ := by
    intro k hk; induction k with
    | zero =>
      refine ⟨fun I₁ h₁ I₂ h₂ hne ↦ absurd (DyadicIdx.ext
          ((mem_dyadicLevel.1 h₁).trans (mem_dyadicLevel.1 h₂).symm) (by
            have := I₁.pos_lt; have := I₂.pos_lt
            rw [mem_dyadicLevel.1 h₁] at *; rw [mem_dyadicLevel.1 h₂] at *; omega)) hne,
        by ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
           exact ⟨DyadicIdx.root, mem_dyadicLevel.2 rfl, by
             rw [hS_lt (by simp; omega), hroot, iUnion_dyadicLevel_toSet]; trivial⟩⟩
    | succ k ih =>
      obtain ⟨hdisj, huniv⟩ := ih (by omega)
      have hpar {L : DyadicIdx} (hL : L ∈ dyadicLevel (k + 1)) :
          let P := L.parent (fun h ↦ by have := mem_dyadicLevel.1 hL; rw [h] at this; simp at this)
          P ∈ dyadicLevel k ∧ (L = P.left ∨ L = P.right) := by
        have hLk := mem_dyadicLevel.1 hL
        have h := eq_left_or_right_parent (L := L) (fun h ↦ by rw [h] at hLk; simp at hLk)
        exact ⟨mem_dyadicLevel.2 (by rw [h.1, hLk]; simp),
          h.2.elim (fun h1 ↦ Or.inl h1.2) (fun h2 ↦ Or.inr h2.2)⟩
      refine ⟨fun I₁ h₁ I₂ h₂ hne ↦ ?_, by
        ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨P, hPk, htP⟩ := Set.mem_iUnion₂.1 (huniv.symm ▸ Set.mem_univ t)
        rw [← (hS_split (by rw [mem_dyadicLevel.1 hPk]; omega)).2] at htP
        exact htP.elim
          (fun hL ↦ ⟨P.left, mem_dyadicLevel.2 (by rw [DyadicIdx.left_level,
            mem_dyadicLevel.1 hPk]), hL⟩)
          (fun hR ↦ ⟨P.right, mem_dyadicLevel.2 (by rw [DyadicIdx.right_level,
            mem_dyadicLevel.1 hPk]), hR⟩)⟩
      obtain ⟨hP₁, hLR₁⟩ := hpar h₁; obtain ⟨hP₂, hLR₂⟩ := hpar h₂
      set P₁ := I₁.parent _; set P₂ := I₂.parent _
      by_cases hPe : P₁ = P₂
      · have hs := (hS_split (by rw [mem_dyadicLevel.1 hP₂]; omega)).1
        rcases hLR₁ with h1 | h1 <;> rcases hLR₂ with h2 | h2 <;>
          [exact absurd (h1.trans (by rw [hPe, ← h2])) hne; (rw [h1, h2, hPe]; exact hs);
           (rw [h1, h2, hPe]; exact hs.symm); exact absurd (h1.trans (by rw [hPe, ← h2])) hne]
      · have hsub {L P : DyadicIdx} (hPk : P ∈ dyadicLevel k) (hLR : L = P.left ∨ L = P.right) :
            S L ⊆ S P := by
          rw [← (hS_split (I := P) (by rw [mem_dyadicLevel.1 hPk]; omega)).2]
          rcases hLR with h | h <;> rw [h]
          · exact Set.subset_union_left
          · exact Set.subset_union_right
        exact (hdisj hP₁ hP₂ hPe).mono (hsub hP₁ hLR₁) (hsub hP₂ hLR₂)
  have hS_desc : ∀ (d : ℕ) (I K : DyadicIdx), I.level + d = m → K ∈ dyadicLevel m →
      ∀ t ∈ S K, (t ∈ S I ↔ K.IsDescendantOf I) := by
    intro d; induction d with
    | zero =>
      intro I K hIm hKm t htK
      have hIK_lev : I.level = K.level := by rw [mem_dyadicLevel.1 hKm]; omega
      refine ⟨fun htI ↦ ?_, fun ⟨_, hdiv⟩ ↦ ?_⟩
      · by_cases hIK : I = K
        · subst hIK; exact ⟨le_rfl, by simp⟩
        · exact absurd htI (Set.disjoint_right.1
            ((hS_lvl m le_rfl).1 (mem_dyadicLevel.2 (by omega)) hKm hIK) htK)
      · rwa [DyadicIdx.ext hIK_lev (by
          rw [hIK_lev, Nat.sub_self, pow_zero, Nat.div_one] at hdiv; exact hdiv.symm)]
    | succ d ih =>
      intro I K hIm hKm t htK
      have hpart := (card_descendants_at_level (mem_dyadicLevel.2 rfl : I ∈ dyadicLevel I.level)
        (by omega : I.level < m)).2.2.2
      have hdesc_iff : K.IsDescendantOf I ↔ K.IsDescendantOf I.left ∨ K.IsDescendantOf I.right := by
        simpa only [mem_dyadicDescendants, hKm, mem_dyadicLevel.1 hKm, true_and,
          DyadicIdx.toSet_subset_iff] using (by rw [← hpart, Finset.mem_union] :
          K ∈ dyadicDescendants I m ↔
            K ∈ dyadicDescendants I.left m ∨ K ∈ dyadicDescendants I.right m)
      rw [← (hS_split (by omega)).2, Set.mem_union, hdesc_iff,
        ih I.left K (by simp; omega) hKm t htK, ih I.right K (by simp; omega) hKm t htK]
  have hdisj_B (I : DyadicIdx) (hI : I ∈ dyadicUpTo (m - 1)) (K : DyadicIdx)
      (hK : K ∈ dyadicUpTo (m - 1)) (hIK : I ≠ K) : Disjoint (B I) (B K) := by
    have hIm : I.level < m := by rw [mem_dyadicUpTo] at hI; omega
    have hKm : K.level < m := by rw [mem_dyadicUpTo] at hK; omega
    rw [Finset.disjoint_left]; intro J hJI hJK; by_cases hlev : I.level = K.level
    · obtain ⟨t, htJ⟩ := J.toSet_nonempty
      exact Set.disjoint_left.1 ((hS_lvl I.level (by omega)).1 (mem_dyadicLevel.2 rfl)
          (mem_dyadicLevel.2 hlev.symm) hIK)
        (hS_lt hIm ▸ Set.mem_biUnion hJI htJ) (hS_lt hKm ▸ Set.mem_biUnion hJK htJ)
    · exact hlev (congrArg Fin.val (hn_mono.injective
        ((mem_dyadicLevel.1 (hB_sub I hIm hJI)).symm.trans (mem_dyadicLevel.1 (hB_sub K hKm hJK)))))
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  let atom₁ : unitInterval → Fin (2 ^ m) := cellFin (2 ^ m)
  have hex_atom (t : unitInterval) : ∃ r : Fin (2 ^ m), t ∈ S ⟨m, r.1, r.2⟩ := by
    obtain ⟨K, hKm, htK⟩ := Set.mem_iUnion₂.1 ((hS_lvl m le_rfl).2.symm ▸ Set.mem_univ t)
    exact ⟨⟨K.pos, (mem_dyadicLevel.1 hKm) ▸ K.pos_lt⟩,
      (DyadicIdx.ext (mem_dyadicLevel.1 hKm) rfl : K = ⟨m, K.pos, _⟩) ▸ htK⟩
  let atom₂ : unitInterval → Fin (2 ^ m) := fun t ↦ (hex_atom t).choose
  have hatom₂_mem (t : unitInterval) : t ∈ S ⟨m, (atom₂ t).1, (atom₂ t).2⟩ :=
    (hex_atom t).choose_spec
  have hatom₂_pre (r : Fin (2 ^ m)) : atom₂ ⁻¹' {r} = S ⟨m, r.1, r.2⟩ := by
    ext t; refine ⟨fun hr ↦ hr ▸ hatom₂_mem t, fun ht ↦ ?_⟩; by_contra hne
    exact Set.disjoint_left.1 ((hS_lvl m le_rfl).1 (mem_dyadicLevel.2 rfl) (mem_dyadicLevel.2 rfl)
      (fun heq ↦ hne (Fin.ext (congrArg DyadicIdx.pos heq)))) (hatom₂_mem t) ht
  have hS_meas_vol (r : Fin (2 ^ m)) :
      MeasurableSet (S ⟨m, r.1, r.2⟩) ∧ volume (S ⟨m, r.1, r.2⟩) = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
    let K : DyadicIdx := ⟨m, r.1, r.2⟩
    let P := K.parent (fun h ↦ by have := congrArg DyadicIdx.level h; simp [K] at this; omega)
    have hP_lt : P.level < m := by change m - 1 < m; omega
    rw [show S K = if K.pos % 2 = 0 then gammaPos (B P) (θ P) else gammaNeg (B P) (θ P) by
      dsimp only [S]; rw [ite_eq_right (by simp [K]), dite_eq_left (by simp [K])]]
    refine ⟨by split_ifs <;> exact (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul (measurable_haarFun _)) (measurableSet_singleton _), ?_⟩
    have hvol := volume_gamma_half (hB_sub P hP_lt) (hB_card P hP_lt)
      (by have := strictMono_add_le hn_mono hP_lt; omega) (θ P) (decide (K.pos % 2 = 0))
    rw [show P.level + 1 = m by change (m - 1) + 1 = m; omega] at hvol
    cases hmod : decide (K.pos % 2 = 0) <;> simp_all
  have hatom_id : IdentDistrib atom₁ atom₂ volume volume := by
    have hm2 : Measurable atom₂ := measurable_to_countable' fun r ↦ hatom₂_pre r ▸ (hS_meas_vol r).1
    refine ⟨measurable_cellFin.aemeasurable, hm2.aemeasurable, Measure.ext_of_singleton fun r ↦ ?_⟩
    rw [Measure.map_apply measurable_cellFin (measurableSet_singleton r),
      Measure.map_apply hm2 (measurableSet_singleton r), hatom₂_pre r, (hS_meas_vol r).2,
      preimage_cellFin_singleton, volume_preimage_cellIdx r.2]
  let Φ : Fin (2 ^ m) → dyadicUpTo (m - 1) → ℝ := fun r I ↦
    if (⟨m, r.1, r.2⟩ : DyadicIdx).IsDescendantOf I.1.left then 1
    else if (⟨m, r.1, r.2⟩ : DyadicIdx).IsDescendantOf I.1.right then -1 else 0
  have hΦ_atom₁ (t : unitInterval) (I : dyadicUpTo (m - 1)) : Φ (atom₁ t) I = I.1.haarFun t := by
    let K : DyadicIdx := ⟨m, (atom₁ t).1, (atom₁ t).2⟩
    have htK : t ∈ K.toSet := DyadicIdx.mem_toSet_iff_cellIdx.2 (coe_cellFin t).symm
    have hIm : I.1.level < m := by have := mem_dyadicUpTo.1 I.2; omega
    have hdesc (J : DyadicIdx) (hJ : J.level ≤ m) : K.IsDescendantOf J ↔ t ∈ J.toSet :=
      ⟨fun hKJ ↦ (DyadicIdx.toSet_subset_iff.2 hKJ) htK, fun htJ ↦
        DyadicIdx.toSet_subset_iff.1 (toSet_subset_of_inter (by simpa [K] using hJ) htK htJ)⟩
    dsimp only [Φ]; split_ifs with h1 h2
    · exact (DyadicIdx.haarFun_eq_one_of_mem_left ((hdesc _ (by simp; omega)).1 h1)).symm
    · exact (DyadicIdx.haarFun_eq_neg_one_of_mem_right ((hdesc _ (by simp; omega)).1 h2)).symm
    · refine (DyadicIdx.haarFun_eq_zero_of_notMem fun ht ↦ ?_).symm
      rw [DyadicIdx.toSet_eq_union] at ht
      exact ht.elim (fun hL ↦ h1 ((hdesc _ (by simp; omega)).2 hL))
        (fun hR ↦ h2 ((hdesc _ (by simp; omega)).2 hR))
  have hΦ_atom₂ (t : unitInterval) (I : dyadicUpTo (m - 1)) :
      Φ (atom₂ t) I = randHaarBlock (B I.1) (θ I.1) t := by
    have hIm : I.1.level < m := by have := mem_dyadicUpTo.1 I.2; omega
    have hdescL := hS_desc (m - (I.1.level + 1)) I.1.left ⟨m, (atom₂ t).1, (atom₂ t).2⟩
      (by simp; omega) (mem_dyadicLevel.2 rfl) t (hatom₂_mem t)
    have hdescR := hS_desc (m - (I.1.level + 1)) I.1.right ⟨m, (atom₂ t).1, (atom₂ t).2⟩
      (by simp; omega) (mem_dyadicLevel.2 rfl) t (hatom₂_mem t)
    rw [hS_left hIm] at hdescL; rw [hS_right hIm] at hdescR; dsimp only [Φ]; split_ifs with h1 h2
    · exact (hdescL.2 h1 : randHaarBlock _ _ _ = 1).symm
    · exact (hdescR.2 h2 : randHaarBlock _ _ _ = -1).symm
    · refine (randHaarBlock_eq_zero_of_notMem (θ I.1) fun J hJB htJ ↦ ?_).symm
      exact ((disjoint_gamma_and_union (hB_sub I.1 hIm) (θ I.1)).2 ▸
        Set.mem_biUnion hJB htJ).elim (fun hP ↦ h1 (hdescL.1 hP)) (fun hN ↦ h2 (hdescR.1 hN))
  exact ⟨(show (fun t (I : dyadicUpTo (m - 1)) ↦ I.1.haarFun t) = Φ ∘ atom₁ from
      funext₂ fun _ _ ↦ (hΦ_atom₁ _ _).symm) ▸
    (show (fun t (I : dyadicUpTo (m - 1)) ↦ randHaarBlock (B I.1) (θ I.1) t) = Φ ∘ atom₂ from
      funext₂ fun _ _ ↦ (hΦ_atom₂ _ _).symm) ▸
    hatom_id.comp (Measurable.of_discrete : Measurable Φ), hdisj_B⟩

/-- Constructs a distributional embedding `L_p^{m,0} → L_p^{M,0}` (`1 ≤ p < ∞`, `1 ≤ m`, `1 ≤ M`)
mapping each `h_I` (`I ∈ 𝒟_{m-1}`) to `∑ J ∈ B I, σ I J • h_J`, given dyadic level containment
`B I ⊆ 𝒟_l` (`l < M`) and joint equality in distribution with `(h_I)_{I ∈ 𝒟_{m-1}}`. -/
theorem distributionalEmbedding_of_block_identDistrib (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    (B : DyadicIdx → Finset DyadicIdx) (σ : ∀ I, SignCube (B I))
    (hB_sub : ∀ I ∈ dyadicUpTo (m - 1), ∃ l < M, B I ⊆ dyadicLevel l)
    (hid_tuple : IdentDistrib (fun (t : unitInterval) (I : dyadicUpTo (m - 1)) ↦ I.1.haarFun t)
      (fun (t : unitInterval) (I : dyadicUpTo (m - 1)) ↦
        randHaarBlock (B I.1) (σ I.1) t) volume volume) :
    ∃ j : DistributionalEmbedding (ENNReal.ofReal p)
        (lpFinZero (ENNReal.ofReal p) m) (lpFinZero (ENNReal.ofReal p) M),
      ∀ (I : DyadicIdx) (hI : I ∈ dyadicUpTo (m - 1)),
        (j (haarLpFinZero (ENNReal.ofReal p) hm I hI)).1 =
          ∑ J ∈ (B I).attach, radSign (σ I J) • J.1.haarLp (ENNReal.ofReal p) := by
  let pE : ℝ≥0∞ := ENNReal.ofReal p; have hp_ne : pE ≠ ∞ := ENNReal.ofReal_ne_top
  have hbVec_mem (I : DyadicIdx) (hI : I ∈ dyadicUpTo (m - 1)) (J : B I) :
      J.1 ∈ dyadicUpTo (M - 1) := by
    obtain ⟨l, hlM, hBl⟩ := hB_sub I hI; rw [mem_dyadicUpTo, mem_dyadicLevel.1 (hBl J.2)]; omega
  let bVec : dyadicUpTo (m - 1) → lpFinZero pE M := fun I ↦
    ∑ J ∈ (B I.1).attach, radSign (σ I.1 J) • haarLpFinZero pE hM J.1 (hbVec_mem I.1 I.2 J)
  let b := haarFinZeroBasis pE hp_ne hm; let j_lin : lpFinZero pE m →ₗ[ℝ] lpFinZero pE M :=
    b.constr ℝ bVec
  have hbVec_ae (I : dyadicUpTo (m - 1)) :
      ((bVec I : lpFinZero pE M) : unitInterval → ℝ) =ᵐ[volume] randHaarBlock (B I.1) (σ I.1) := by
    rw [show (bVec I).1 = ∑ J ∈ (B I.1).attach, radSign (σ I.1 J) • J.1.haarLp pE by
      simp only [bVec, Submodule.coe_sum, SetLike.val_smul, coe_haarLpFinZero]]
    exact coeFn_finsetSum_smul (B I.1).attach (fun J ↦ radSign (σ I.1 J))
      (fun J ↦ J.1.haarLp pE) fun J ↦ J.1.coeFn_haarLp pE
  have hid_j (x : lpFinZero pE m) :
      IdentDistrib (x.1 : unitInterval → ℝ) ((j_lin x).1 : unitInterval → ℝ) volume volume := by
    let c := b.repr x
    have hx_ae : (x.1 : unitInterval → ℝ) =ᵐ[volume] fun t ↦ ∑ I, c I * I.1.haarFun t :=
      (show x.1 = ∑ I : dyadicUpTo (m - 1), c I • I.1.haarLp pE by
        conv_lhs => rw [← b.sum_repr x, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [SetLike.val_smul, haarFinZeroBasis_apply, coe_haarLpFinZero]) ▸
      coeFn_finsetSum_smul Finset.univ c _ fun I ↦ I.1.coeFn_haarLp pE
    have hj_ae : ((j_lin x).1 : unitInterval → ℝ) =ᵐ[volume]
        fun t ↦ ∑ I, c I * randHaarBlock (B I.1) (σ I.1) t :=
      (show (j_lin x).1 = ∑ I : dyadicUpTo (m - 1), c I • (bVec I).1 by
        conv_lhs => rw [← b.sum_repr x, map_sum, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [map_smul, Module.Basis.constr_basis, SetLike.val_smul]) ▸
      coeFn_finsetSum_smul Finset.univ c (fun I : dyadicUpTo (m - 1) ↦ (bVec I).1) hbVec_ae
    have hψ : Measurable (fun v : dyadicUpTo (m - 1) → ℝ ↦ ∑ I, c I * v I) := by fun_prop
    exact ((IdentDistrib.of_ae_eq (Lp.aestronglyMeasurable x.1).aemeasurable hx_ae).trans
      (hid_tuple.comp hψ)).trans (IdentDistrib.of_ae_eq (hψ.comp (Measurable.of_eval fun I ↦
        Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_haarFun _))).aemeasurable
        hj_ae.symm)
  refine ⟨⟨j_lin, hid_j⟩, fun I hI ↦ ?_⟩
  change (j_lin (haarLpFinZero pE hm I hI)).1 = _
  rw [show j_lin (haarLpFinZero pE hm I hI) = bVec ⟨I, hI⟩ from (congrArg j_lin
      (haarFinZeroBasis_apply pE hp_ne hm ⟨I, hI⟩).symm).trans (b.constr_basis ℝ bVec ⟨I, hI⟩)]
  simp only [bVec, Submodule.coe_sum, SetLike.val_smul, coe_haarLpFinZero]; rfl

private theorem orthogCompress_eq_of_proj {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X Y : Submodule ℝ (Lp ℝ p (volume : Measure unitInterval))}
    (hX : IsOrthogComplemented p 2 X) (j : DistributionalEmbedding p X Y) (T : Y →L[ℝ] Y)
    {x z : X} (hproj : (hX.of_distributionalIso j.isoRange).orthogProjLp (T (j x)).1 = (j z).1) :
    j.orthogCompress hX T x = z := by
  rw [j.orthogCompress_apply hX]; exact (congrArg j.symmRange (Subtype.ext hproj :
    (⟨_, (hX.of_distributionalIso j.isoRange).orthogProjLp_mem _⟩ : j.range) =
    ⟨(j z).1, j.mem_range.mpr ⟨z, rfl⟩⟩)).trans (j.symmRange_apply_self z)

/-- Monotonicity `L_p^{m,0} ≤ L_p^{M,0}` for `1 ≤ m ≤ M`. -/
theorem lpFinZero_mono (p : ℝ≥0∞) {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) :
    lpFinZero p m ≤ lpFinZero p M := by
  rw [lpFinZero_of_ne_zero p (by omega), lpFinZero_of_ne_zero p (by omega)]
  exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 fun I hI ↦
    mem_dyadicUpTo.2 (le_trans (mem_dyadicUpTo.1 hI) (by omega))))

private theorem integral_haarSum_mul_haarSum (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {s₁ s₂ : Finset DyadicIdx} (a : s₁ → ℝ) (c : s₂ → ℝ) :
    ∫ t, ((∑ J₁ ∈ s₁.attach, a J₁ • J₁.1.haarLp p : Lp ℝ p (volume : Measure unitInterval)) :
        unitInterval → ℝ) t *
      ((∑ J₂ ∈ s₂.attach, c J₂ • J₂.1.haarLp p : Lp ℝ p (volume : Measure unitInterval)) :
        unitInterval → ℝ) t =
      ∑ J₁ ∈ s₁.attach, ∑ J₂ ∈ s₂.attach,
        a J₁ * c J₂ * (if J₁.1 = J₂.1 then J₁.1.measure else 0) := by
  let g : Lp ℝ p (volume : Measure unitInterval) := ∑ J₂ ∈ s₂.attach, c J₂ • J₂.1.haarLp p
  have hae : (fun t ↦ ((∑ J₁ ∈ s₁.attach, a J₁ • J₁.1.haarLp p :
        Lp ℝ p (volume : Measure unitInterval)) : unitInterval → ℝ) t * (g : unitInterval → ℝ) t)
      =ᵐ[volume] fun t ↦ ∑ J₁ ∈ s₁.attach, a J₁ * (J₁.1.haarFun t * (g : unitInterval → ℝ) t) :=
    (coeFn_finsetSum_smul s₁.attach a (fun J₁ ↦ J₁.1.haarLp p) fun J₁ ↦ J₁.1.coeFn_haarLp p).mono
      fun t ht ↦ by
        dsimp only at ht ⊢; rw [ht, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [integral_congr_ae hae, integral_finsetSum s₁.attach fun J₁ _ ↦
    (bdd_mul_integrable_and_abs_le
      (show Measurable J₁.1.haarFun from measurable_haarFun _).aestronglyMeasurable
      (ae_of_all _ (abs_haarFun_le_one J₁.1)) g).1.const_mul _]
  refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
  rw [integral_const_mul, integral_haarFun_mul_sum p s₂.attach (fun J₂ ↦ J₂.1) c J₁.1,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Finite-dimensional block stabilization for Haar-diagonal operators**: given
`T : L_p^{M,0} → L_p^{M,0}` (`1 < p < ∞`, `1 ≤ m ≤ M`) with `‖T‖ ≤ Γ` and `M` above the
logarithmic threshold, produces `lam₀ ∈ 𝒜(𝒟(T))`, pairwise disjoint dyadic blocks
`(B I)_{I ∈ 𝒟_{m-1}}` each supported on a single dyadic level `< M`, signs
`σ I ∈ {-1, 1}^{B I}`, and block averages `lam_I` within `3ε / 4` of `lam₀` such that the signed
Haar blocks `(b_I)_{I ∈ 𝒟_{m-1}}` have the same joint distribution as `(h_I)_{I ∈ 𝒟_{m-1}}`. -/
theorem exists_stabilized_blocks_of_lpFinZero {p : ℝ} (_hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M)
    {Γ ε : ℝ} (hΓ : 0 < Γ) (hε : 0 < ε)
    (hM_ineq : (m : ℝ) + 6 + (m : ℝ) * (4 * Γ / ε) + 3 * Real.logb 2 m +
      2 * Real.logb 2 (Γ / ε) < M)
    (T : lpFinZero (ENNReal.ofReal p) M →L[ℝ] lpFinZero (ENNReal.ofReal p) M)
    (hT_diag : IsHaarDiagonalFin (ENNReal.ofReal p) (by omega : 1 ≤ M) T)
    (hT_norm : ‖T‖ ≤ Γ) :
    ∃ (lam₀ : ℝ) (B : DyadicIdx → Finset DyadicIdx) (σ : ∀ I, SignCube (B I))
      (lam_I : DyadicIdx → ℝ),
      lam₀ ∈ diagEntryAvgFin (by omega : 1 ≤ M) T ∧
      (∀ I ∈ dyadicUpTo (m - 1), ∃ l < M, B I ⊆ dyadicLevel l) ∧
      (∀ I₁ ∈ dyadicUpTo (m - 1), ∀ I₂ ∈ dyadicUpTo (m - 1),
        I₁ ≠ I₂ → Disjoint (B I₁) (B I₂)) ∧
      IdentDistrib (fun (t : unitInterval) (I : dyadicUpTo (m - 1)) ↦ I.1.haarFun t)
        (fun (t : unitInterval) (I : dyadicUpTo (m - 1)) ↦
          randHaarBlock (B I.1) (σ I.1) t) volume volume ∧
      (∀ I ∈ dyadicUpTo (m - 1),
        I.measure⁻¹ * ∑ J ∈ B I,
          J.measure * haarDiagEntryFinTotal (by omega : 1 ≤ M) T J = lam_I I) ∧
      (∀ I ∈ dyadicUpTo (m - 1), |lam_I I - lam₀| ≤ 3 * ε / 4) := by
  let pE : ℝ≥0∞ := ENNReal.ofReal p; have hp_ne : pE ≠ ∞ := ENNReal.ofReal_ne_top
  have hM : 1 ≤ M := (by omega); let d := haarDiagEntryFinTotal hM T
  have hd_bdd (J : DyadicIdx) (hJ : J ∈ dyadicUpTo (M - 1)) : |d J| ≤ Γ := by
    dsimp only [d]; rw [haarDiagEntryFinTotal_eq hM T hJ]
    exact (abs_haarDiagEntryFin_le_opNorm pE hM hT_diag hp_ne J hJ).trans hT_norm
  by_cases hsmall : m = 1 ∨ 4 * Γ < ε
  · have hroot_mem : DyadicIdx.root ∈ dyadicUpTo (M - 1) := by rw [mem_dyadicUpTo]; simp
    refine ⟨d DyadicIdx.root, fun I ↦ {I}, fun _ _ ↦ true, d, ⟨{DyadicIdx.root},
        Finset.singleton_nonempty _, Finset.singleton_subset_iff.2 hroot_mem, by simp [d]⟩,
      fun I hI ↦ ⟨I.level, by rw [mem_dyadicUpTo] at hI; omega,
        fun J hJ ↦ mem_dyadicLevel.2 (by rw [Finset.mem_singleton.1 hJ])⟩,
      fun _ _ _ _ hne ↦ Finset.disjoint_singleton.2 hne, ?_,
      fun I _ ↦ by rw [Finset.sum_singleton, inv_mul_cancel_left₀ I.measure_pos.ne'],
      fun I hI ↦ ?_⟩
    · have hrand : (fun (t : unitInterval) (I : dyadicUpTo (m - 1)) ↦
          randHaarBlock ({I.1} : Finset DyadicIdx) (fun _ ↦ true) t) = fun t I ↦ I.1.haarFun t :=
        funext₂ fun t I ↦ by
          rw [randHaarBlock_def, Finset.sum_attach ({I.1} : Finset DyadicIdx)
            (fun J ↦ radSign true * J.haarFun t)]
          simp
      rw [hrand]; exact IdentDistrib.refl
        (Measurable.of_eval fun I : dyadicUpTo (m - 1) ↦ by
          rw [DyadicIdx.haarFun_def]; exact measurable_haarFun _).aemeasurable
    · rcases hsmall with rfl | hεΓ
      · rw [mem_dyadicUpTo] at hI; have hl : I.level = 0 := by omega
        have hp0 : I.pos = 0 := by have := I.pos_lt; rw [hl, pow_zero] at this; omega
        rw [show I = DyadicIdx.root from DyadicIdx.ext hl hp0, sub_self, abs_zero]; positivity
      · exact (abs_sub _ _).trans (by linarith [hd_bdd I (mem_dyadicUpTo.2
          (le_trans (mem_dyadicUpTo.1 hI) (by omega))), hd_bdd DyadicIdx.root hroot_mem])
  · push Not at hsmall
    have hm2 : 2 ≤ m := (by omega); have hεΓ : ε ≤ 4 * Γ := hsmall.2
    let R : ℝ := 6 + 3 * Real.logb 2 m + 2 * Real.logb 2 (Γ / ε)
    have hR_nn : 0 ≤ R := by
      have h1 : (0 : ℝ) ≤ Real.logb 2 m := Real.logb_nonneg one_lt_two (by exact_mod_cast hm)
      have h2 : (-2 : ℝ) ≤ Real.logb 2 (Γ / ε) := (Real.logb_rpow two_pos one_lt_two.ne' :
        Real.logb 2 ((2 : ℝ) ^ (-2 : ℝ)) = -2) ▸ Real.logb_le_logb_of_le one_lt_two (by positivity)
        (by rw [show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num, div_le_div_iff₀ (by norm_num) hε]
            linarith)
      dsimp [R]; linarith
    let x : ℕ := Nat.floor R + 1
    have hx_pow : 32 * (m : ℝ) ^ 3 * (Γ / ε) ^ 2 * (2 : ℝ) ^ (-(x : ℤ)) < 1 := by
      have h2R : (2 : ℝ) ^ R = 64 * (m : ℝ) ^ 3 * (Γ / ε) ^ 2 := by
        dsimp [R]; rw [Real.rpow_add two_pos, Real.rpow_add two_pos, mul_comm 3 (Real.logb 2 m),
          Real.rpow_mul two_pos.le, mul_comm 2 (Real.logb 2 (Γ / ε)), Real.rpow_mul two_pos.le,
          Real.rpow_logb two_pos one_lt_two.ne' (by exact_mod_cast (by omega : 0 < m)),
          Real.rpow_logb two_pos one_lt_two.ne' (div_pos hΓ hε)]; norm_num
      have h2R_lt : (2 : ℝ) ^ R < (2 : ℝ) ^ (x : ℤ) := by
        simpa only [← Real.rpow_intCast, Int.cast_natCast] using Real.rpow_lt_rpow_of_exponent_lt
          one_lt_two (by exact_mod_cast Nat.lt_floor_add_one R : R < (x : ℝ))
      rw [zpow_neg, ← div_eq_mul_inv, div_lt_one (by positivity), ← zpow_natCast]
      have hm0 : 0 ≤ (m : ℝ) ^ 3 * (Γ / ε) ^ 2 := by positivity
      have h64 : 64 * (m : ℝ) ^ 3 * (Γ / ε) ^ 2 < (2 : ℝ) ^ (x : ℤ) := by
        rw [← h2R]; simpa only [← zpow_natCast] using h2R_lt
      have h32 : 32 * (m : ℝ) ^ 3 * (Γ / ε) ^ 2 ≤ 64 * (m : ℝ) ^ 3 * (Γ / ε) ^ 2 := by
        linarith
      exact h32.trans_lt h64
    have hM_pigeon : x + (Nat.floor (4 * Γ / ε) + 1) * (m - 1) < M := by
      have hx_le : (x : ℝ) ≤ R + 1 := by have := Nat.floor_le hR_nn; push_cast [x]; linarith
      have hfl : (Nat.floor (4 * Γ / ε) : ℝ) ≤ 4 * Γ / ε := Nat.floor_le (by positivity)
      refine (Nat.cast_lt (α := ℝ)).1 ?_; push_cast; rw [Nat.cast_sub hm, Nat.cast_one]
      have hmul : ((Nat.floor (4 * Γ / ε) : ℝ) + 1) * ((m : ℝ) - 1) ≤
          (4 * Γ / ε + 1) * ((m : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (by exact_mod_cast hm))
      dsimp [R] at hx_le; linarith
    let lvlAvg (k : ℕ) : ℝ := ((dyadicLevel k).card : ℝ)⁻¹ * ∑ J ∈ dyadicLevel k, d J
    have hlvl_bdd (k : ℕ) (hk : k ∈ Finset.Ico x M) : |lvlAvg k| ≤ Γ := by
      have hkM : k ≤ M - 1 := by rw [Finset.mem_Ico] at hk; omega
      have hcp : (0 : ℝ) < (dyadicLevel k).card := by rw [card_dyadicLevel]; positivity
      dsimp only [lvlAvg]; rw [abs_mul, abs_of_pos (inv_pos.2 hcp)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun J hJ ↦ hd_bdd J (mem_dyadicUpTo.2
          ((mem_dyadicLevel.1 hJ).symm ▸ hkM))) (inv_nonneg.2 hcp.le)).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcp.ne']
    obtain ⟨n, hn_mono, hn_bounds, hn_close⟩ :=
      exists_strictMono_close_levels hm2 hε hM_pigeon lvlAvg hlvl_bdd
    obtain ⟨B, σ₀, hroot, hB_inv, hch⟩ := build_stabilized_tree hp_ne hM hm2 hΓ hε hx_pow
      hn_mono (hn_bounds ⟨0, by omega⟩).1 (fun i ↦ (hn_bounds i).2) hT_diag hT_norm
    obtain ⟨hid_tuple, hdisj_B⟩ := identDistrib_stabilized_tree hm2 hn_mono hroot
      (fun I hI ↦ (hB_inv I hI).1) (fun I hI ↦ (hB_inv I hI).2.1) hch
    let σ : ∀ I, SignCube (B I) := fun I J ↦ σ₀ I J.1
    let lam₀ : ℝ := lvlAvg (n ⟨0, by omega⟩); let lam_I : DyadicIdx → ℝ := fun I ↦
      if hI : I.level < m then levelUnionAvgSeq d (B I) (n ⟨I.level, hI⟩) else 0
    refine ⟨lam₀, B, σ, lam_I, ⟨dyadicLevel (n ⟨0, by omega⟩),
        Finset.card_pos.mp (by rw [card_dyadicLevel]; exact Nat.two_pow_pos _),
        fun J hJ ↦ mem_dyadicUpTo.2 (by
          rw [mem_dyadicLevel.1 hJ]; have := (hn_bounds ⟨0, by omega⟩).2; omega), rfl⟩,
      fun I hI ↦ let hIm : I.level < m := by rw [mem_dyadicUpTo] at hI; omega
        ⟨n ⟨I.level, hIm⟩, (hn_bounds ⟨I.level, hIm⟩).2, (hB_inv I hIm).1⟩,
      hdisj_B, hid_tuple, fun I hI ↦ ?_, fun I hI ↦ ?_⟩
    · have hIm : I.level < m := by rw [mem_dyadicUpTo] at hI; omega
      have hBI := (hB_inv I hIm).1
      have hI_le : I.level ≤ n ⟨I.level, hIm⟩ := by
        have := strictMono_add_le hn_mono hIm; have := (hn_bounds ⟨0, by omega⟩).1; omega
      rw [show ∑ J ∈ B I, J.measure * d J =
            (2 : ℝ) ^ (-(n ⟨I.level, hIm⟩ : ℤ)) * ∑ J ∈ B I, d J by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J hJ ↦ by
            rw [DyadicIdx.measure_def, mem_dyadicLevel.1 (hBI hJ)],
        ← mul_assoc, DyadicIdx.measure_def, zpow_neg, inv_inv, ← zpow_add₀ two_ne_zero,
        show (I.level : ℤ) + -(n ⟨I.level, hIm⟩ : ℤ) =
          -((n ⟨I.level, hIm⟩ - I.level : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
        ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, ← (hB_inv I hIm).2.1,
        ← subLevelUnion_self_of_subset hBI]
      dsimp only [lam_I]; rw [dite_eq_left hIm]; rfl
    · have hIm : I.level < m := by rw [mem_dyadicUpTo] at hI; omega
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have h1 : |lam_I I - lvlAvg (n ⟨I.level, hIm⟩)| ≤ ε / 4 := by
        dsimp only [lam_I]; rw [dite_eq_left hIm]
        exact (hB_inv I hIm).2.2.trans ((mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hIm.le) (by positivity)).trans_eq (by field_simp))
      exact (abs_sub_le _ (lvlAvg (n ⟨I.level, hIm⟩)) _).trans
        (by linarith [hn_close ⟨I.level, hIm⟩ ⟨0, by omega⟩])

private theorem orthogCompress_haarBlock_diag {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    (T : lpFinZero (ENNReal.ofReal p) M →L[ℝ] lpFinZero (ENNReal.ofReal p) M)
    (hT_diag : IsHaarDiagonalFin (ENNReal.ofReal p) hM T)
    (B : DyadicIdx → Finset DyadicIdx) (σ : ∀ I, SignCube (B I))
    (hB_sub : ∀ I ∈ dyadicUpTo (m - 1), ∃ l < M, B I ⊆ dyadicLevel l)
    (hdisj_B : ∀ I₁ ∈ dyadicUpTo (m - 1), ∀ I₂ ∈ dyadicUpTo (m - 1),
      I₁ ≠ I₂ → Disjoint (B I₁) (B I₂))
    (lam_I : DyadicIdx → ℝ) (hlam_eq : ∀ I ∈ dyadicUpTo (m - 1),
      I.measure⁻¹ * ∑ J ∈ B I, J.measure * haarDiagEntryFinTotal hM T J = lam_I I)
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (lpFinZero (ENNReal.ofReal p) m) (lpFinZero (ENNReal.ofReal p) M))
    (hj_apply : ∀ (I : DyadicIdx) (hI : I ∈ dyadicUpTo (m - 1)),
      (j (haarLpFinZero (ENNReal.ofReal p) hm I hI)).1 =
        ∑ J ∈ (B I).attach, radSign (σ I J) • J.1.haarLp (ENNReal.ofReal p))
    (I : DyadicIdx) (hI : I ∈ dyadicUpTo (m - 1)) :
    j.orthogCompress (isOrthogComplemented_lpFinZero (ENNReal.ofReal p) ENNReal.ofReal_ne_top m) T
      (haarLpFinZero (ENNReal.ofReal p) hm I hI) =
      lam_I I • haarLpFinZero (ENNReal.ofReal p) hm I hI := by
  let pE := ENNReal.ofReal p; let d := haarDiagEntryFinTotal hM T
  let hFin0 := isOrthogComplemented_lpFinZero pE ENNReal.ofReal_ne_top m
  have hJM {K : DyadicIdx} (hK : K ∈ dyadicUpTo (m - 1)) {J : DyadicIdx} (hJ : J ∈ B K) :
      J ∈ dyadicUpTo (M - 1) := by
    obtain ⟨l, _, hBl⟩ := hB_sub K hK; rw [mem_dyadicUpTo, mem_dyadicLevel.1 (hBl hJ)]; omega
  have hTI : (T (j (haarLpFinZero pE hm I hI))).1 =
      ∑ J ∈ (B I).attach, (radSign (σ I J) * d J.1) • J.1.haarLp pE := by
    rw [show j (haarLpFinZero pE hm I hI) = ∑ J ∈ (B I).attach,
          radSign (σ I J) • haarLpFinZero pE hM J.1 (hJM hI J.2) from Subtype.ext <| by
        change (j (haarLpFinZero (ENNReal.ofReal p) hm I hI)).1 = _
        rw [hj_apply I hI]; simp only [Submodule.coe_sum, SetLike.val_smul, coe_haarLpFinZero]; rfl,
      map_sum, Submodule.coe_sum]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [map_smul, hT_diag.apply_haarLpFinZero pE hM J.1 (hJM hI J.2),
      ← haarDiagEntryFinTotal_eq hM T (hJM hI J.2), smul_smul, SetLike.val_smul, coe_haarLpFinZero]
  refine orthogCompress_eq_of_proj hFin0 j T ?_
  rw [orthogProjLp_distributionalEmbedding_eq_sum ENNReal.ofReal_ne_top hm j, hTI]
  have hint (K : dyadicUpTo (m - 1)) :
      ∫ t, ((j (haarLpFinZero pE hm K.1 K.2) : lpFinZero pE M) :
          Lp ℝ pE (volume : Measure unitInterval)) t *
        ((∑ J ∈ (B I).attach, (radSign (σ I J) * d J.1) • J.1.haarLp pE :
          Lp ℝ pE (volume : Measure unitInterval)) : unitInterval → ℝ) t =
        if K.1 = I then ∑ J ∈ (B I).attach, J.1.measure * d J.1 else 0 := by
    rw [hj_apply K.1 K.2, integral_haarSum_mul_haarSum pE]; by_cases hKI : K.1 = I
    · rw [ite_eq_left hKI]; subst hKI; refine Finset.sum_congr rfl fun J₁ _ ↦ by
        rw [Finset.sum_eq_single J₁ (fun J₂ _ hne ↦ by
            rw [ite_eq_right fun h ↦ hne (Subtype.ext h.symm), mul_zero])
          (fun h ↦ absurd (Finset.mem_attach _ J₁) h), ite_eq_left rfl,
          show radSign (σ K.1 J₁) * (radSign (σ K.1 J₁) * d J₁.1) * J₁.1.measure =
            radSign (σ K.1 J₁) ^ 2 * (J₁.1.measure * d J₁.1) by ring, radSign_sq, one_mul]
    · rw [ite_eq_right hKI]; exact Finset.sum_eq_zero fun J₁ _ ↦ Finset.sum_eq_zero fun J₂ _ ↦
        by rw [ite_eq_right (fun (h : J₁.1 = J₂.1) ↦
          Finset.disjoint_left.1 (hdisj_B K.1 K.2 I hI hKI) J₁.2 (h.symm ▸ J₂.2)), mul_zero]
  rw [Finset.sum_eq_single (⟨I, hI⟩ : dyadicUpTo (m - 1)) (fun K _ hKI ↦ by
      rw [hint K, ite_eq_right fun h ↦ hKI (Subtype.ext h), mul_zero, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ _) h), hint ⟨I, hI⟩, ite_eq_left rfl,
    Finset.sum_attach (B I) (fun J ↦ J.measure * d J), hlam_eq I hI, map_smul, SetLike.val_smul]

/-- **Finite-dimensional scalar reduction theorem** (repaired Theorem `\label{memonomeno theorem}`
of `arXiv:2401.09583` with explicit `m ≤ M` and binary logarithm `Real.logb 2`). -/
theorem memonomeno_theorem {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) {Γ ε : ℝ} (hΓ : 0 < Γ) (hε : 0 < ε)
    (hM_ineq : (m : ℝ) + 6 + (m : ℝ) * (4 * Γ / ε) + 3 * Real.logb 2 m +
      2 * Real.logb 2 (Γ / ε) < M)
    (T : lpFinZero (ENNReal.ofReal p) M →L[ℝ] lpFinZero (ENNReal.ofReal p) M)
    (hT_diag : IsHaarDiagonalFin (ENNReal.ofReal p) (by omega : 1 ≤ M) T)
    (hT_norm : ‖T‖ ≤ Γ) :
    ∃ lam₀ ∈ diagEntryAvgFin (by omega : 1 ≤ M) T,
      IsOrthogFactorWithError
        (isOrthogComplemented_lpFinZero (ENNReal.ofReal p) ENNReal.ofReal_ne_top m)
        ((burkholderPStar p - 1) * ε) T
        (lam₀ • ContinuousLinearMap.id ℝ (lpFinZero (ENNReal.ofReal p) m)) := by
  have hpstar_pos : 0 < burkholderPStar p - 1 := by linarith [one_le_burkholderPStar_sub_one hp]
  obtain ⟨lam₀, B, σ, lam_I, hlam₀, hB_sub, hdisj_B, hid_tuple, hlam_eq, hlam_close⟩ :=
    exists_stabilized_blocks_of_lpFinZero hp hm hmM hΓ hε hM_ineq T hT_diag hT_norm
  obtain ⟨j, hj_apply⟩ :=
    distributionalEmbedding_of_block_identDistrib p hm (by omega) B σ hB_sub hid_tuple
  exact ⟨lam₀, hlam₀, j, (opNorm_diag_le_burkholder_of_lpFinZero hp hm _ (fun I ↦ lam_I I - lam₀)
      (by positivity) hlam_close fun I hI ↦ by
        rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, orthogCompress_haarBlock_diag hm
          (by omega) T hT_diag B σ hB_sub hdisj_B lam_I hlam_eq j hj_apply I hI,
            ← sub_smul]).trans_lt
    (mul_lt_mul_of_pos_left (by linarith) hpstar_pos)⟩

end Papers.arxiv_2401_09583.BRS
