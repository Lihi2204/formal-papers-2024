module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "Almost Auerbach,
   Markushevich and Schauder bases in Hilbert and Banach spaces", arXiv:2406.16467,
   https://arxiv.org/abs/2406.16467v1, DOI: https://doi.org/10.1016/j.jfa.2025.110895. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_16467.HilbertNonStrong

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Finite-Dimensional Hilbert Basis-Constant Lower Bounds and Strong `ℓ²` Markushevich Bases

This module formalizes under standard Lean axioms the finite-dimensional Hilbert-space
biorthogonal construction whose permuted basis constant exceeds any prescribed bound `C > 0`,
together with its infinite orthogonal block-sum consequence in `ℓ²(ℕ, 𝕜)`, from Anton Tselishchev,
*Almost Auerbach, Markushevich and Schauder bases in Hilbert and Banach spaces*
(`arXiv:2406.16467`).

## Main declarations (in `Papers.arxiv_2406_16467`)

- `exists_pos_antitone_euclidean_biorthogonal_finiteBasisConstant_ge`
- `exists_euclideanSpace_biorthogonal_permuted_finiteBasisConstant_ge`
- `exists_finite_hilbert_biorthogonal_permuted_finiteBasisConstant_ge`
- `exists_isStrongMarkushevichBasis_not_isPermutedSchauderBasis_lp_two`
- `exists_almostAuerbach_isStrongMarkushevichBasis_not_isPermutedSchauderBasis_lp_two`

## Source correspondence

- Section 1.2 (`main.tex` lines 97–102): existence for any nonnegative divergent sequence `(ε_n)`
  and any `C > 0` of an `N`-dimensional Hilbert space `H` and a `(1 + ε_n)`-bounded biorthogonal
  system in `H` whose basis constant in every permutation is at least `C`.
- Section 1.2 (`main.tex` lines 109–116): orthogonal direct-sum block construction in `ℓ²` of a
  `(1 + ε_n)`-bounded strong Markushevich basis (almost Auerbach when `ε_n → 0`) that fails to be a
  Schauder basis after any permutation.
- Section 3 (`main.tex` lines 194–292): selection of parity-subseries cutoffs `L < M`
  (`\ref{L_is_big}`, `\ref{M_is_large}`, `\ref{A_is_big}`), subspace
  `H = \mathrm{span}\{x_1, \dots, x_{2M}\}` with projected duals `x_n^* = P y_n`, test vector
  `z = \sum_{n=1}^{2M} γ_n x_n` (`\ref{defeven-gamma}`, `\ref{defodd-gamma}`), unique threshold `t`
  (`\ref{t-def}`, `\ref{est_above}`), coordinate lower bounds
  `|\langle w, e_{2l-1}\rangle| \ge β_{2l-1} / 4` (`\ref{firstcase}`, `\ref{est_first_case}`,
  `\ref{est_second_case}`), and coordinate extension from positive antitone null-convergent
  sequences to arbitrary nonnegative divergent sequences.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_16467

open Filter Set Topology
open scoped ENNReal ComplexConjugate

universe u

/-! ### Isometric transport, finite basis expansion, and induced order permutations -/

section Prelims

private lemma finitePartialSumProj_map_linearIsometryEquiv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) {N : ℕ}
    (x : Fin N → E) (f : Fin N → StrongDual 𝕜 E) (m : ℕ) (z : E) :
    finitePartialSumProj (fun n ↦ e (x n))
      (fun n ↦ (f n).comp e.symm.toLinearIsometry.toContinuousLinearMap) m (e z) =
      e (finitePartialSumProj x f m z) := by
  rw [finitePartialSumProj_apply, finitePartialSumProj_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

private lemma finiteBasisConstant_map_linearIsometryEquiv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) {N : ℕ}
    (x : Fin N → E) (f : Fin N → StrongDual 𝕜 E) :
    finiteBasisConstant (fun n ↦ e (x n))
      (fun n ↦ (f n).comp e.symm.toLinearIsometry.toContinuousLinearMap) =
      finiteBasisConstant x f := by
  let x' : Fin N → F := fun n ↦ e (x n)
  let f' : Fin N → StrongDual 𝕜 F :=
    fun n ↦ (f n).comp e.symm.toLinearIsometry.toContinuousLinearMap
  have hop : ∀ m : ℕ, ‖finitePartialSumProj x' f' m‖ = ‖finitePartialSumProj x f m‖ := fun m ↦ by
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_)
    · rw [← e.apply_symm_apply w, finitePartialSumProj_map_linearIsometryEquiv e x f m (e.symm w),
        e.norm_map, e.norm_map]
      exact (finitePartialSumProj x f m).le_opNorm (e.symm w)
    · rw [← e.norm_map (finitePartialSumProj x f m z),
        ← finitePartialSumProj_map_linearIsometryEquiv e x f m z, ← e.norm_map z]
      exact (finitePartialSumProj x' f' m).le_opNorm (e z)
  have hfn : (fun m ↦ ‖finitePartialSumProj x' f' m‖₊) =
      fun m ↦ ‖finitePartialSumProj x f m‖₊ := funext fun m ↦ NNReal.eq (hop m)
  rw [finiteBasisConstant_def, finiteBasisConstant_def]
  exact congrArg (fun g ↦ (((Finset.Icc 1 N).sup g : NNReal) : ℝ)) hfn

private lemma transport_to_euclideanSpace {𝕜 H₀ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₀]
    [InnerProductSpace 𝕜 H₀] [FiniteDimensional 𝕜 H₀] {N : ℕ} {η : ℕ → ℝ} {C : ℝ}
    (hdim : Module.finrank 𝕜 H₀ = N) {x₀ : Fin N → H₀} {xStar₀ : Fin N → StrongDual 𝕜 H₀}
    (hbio₀ : NormedSpace.IsBiorthogonal x₀ xStar₀)
    (hbound₀ : ∀ n : Fin N, ‖x₀ n‖ * ‖xStar₀ n‖ ≤ 1 + η n.1)
    (hconst₀ : ∀ π : Equiv.Perm (Fin N), C ≤ finiteBasisConstant (x₀ ∘ π) (xStar₀ ∘ π)) :
    ∃ (x : Fin N → EuclideanSpace 𝕜 (Fin N))
      (xStar : Fin N → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin N))),
      NormedSpace.IsBiorthogonal x xStar ∧ (∀ n : Fin N, ‖x n‖ * ‖xStar n‖ ≤ 1 + η n.1) ∧
      ∀ π : Equiv.Perm (Fin N), C ≤ finiteBasisConstant (x ∘ π) (xStar ∘ π) := by
  let e : H₀ ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N) := ((stdOrthonormalBasis 𝕜 H₀).repr).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (finCongr hdim))
  let x : Fin N → EuclideanSpace 𝕜 (Fin N) := fun n ↦ e (x₀ n)
  let xStar : Fin N → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin N)) :=
    fun n ↦ (xStar₀ n).comp e.symm.toLinearIsometry.toContinuousLinearMap
  have hbio : NormedSpace.IsBiorthogonal x xStar := NormedSpace.isBiorthogonal_iff.mpr
    ⟨fun n ↦ by simp [x, xStar, hbio₀.apply_same],
      fun n m hnm ↦ by simp [x, xStar, hbio₀.apply_ne hnm]⟩
  have hbound : ∀ n : Fin N, ‖x n‖ * ‖xStar n‖ ≤ 1 + η n.1 := fun n ↦ by
    have hf_le : ‖xStar n‖ ≤ ‖xStar₀ n‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      fun w ↦ by simpa [xStar] using (xStar₀ n).le_opNorm (e.symm w)
    rw [show ‖x n‖ = ‖x₀ n‖ from e.norm_map (x₀ n)]
    exact (mul_le_mul_of_nonneg_left hf_le (norm_nonneg _)).trans (hbound₀ n)
  refine ⟨x, xStar, hbio, hbound, fun π ↦ ?_⟩
  rw [show finiteBasisConstant (x ∘ π) (xStar ∘ π) = finiteBasisConstant (x₀ ∘ π) (xStar₀ ∘ π) from
    finiteBasisConstant_map_linearIsometryEquiv e (x₀ ∘ π) (xStar₀ ∘ π)]
  exact hconst₀ π

private lemma eq_sum_biorthogonal_of_finrank_eq {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ}
    {b : Fin d → E} {bStar : Fin d → StrongDual 𝕜 E}
    (hdim : Module.finrank 𝕜 E = d) (hbio : NormedSpace.IsBiorthogonal b bStar) (u : E) :
    u = ∑ k : Fin d, bStar k u • b k := by
  obtain ⟨_, hspan⟩ := eq_of_isBiorthogonal_of_finrank_eq hdim hbio hbio
  have hu : u ∈ Submodule.span 𝕜 (Set.range b) := by rw [hspan]; trivial
  symm; refine Submodule.span_induction ?_ (by simp) ?_ ?_ hu
  · rintro _ ⟨j, rfl⟩
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hbio.apply_ne hkj, zero_smul])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), hbio.apply_same, one_smul]
  · intro v w _ _ hv hw; simp_rw [map_add, add_smul, Finset.sum_add_distrib, hv, hw]
  · intro c v _ hv; simp_rw [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, hv]

private lemma exists_perm_strictMono_comp {α : Type*} [LinearOrder α] {K : ℕ} {ψ : Fin K → α}
    (hψ : Function.Injective ψ) : ∃ π₀ : Equiv.Perm (Fin K), StrictMono (ψ ∘ π₀) := by
  classical
  let s : Finset α := Finset.univ.image ψ
  have hcard : s.card = K := by
    rw [Finset.card_image_of_injective _ hψ, Finset.card_univ, Fintype.card_fin]
  let emb : Fin K ↪o α := s.orderEmbOfFin hcard
  have hmem : ∀ j : Fin K, emb j ∈ Set.range ψ := fun j ↦ by
    have hj : emb j ∈ (s : Set α) := s.orderEmbOfFin_mem hcard j; simpa [s] using hj
  let f : Fin K → Fin K := fun j ↦ (hmem j).choose
  have hf_eq : ∀ j : Fin K, ψ (f j) = emb j := fun j ↦ (hmem j).choose_spec
  have hf_inj : Function.Injective f := fun i j hij ↦
    emb.injective (by rw [← hf_eq i, ← hf_eq j, hij])
  let π₀ : Equiv.Perm (Fin K) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  exact ⟨π₀, (funext hf_eq : (ψ ∘ π₀) = ⇑emb) ▸ emb.strictMono⟩

private lemma sum_norm_sq_le_lp_norm_sq {𝕜 : Type*} [RCLike 𝕜]
    (v : lp (fun _ : ℕ ↦ 𝕜) 2) (s : Finset ℕ) : ∑ i ∈ s, ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hhas : HasSum (fun i : ℕ ↦ ‖v i‖ ^ 2) (‖v‖ ^ 2) := by
    convert lp.hasSum_norm hp v using 1 <;> [ext i; skip] <;> norm_cast
  exact hhas.tsum_eq ▸ hhas.summable.sum_le_tsum s fun _ _ ↦ sq_nonneg _

private lemma sum_range_even_add_odd {α : Type*} [AddCommMonoid α] (g : ℕ → α) (M : ℕ) :
    ∑ n ∈ Finset.range (2 * M), g n =
      (∑ l ∈ Finset.range M, g (2 * l)) + ∑ k ∈ Finset.range M, g (2 * k + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]; abel

private lemma exists_sum_range_gt_of_not_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hns : ¬ Summable a) (R : ℝ) : ∃ K : ℕ, R < ∑ j ∈ Finset.range K, a j := by
  by_contra hall; push Not at hall; exact hns (summable_of_sum_range_le ha hall)

end Prelims

/-! ### Finite-dimensional Hilbert construction for positive antitone sequences -/

section PositiveAntitone

private noncomputable abbrev oddBetaSqSum (η : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range M, (tselishchevBeta η (2 * k + 1)) ^ 2

private lemma exists_tselishchev_cutoffs {η : ℕ → ℝ} (hη_pos : ∀ n, 0 < η n)
    (hη_anti : Antitone η) (hη_div : ¬ Summable η) {C : ℝ} (hC : 0 < C) :
    ∃ L M : ℕ, 1 ≤ L ∧ L < M ∧
      64 * C ^ 2 ≤ ∑ l ∈ Finset.range L, (tselishchevBeta η (2 * l)) ^ 2 ∧
      1 < oddBetaSqSum η M ∧ oddBetaSqSum η L ≤ oddBetaSqSum η M / 8 ∧
      (tselishchevBeta η 1) ^ 2 ≤ oddBetaSqSum η M / 8 := by
  obtain ⟨L, hL_gt⟩ := exists_sum_range_gt_of_not_summable (fun _ ↦ sq_nonneg _)
    (not_summable_sq_tselishchevBeta_even hη_pos hη_anti hη_div) (64 * C ^ 2)
  have hsum_pos : 0 < ∑ l ∈ Finset.range L, (tselishchevBeta η (2 * l)) ^ 2 :=
    (show 0 < 64 * C ^ 2 by positivity).trans hL_gt
  have hL_pos : 1 ≤ L := by
    by_contra hL0; rw [show L = 0 by omega, Finset.range_zero, Finset.sum_empty] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  obtain ⟨M₀, hM₀_gt⟩ := exists_sum_range_gt_of_not_summable (fun _ ↦ sq_nonneg _)
    (not_summable_sq_tselishchevBeta_odd hη_pos hη_anti hη_div) (max (8 * oddBetaSqSum η L) 1)
  let M : ℕ := max M₀ (L + 1)
  have hLM : L < M := lt_of_lt_of_le (Nat.lt_succ_self L) (le_max_right M₀ (L + 1))
  have hB_max : max (8 * oddBetaSqSum η L) 1 < oddBetaSqSum η M :=
    hM₀_gt.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_max_left M₀ (L + 1))) fun _ _ _ ↦ sq_nonneg _)
  have hSL_le : oddBetaSqSum η L ≤ oddBetaSqSum η M / 8 := by
    linarith [(le_max_left (8 * oddBetaSqSum η L) 1).trans_lt hB_max]
  have hβ1_le : (tselishchevBeta η 1) ^ 2 ≤ oddBetaSqSum η L := by
    simpa using Finset.single_le_sum (fun k _ ↦ sq_nonneg (tselishchevBeta η (2 * k + 1)))
      (Finset.mem_range.mpr hL_pos)
  exact ⟨L, M, hL_pos, hLM, hL_gt.le, (le_max_right _ 1).trans_lt hB_max, hSL_le,
    hβ1_le.trans hSL_le⟩

private noncomputable def tselishchevGamma (η : ℕ → ℝ) (M n : ℕ) : ℝ :=
  if n % 2 = 0 then
    (tselishchevBeta η (2 * (n / 2)) / oddBetaSqSum η M) *
      ∑ k ∈ Finset.Ico (n / 2) M, (tselishchevBeta η (2 * k + 1)) ^ 2
  else
    tselishchevBeta η (2 * (n / 2) + 1) / oddBetaSqSum η M

private lemma tselishchevGamma_even (η : ℕ → ℝ) (M l : ℕ) :
    tselishchevGamma η M (2 * l) = (tselishchevBeta η (2 * l) / oddBetaSqSum η M) *
      ∑ k ∈ Finset.Ico l M, (tselishchevBeta η (2 * k + 1)) ^ 2 := by
  rw [tselishchevGamma, ite_eq_left (by omega), show (2 * l) / 2 = l by omega]

private lemma tselishchevGamma_odd (η : ℕ → ℝ) (M k : ℕ) :
    tselishchevGamma η M (2 * k + 1) = tselishchevBeta η (2 * k + 1) / oddBetaSqSum η M := by
  rw [tselishchevGamma, ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]

private lemma tselishchevGamma_of_mod_two_eq_one (η : ℕ → ℝ) (M : ℕ) {n : ℕ} (hn : n % 2 = 1) :
    tselishchevGamma η M n = tselishchevBeta η n / oddBetaSqSum η M := by
  have hEq : n = 2 * (n / 2) + 1 := by omega
  conv_lhs => rw [hEq]
  rw [tselishchevGamma_odd, ← hEq]

private noncomputable def tselishchevTestVec (𝕜 : Type*) [RCLike 𝕜] (η : ℕ → ℝ) (M : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 :=
  ∑ n ∈ Finset.range (2 * M), ((tselishchevGamma η M n : ℝ) : 𝕜) • tselishchevPrimal 𝕜 η n

private lemma tselishchevTestVec_apply_zero {𝕜 : Type*} [RCLike 𝕜] {η : ℕ → ℝ} {M : ℕ}
    (hB_pos : 0 < oddBetaSqSum η M) : tselishchevTestVec 𝕜 η M 0 = 1 := by
  rw [tselishchevTestVec, sum_range_even_add_odd]
  simp only [lp.coeFn_add, lp.coeFn_sum, lp.coeFn_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have heven0 : ∑ l ∈ Finset.range M,
      ((tselishchevGamma η M (2 * l) : ℝ) : 𝕜) * tselishchevPrimal 𝕜 η (2 * l) 0 = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      rw [tselishchevPrimal_apply_zero, ite_eq_left (by omega), mul_zero]
  have hcast : ∑ k ∈ Finset.range M,
      ((tselishchevGamma η M (2 * k + 1) : ℝ) : 𝕜) * tselishchevPrimal 𝕜 η (2 * k + 1) 0 =
      ((oddBetaSqSum η M / oddBetaSqSum η M : ℝ) : 𝕜) := by
    rw [oddBetaSqSum, Finset.sum_div, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tselishchevGamma_odd, tselishchevPrimal_apply_zero, ite_eq_right (by omega)]
    push_cast; ring
  rw [heven0, zero_add, hcast, div_self hB_pos.ne', RCLike.ofReal_one]

private lemma tselishchevTestVec_apply_odd (𝕜 : Type*) [RCLike 𝕜] (η : ℕ → ℝ) (M j : ℕ) :
    tselishchevTestVec 𝕜 η M (2 * j + 1) = 0 := by
  by_cases hjM : j < M
  · rw [tselishchevTestVec, sum_range_even_add_odd]
    simp only [lp.coeFn_add, lp.coeFn_sum, lp.coeFn_smul, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have heven_j : ∑ l ∈ Finset.range M,
        ((tselishchevGamma η M (2 * l) : ℝ) : 𝕜) * tselishchevPrimal 𝕜 η (2 * l) (2 * j + 1) =
        ((tselishchevGamma η M (2 * j) : ℝ) : 𝕜) := by
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ by
          rw [tselishchevPrimal_even, lp.single_apply,
            Pi.single_eq_of_ne (by omega : 2 * j + 1 ≠ 2 * l + 1), mul_zero])
        (fun hj ↦ absurd (Finset.mem_range.mpr hjM) hj),
        tselishchevPrimal_even, lp.single_apply, Pi.single_eq_same, mul_one]
    have hodd_j : ∑ k ∈ Finset.range M, ((tselishchevGamma η M (2 * k + 1) : ℝ) : 𝕜) *
        tselishchevPrimal 𝕜 η (2 * k + 1) (2 * j + 1) =
        -((tselishchevGamma η M (2 * j) : ℝ) : 𝕜) := by
      rw [← Finset.sum_range_add_sum_Ico _ hjM.le]
      have hlow : ∑ k ∈ Finset.range j, ((tselishchevGamma η M (2 * k + 1) : ℝ) : 𝕜) *
          tselishchevPrimal 𝕜 η (2 * k + 1) (2 * j + 1) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have := Finset.mem_range.mp hk
          rw [tselishchevPrimal_apply_odd_coord, ite_eq_right (by omega),
            ite_eq_right (by omega), mul_zero]
      have hhigh : ∑ k ∈ Finset.Ico j M, ((tselishchevGamma η M (2 * k + 1) : ℝ) : 𝕜) *
          tselishchevPrimal 𝕜 η (2 * k + 1) (2 * j + 1) =
          -((tselishchevGamma η M (2 * j) : ℝ) : 𝕜) := by
        rw [tselishchevGamma_even, Finset.mul_sum, RCLike.ofReal_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have := (Finset.mem_Ico.mp hk).1
        rw [tselishchevGamma_odd, tselishchevPrimal_apply_odd_coord,
          ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]; push_cast; ring
      rw [hlow, hhigh, zero_add]
    rw [heven_j, hodd_j, add_neg_cancel]
  · rw [tselishchevTestVec]
    simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have := Finset.mem_range.mp hn
    rw [tselishchevPrimal_apply_of_lt_two_mul_of_gt 𝕜 η (M := M) (by omega) (by omega), mul_zero]

private lemma tselishchevTestVec_apply_even (𝕜 : Type*) [RCLike 𝕜] (η : ℕ → ℝ) (M j : ℕ) :
    tselishchevTestVec 𝕜 η M (2 * j + 2) =
      if j < M then ((tselishchevBeta η (2 * j + 1) / oddBetaSqSum η M : ℝ) : 𝕜) else 0 := by
  rw [tselishchevTestVec, sum_range_even_add_odd]
  simp only [lp.coeFn_add, lp.coeFn_sum, lp.coeFn_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have heven_z : ∑ l ∈ Finset.range M,
      ((tselishchevGamma η M (2 * l) : ℝ) : 𝕜) * tselishchevPrimal 𝕜 η (2 * l) (2 * j + 2) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      rw [tselishchevPrimal_apply_even_coord, ite_eq_right (by omega), mul_zero]
  rw [heven_z, zero_add]
  by_cases hjM : j < M
  · rw [ite_eq_left hjM, Finset.sum_eq_single j
      (fun k _ hkj ↦ by rw [tselishchevPrimal_apply_even_coord, ite_eq_right (by omega), mul_zero])
      (fun hj ↦ absurd (Finset.mem_range.mpr hjM) hj),
      tselishchevGamma_odd, tselishchevPrimal_apply_even_coord, ite_eq_left rfl, mul_one]
  · rw [ite_eq_right hjM]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have := Finset.mem_range.mp hk
    rw [tselishchevPrimal_apply_even_coord, ite_eq_right (by omega), mul_zero]

private lemma norm_tselishchevTestVec_bounds {𝕜 : Type*} [RCLike 𝕜] {η : ℕ → ℝ} {M : ℕ}
    (hB_gt_one : 1 < oddBetaSqSum η M) :
    1 ≤ ‖tselishchevTestVec 𝕜 η M‖ ∧ ‖tselishchevTestVec 𝕜 η M‖ ≤ 2 := by
  have hB_pos : 0 < oddBetaSqSum η M := zero_lt_one.trans hB_gt_one
  let z := tselishchevTestVec 𝕜 η M
  let img : Finset ℕ := (Finset.range M).image (fun k ↦ 2 * k + 2)
  let s : Finset ℕ := insert 0 img
  have h0_not : (0 : ℕ) ∉ img := by simp [img]
  have hinj : ∀ a ∈ Finset.range M, ∀ b ∈ Finset.range M, 2 * a + 2 = 2 * b + 2 → a = b :=
    fun _ _ _ _ h ↦ by omega
  have hz_supp : ∀ m ∉ s, z m = 0 := fun m hm ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · exact absurd (Finset.mem_insert_self 0 img) hm
    · rcases (⟨(m - 1) / 2, by omega⟩ : ∃ j, m - 1 = 2 * j ∨ m - 1 = 2 * j + 1) with ⟨j, h | h⟩
      · rw [show m = 2 * j + 1 by omega]; exact tselishchevTestVec_apply_odd 𝕜 η M j
      · have hm_eq : m = 2 * j + 2 := by omega
        have hj_not : ¬ j < M := fun hjM ↦ hm (Finset.mem_insert_of_mem
          (hm_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjM)))
        exact hm_eq ▸ (tselishchevTestVec_apply_even 𝕜 η M j).trans (ite_eq_right hj_not)
  have hz_sum : z = ∑ i ∈ s, lp.single 2 i (z i) := by
    ext m; simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Finset.sum_pi_single]
    split_ifs with hm
    · rfl
    · exact hz_supp m hm
  have hnorm_sq : ‖z‖ ^ 2 = ∑ i ∈ s, ‖z i‖ ^ 2 := by
    have hnorm := lp.norm_sum_single (E := fun _ : ℕ ↦ 𝕜) (p := 2)
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (fun i ↦ z i) s
    rw [← hz_sum] at hnorm; norm_cast at hnorm
  have hz_sq_val : ‖z‖ ^ 2 = 1 + 1 / oddBetaSqSum η M := by
    rw [hnorm_sq, Finset.sum_insert h0_not, Finset.sum_image hinj,
      tselishchevTestVec_apply_zero hB_pos, norm_one, one_pow]; congr 1
    calc
      ∑ k ∈ Finset.range M, ‖z (2 * k + 2)‖ ^ 2
        = ∑ k ∈ Finset.range M, (tselishchevBeta η (2 * k + 1) / oddBetaSqSum η M) ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [(tselishchevTestVec_apply_even 𝕜 η M k).trans
              (ite_eq_left (Finset.mem_range.mp hk)), RCLike.norm_ofReal, sq_abs]
      _ = oddBetaSqSum η M / (oddBetaSqSum η M) ^ 2 := by simp_rw [div_pow]; rw [← Finset.sum_div]
      _ = 1 / oddBetaSqSum η M := by field_simp [hB_pos.ne']
  have hinv_pos : 0 < 1 / oddBetaSqSum η M := one_div_pos.mpr hB_pos
  have hinv_lt : 1 / oddBetaSqSum η M < 1 := (div_lt_one hB_pos).mpr hB_gt_one
  exact ⟨by nlinarith [norm_nonneg z], by nlinarith [norm_nonneg z]⟩

private noncomputable def oddPermWeight (η : ℕ → ℝ) (M : ℕ) (π : Equiv.Perm (Fin (2 * M)))
    (t : ℕ) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < t ∧ (π m).1 % 2 = 1),
    (tselishchevBeta η (π m).1) ^ 2

private lemma oddPermWeight_mono (η : ℕ → ℝ) (M : ℕ) (π : Equiv.Perm (Fin (2 * M))) :
    Monotone (oddPermWeight η M π) := fun _ _ hle ↦
  Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨h1, by omega, h2.2⟩) fun _ _ _ ↦ sq_nonneg _

private lemma oddPermWeight_full (η : ℕ → ℝ) (M : ℕ) (π : Equiv.Perm (Fin (2 * M))) :
    oddPermWeight η M π (2 * M) = oddBetaSqSum η M := by
  have hfilt : Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < 2 * M ∧ (π m).1 % 2 = 1) =
      Finset.univ.filter (fun m : Fin (2 * M) ↦ (π m).1 % 2 = 1) := by ext m; simp
  rw [oddPermWeight, hfilt, Finset.sum_filter]
  let g : ℕ → ℝ := fun n ↦ if n % 2 = 1 then (tselishchevBeta η n) ^ 2 else 0
  change ∑ m : Fin (2 * M), g (π m).1 = _
  rw [Equiv.sum_comp π (fun n : Fin (2 * M) ↦ g n.1), Fin.sum_univ_eq_sum_range g (2 * M),
    sum_range_even_add_odd,
    Finset.sum_eq_zero (fun l _ ↦ by simp [g] : ∀ l ∈ Finset.range M, g (2 * l) = 0), zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [g]

private lemma existsUnique_oddPermWeight_threshold {η : ℕ → ℝ} (hη_pos : ∀ n, 0 < η n)
    (hη_anti : Antitone η) {M : ℕ} (hB_gt_one : 1 < oddBetaSqSum η M)
    (π : Equiv.Perm (Fin (2 * M))) :
    (∃! t : ℕ, oddBetaSqSum η M / 2 ≤ oddPermWeight η M π t ∧
        oddPermWeight η M π (t - 1) < oddBetaSqSum η M / 2) ∧
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 2 * M ∧ oddBetaSqSum η M / 2 ≤ oddPermWeight η M π t ∧
      oddPermWeight η M π t < oddBetaSqSum η M / 2 + (tselishchevBeta η 1) ^ 2 := by
  classical
  have hB_pos : 0 < oddBetaSqSum η M := zero_lt_one.trans hB_gt_one
  have hex : ∃ s : ℕ, oddBetaSqSum η M / 2 ≤ oddPermWeight η M π s :=
    ⟨2 * M, by rw [oddPermWeight_full]; linarith⟩
  let t : ℕ := Nat.find hex
  have ht_ge : oddBetaSqSum η M / 2 ≤ oddPermWeight η M π t := Nat.find_spec hex
  have ht_le_2M : t ≤ 2 * M := Nat.find_min' hex (by rw [oddPermWeight_full]; linarith)
  have ht_zero_val : oddPermWeight η M π 0 = 0 := by simp [oddPermWeight]
  have ht_pos : 1 ≤ t := by by_contra ht0; rw [show t = 0 by omega, ht_zero_val] at ht_ge; linarith
  have ht_prev : oddPermWeight η M π (t - 1) < oddBetaSqSum η M / 2 :=
    not_le.mp (Nat.find_min hex (by omega : t - 1 < t))
  have huniq : ∀ t' : ℕ, oddBetaSqSum η M / 2 ≤ oddPermWeight η M π t' ∧
      oddPermWeight η M π (t' - 1) < oddBetaSqSum η M / 2 → t' = t := by
    rintro t' ⟨ht'_ge, ht'_prev⟩
    have ht'_pos : 1 ≤ t' := by
      by_contra h0; rw [show t' = 0 by omega, ht_zero_val] at ht'_ge; linarith
    rcases lt_trichotomy t' t with hlt | rfl | hgt
    · linarith [oddPermWeight_mono η M π (by omega : t' ≤ t - 1)]
    · rfl
    · linarith [oddPermWeight_mono η M π (by omega : t ≤ t' - 1)]
  let m₀ : Fin (2 * M) := ⟨t - 1, by omega⟩
  have hm₀_not :
      m₀ ∉ Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < t - 1 ∧ (π m).1 % 2 = 1) := by simp [m₀]
  have hm₀_odd : (π m₀).1 % 2 = 1 := by
    by_contra hnot
    have hsame : Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < t ∧ (π m).1 % 2 = 1) =
        Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < t - 1 ∧ (π m).1 % 2 = 1) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
      by_contra hge; have hm_eq : m = m₀ := Fin.ext (by dsimp [m₀]; omega)
      exact hnot (hm_eq ▸ h2)
    have hEq : oddPermWeight η M π t = oddPermWeight η M π (t - 1) := by
      simp only [oddPermWeight, hsame]
    linarith
  have hfilt_ins : Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < t ∧ (π m).1 % 2 = 1) =
      insert m₀ (Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < t - 1 ∧ (π m).1 % 2 = 1)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, m₀]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
    · rcases eq_or_ne m.1 (t - 1) with hEq | hNe
      · exact Or.inl hEq
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (hEq | ⟨h1, h2⟩)
      · have hm_eq : m = m₀ := Fin.ext hEq; exact ⟨by omega, hm_eq ▸ hm₀_odd⟩
      · exact ⟨by omega, h2⟩
  have hstep : oddPermWeight η M π t =
      oddPermWeight η M π (t - 1) + (tselishchevBeta η (π m₀).1) ^ 2 := by
    rw [oddPermWeight, hfilt_ins, Finset.sum_insert hm₀_not, add_comm]; rfl
  have hβ_le : (tselishchevBeta η (π m₀).1) ^ 2 ≤ (tselishchevBeta η 1) ^ 2 := by
    have hle := antitone_tselishchevBeta hη_pos hη_anti (by omega : 1 ≤ (π m₀).1)
    exact sq_le_sq' (by linarith [tselishchevBeta_nonneg η (π m₀).1]) hle
  exact ⟨⟨t, ⟨ht_ge, ht_prev⟩, huniq⟩, ⟨t, ht_pos, ht_le_2M, ht_ge, by linarith⟩⟩

private lemma norm_partialSum_odd_coord_ge (𝕜 : Type*) [RCLike 𝕜] {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) {L M t l : ℕ} (hlL : l < L) (hLM : L < M)
    (hB_gt_one : 1 < oddBetaSqSum η M) (hSL_le : oddBetaSqSum η L ≤ oddBetaSqSum η M / 8)
    (hβ1_le : (tselishchevBeta η 1) ^ 2 ≤ oddBetaSqSum η M / 8) (π : Equiv.Perm (Fin (2 * M)))
    (ht_lo : oddBetaSqSum η M / 2 ≤ oddPermWeight η M π t)
    (ht_hi : oddPermWeight η M π t < oddBetaSqSum η M / 2 + (tselishchevBeta η 1) ^ 2) :
    tselishchevBeta η (2 * l) / 4 ≤
      ‖(∑ m ∈ Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < t),
        ((tselishchevGamma η M (π m).1 : ℝ) : 𝕜) •
          tselishchevPrimal 𝕜 η (π m).1) (2 * l + 1)‖ := by
  let B := oddBetaSqSum η M
  have hB_pos : 0 < B := zero_lt_one.trans hB_gt_one
  have hlM : l < M := hlL.trans hLM
  let ml : Fin (2 * M) := π.symm ⟨2 * l, by omega⟩
  let Ft : Finset (Fin (2 * M)) := Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < t)
  let Ot : Finset (Fin (2 * M)) :=
    Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < t ∧ (π m).1 % 2 = 1)
  let Ale : Finset (Fin (2 * M)) :=
    Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < t ∧ (π m).1 % 2 = 1 ∧ 2 * l < (π m).1)
  let Dt : Finset (Fin (2 * M)) :=
    Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < t ∧ (π m).1 % 2 = 1 ∧ ¬ 2 * l < (π m).1)
  have hπ_ml : (π ml).1 = 2 * l := by simp [ml]
  have hsum_non_ml : ∀ S : Finset (Fin (2 * M)), ml ∉ S →
      ∑ m ∈ S, ((tselishchevGamma η M (π m).1 : ℝ) : 𝕜) *
        tselishchevPrimal 𝕜 η (π m).1 (2 * l + 1) =
      ((-((tselishchevBeta η (2 * l) / B) *
        ∑ m ∈ S.filter (fun m ↦ (π m).1 % 2 = 1 ∧ 2 * l < (π m).1),
          (tselishchevBeta η (π m).1) ^ 2) : ℝ) : 𝕜) := by
    intro S hml_not
    rw [Finset.mul_sum, RCLike.ofReal_neg, RCLike.ofReal_sum, ← Finset.sum_neg_distrib,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hmS ↦ ?_
    have hm_ne_ml : m ≠ ml := fun hEq ↦ hml_not (hEq ▸ hmS)
    have hπ_ne : (π m).1 ≠ 2 * l := fun hEq ↦
      hm_ne_ml (π.injective (Fin.ext (by rw [hEq, ← hπ_ml])))
    rw [tselishchevPrimal_apply_odd_coord, ite_eq_right hπ_ne]
    by_cases hcond : (π m).1 % 2 = 1 ∧ 2 * l < (π m).1
    · rw [ite_eq_left hcond, ite_eq_left hcond, tselishchevGamma_of_mod_two_eq_one η M hcond.1]
      dsimp [B]; push_cast; ring
    · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
  have hDt_le_B8 : ∑ m ∈ Dt, (tselishchevBeta η (π m).1) ^ 2 ≤ B / 8 := by
    let Dfull : Finset (Fin (2 * M)) :=
      Finset.univ.filter (fun m : Fin (2 * M) ↦ (π m).1 % 2 = 1 ∧ ¬ 2 * l < (π m).1)
    have hsub : Dt ⊆ Dfull := fun m hm ↦ by
      obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, h1, h2⟩
    have hDfull_eq : ∑ m ∈ Dfull, (tselishchevBeta η (π m).1) ^ 2 = oddBetaSqSum η l := by
      rw [Finset.sum_filter]
      let g : ℕ → ℝ :=
        fun n ↦ if n % 2 = 1 ∧ ¬ 2 * l < n then (tselishchevBeta η n) ^ 2 else 0
      change ∑ m : Fin (2 * M), g (π m).1 = _
      rw [Equiv.sum_comp π (fun n : Fin (2 * M) ↦ g n.1), Fin.sum_univ_eq_sum_range g (2 * M),
        sum_range_even_add_odd,
        Finset.sum_eq_zero (fun j _ ↦ by simp [g] : ∀ j ∈ Finset.range M, g (2 * j) = 0),
        zero_add, ← Finset.sum_range_add_sum_Ico _ hlM.le]
      have h1 : ∑ k ∈ Finset.range l, g (2 * k + 1) = oddBetaSqSum η l :=
        Finset.sum_congr rfl fun k hk ↦ by
          have := Finset.mem_range.mp hk; exact ite_eq_left ⟨by omega, by omega⟩
      have h2 : ∑ k ∈ Finset.Ico l M, g (2 * k + 1) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have := (Finset.mem_Ico.mp hk).1; exact ite_eq_right (by omega)
      rw [h1, h2, add_zero]
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
      (hDfull_eq ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlL.le)
        fun _ _ _ ↦ sq_nonneg _)).trans hSL_le
  have hOt_split : oddPermWeight η M π t =
      (∑ m ∈ Ale, (tselishchevBeta η (π m).1) ^ 2) +
        ∑ m ∈ Dt, (tselishchevBeta η (π m).1) ^ 2 := by
    have hAle_eq : Ot.filter (fun m ↦ 2 * l < (π m).1) = Ale := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ot, Ale]; tauto
    have hDt_eq : Ot.filter (fun m ↦ ¬ 2 * l < (π m).1) = Dt := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ot, Dt]; tauto
    rw [← hAle_eq, ← hDt_eq, Finset.sum_filter_add_sum_filter_not]; rfl
  have hβB_nonneg : 0 ≤ tselishchevBeta η (2 * l) / B :=
    div_nonneg (tselishchevBeta_pos hη_pos (2 * l)).le hB_pos.le
  simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hml_mem : ml ∈ Ft
  · have hFt_erase :
        (Ft.erase ml).filter (fun m ↦ (π m).1 % 2 = 1 ∧ 2 * l < (π m).1) = Ale := by
      ext m; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, Ft, Ale]
      refine ⟨fun ⟨⟨_, hlt⟩, h1, h2⟩ ↦ ⟨hlt, h1, h2⟩, fun ⟨hlt, h1, h2⟩ ↦ ⟨⟨?_, hlt⟩, h1, h2⟩⟩
      intro hEq; rw [hEq, hπ_ml] at h1; omega
    rw [← Finset.add_sum_erase Ft _ hml_mem,
      hsum_non_ml (Ft.erase ml) (Finset.notMem_erase ml Ft), hFt_erase]
    have hterm_ml : ((tselishchevGamma η M (π ml).1 : ℝ) : 𝕜) *
        tselishchevPrimal 𝕜 η (π ml).1 (2 * l + 1) = (((tselishchevBeta η (2 * l) / B) *
          ∑ k ∈ Finset.Ico l M, (tselishchevBeta η (2 * k + 1)) ^ 2 : ℝ) : 𝕜) := by
      rw [hπ_ml, tselishchevPrimal_even, lp.single_apply, Pi.single_eq_same, mul_one,
        tselishchevGamma_even]
    let r : ℝ := (tselishchevBeta η (2 * l) / B) *
      ((∑ k ∈ Finset.Ico l M, (tselishchevBeta η (2 * k + 1)) ^ 2) -
        ∑ m ∈ Ale, (tselishchevBeta η (π m).1) ^ 2)
    have hval_r : (((tselishchevBeta η (2 * l) / B) *
        ∑ k ∈ Finset.Ico l M, (tselishchevBeta η (2 * k + 1)) ^ 2 : ℝ) : 𝕜) +
        ((-((tselishchevBeta η (2 * l) / B) *
          ∑ m ∈ Ale, (tselishchevBeta η (π m).1) ^ 2) : ℝ) : 𝕜) = ((r : ℝ) : 𝕜) := by
      dsimp [r, B]; push_cast; ring
    rw [hterm_ml, hval_r, RCLike.norm_ofReal]
    have hIco_ge : 7 * B / 8 ≤ ∑ k ∈ Finset.Ico l M, (tselishchevBeta η (2 * k + 1)) ^ 2 := by
      have hadd : oddBetaSqSum η l +
          ∑ k ∈ Finset.Ico l M, (tselishchevBeta η (2 * k + 1)) ^ 2 = B :=
        Finset.sum_range_add_sum_Ico (fun k ↦ (tselishchevBeta η (2 * k + 1)) ^ 2) hlM.le
      have hrl_le : oddBetaSqSum η l ≤ B / 8 := (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hlL.le) fun _ _ _ ↦ sq_nonneg _).trans hSL_le
      linarith
    have hAle_le : ∑ m ∈ Ale, (tselishchevBeta η (π m).1) ^ 2 ≤ 5 * B / 8 := by
      have := Finset.sum_nonneg fun m (_ : m ∈ Dt) ↦ sq_nonneg (tselishchevBeta η (π m).1)
      linarith
    exact ((show tselishchevBeta η (2 * l) / 4 = (tselishchevBeta η (2 * l) / B) * (B / 4) by
      field_simp [hB_pos.ne']).trans_le
        (mul_le_mul_of_nonneg_left (by linarith) hβB_nonneg)).trans (le_abs_self r)
  · have hFt_filt : Ft.filter (fun m ↦ (π m).1 % 2 = 1 ∧ 2 * l < (π m).1) = Ale := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ft, Ale]
    rw [hsum_non_ml Ft hml_mem, hFt_filt, RCLike.ofReal_neg, norm_neg, RCLike.norm_ofReal]
    let r : ℝ := (tselishchevBeta η (2 * l) / B) * ∑ m ∈ Ale, (tselishchevBeta η (π m).1) ^ 2
    exact ((show tselishchevBeta η (2 * l) / 4 = (tselishchevBeta η (2 * l) / B) * (B / 4) by
      field_simp [hB_pos.ne']).trans_le
        (mul_le_mul_of_nonneg_left (by linarith) hβB_nonneg)).trans (le_abs_self r)

/-- For every strictly positive, antitone, non-summable sequence `η : ℕ → ℝ` and every `C > 0`,
there exist `M ≥ 1` and a `(1 + η_n)`-bounded biorthogonal system `(x, xStar)` on
`EuclideanSpace 𝕜 (Fin (2 * M))` whose finite basis constant after any permutation is at least
`C`. -/
theorem exists_pos_antitone_euclidean_biorthogonal_finiteBasisConstant_ge
    (𝕜 : Type*) [RCLike 𝕜] {η : ℕ → ℝ} (hη_pos : ∀ n, 0 < η n)
    (hη_anti : Antitone η) (hη_div : ¬ Summable η) {C : ℝ} (hC : 0 < C) :
    ∃ (M : ℕ) (x : Fin (2 * M) → EuclideanSpace 𝕜 (Fin (2 * M)))
      (xStar : Fin (2 * M) → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin (2 * M)))),
      1 ≤ M ∧ NormedSpace.IsBiorthogonal x xStar ∧
      (∀ n : Fin (2 * M), ‖x n‖ * ‖xStar n‖ ≤ 1 + η n.1) ∧
      ∀ π : Equiv.Perm (Fin (2 * M)), C ≤ finiteBasisConstant (x ∘ π) (xStar ∘ π) := by
  obtain ⟨L, M, hL_pos, hLM, hL_sq, hB_gt_one, hSL_le, hβ1_le⟩ :=
    exists_tselishchev_cutoffs hη_pos hη_anti hη_div hC
  let v : Fin (2 * M) → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦ tselishchevPrimal 𝕜 η n.1
  let H₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := Submodule.span 𝕜 (Set.range v)
  have _ : FiniteDimensional 𝕜 H₀ := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have hbio_lp : NormedSpace.IsBiorthogonal v (fun n : Fin (2 * M) ↦ tselishchevDual 𝕜 η n.1) :=
    (isBiorthogonal_tselishchevPrimal 𝕜 η).comp_injective Fin.val_injective
  have hdim : Module.finrank 𝕜 H₀ = 2 * M := by
    rw [finrank_span_eq_card hbio_lp.toModule.linearIndependent_left, Fintype.card_fin]
  let x₀ : Fin (2 * M) → H₀ := fun n ↦ ⟨v n, Submodule.subset_span ⟨n, rfl⟩⟩
  let y₀ : Fin (2 * M) → H₀ := fun n ↦ H₀.orthogonalProjectionOnto (tselishchevDualVec 𝕜 η n.1)
  let xStar₀ : Fin (2 * M) → StrongDual 𝕜 H₀ := fun n ↦ innerSL 𝕜 (y₀ n)
  have hinner_y₀ : ∀ (n : Fin (2 * M)) (u : H₀),
      inner 𝕜 (y₀ n) u = inner 𝕜 (tselishchevDualVec 𝕜 η n.1) (u : lp (fun _ : ℕ ↦ 𝕜) 2) := by
    intro n u
    change inner 𝕜 (H₀.starProjection (tselishchevDualVec 𝕜 η n.1)) (u : lp (fun _ : ℕ ↦ 𝕜) 2) = _
    have horth := H₀.starProjection_inner_eq_zero (tselishchevDualVec 𝕜 η n.1) u.1 u.2
    rwa [inner_sub_left, sub_eq_zero, eq_comm] at horth
  have hbio₀ : NormedSpace.IsBiorthogonal x₀ xStar₀ := NormedSpace.isBiorthogonal_iff.mpr
    ⟨fun n ↦ by
      change inner 𝕜 (y₀ n) (x₀ n) = 1
      rw [hinner_y₀, inner_tselishchevDualVec_tselishchevPrimal, ite_eq_left rfl],
     fun n m hnm ↦ by
      change inner 𝕜 (y₀ n) (x₀ m) = 0
      rw [hinner_y₀, inner_tselishchevDualVec_tselishchevPrimal,
        ite_eq_right (fun hEq ↦ hnm (Fin.ext hEq))]⟩
  have hbound₀ : ∀ n : Fin (2 * M), ‖x₀ n‖ * ‖xStar₀ n‖ ≤ 1 + η n.1 := fun n ↦ by
    have hy_le : ‖xStar₀ n‖ ≤ ‖tselishchevDualVec 𝕜 η n.1‖ := by
      change ‖innerSL 𝕜 (y₀ n)‖ ≤ _; rw [innerSL_apply_norm 𝕜 (y₀ n)]
      change ‖H₀.starProjection (tselishchevDualVec 𝕜 η n.1)‖ ≤ _
      rw [Submodule.starProjection_apply_eq_isComplProjection]
      exact H₀.norm_projection_orthogonal_le _
    exact (mul_le_mul_of_nonneg_left hy_le (norm_nonneg _)).trans
      (norm_tselishchevPrimal_mul_norm_tselishchevDualVec_le 𝕜 (fun k ↦ (hη_pos k).le) n.1)
  let z₀ : H₀ := ∑ n : Fin (2 * M), ((tselishchevGamma η M n.1 : ℝ) : 𝕜) • x₀ n
  have hz₀_coe : (z₀ : lp (fun _ : ℕ ↦ 𝕜) 2) = tselishchevTestVec 𝕜 η M := by
    simp only [z₀, Submodule.coe_sum, Submodule.coe_smul, x₀, v, tselishchevTestVec]
    exact Fin.sum_univ_eq_sum_range
      (fun n ↦ ((tselishchevGamma η M n : ℝ) : 𝕜) • tselishchevPrimal 𝕜 η n) (2 * M)
  obtain ⟨hz₀_ge_one, hz₀_le_two⟩ : 1 ≤ ‖z₀‖ ∧ ‖z₀‖ ≤ 2 := by
    rw [← Submodule.norm_coe, hz₀_coe]; exact norm_tselishchevTestVec_bounds hB_gt_one
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz₀_ge_one; linarith
  have hxStar₀_z₀ : ∀ n : Fin (2 * M), xStar₀ n z₀ = ((tselishchevGamma η M n.1 : ℝ) : 𝕜) :=
    fun n ↦ by
      simp only [z₀, map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single n (fun k _ hkn ↦ by rw [hbio₀.apply_ne hkn.symm, mul_zero])
        (fun hn ↦ absurd (Finset.mem_univ n) hn), hbio₀.apply_same, mul_one]
  have hconst₀ : ∀ π : Equiv.Perm (Fin (2 * M)),
      C ≤ finiteBasisConstant (x₀ ∘ π) (xStar₀ ∘ π) := fun π ↦ by
    obtain ⟨_, t, ht_pos, ht_le_2M, ht_lo, ht_hi⟩ :=
      existsUnique_oddPermWeight_threshold hη_pos hη_anti hB_gt_one π
    let w₀ : H₀ := finitePartialSumProj (x₀ ∘ π) (xStar₀ ∘ π) t z₀
    let w_lp : lp (fun _ : ℕ ↦ 𝕜) 2 :=
      ∑ m ∈ Finset.univ.filter (fun m : Fin (2 * M) ↦ m.1 < t),
        ((tselishchevGamma η M (π m).1 : ℝ) : 𝕜) • tselishchevPrimal 𝕜 η (π m).1
    have hw_coe : (w₀ : lp (fun _ : ℕ ↦ 𝕜) 2) = w_lp := by
      simp only [w₀, finitePartialSumProj_apply, Function.comp_apply, hxStar₀_z₀,
        Submodule.coe_sum, Submodule.coe_smul, x₀, v, w_lp]
    have hw_norm_sq : (2 * C) ^ 2 ≤ ‖w_lp‖ ^ 2 := by
      let imgL : Finset ℕ := (Finset.range L).image (fun l ↦ 2 * l + 1)
      have hinjL : ∀ a ∈ Finset.range L, ∀ b ∈ Finset.range L, 2 * a + 1 = 2 * b + 1 → a = b :=
        fun _ _ _ _ h ↦ by omega
      calc
        (2 * C) ^ 2 = (1 / 16 : ℝ) * (64 * C ^ 2) := by ring
        _ ≤ (1 / 16 : ℝ) * ∑ l ∈ Finset.range L, (tselishchevBeta η (2 * l)) ^ 2 :=
          mul_le_mul_of_nonneg_left hL_sq (by positivity)
        _ = ∑ l ∈ Finset.range L, (tselishchevBeta η (2 * l) / 4) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ l ∈ Finset.range L, ‖w_lp (2 * l + 1)‖ ^ 2 :=
          Finset.sum_le_sum fun l hl ↦
            sq_le_sq' (by
              have := div_nonneg (tselishchevBeta_nonneg η (2 * l)) (by positivity : (0 : ℝ) ≤ 4)
              linarith [norm_nonneg (w_lp (2 * l + 1))])
            (norm_partialSum_odd_coord_ge 𝕜 hη_pos (Finset.mem_range.mp hl) hLM
              hB_gt_one hSL_le hβ1_le π ht_lo ht_hi)
        _ = ∑ i ∈ imgL, ‖w_lp i‖ ^ 2 :=
          (Finset.sum_image (f := fun i : ℕ ↦ ‖w_lp i‖ ^ 2) hinjL).symm
        _ ≤ ‖w_lp‖ ^ 2 := sum_norm_sq_le_lp_norm_sq w_lp imgL
    have hw_ge_2C : 2 * C ≤ ‖w₀‖ := by
      rw [← Submodule.norm_coe, hw_coe]; nlinarith [norm_nonneg w_lp]
    exact le_finiteBasisConstant_of_le_norm ht_pos ht_le_2M hz₀_ne (by nlinarith)
  obtain ⟨x, xStar, hbio, hbound, hconst⟩ :=
    transport_to_euclideanSpace hdim hbio₀ hbound₀ hconst₀
  exact ⟨M, x, xStar, hL_pos.trans hLM.le, hbio, hbound, hconst⟩

end PositiveAntitone

/-! ### Arbitrary nonnegative divergent sequences on finite-dimensional Hilbert spaces -/

section ArbitraryDivergentFinite

private noncomputable def embedFinEuclidean (𝕜 : Type*) [RCLike 𝕜] {N₀ N : ℕ}
    (φ : Fin N₀ ↪ Fin N) : EuclideanSpace 𝕜 (Fin N₀) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N) where
  toFun u := WithLp.toLp 2 (Function.extend φ (fun m ↦ u m) (0 : Fin N → 𝕜))
  map_add' u v := by
    ext n; change Function.extend φ (fun m ↦ (u + v) m) (0 : Fin N → 𝕜) n =
      Function.extend φ (fun m ↦ u m) (0 : Fin N → 𝕜) n +
        Function.extend φ (fun m ↦ v m) (0 : Fin N → 𝕜) n
    by_cases hn : n ∈ Set.range φ
    · obtain ⟨m, rfl⟩ := hn; simp [φ.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hn]
  map_smul' c u := by
    ext n; change Function.extend φ (fun m ↦ (c • u) m) (0 : Fin N → 𝕜) n =
      c • Function.extend φ (fun m ↦ u m) (0 : Fin N → 𝕜) n
    by_cases hn : n ∈ Set.range φ
    · obtain ⟨m, rfl⟩ := hn; simp [φ.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hn]
  norm_map' u := by
    let w : EuclideanSpace 𝕜 (Fin N) :=
      WithLp.toLp 2 (Function.extend φ (fun m ↦ u m) (0 : Fin N → 𝕜))
    have hsq : ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hzero : ∀ n : Fin N, n ∉ Finset.univ.image φ → ‖w n‖ ^ 2 = 0 := fun n hn ↦ by
        have hnot : n ∉ Set.range φ := fun ⟨m, hm⟩ ↦
          hn (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩)
        change ‖Function.extend φ (fun m ↦ u m) (0 : Fin N → 𝕜) n‖ ^ 2 = 0
        rw [Function.extend_apply' _ _ _ hnot, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ)) (fun n _ hn ↦ hzero n hn),
        Finset.sum_image (fun a _ b _ h ↦ φ.injective h)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change ‖Function.extend φ (fun j ↦ u j) (0 : Fin N → 𝕜) (φ m)‖ ^ 2 = ‖u m‖ ^ 2
      rw [φ.injective.extend_apply]
    change ‖w‖ = ‖u‖; nlinarith [norm_nonneg w, norm_nonneg u]

private lemma embedFinEuclidean_apply_mem {𝕜 : Type*} [RCLike 𝕜] {N₀ N : ℕ}
    (φ : Fin N₀ ↪ Fin N) (u : EuclideanSpace 𝕜 (Fin N₀)) (m : Fin N₀) :
    embedFinEuclidean 𝕜 φ u (φ m) = u m :=
  φ.injective.extend_apply (fun m ↦ u m) (0 : Fin N → 𝕜) m

private lemma embedFinEuclidean_apply_notMem {𝕜 : Type*} [RCLike 𝕜] {N₀ N : ℕ}
    (φ : Fin N₀ ↪ Fin N) (u : EuclideanSpace 𝕜 (Fin N₀)) {n : Fin N} (hn : n ∉ Set.range φ) :
    embedFinEuclidean 𝕜 φ u n = 0 :=
  Function.extend_apply' (fun m ↦ u m) (0 : Fin N → 𝕜) n hn

private noncomputable def restrictFinEuclidean (𝕜 : Type*) [RCLike 𝕜] {N₀ N : ℕ}
    (φ : Fin N₀ ↪ Fin N) : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N₀) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ WithLp.toLp 2 (fun m : Fin N₀ ↦ w (φ m))
      map_add' := fun _ _ ↦ by ext m; rfl
      map_smul' := fun _ _ ↦ by ext m; rfl }
    1 fun w ↦ by
      rw [one_mul]
      let r : EuclideanSpace 𝕜 (Fin N₀) := WithLp.toLp 2 (fun m : Fin N₀ ↦ w (φ m))
      have hsq : ‖r‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        have hinj : ∀ a ∈ (Finset.univ : Finset (Fin N₀)), ∀ b ∈ (Finset.univ : Finset (Fin N₀)),
            φ a = φ b → a = b := fun _ _ _ _ h ↦ φ.injective h
        change ∑ m : Fin N₀, ‖w (φ m)‖ ^ 2 ≤ ∑ n : Fin N, ‖w n‖ ^ 2
        rw [← Finset.sum_image (f := fun n : Fin N ↦ ‖w n‖ ^ 2) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun n _ ↦ Finset.mem_univ n)
          fun _ _ _ ↦ sq_nonneg _
      change ‖r‖ ≤ ‖w‖; nlinarith [norm_nonneg r, norm_nonneg w]

private lemma restrictFinEuclidean_apply {𝕜 : Type*} [RCLike 𝕜] {N₀ N : ℕ}
    (φ : Fin N₀ ↪ Fin N) (w : EuclideanSpace 𝕜 (Fin N)) (m : Fin N₀) :
    restrictFinEuclidean 𝕜 φ w m = w (φ m) := rfl

private lemma norm_restrictFinEuclidean_le {𝕜 : Type*} [RCLike 𝕜] {N₀ N : ℕ}
    (φ : Fin N₀ ↪ Fin N) (w : EuclideanSpace 𝕜 (Fin N)) :
    ‖restrictFinEuclidean 𝕜 φ w‖ ≤ ‖w‖ := by
  simpa only [one_mul] using ((restrictFinEuclidean 𝕜 φ).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg w))

/-- For every nonnegative divergent sequence `ε : ℕ → ℝ` (`∑ ε_n = ∞`) and every `C > 0`, there
exist `N ≥ 1` and a `(1 + ε_n)`-bounded biorthogonal system `(x, xStar)` on
`EuclideanSpace 𝕜 (Fin N)` whose finite basis constant after any permutation is at least `C`. -/
theorem exists_euclideanSpace_biorthogonal_permuted_finiteBasisConstant_ge
    (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ ε n)
    (hε_div : ¬ Summable ε) {C : ℝ} (hC : 0 < C) :
    ∃ (N : ℕ) (x : Fin N → EuclideanSpace 𝕜 (Fin N))
      (xStar : Fin N → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin N))),
      1 ≤ N ∧ NormedSpace.IsBiorthogonal x xStar ∧
      (∀ n : Fin N, ‖x n‖ * ‖xStar n‖ ≤ 1 + ε n.1) ∧
      ∀ π : Equiv.Perm (Fin N), C ≤ finiteBasisConstant (x ∘ π) (xStar ∘ π) := by
  classical
  obtain ⟨g, η, hg, hη_pos, hη_anti, _, hη_div, hη_le⟩ :=
    exists_injective_pos_antitone_le_of_not_summable hε_nonneg hε_div
  obtain ⟨M, x₀, xStar₀, _, hbio₀, hbound₀, hconst₀⟩ :=
    exists_pos_antitone_euclidean_biorthogonal_finiteBasisConstant_ge 𝕜 hη_pos hη_anti hη_div hC
  let N₀ : ℕ := 2 * M
  let N : ℕ := (Finset.univ.sup fun m : Fin N₀ ↦ g m.1) + 1
  have hg_lt : ∀ m : Fin N₀, g m.1 < N := fun m ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := fun m : Fin N₀ ↦ g m.1) (Finset.mem_univ m))
  let φ : Fin N₀ ↪ Fin N :=
    ⟨fun m ↦ ⟨g m.1, hg_lt m⟩, fun _ _ hEq ↦ Fin.ext (hg (Fin.ext_iff.mp hEq))⟩
  let ιφ := embedFinEuclidean 𝕜 φ
  let ρφ := restrictFinEuclidean 𝕜 φ
  let x : Fin N → EuclideanSpace 𝕜 (Fin N) := fun n ↦
    if hn : n ∈ Set.range φ then ιφ (x₀ hn.choose) else EuclideanSpace.single n (1 : 𝕜)
  let xStar : Fin N → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin N)) := fun n ↦
    if hn : n ∈ Set.range φ then (xStar₀ hn.choose).comp ρφ
    else innerSL 𝕜 (EuclideanSpace.single n (1 : 𝕜))
  have hx_mem : ∀ m : Fin N₀, x (φ m) = ιφ (x₀ m) := fun m ↦ by
    have hm : φ m ∈ Set.range φ := ⟨m, rfl⟩
    simp only [x, dite_eq_left hm, φ.injective hm.choose_spec]
  have hxStar_mem : ∀ m : Fin N₀, xStar (φ m) = (xStar₀ m).comp ρφ := fun m ↦ by
    have hm : φ m ∈ Set.range φ := ⟨m, rfl⟩
    simp only [xStar, dite_eq_left hm, φ.injective hm.choose_spec]
  have hx_notMem : ∀ {n : Fin N}, n ∉ Set.range φ → x n = EuclideanSpace.single n (1 : 𝕜) :=
    fun hn ↦ dite_eq_right hn
  have hxStar_notMem :
      ∀ {n : Fin N}, n ∉ Set.range φ → xStar n = innerSL 𝕜 (EuclideanSpace.single n (1 : 𝕜)) :=
    fun hn ↦ dite_eq_right hn
  have hρφ_ιφ : ∀ u : EuclideanSpace 𝕜 (Fin N₀), ρφ (ιφ u) = u := fun u ↦ by
    ext m; rw [restrictFinEuclidean_apply, embedFinEuclidean_apply_mem]
  have hbio : NormedSpace.IsBiorthogonal x xStar := by
    have hpair : ∀ n₁ n₂ : Fin N, xStar n₁ (x n₂) = if n₁ = n₂ then 1 else 0 := fun n₁ n₂ ↦ by
      by_cases hn₁ : n₁ ∈ Set.range φ <;> by_cases hn₂ : n₂ ∈ Set.range φ
      · obtain ⟨m₁, rfl⟩ := hn₁; obtain ⟨m₂, rfl⟩ := hn₂
        rw [hxStar_mem, hx_mem, ContinuousLinearMap.comp_apply, hρφ_ιφ]
        by_cases hEq : m₁ = m₂
        · subst hEq; simp [hbio₀.apply_same]
        · rw [hbio₀.apply_ne hEq, ite_eq_right (fun h ↦ hEq (φ.injective h))]
      · obtain ⟨m₁, rfl⟩ := hn₁
        rw [hxStar_mem, hx_notMem hn₂, ContinuousLinearMap.comp_apply,
          ite_eq_right (fun h : φ m₁ = n₂ ↦ hn₂ ⟨m₁, h⟩)]
        have hzero : ρφ (EuclideanSpace.single n₂ (1 : 𝕜)) = 0 := by
          ext m; rw [restrictFinEuclidean_apply, PiLp.zero_apply, EuclideanSpace.single,
            PiLp.single_apply, ite_eq_right (fun h : φ m = n₂ ↦ hn₂ ⟨m, h⟩)]
        rw [hzero, map_zero]
      · obtain ⟨m₂, rfl⟩ := hn₂
        rw [hxStar_notMem hn₁, hx_mem, innerSL_apply_apply, EuclideanSpace.inner_single_left,
          map_one, one_mul, embedFinEuclidean_apply_notMem φ _ hn₁,
          ite_eq_right (fun h : n₁ = φ m₂ ↦ hn₁ ⟨m₂, h.symm⟩)]
      · rw [hxStar_notMem hn₁, hx_notMem hn₂, innerSL_apply_apply,
          EuclideanSpace.inner_single_left, map_one, one_mul, EuclideanSpace.single,
          PiLp.single_apply]
    exact NormedSpace.isBiorthogonal_iff.mpr
      ⟨fun n ↦ by rw [hpair, ite_eq_left rfl], fun n₁ n₂ hne ↦ by rw [hpair, ite_eq_right hne]⟩
  have hbound : ∀ n : Fin N, ‖x n‖ * ‖xStar n‖ ≤ 1 + ε n.1 := fun n ↦ by
    by_cases hn : n ∈ Set.range φ
    · obtain ⟨m, rfl⟩ := hn
      have hf_norm : ‖xStar (φ m)‖ ≤ ‖xStar₀ m‖ := by
        rw [hxStar_mem]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦
          ((xStar₀ m).le_opNorm (ρφ w)).trans
            (mul_le_mul_of_nonneg_left (norm_restrictFinEuclidean_le φ w) (norm_nonneg _))
      have hprod : ‖x (φ m)‖ * ‖xStar (φ m)‖ ≤ ‖x₀ m‖ * ‖xStar₀ m‖ := by
        rw [hx_mem, ιφ.norm_map]; exact mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
      change _ ≤ 1 + ε (g m.1); linarith [hbound₀ m, hη_le m]
    · rw [hx_notMem hn, hxStar_notMem hn, innerSL_apply_norm 𝕜,
        EuclideanSpace.orthonormal_single.norm_eq_one n, one_mul]
      linarith [hε_nonneg n.1]
  refine ⟨N, x, xStar, Nat.succ_pos _, hbio, hbound, fun π ↦ ?_⟩
  let ψ : Fin N₀ → Fin N := fun m ↦ π.symm (φ m)
  have hψ_inj : Function.Injective ψ := π.symm.injective.comp φ.injective
  obtain ⟨π₀, hmono⟩ := exists_perm_strictMono_comp hψ_inj
  refine (hconst₀ π₀).trans ((finiteBasisConstant_le_iff (finiteBasisConstant_nonneg _ _)).mpr ?_)
  intro r hr1 _ z₀
  let idx : Fin N₀ := ⟨r - 1, by omega⟩
  let Mr : ℕ := (ψ (π₀ idx)).1 + 1
  have hproj_eq : finitePartialSumProj (x ∘ π) (xStar ∘ π) Mr (ιφ z₀) =
      ιφ (finitePartialSumProj (x₀ ∘ π₀) (xStar₀ ∘ π₀) r z₀) := by
    rw [finitePartialSumProj_apply, finitePartialSumProj_apply, map_sum, Finset.sum_filter,
      Finset.sum_filter]
    let termN : Fin N → EuclideanSpace 𝕜 (Fin N) :=
      fun i ↦ if i.1 < Mr then (xStar (π i)) (ιφ z₀) • x (π i) else 0
    change ∑ i : Fin N, termN i = _
    have hsupp : ∀ i : Fin N, i ∉ Finset.univ.image (ψ ∘ π₀) → termN i = 0 := fun i hi ↦ by
      dsimp [termN]; split_ifs with hlt
      · have hnot_range : π i ∉ Set.range φ := by
          rintro ⟨m, hm⟩; apply hi
          refine Finset.mem_image.mpr ⟨π₀.symm m, Finset.mem_univ _, ?_⟩
          rw [Function.comp_apply, π₀.apply_symm_apply]; dsimp [ψ]; rw [hm, π.symm_apply_apply]
        rw [hxStar_notMem hnot_range, innerSL_apply_apply, EuclideanSpace.inner_single_left,
          map_one, one_mul, embedFinEuclidean_apply_notMem φ z₀ hnot_range, zero_smul]
      · rfl
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ψ ∘ π₀)))
      (fun i _ hi ↦ hsupp i hi),
      Finset.sum_image (fun a _ b _ h ↦ (hψ_inj.comp π₀.injective) h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt_iff : (ψ (π₀ j)).1 < Mr ↔ j.1 < r := by
      have hle_iff : (ψ (π₀ j)).1 < Mr ↔ (ψ ∘ π₀) j ≤ (ψ ∘ π₀) idx := by
        simp only [Mr, Function.comp_apply, Fin.le_def]; omega
      rw [hle_iff, hmono.le_iff_le, Fin.le_def]; dsimp [idx]; omega
    dsimp [termN]
    by_cases hjr : j.1 < r
    · rw [ite_eq_left (hlt_iff.mpr hjr), ite_eq_left hjr,
        show π (ψ (π₀ j)) = φ (π₀ j) from π.apply_symm_apply _, hxStar_mem, hx_mem,
        ContinuousLinearMap.comp_apply, hρφ_ιφ, map_smul]
    · rw [ite_eq_right (mt hlt_iff.mp hjr), ite_eq_right hjr]
  rw [← ιφ.norm_map, ← hproj_eq]
  simpa only [ιφ.norm_map] using
    norm_finitePartialSumProj_le_finiteBasisConstant (x ∘ π) (xStar ∘ π)
      (Nat.succ_pos _) (ψ (π₀ idx)).2 (ιφ z₀)

/-- For every nonnegative divergent sequence `ε : ℕ → ℝ` (`∑ ε_n = ∞`) and every `C > 0`, there
exist an integer `N ≥ 1`, an `N`-dimensional Hilbert space `H` over `𝕜`, and a `(1 + ε_n)`-bounded
biorthogonal system `(x, xStar)` in `H` whose basis constant after any permutation of `{1, …, N}`
is at least `C`. -/
theorem exists_finite_hilbert_biorthogonal_permuted_finiteBasisConstant_ge
    (𝕜 : Type u) [RCLike 𝕜] {ε : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ ε n)
    (hε_div : ¬ Summable ε) {C : ℝ} (hC : 0 < C) :
    ∃ (N : ℕ) (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : FiniteDimensional 𝕜 H) (_ : CompleteSpace H)
      (x : Fin N → H) (xStar : Fin N → StrongDual 𝕜 H),
      1 ≤ N ∧
      Module.finrank 𝕜 H = N ∧
      NormedSpace.IsBiorthogonal x xStar ∧
      (∀ n : Fin N, ‖x n‖ * ‖xStar n‖ ≤ 1 + ε n.1) ∧
      ∀ π : Equiv.Perm (Fin N),
        C ≤ finiteBasisConstant (x ∘ π) (xStar ∘ π) := by
  obtain ⟨N, x, xStar, hN, hbio, hbound, hconst⟩ :=
    exists_euclideanSpace_biorthogonal_permuted_finiteBasisConstant_ge 𝕜 hε_nonneg hε_div hC
  exact ⟨N, EuclideanSpace 𝕜 (Fin N), inferInstance, inferInstance, inferInstance, inferInstance,
    x, xStar, hN, finrank_euclideanSpace_fin, hbio, hbound, hconst⟩

end ArbitraryDivergentFinite

/-! ### Orthogonal block-sum strong Markushevich basis in `ℓ²(ℕ, 𝕜)` -/

section BlockSumStrongBasis

private noncomputable def embedBlockLpLin (𝕜 : Type*) [RCLike 𝕜] (S d : ℕ) :
    EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  ∑ k : Fin d, (EuclideanSpace.projₗ k).smulRight (lp.single 2 (S + k.1) (1 : 𝕜))

private lemma embedBlockLpLin_apply_mem {𝕜 : Type*} [RCLike 𝕜] (S d : ℕ)
    (u : EuclideanSpace 𝕜 (Fin d)) (k : Fin d) :
    embedBlockLpLin 𝕜 S d u (S + k.1) = u k := by
  simp only [embedBlockLpLin, LinearMap.sum_apply, LinearMap.smulRight_apply,
    EuclideanSpace.projₗ, PiLp.projₗ_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, lp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
      rw [Pi.single_eq_of_ne (fun hEq ↦ hjk (Fin.ext (by omega)).symm), mul_zero])
    (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same, mul_one]

private lemma embedBlockLpLin_apply_out {𝕜 : Type*} [RCLike 𝕜] (S d : ℕ)
    (u : EuclideanSpace 𝕜 (Fin d)) {j : ℕ} (hj : j < S ∨ S + d ≤ j) :
    embedBlockLpLin 𝕜 S d u j = 0 := by
  simp only [embedBlockLpLin, LinearMap.sum_apply, LinearMap.smulRight_apply,
    EuclideanSpace.projₗ, PiLp.projₗ_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, lp.single_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have := k.2
  rw [Pi.single_eq_of_ne (by omega : j ≠ S + k.1), mul_zero]

private noncomputable def embedBlockLp (𝕜 : Type*) [RCLike 𝕜] (S d : ℕ) :
    EuclideanSpace 𝕜 (Fin d) →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  (embedBlockLpLin 𝕜 S d).isometryOfInner fun u v ↦ by
    have hu : embedBlockLpLin 𝕜 S d u = ∑ k : Fin d, u k • lp.single 2 (S + k.1) (1 : 𝕜) := by
      simp [embedBlockLpLin, EuclideanSpace.projₗ]
    rw [hu, sum_inner, PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, lp.inner_single_left, embedBlockLpLin_apply_mem S d v k]
    simp [RCLike.inner_apply, mul_comm]

private lemma embedBlockLp_apply_mem {𝕜 : Type*} [RCLike 𝕜] (S d : ℕ)
    (u : EuclideanSpace 𝕜 (Fin d)) (k : Fin d) : embedBlockLp 𝕜 S d u (S + k.1) = u k := by
  rw [embedBlockLp, LinearMap.coe_isometryOfInner]; exact embedBlockLpLin_apply_mem S d u k

private lemma embedBlockLp_apply_out {𝕜 : Type*} [RCLike 𝕜] (S d : ℕ)
    (u : EuclideanSpace 𝕜 (Fin d)) {j : ℕ} (hj : j < S ∨ S + d ≤ j) :
    embedBlockLp 𝕜 S d u j = 0 := by
  rw [embedBlockLp, LinearMap.coe_isometryOfInner]; exact embedBlockLpLin_apply_out S d u hj

private noncomputable def restrictBlockLp (𝕜 : Type*) [RCLike 𝕜] (S d : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun k : Fin d ↦ v (S + k.1))
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
    1 fun v ↦ by
      rw [one_mul]
      let r : EuclideanSpace 𝕜 (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ v (S + k.1))
      have hsq : ‖r‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        let img : Finset ℕ := Finset.univ.image (fun k : Fin d ↦ S + k.1)
        have hinj : ∀ a ∈ (Finset.univ : Finset (Fin d)), ∀ b ∈ (Finset.univ : Finset (Fin d)),
            S + a.1 = S + b.1 → a = b := fun _ _ _ _ h ↦ Fin.ext (by omega)
        change ∑ k : Fin d, ‖v (S + k.1)‖ ^ 2 ≤ ‖v‖ ^ 2
        rw [← Finset.sum_image (f := fun j : ℕ ↦ ‖v j‖ ^ 2) hinj]
        exact sum_norm_sq_le_lp_norm_sq v img
      change ‖r‖ ≤ ‖v‖; nlinarith [norm_nonneg r, norm_nonneg v]

private lemma restrictBlockLp_apply {𝕜 : Type*} [RCLike 𝕜] (S d : ℕ)
    (v : lp (fun _ : ℕ ↦ 𝕜) 2) (k : Fin d) : restrictBlockLp 𝕜 S d v k = v (S + k.1) := rfl

private lemma norm_restrictBlockLp_le {𝕜 : Type*} [RCLike 𝕜] (S d : ℕ)
    (v : lp (fun _ : ℕ ↦ 𝕜) 2) : ‖restrictBlockLp 𝕜 S d v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using ((restrictBlockLp 𝕜 S d).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg v))

private structure BlockData (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (S m : ℕ) where
  dim : ℕ
  one_le_dim : 1 ≤ dim
  x : Fin dim → EuclideanSpace 𝕜 (Fin dim)
  xStar : Fin dim → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin dim))
  isBiorthogonal : NormedSpace.IsBiorthogonal x xStar
  norm_mul_le : ∀ k : Fin dim, ‖x k‖ * ‖xStar k‖ ≤ 1 + ε (S + k.1)
  permuted_const_ge : ∀ π : Equiv.Perm (Fin dim),
    (m + 1 : ℝ) ≤ finiteBasisConstant (x ∘ π) (xStar ∘ π)

private noncomputable def chooseBlockData (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ}
    (hε_nonneg : ∀ n, 0 ≤ ε n) (hε_div : ¬ Summable ε) (S m : ℕ) : BlockData 𝕜 ε S m :=
  let hex := exists_euclideanSpace_biorthogonal_permuted_finiteBasisConstant_ge 𝕜
    (fun k ↦ hε_nonneg (k + S)) (not_summable_nat_add hε_div S)
    (show (0 : ℝ) < (m + 1 : ℝ) by positivity)
  let hspec := hex.choose_spec.choose_spec.choose_spec
  { dim := hex.choose, one_le_dim := hspec.1
    x := hex.choose_spec.choose, xStar := hex.choose_spec.choose_spec.choose
    isBiorthogonal := hspec.2.1
    norm_mul_le := fun k ↦ by simpa [Nat.add_comm] using hspec.2.2.1 k
    permuted_const_ge := hspec.2.2.2 }

private noncomputable def blockOffsetSeq (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ}
    (hε_nonneg : ∀ n, 0 ≤ ε n) (hε_div : ¬ Summable ε) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
      let S := blockOffsetSeq 𝕜 hε_nonneg hε_div m
      S + (chooseBlockData 𝕜 hε_nonneg hε_div S m).dim

private lemma not_isPermutedSchauderBasis_of_blocks {𝕜 : Type*} [RCLike 𝕜] {ε : ℕ → ℝ}
    {S : ℕ → ℕ} {B : ∀ m : ℕ, BlockData 𝕜 ε (S m) m}
    {x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2} {f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)}
    (hM : NormedSpace.IsMarkushevichBasis x f)
    (hdecomp : ∀ n : ℕ, ∃ (m : ℕ) (k : Fin (B m).dim), n = S m + k.1)
    (hx_add : ∀ (m : ℕ) (k : Fin (B m).dim),
      x (S m + k.1) = embedBlockLp 𝕜 (S m) (B m).dim ((B m).x k))
    (hf_add : ∀ (m : ℕ) (k : Fin (B m).dim),
      f (S m + k.1) = ((B m).xStar k).comp (restrictBlockLp 𝕜 (S m) (B m).dim))
    (hρ_ι_same : ∀ (m : ℕ) (u : EuclideanSpace 𝕜 (Fin (B m).dim)),
      restrictBlockLp 𝕜 (S m) (B m).dim (embedBlockLp 𝕜 (S m) (B m).dim u) = u)
    (hρ_ι_ne : ∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ → ∀ u : EuclideanSpace 𝕜 (Fin (B m₂).dim),
      restrictBlockLp 𝕜 (S m₁) (B m₁).dim (embedBlockLp 𝕜 (S m₂) (B m₂).dim u) = 0) :
    ¬ IsPermutedSchauderBasis 𝕜 x := by
  rw [isPermutedSchauderBasis_iff]; rintro ⟨π, b, hb⟩
  have hM_perm : NormedSpace.IsMarkushevichBasis (x ∘ π) (f ∘ π) :=
    isMarkushevichBasis_comp_equiv hM π
  have hcoord : b.coord = f ∘ π := eq_of_isFundamental_of_isBiorthogonal hM_perm.isFundamental
    (hb ▸ b.isBiorthogonal) hM_perm.isBiorthogonal
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (b.nnNormProjBound : ℝ)
  let ψ : Fin (B m).dim → ℕ := fun k ↦ π.symm (S m + k.1)
  have hψ_inj : Function.Injective ψ := fun k₁ k₂ hEq ↦ by
    have := π.symm.injective hEq; exact Fin.ext (by omega)
  obtain ⟨πm, hmono⟩ := exists_perm_strictMono_comp hψ_inj
  have hconst_le :
      finiteBasisConstant ((B m).x ∘ πm) ((B m).xStar ∘ πm) ≤ (b.nnNormProjBound : ℝ) := by
    rw [finiteBasisConstant_le_iff (NNReal.coe_nonneg _)]
    intro r hr1 _ z₀
    let idx : Fin (B m).dim := ⟨r - 1, by omega⟩
    let Mr : ℕ := ψ (πm idx) + 1
    let ιm := embedBlockLp 𝕜 (S m) (B m).dim
    have hproj_eq : b.proj Mr (ιm z₀) =
        ιm (finitePartialSumProj ((B m).x ∘ πm) ((B m).xStar ∘ πm) r z₀) := by
      rw [b.proj_apply, finitePartialSumProj_apply, map_sum, Finset.sum_filter]
      let term : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 :=
        fun i ↦ if i < Mr then b.coord i (ιm z₀) • b i else 0
      rw [show ∑ i ∈ Finset.range Mr, b.coord i (ιm z₀) • b i = ∑ i ∈ Finset.range Mr, term i from
        Finset.sum_congr rfl fun i hi ↦ (ite_eq_left (Finset.mem_range.mp hi)).symm]
      let img : Finset ℕ := Finset.univ.image (ψ ∘ πm)
      have hzero_out : ∀ i : ℕ, i ∉ img → term i = 0 := fun i hi ↦ by
        dsimp [term]; split_ifs with hlt
        · rw [hcoord, hb]; dsimp [Function.comp_apply]
          obtain ⟨m', k', hπi⟩ := hdecomp (π i)
          have hm'_ne : m' ≠ m := by
            rintro rfl; apply hi
            refine Finset.mem_image.mpr ⟨πm.symm k', Finset.mem_univ _, ?_⟩
            rw [Function.comp_apply, πm.apply_symm_apply]; dsimp [ψ]
            rw [← hπi, π.symm_apply_apply]
          rw [hπi, hf_add, ContinuousLinearMap.comp_apply, hρ_ι_ne hm'_ne z₀, map_zero, zero_smul]
        · rfl
      have hsum_union : ∑ i ∈ Finset.range Mr, term i = ∑ i ∈ Finset.range Mr ∪ img, term i :=
        Finset.sum_subset Finset.subset_union_left fun i _ hi ↦
          ite_eq_right (mt Finset.mem_range.mpr hi)
      have hsum_img : ∑ i ∈ img, term i = ∑ i ∈ Finset.range Mr ∪ img, term i :=
        Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ hzero_out i hi
      rw [hsum_union, ← hsum_img,
        Finset.sum_image (fun a _ b _ h ↦ (hψ_inj.comp πm.injective) h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt_iff : ψ (πm j) < Mr ↔ j.1 < r := by
        have hle_iff : ψ (πm j) < Mr ↔ (ψ ∘ πm) j ≤ (ψ ∘ πm) idx := by
          simp only [Mr, Function.comp_apply]; omega
        rw [hle_iff, hmono.le_iff_le, Fin.le_def]; dsimp [idx]; omega
      dsimp [term]
      by_cases hjr : j.1 < r
      · rw [ite_eq_left (hlt_iff.mpr hjr), ite_eq_left hjr, hcoord, hb]; dsimp [Function.comp_apply]
        rw [show π (ψ (πm j)) = S m + (πm j).1 from π.apply_symm_apply _, hf_add, hx_add,
          ContinuousLinearMap.comp_apply, hρ_ι_same, map_smul]
      · rw [ite_eq_right (mt hlt_iff.mp hjr), ite_eq_right hjr]
    rw [← ιm.norm_map, ← hproj_eq, ← ιm.norm_map z₀]
    exact ((b.proj Mr).le_opNorm (ιm z₀)).trans
      (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound Mr) (norm_nonneg _))
  linarith [(B m).permuted_const_ge πm]

private lemma exists_block_offset_decomp {S d : ℕ → ℕ} (hS0 : S 0 = 0)
    (hS_succ : ∀ m, S (m + 1) = S m + d m) (hd_pos : ∀ m, 1 ≤ d m) :
    StrictMono S ∧ ∃ mOf : ℕ → ℕ,
      (∀ n, S (mOf n) ≤ n ∧ n < S (mOf n) + d (mOf n)) ∧
      ∀ (m : ℕ) (k : Fin (d m)), mOf (S m + k.1) = m := by
  have hS_strict : StrictMono S := strictMono_nat_of_lt_succ fun m ↦ by
    rw [hS_succ]; have := hd_pos m; omega
  have hex_m : ∀ n : ℕ, ∃ m : ℕ, n < S (m + 1) := fun n ↦
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hS_strict.id_le (n + 1))⟩
  let mOf : ℕ → ℕ := fun n ↦ Nat.find (hex_m n)
  have hmOf_hi : ∀ n : ℕ, n < S (mOf n) + d (mOf n) := fun n ↦
    hS_succ (mOf n) ▸ Nat.find_spec (hex_m n)
  have hmOf_lo : ∀ n : ℕ, S (mOf n) ≤ n := fun n ↦ by
    rcases eq_or_ne (mOf n) 0 with h0 | hpos
    · rw [h0, hS0]; exact Nat.zero_le n
    · have hprev := Nat.find_min (hex_m n) (by omega : mOf n - 1 < mOf n)
      rw [show mOf n - 1 + 1 = mOf n by omega] at hprev; omega
  refine ⟨hS_strict, mOf, fun n ↦ ⟨hmOf_lo n, hmOf_hi n⟩, fun m k ↦ ?_⟩
  have hlo := hmOf_lo (S m + k.1); have hhi := hmOf_hi (S m + k.1); have hk := k.2
  rcases lt_trichotomy (mOf (S m + k.1)) m with hlt | hEq | hgt
  · have hle := hS_strict.monotone (by omega : mOf (S m + k.1) + 1 ≤ m)
    rw [hS_succ] at hle; omega
  · exact hEq
  · have hle := hS_strict.monotone (by omega : m + 1 ≤ mOf (S m + k.1))
    rw [hS_succ] at hle; omega

/-- For every nonnegative sequence `ε : ℕ → ℝ` with `∑ ε_n = ∞`, `ℓ²(ℕ, 𝕜)` (`𝕜 = ℝ` or `ℂ`)
admits a `(1 + ε)`-bounded strong Markushevich basis that is not a Schauder basis after any
permutation of its elements. -/
theorem exists_isStrongMarkushevichBasis_not_isPermutedSchauderBasis_lp_two
    (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ ε n) (hε_div : ¬ Summable ε) :
    ∃ (x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2) (f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      IsOneAddBoundedMarkushevichBasis ε x f ∧
      IsStrongMarkushevichBasis x f ∧ ¬ IsPermutedSchauderBasis 𝕜 x := by
  classical
  let S : ℕ → ℕ := blockOffsetSeq 𝕜 hε_nonneg hε_div
  let B : ∀ m : ℕ, BlockData 𝕜 ε (S m) m := fun m ↦ chooseBlockData 𝕜 hε_nonneg hε_div (S m) m
  have hS_succ : ∀ m : ℕ, S (m + 1) = S m + (B m).dim := fun _ ↦ rfl
  obtain ⟨hS_strict, mOf, hmOf_bounds, hmOf_add⟩ :=
    exists_block_offset_decomp (S := S) (d := fun m ↦ (B m).dim) rfl hS_succ
      (fun m ↦ (B m).one_le_dim)
  let xBlock : ∀ m : ℕ, Fin (B m).dim → lp (fun _ : ℕ ↦ 𝕜) 2 :=
    fun m k ↦ embedBlockLp 𝕜 (S m) (B m).dim ((B m).x k)
  let fBlock : ∀ m : ℕ, Fin (B m).dim → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    fun m k ↦ ((B m).xStar k).comp (restrictBlockLp 𝕜 (S m) (B m).dim)
  let x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 :=
    fun n ↦ xBlock (mOf n) ⟨n - S (mOf n), by have := hmOf_bounds n; omega⟩
  let f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    fun n ↦ fBlock (mOf n) ⟨n - S (mOf n), by have := hmOf_bounds n; omega⟩
  have hx_add : ∀ (m : ℕ) (k : Fin (B m).dim), x (S m + k.1) = xBlock m k := fun m k ↦ by
    have hgen : ∀ (m' : ℕ) (hb : S m' ≤ S m + k.1 ∧ S m + k.1 < S m' + (B m').dim),
        m' = m → xBlock m' ⟨S m + k.1 - S m', by omega⟩ = xBlock m k := by
      rintro m' _ rfl; congr 1; ext; dsimp; omega
    exact hgen (mOf (S m + k.1)) (hmOf_bounds _) (hmOf_add m k)
  have hf_add : ∀ (m : ℕ) (k : Fin (B m).dim), f (S m + k.1) = fBlock m k := fun m k ↦ by
    have hgen : ∀ (m' : ℕ) (hb : S m' ≤ S m + k.1 ∧ S m + k.1 < S m' + (B m').dim),
        m' = m → fBlock m' ⟨S m + k.1 - S m', by omega⟩ = fBlock m k := by
      rintro m' _ rfl; congr 1; ext; dsimp; omega
    exact hgen (mOf (S m + k.1)) (hmOf_bounds _) (hmOf_add m k)
  have h_out_ne : ∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ → ∀ (k : Fin (B m₁).dim)
      (u : EuclideanSpace 𝕜 (Fin (B m₂).dim)),
      embedBlockLp 𝕜 (S m₂) (B m₂).dim u (S m₁ + k.1) = 0 := by
    intro m₁ m₂ hne k u
    refine embedBlockLp_apply_out (S m₂) (B m₂).dim u ?_
    have := k.2
    rcases lt_trichotomy m₁ m₂ with hlt | hEq | hgt
    · left; have hle := hS_strict.monotone (by omega : m₁ + 1 ≤ m₂); rw [hS_succ] at hle; omega
    · exact absurd hEq hne
    · right; have hle := hS_strict.monotone (by omega : m₂ + 1 ≤ m₁); rw [hS_succ] at hle; omega
  have hρ_ι_same : ∀ (m : ℕ) (u : EuclideanSpace 𝕜 (Fin (B m).dim)),
      restrictBlockLp 𝕜 (S m) (B m).dim (embedBlockLp 𝕜 (S m) (B m).dim u) = u := fun m u ↦ by
    ext k; rw [restrictBlockLp_apply, embedBlockLp_apply_mem]
  have hρ_ι_ne : ∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ → ∀ u : EuclideanSpace 𝕜 (Fin (B m₂).dim),
      restrictBlockLp 𝕜 (S m₁) (B m₁).dim (embedBlockLp 𝕜 (S m₂) (B m₂).dim u) = 0 := by
    intro m₁ m₂ hne u; ext k; rw [restrictBlockLp_apply, PiLp.zero_apply]; exact h_out_ne hne k u
  have hdecomp : ∀ n : ℕ, ∃ (m : ℕ) (k : Fin (B m).dim), n = S m + k.1 := fun n ↦
    ⟨mOf n, ⟨n - S (mOf n), by have := hmOf_bounds n; omega⟩,
      by have := (hmOf_bounds n).1; dsimp; omega⟩
  have hbio : NormedSpace.IsBiorthogonal x f := by
    have hpair : ∀ n₁ n₂ : ℕ, f n₁ (x n₂) = if n₁ = n₂ then 1 else 0 := fun n₁ n₂ ↦ by
      obtain ⟨m₁, k₁, rfl⟩ := hdecomp n₁; obtain ⟨m₂, k₂, rfl⟩ := hdecomp n₂
      rw [hf_add, hx_add]; dsimp [fBlock, xBlock]
      by_cases hm : m₁ = m₂
      · subst hm; rw [hρ_ι_same]
        by_cases hk : k₁ = k₂
        · subst hk; simp [(B m₁).isBiorthogonal.apply_same]
        · rw [(B m₁).isBiorthogonal.apply_ne hk, ite_eq_right (fun h ↦ hk (Fin.ext (by omega)))]
      · have hne : S m₁ + k₁.1 ≠ S m₂ + k₂.1 := fun hEq ↦ hm (by
          have hmEq := congrArg mOf hEq; rwa [hmOf_add, hmOf_add] at hmEq)
        rw [hρ_ι_ne hm, map_zero, ite_eq_right hne]
    exact NormedSpace.isBiorthogonal_iff.mpr
      ⟨fun n ↦ by rw [hpair, ite_eq_left rfl], fun n₁ n₂ hne ↦ by rw [hpair, ite_eq_right hne]⟩
  have hbound : ∀ n : ℕ, ‖x n‖ * ‖f n‖ ≤ 1 + ε n := fun n ↦ by
    obtain ⟨m, k, rfl⟩ := hdecomp n; rw [hx_add, hf_add]
    have hf_norm : ‖fBlock m k‖ ≤ ‖(B m).xStar k‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
        (((B m).xStar k).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_restrictBlockLp_le (S m) (B m).dim v) (norm_nonneg _))
    rw [show ‖xBlock m k‖ = ‖(B m).x k‖ from (embedBlockLp 𝕜 (S m) (B m).dim).norm_map _]
    exact (mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)).trans ((B m).norm_mul_le k)
  have hblock_expand : ∀ (m : ℕ) (u : EuclideanSpace 𝕜 (Fin (B m).dim)),
      u = ∑ k : Fin (B m).dim, (B m).xStar k u • (B m).x k :=
    fun m u ↦ eq_sum_biorthogonal_of_finrank_eq finrank_euclideanSpace_fin (B m).isBiorthogonal u
  have htot : NormedSpace.IsTotalDual f := NormedSpace.isTotalDual_iff.mpr fun v hv ↦ by
    ext j; obtain ⟨m, k₀, rfl⟩ := hdecomp j
    have hu_zero : restrictBlockLp 𝕜 (S m) (B m).dim v = 0 := by
      rw [hblock_expand m (restrictBlockLp 𝕜 (S m) (B m).dim v)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hfk : (B m).xStar k (restrictBlockLp 𝕜 (S m) (B m).dim v) = f (S m + k.1) v := by
        rw [hf_add]; rfl
      rw [hfk, hv (S m + k.1), zero_smul]
    have hcoord := restrictBlockLp_apply (S m) (B m).dim v k₀
    rwa [hu_zero, PiLp.zero_apply, eq_comm] at hcoord
  have hstrong_all : ∀ v : lp (fun _ : ℕ ↦ 𝕜) 2,
      v ∈ (Submodule.span 𝕜 (Set.range fun n ↦ f n v • x n)).topologicalClosure := fun v ↦ by
    let W : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
      Submodule.span 𝕜 (Set.range fun n ↦ f n v • x n)
    let trunc : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun K ↦ ∑ j ∈ Finset.range K, lp.single 2 j (v j)
    have htrunc_block : ∀ M : ℕ, trunc (S M) = ∑ m ∈ Finset.range M,
        embedBlockLp 𝕜 (S m) (B m).dim (restrictBlockLp 𝕜 (S m) (B m).dim v) := fun M ↦ by
      ext j; simp only [trunc, lp.coeFn_sum, Finset.sum_apply, lp.single_apply,
        Finset.sum_pi_single]
      obtain ⟨m, k, rfl⟩ := hdecomp j
      by_cases hmM : m < M
      · have hj_lt : S m + k.1 < S M := by
          have hle := hS_strict.monotone (by omega : m + 1 ≤ M)
          rw [hS_succ] at hle; have := k.2; omega
        rw [ite_eq_left (Finset.mem_range.mpr hj_lt),
          Finset.sum_eq_single m (fun m' _ hm' ↦ h_out_ne hm'.symm k _)
            (fun hm_not ↦ absurd (Finset.mem_range.mpr hmM) hm_not),
          embedBlockLp_apply_mem, restrictBlockLp_apply]
      · have hj_ge : ¬ S m + k.1 < S M := by have := hS_strict.monotone (by omega : M ≤ m); omega
        rw [ite_eq_right (mt Finset.mem_range.mp hj_ge)]
        exact (Finset.sum_eq_zero fun m' hm' ↦
          h_out_ne (by have := Finset.mem_range.mp hm'; omega) k _).symm
    have htrunc_mem : ∀ M : ℕ, trunc (S M) ∈ W := fun M ↦ by
      rw [htrunc_block M]; refine Submodule.sum_mem W fun m _ ↦ ?_
      have hproj : embedBlockLp 𝕜 (S m) (B m).dim (restrictBlockLp 𝕜 (S m) (B m).dim v) =
          ∑ k : Fin (B m).dim, f (S m + k.1) v • x (S m + k.1) := by
        conv_lhs => rw [hblock_expand m (restrictBlockLp 𝕜 (S m) (B m).dim v)]
        rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, hf_add, hx_add]; rfl
      rw [hproj]; exact Submodule.sum_mem W fun k _ ↦ Submodule.subset_span ⟨_, rfl⟩
    have htend : Filter.Tendsto (fun M : ℕ ↦ trunc (S M)) Filter.atTop (nhds v) :=
      (lp.hasSum_single ENNReal.ofNat_ne_top v).tendsto_sum_nat.comp hS_strict.tendsto_atTop
    exact W.isClosed_topologicalClosure.mem_of_tendsto htend
      (Eventually.of_forall fun M ↦ Submodule.le_topologicalClosure W (htrunc_mem M))
  have hfund : NormedSpace.IsFundamental 𝕜 x := by
    rw [NormedSpace.isFundamental_iff, eq_top_iff]; intro v _
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_) (hstrong_all v)
    rintro _ ⟨n, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hM : NormedSpace.IsMarkushevichBasis x f :=
    NormedSpace.isMarkushevichBasis_iff.mpr ⟨hbio, hfund, htot⟩
  exact ⟨x, f, isOneAddBoundedMarkushevichBasis_iff.mpr ⟨hM, hbound⟩,
    isStrongMarkushevichBasis_iff.mpr ⟨hM, hstrong_all⟩,
    not_isPermutedSchauderBasis_of_blocks hM hdecomp hx_add hf_add hρ_ι_same hρ_ι_ne⟩

/-- For every nonnegative null-convergent sequence `ε : ℕ → ℝ` (`ε_n → 0`) with `∑ ε_n = ∞`,
`ℓ²(ℕ, 𝕜)` (`𝕜 = ℝ` or `ℂ`) admits an almost Auerbach `(1 + ε)`-bounded strong Markushevich basis
that is not a Schauder basis after any permutation of its elements. -/
theorem exists_almostAuerbach_isStrongMarkushevichBasis_not_isPermutedSchauderBasis_lp_two
    (𝕜 : Type*) [RCLike 𝕜] {ε : ℕ → ℝ} (hε_nonneg : ∀ n, 0 ≤ ε n)
    (hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0)) (hε_div : ¬ Summable ε) :
    ∃ (x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2)
      (f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      IsOneAddBoundedMarkushevichBasis ε x f ∧
      IsAlmostAuerbachMarkushevichBasis x f ∧
      IsStrongMarkushevichBasis x f ∧
      ¬ IsPermutedSchauderBasis 𝕜 x := by
  obtain ⟨x, f, hM, hstrong, hnot_perm⟩ :=
    exists_isStrongMarkushevichBasis_not_isPermutedSchauderBasis_lp_two 𝕜 hε_nonneg hε_div
  exact ⟨x, f, hM, isAlmostAuerbachMarkushevichBasis_iff.mpr ⟨ε, hε_nonneg, hε_tendsto, hM⟩,
    hstrong, hnot_perm⟩

end BlockSumStrongBasis

end Papers.arxiv_2406_16467
