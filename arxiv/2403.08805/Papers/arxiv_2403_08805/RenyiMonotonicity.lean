module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymyr Braiman, Anatoliy Malyarenko,
   Yuliya Mishura, Yevheniia Anastasiia Rudyk, "Properties of Shannon and R\'{e}nyi entropies of
   the Poisson distribution as the functions of intensity parameter", arXiv:2403.08805 (v1),
   https://arxiv.org/abs/2403.08805. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08805.PoissonPartialSums

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Strict Monotonicity of Rényi Entropy of the Poisson Distribution (`arXiv:2403.08805`)

Formalization of Section 3 Theorem 2 (strict monotonicity of `ψ(α, λ)` and of the Poisson Rényi
entropy `H_R^α(λ)` as functions of the intensity parameter `λ > 0` for `α > 0`, `α ≠ 1`),
together with the `InformationTheory.pmfRenyiEntropy` bridge, following
`Poisson.tex` (`arXiv:2403.08805v1`).

## Main declarations

- `Papers.arxiv_2403_08805.strictMonoOn_poissonPsi`,
  `Papers.arxiv_2403_08805.strictAntiOn_poissonPsi`,
  `Papers.arxiv_2403_08805.strictMonoOn_poissonRenyiEntropy`,
  `Papers.arxiv_2403_08805.strictMono_pmfRenyiEntropy_poissonPMF`,
  `Papers.arxiv_2403_08805.exists_poissonRenyi_monotonicity_witness`.

## Source correspondence

In `Poisson.tex` (`arXiv:2403.08805v1`):
- Section 3, Theorem 2: `strictMonoOn_poissonPsi`,
  `strictAntiOn_poissonPsi`, `strictMonoOn_poissonRenyiEntropy`,
  `strictMono_pmfRenyiEntropy_poissonPMF`.
- Concrete non-vacuity witness: `exists_poissonRenyi_monotonicity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_08805

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory

/-! ### Section 3, Theorem 2: Strict monotonicity of `ψ(α, λ)` and `H_R^α(λ)` -/

private lemma exists_poissonDecRearr_tail_alignment {lam : ℝ} (hlam : 0 < lam) :
    ∃ N : ℕ, ∀ n ≥ N,
      poissonDecRearr lam n = poissonWeight lam n ∧
        ∑' k : ℕ, poissonDecRearr lam (n + 1 + k) ≤ poissonDecRearr lam n := by
  let M₀ : ℕ := Nat.ceil (2 * lam) + 1
  have hM₀_gt : 2 * lam < (M₀ : ℝ) := by
    have hceil : 2 * lam ≤ (Nat.ceil (2 * lam) : ℝ) := Nat.le_ceil (2 * lam)
    have hcast : (M₀ : ℝ) = (Nat.ceil (2 * lam) : ℝ) + 1 := by
      simp [M₀]
    linarith
  have hstep_half : ∀ j : ℕ, M₀ ≤ j →
      poissonWeight lam (j + 1) ≤ (1 / 2 : ℝ) * poissonWeight lam j := by
    intro j hj
    rw [poissonWeight_succ]
    have hj_r : (M₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hratio : lam / ((j : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hj1_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact mul_le_mul_of_nonneg_right hratio (poissonWeight_pos lam hlam j).le
  have hstrict_tail : ∀ i j : ℕ, M₀ ≤ i → i < j →
      poissonWeight lam j < poissonWeight lam i := by
    intro i j hi hij
    have hi_r : (M₀ : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
    exact poissonWeight_lt_of_lt_of_lam_le hlam hij (by linarith)
  have hIic_ne : (Finset.Iic M₀).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M₀)⟩
  let μ : ℝ := (Finset.Iic M₀).inf' hIic_ne (poissonWeight lam)
  have hμ_pos : 0 < μ := by
    obtain ⟨j₀, _, hj₀⟩ := (Finset.Iic M₀).exists_mem_eq_inf' hIic_ne (poissonWeight lam)
    change μ = poissonWeight lam j₀ at hj₀
    rw [hj₀]
    exact poissonWeight_pos lam hlam j₀
  have hμ_le : ∀ j ≤ M₀, μ ≤ poissonWeight lam j :=
    fun j hj ↦ Finset.inf'_le (poissonWeight lam) (Finset.mem_Iic.mpr hj)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_poissonWeight_zero lam hlam.le) μ hμ_pos
  have hN₀_lt : ∀ k : ℕ, N₀ ≤ k → poissonWeight lam k < μ := by
    intro k hk
    have hdist := hN₀ k hk
    rwa [Real.dist_eq, sub_zero, abs_of_pos (poissonWeight_pos lam hlam k)] at hdist
  let N := max N₀ (M₀ + 1)
  have hrearr : ∀ m : ℕ, N ≤ m → poissonDecRearr lam m = poissonWeight lam m := by
    intro m hm
    have hmN₀ : N₀ ≤ m := (le_max_left N₀ (M₀ + 1)).trans hm
    have hmM₀ : M₀ + 1 ≤ m := (le_max_right N₀ (M₀ + 1)).trans hm
    have hrank_m : Sequence.rankSeq (poissonWeight lam) (poissonWeight_pos lam hlam)
        (tendsto_poissonWeight_zero lam hlam.le) m = m := by
      rw [Sequence.rankSeq_def]
      suffices hset :
          (Sequence.finite_setOf_rankLt (poissonWeight lam) (poissonWeight_pos lam hlam)
            (tendsto_poissonWeight_zero lam hlam.le) m).toFinset = Finset.range m by
        rw [hset, Finset.card_range]
      ext i
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Sequence.rankLt_iff, Finset.mem_range]
      constructor
      · rintro (hlt | ⟨_, hilt⟩)
        · by_contra! hmi
          rcases eq_or_lt_of_le hmi with rfl | hlt_mi
          · exact lt_irrefl _ hlt
          · exact absurd hlt (not_lt_of_gt (hstrict_tail m i (by omega) hlt_mi))
        · exact hilt
      · intro him
        rcases le_or_gt i M₀ with hiM₀ | hiM₀
        · exact Or.inl ((hN₀_lt m hmN₀).trans_le (hμ_le i hiM₀))
        · exact Or.inl (hstrict_tail i m hiM₀.le him)
    rw [poissonDecRearr_eq hlam, Sequence.decRearr_apply, ← hrank_m, Sequence.decPerm_rankSeq,
      hrank_m]
  refine ⟨N, fun n hn ↦ ⟨hrearr n hn, ?_⟩⟩
  have hnM₀ : M₀ + 1 ≤ n := (le_max_right N₀ (M₀ + 1)).trans hn
  have htail_le : ∀ k : ℕ,
      poissonDecRearr lam (n + 1 + k) ≤ (1 / 2 : ℝ) ^ (k + 1) * poissonWeight lam n := by
    intro k
    rw [hrearr (n + 1 + k) (by omega)]
    induction k with
    | zero =>
      simpa using hstep_half n (by omega)
    | succ k ih =>
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega]
      calc
        poissonWeight lam ((n + 1 + k) + 1)
          ≤ (1 / 2 : ℝ) * poissonWeight lam (n + 1 + k) := hstep_half (n + 1 + k) (by omega)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * poissonWeight lam n) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1 + 1) * poissonWeight lam n := by ring
  have hsum_tail : Summable (fun k : ℕ ↦ poissonDecRearr lam (n + 1 + k)) :=
    (hasSum_poissonDecRearr hlam).summable.comp_injective (fun a b h ↦ by omega)
  have hgeom0 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_geom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * poissonWeight lam n) :=
    (hgeom0.mul_right ((1 / 2 : ℝ) * poissonWeight lam n)).congr fun k ↦ by ring
  have htsum_le : (∑' k : ℕ, poissonDecRearr lam (n + 1 + k)) ≤
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * poissonWeight lam n :=
    hsum_tail.tsum_le_tsum htail_le hsum_geom
  have hgeom_val : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * poissonWeight lam n) =
      poissonWeight lam n := by
    have hcongr : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * poissonWeight lam n) =
        fun k : ℕ ↦ ((1 / 2 : ℝ) * poissonWeight lam n) * (1 / 2 : ℝ) ^ k := by
      ext k
      ring
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  linarith [hrearr n hn]

private lemma exists_poissonDecRearr_strict_step {lam : ℝ} (hlam : 0 < lam) :
    ∃ m : ℕ, poissonDecRearr lam (m + 1) < poissonDecRearr lam m := by
  by_contra! hle
  have hconst : ∀ m : ℕ, poissonDecRearr lam m = poissonDecRearr lam 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      exact le_antisymm ((poissonDecRearr_antitone hlam (Nat.le_succ m)).trans_eq ih)
        (ih.symm.trans_le (hle m))
  have hlim := (tendsto_poissonDecRearr_zero hlam).congr hconst
  have hzero : poissonDecRearr lam 0 = 0 := tendsto_const_nhds_iff.mp hlim
  exact (poissonDecRearr_pos hlam 0).ne' hzero

private def appendTailTuple (f : ℕ → ℝ) (c : ℝ) (n : ℕ) : Fin (n + 2) → ℝ :=
  fun k ↦ if k.val ≤ n then f k.val else c

private lemma appendTailTuple_antitone {f : ℕ → ℝ} {c : ℝ} {n : ℕ}
    (hf : Antitone f) (hcn : c ≤ f n) :
    Antitone (appendTailTuple f c n) := by
  intro j k hjk
  dsimp only [appendTailTuple]
  by_cases hkn : k.val ≤ n
  · have hjn : j.val ≤ n := (Fin.le_def.mp hjk).trans hkn
    simp only [hkn, hjn, ↓reduceIte]
    exact hf (Fin.le_def.mp hjk)
  · simp only [hkn, ↓reduceIte]
    by_cases hjn : j.val ≤ n
    · simp only [hjn, ↓reduceIte]
      exact hcn.trans (hf hjn)
    · simp only [hjn, ↓reduceIte, le_rfl]

private lemma sum_Iic_appendTailTuple {n : ℕ} (f : ℕ → ℝ) (c : ℝ) (i : Fin (n + 2))
    (hi : i.val ≤ n) :
    (∑ k ∈ Finset.Iic i, appendTailTuple f c n k) =
      ∑ r ∈ Finset.range (i.val + 1), f r := by
  refine Finset.sum_bij (fun k _ ↦ k.val) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hk))
  · rw [Finset.mem_range] at hr
    exact ⟨⟨r, by omega⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp hr)), rfl⟩
  · have hk_le : k.val ≤ n := (Fin.le_def.mp (Finset.mem_Iic.mp hk)).trans hi
    simp only [appendTailTuple, hk_le, ↓reduceIte]

private lemma sum_univ_appendTailTuple {n : ℕ} (f : ℕ → ℝ) (c : ℝ) :
    (∑ k : Fin (n + 2), appendTailTuple f c n k) =
      (∑ r ∈ Finset.range (n + 1), f r) + c := by
  rw [Fin.sum_univ_castSucc]
  simp only [appendTailTuple, Fin.val_last, show ¬ (n + 1 ≤ n) by omega, ↓reduceIte,
    Fin.val_castSucc]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k ≤ n then f k else c) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  simp only [Nat.lt_succ_iff.mp hk, ↓reduceIte]

private lemma tendsto_rpow_tail_zero {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (∑' k : ℕ, poissonDecRearr lam (n + 1 + k)) ^ α) atTop (𝓝 0) := by
  have hsum := (hasSum_poissonDecRearr hlam).summable
  have htail_eq : (fun n : ℕ ↦ ∑' k : ℕ, poissonDecRearr lam (n + 1 + k)) =
      fun n : ℕ ↦ (∑' k : ℕ, poissonDecRearr lam k) -
        ∑ k ∈ Finset.range (n + 1), poissonDecRearr lam k := by
    ext n
    have hcomm : (∑' k : ℕ, poissonDecRearr lam (n + 1 + k)) =
        ∑' i : ℕ, poissonDecRearr lam (i + (n + 1)) :=
      tsum_congr fun k ↦ by rw [add_comm]
    linarith [hsum.sum_add_tsum_nat_add (n + 1)]
  have hlim_tail : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, poissonDecRearr lam (n + 1 + k))
      atTop (𝓝 0) := by
    rw [htail_eq]
    have hpart : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), poissonDecRearr lam k)
        atTop (𝓝 (∑' k : ℕ, poissonDecRearr lam k)) :=
      hsum.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
    simpa using (tendsto_const_nhds (x := ∑' k : ℕ, poissonDecRearr lam k)).sub hpart
  have hlim_rpow : Tendsto (fun n : ℕ ↦ (∑' k : ℕ, poissonDecRearr lam (n + 1 + k)) ^ α)
      atTop (𝓝 ((0 : ℝ) ^ α)) :=
    ((Real.continuous_rpow_const hα.le).tendsto 0).comp hlim_tail
  simpa [Real.zero_rpow hα.ne'] using hlim_rpow

private lemma poissonPsi_perturbation_bound {α lam₁ lam₂ : ℝ} (hα : 0 < α)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt : lam₁ < lam₂) :
    ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧
      poissonDecRearr lam₁ (m + 1) + δ < poissonDecRearr lam₁ m - δ ∧
      let Δ := ((poissonDecRearr lam₁ m - δ) ^ α + (poissonDecRearr lam₁ (m + 1) + δ) ^ α) -
        ((poissonDecRearr lam₁ m) ^ α + (poissonDecRearr lam₁ (m + 1)) ^ α)
      (α < 1 → poissonPsi α lam₁ + Δ ≤ poissonPsi α lam₂) ∧
      (1 < α → poissonPsi α lam₂ ≤ poissonPsi α lam₁ + Δ) := by
  let q₁ := poissonDecRearr lam₁
  let q₂ := poissonDecRearr lam₂
  obtain ⟨m, hm⟩ := exists_poissonDecRearr_strict_step hlam₁
  have hS : poissonPartialSum m lam₂ < poissonPartialSum m lam₁ :=
    strictAntiOn_poissonPartialSum m hlam₁ hlam₂ hlt
  let gap := min (q₁ m - q₁ (m + 1)) (poissonPartialSum m lam₁ - poissonPartialSum m lam₂)
  have hgap_pos : 0 < gap := lt_min (sub_pos.mpr hm) (sub_pos.mpr hS)
  let δ := (1 / 4 : ℝ) * gap
  have hδ_pos : 0 < δ := mul_pos (by norm_num) hgap_pos
  have hδ_diff : 2 * δ < q₁ m - q₁ (m + 1) := by
    have h1 : gap ≤ q₁ m - q₁ (m + 1) := min_le_left _ _
    dsimp only [δ]
    linarith [hgap_pos]
  have hδ_sum : δ < poissonPartialSum m lam₁ - poissonPartialSum m lam₂ := by
    have h2 : gap ≤ poissonPartialSum m lam₁ - poissonPartialSum m lam₂ := min_le_right _ _
    dsimp only [δ]
    linarith [hgap_pos]
  have hmid_lt : q₁ (m + 1) + δ < q₁ m - δ := by linarith
  let qtilde : ℕ → ℝ := fun k ↦
    if k = m then q₁ m - δ else if k = m + 1 then q₁ (m + 1) + δ else q₁ k
  have hqtilde_anti : Antitone qtilde := by
    intro j k hjk
    rcases eq_or_lt_of_le hjk with rfl | hjk_lt
    · exact le_rfl
    · have hq₁_anti := poissonDecRearr_antitone hlam₁
      by_cases hjm : j = m
      · rw [hjm]
        simp only [qtilde, ↓reduceIte]
        by_cases hkm1 : k = m + 1
        · rw [hkm1]
          simp only [show m + 1 ≠ m by omega, ↓reduceIte]
          exact hmid_lt.le
        · simp only [show k ≠ m by omega, hkm1, ↓reduceIte]
          exact (hq₁_anti (by omega : m + 1 ≤ k)).trans (by linarith)
      · by_cases hjm1 : j = m + 1
        · rw [hjm1]
          simp only [qtilde, show m + 1 ≠ m by omega, ↓reduceIte,
            show k ≠ m by omega, show k ≠ m + 1 by omega]
          exact (hq₁_anti (by omega : m + 1 ≤ k)).trans (by linarith)
        · simp only [qtilde, hjm, hjm1, ↓reduceIte]
          by_cases hkm : k = m
          · rw [hkm]
            simp only [↓reduceIte]
            exact (by linarith : q₁ m - δ ≤ q₁ m).trans (hq₁_anti (by omega : j ≤ m))
          · by_cases hkm1 : k = m + 1
            · rw [hkm1]
              simp only [show m + 1 ≠ m by omega, ↓reduceIte]
              have hjm_lt : j < m := by omega
              exact hmid_lt.le.trans ((by linarith : q₁ m - δ ≤ q₁ m).trans (hq₁_anti hjm_lt.le))
            · simp only [hkm, hkm1, ↓reduceIte]
              exact hq₁_anti hjk_lt.le
  have hqtilde_sum_eq : ∀ n : ℕ, m + 1 ≤ n →
      (∑ k ∈ Finset.range (n + 1), qtilde k) = ∑ k ∈ Finset.range (n + 1), q₁ k := by
    intro n hn
    have hsplit : ∀ f : ℕ → ℝ,
        (∑ k ∈ Finset.range (n + 1), f k) =
          f m + f (m + 1) +
            ∑ k ∈ ((Finset.range (n + 1)).erase m).erase (m + 1), f k := by
      intro f
      have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hm1_mem : m + 1 ∈ (Finset.range (n + 1)).erase m :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase (Finset.range (n + 1)) f hm_mem,
        ← Finset.add_sum_erase ((Finset.range (n + 1)).erase m) f hm1_mem]
      ring
    rw [hsplit qtilde, hsplit q₁]
    have hpair : qtilde m + qtilde (m + 1) = q₁ m + q₁ (m + 1) := by
      simp only [qtilde, ↓reduceIte, show m + 1 ≠ m by omega]
      ring
    have hrest : (∑ k ∈ ((Finset.range (n + 1)).erase m).erase (m + 1), qtilde k) =
        ∑ k ∈ ((Finset.range (n + 1)).erase m).erase (m + 1), q₁ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm1 : k ≠ m + 1 := (Finset.mem_erase.mp hk).1
      have hkm : k ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [qtilde, hkm, hkm1, ↓reduceIte]
    rw [hpair, hrest]
  have hpref_nat : ∀ i : ℕ,
      (∑ k ∈ Finset.range (i + 1), q₂ k) ≤ ∑ k ∈ Finset.range (i + 1), qtilde k := by
    intro i
    have hSi : poissonPartialSum i lam₂ < poissonPartialSum i lam₁ :=
      strictAntiOn_poissonPartialSum i hlam₁ hlam₂ hlt
    rw [poissonPartialSum_def, poissonPartialSum_def] at hSi
    rcases lt_trichotomy i m with him | him | him
    · have heq : (∑ k ∈ Finset.range (i + 1), qtilde k) =
          ∑ k ∈ Finset.range (i + 1), q₁ k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [qtilde, show k ≠ m by omega, show k ≠ m + 1 by omega, ↓reduceIte]
      rw [heq]
      exact hSi.le
    · rw [him] at hSi ⊢
      have heq : (∑ k ∈ Finset.range (m + 1), qtilde k) =
          (∑ k ∈ Finset.range (m + 1), q₁ k) - δ := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ q₁ m]
        have hcongr : (∑ k ∈ Finset.range m, qtilde k) = ∑ k ∈ Finset.range m, q₁ k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k < m := Finset.mem_range.mp hk
          simp only [qtilde, show k ≠ m by omega, show k ≠ m + 1 by omega, ↓reduceIte]
        rw [hcongr]
        simp only [qtilde, ↓reduceIte]
        ring
      rw [heq]
      have hδ_sum' :
          δ < (∑ k ∈ Finset.range (m + 1), q₁ k) - ∑ k ∈ Finset.range (m + 1), q₂ k := by
        simpa [poissonPartialSum_def] using hδ_sum
      linarith
    · rw [hqtilde_sum_eq i him]
      exact hSi.le
  obtain ⟨N₁, hN₁⟩ := exists_poissonDecRearr_tail_alignment hlam₁
  obtain ⟨N₂, hN₂⟩ := exists_poissonDecRearr_tail_alignment hlam₂
  let N := max (max N₁ N₂) (m + 2)
  let r₁ : ℕ → ℝ := fun n ↦ ∑' k : ℕ, q₁ (n + 1 + k)
  let r₂ : ℕ → ℝ := fun n ↦ ∑' k : ℕ, q₂ (n + 1 + k)
  let a := fun n ↦ appendTailTuple qtilde (r₁ n) n
  let b := fun n ↦ appendTailTuple q₂ (r₂ n) n
  have ha_anti : ∀ n, N ≤ n → Antitone (a n) := by
    intro n hn
    have hn1 : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_left _ (m + 2))).trans hn
    have hnm : m + 2 ≤ n := (le_max_right _ (m + 2)).trans hn
    have hqn_eq : qtilde n = q₁ n := by
      simp only [qtilde, show n ≠ m by omega, show n ≠ m + 1 by omega, ↓reduceIte]
    exact appendTailTuple_antitone hqtilde_anti (hqn_eq ▸ (hN₁ n hn1).2)
  have hb_anti : ∀ n, N ≤ n → Antitone (b n) := by
    intro n hn
    have hn2 : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_left _ (m + 2))).trans hn
    exact appendTailTuple_antitone (poissonDecRearr_antitone hlam₂) (hN₂ n hn2).2
  have ha_sum : ∀ n, N ≤ n → ∑ k : Fin (n + 2), a n k = 1 := by
    intro n hn
    have hnm : m + 2 ≤ n := (le_max_right _ (m + 2)).trans hn
    rw [sum_univ_appendTailTuple, hqtilde_sum_eq n (by omega)]
    have hadd := (hasSum_poissonDecRearr hlam₁).summable.sum_add_tsum_nat_add (n + 1)
    have hcomm : (∑' k : ℕ, q₁ (n + 1 + k)) = ∑' k : ℕ, q₁ (k + (n + 1)) :=
      tsum_congr fun k ↦ by rw [add_comm]
    have htot := (hasSum_poissonDecRearr hlam₁).tsum_eq
    dsimp only [q₁, r₁] at hcomm ⊢
    linarith
  have hb_sum : ∀ n, N ≤ n → ∑ k : Fin (n + 2), b n k = 1 := by
    intro n _
    rw [sum_univ_appendTailTuple]
    have hadd := (hasSum_poissonDecRearr hlam₂).summable.sum_add_tsum_nat_add (n + 1)
    have hcomm : (∑' k : ℕ, q₂ (n + 1 + k)) = ∑' k : ℕ, q₂ (k + (n + 1)) :=
      tsum_congr fun k ↦ by rw [add_comm]
    have htot := (hasSum_poissonDecRearr hlam₂).tsum_eq
    dsimp only [q₂, r₂] at hcomm ⊢
    linarith
  have hpref_fin : ∀ n, N ≤ n → ∀ i : Fin (n + 2),
      ∑ k ∈ Finset.Iic i, b n k ≤ ∑ k ∈ Finset.Iic i, a n k := by
    intro n hn i
    by_cases hin : i.val ≤ n
    · rw [sum_Iic_appendTailTuple q₂ (r₂ n) i hin, sum_Iic_appendTailTuple qtilde (r₁ n) i hin]
      exact hpref_nat i.val
    · have hi_last : i = Fin.last (n + 1) := by
        ext
        rw [Fin.val_last]
        omega
      subst hi_last
      rw [← Fin.top_eq_last, Finset.Iic_top, hb_sum n hn, ha_sum n hn]
  have ha_nonneg : ∀ n, N ≤ n → ∀ k : Fin (n + 2), a n k ∈ Set.Ici (0 : ℝ) := by
    intro n hn k
    have hnm : m + 2 ≤ n := (le_max_right _ (m + 2)).trans hn
    rw [Set.mem_Ici]
    dsimp only [a, appendTailTuple]
    by_cases hkn : k.val ≤ n
    · simp only [hkn, ↓reduceIte]
      have hqn1 : qtilde (n + 1) = q₁ (n + 1) := by
        simp only [qtilde, show n + 1 ≠ m by omega, show n + 1 ≠ m + 1 by omega, ↓reduceIte]
      have hpos : 0 < q₁ (n + 1) := poissonDecRearr_pos hlam₁ (n + 1)
      have hle : qtilde (n + 1) ≤ qtilde k.val := hqtilde_anti (by omega)
      linarith
    · simp only [hkn, ↓reduceIte]
      exact tsum_nonneg fun j ↦ (poissonDecRearr_pos hlam₁ (n + 1 + j)).le
  let Δ := ((q₁ m - δ) ^ α + (q₁ (m + 1) + δ) ^ α) - ((q₁ m) ^ α + (q₁ (m + 1)) ^ α)
  have hsum_rpow_a : ∀ n, N ≤ n →
      (∑ k : Fin (n + 2), (a n k) ^ α) =
        (∑ k ∈ Finset.range (n + 1), (q₁ k) ^ α) + Δ + (r₁ n) ^ α := by
    intro n hn
    have hnm : m + 2 ≤ n := (le_max_right _ (m + 2)).trans hn
    have hfn : (fun k : Fin (n + 2) ↦ (a n k) ^ α) =
        appendTailTuple (fun r ↦ (qtilde r) ^ α) ((r₁ n) ^ α) n := by
      ext k
      dsimp only [a, appendTailTuple]
      split_ifs <;> rfl
    rw [hfn, sum_univ_appendTailTuple]
    have hsplit : ∀ f : ℕ → ℝ,
        (∑ k ∈ Finset.range (n + 1), (f k) ^ α) =
          (f m) ^ α + (f (m + 1)) ^ α +
            ∑ k ∈ ((Finset.range (n + 1)).erase m).erase (m + 1), (f k) ^ α := by
      intro f
      have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hm1_mem : m + 1 ∈ (Finset.range (n + 1)).erase m :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase (Finset.range (n + 1)) (fun k ↦ (f k) ^ α) hm_mem,
        ← Finset.add_sum_erase ((Finset.range (n + 1)).erase m) (fun k ↦ (f k) ^ α) hm1_mem]
      ring
    rw [hsplit qtilde, hsplit q₁]
    have hpair : (qtilde m) ^ α + (qtilde (m + 1)) ^ α =
        (q₁ m - δ) ^ α + (q₁ (m + 1) + δ) ^ α := by
      simp only [qtilde, ↓reduceIte, show m + 1 ≠ m by omega]
    have hrest : (∑ k ∈ ((Finset.range (n + 1)).erase m).erase (m + 1), (qtilde k) ^ α) =
        ∑ k ∈ ((Finset.range (n + 1)).erase m).erase (m + 1), (q₁ k) ^ α := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm1 : k ≠ m + 1 := (Finset.mem_erase.mp hk).1
      have hkm : k ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [qtilde, hkm, hkm1, ↓reduceIte]
    rw [hpair, hrest]
    dsimp only [Δ]
    ring
  have hsum_rpow_b : ∀ n : ℕ,
      (∑ k : Fin (n + 2), (b n k) ^ α) =
        (∑ k ∈ Finset.range (n + 1), (q₂ k) ^ α) + (r₂ n) ^ α := by
    intro n
    have hfn : (fun k : Fin (n + 2) ↦ (b n k) ^ α) =
        appendTailTuple (fun r ↦ (q₂ r) ^ α) ((r₂ n) ^ α) n := by
      ext k
      dsimp only [b, appendTailTuple]
      split_ifs <;> rfl
    rw [hfn, sum_univ_appendTailTuple]
  have hsum_α₁ : Summable (fun k : ℕ ↦ (q₁ k) ^ α) := by
    have hbase : Summable (fun k : ℕ ↦ (poissonWeight lam₁ k) ^ α) := by
      simpa using summable_poly_mul_poissonWeight_rpow α hα lam₁ hlam₁ 0
    have hperm := (Sequence.decPerm (poissonWeight lam₁) (poissonWeight_pos lam₁ hlam₁)
      (tendsto_poissonWeight_zero lam₁ hlam₁.le)).summable_iff.mpr hbase
    refine hperm.congr fun k ↦ ?_
    dsimp only [q₁, Function.comp_apply]
    rw [poissonDecRearr_eq hlam₁, Sequence.decRearr_apply]
  have hsum_α₂ : Summable (fun k : ℕ ↦ (q₂ k) ^ α) := by
    have hbase : Summable (fun k : ℕ ↦ (poissonWeight lam₂ k) ^ α) := by
      simpa using summable_poly_mul_poissonWeight_rpow α hα lam₂ hlam₂ 0
    have hperm := (Sequence.decPerm (poissonWeight lam₂) (poissonWeight_pos lam₂ hlam₂)
      (tendsto_poissonWeight_zero lam₂ hlam₂.le)).summable_iff.mpr hbase
    refine hperm.congr fun k ↦ ?_
    dsimp only [q₂, Function.comp_apply]
    rw [poissonDecRearr_eq hlam₂, Sequence.decRearr_apply]
  have hlim₁ : Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (q₁ k) ^ α) + Δ + (r₁ n) ^ α)
      atTop (𝓝 (poissonPsi α lam₁ + Δ)) := by
    have hp1 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (q₁ k) ^ α)
        atTop (𝓝 (poissonPsi α lam₁)) := by
      rw [← tsum_rpow_poissonDecRearr hα hlam₁]
      exact hsum_α₁.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
    have hr1 : Tendsto (fun n : ℕ ↦ (r₁ n) ^ α) atTop (𝓝 0) :=
      tendsto_rpow_tail_zero hlam₁ hα
    simpa using (hp1.add tendsto_const_nhds).add hr1
  have hlim₂ : Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (q₂ k) ^ α) + (r₂ n) ^ α)
      atTop (𝓝 (poissonPsi α lam₂)) := by
    have hp2 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (q₂ k) ^ α)
        atTop (𝓝 (poissonPsi α lam₂)) := by
      rw [← tsum_rpow_poissonDecRearr hα hlam₂]
      exact hsum_α₂.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
    have hr2 : Tendsto (fun n : ℕ ↦ (r₂ n) ^ α) atTop (𝓝 0) :=
      tendsto_rpow_tail_zero hlam₂ hα
    simpa using hp2.add hr2
  refine ⟨m, δ, hδ_pos, hmid_lt, fun hα1 ↦ ?_, fun hα1 ↦ ?_⟩
  · refine le_of_tendsto_of_tendsto hlim₁ hlim₂ (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    have hkar := karamata_concave (Real.concaveOn_rpow hα.le hα1.le)
      (ha_nonneg n hn) (ha_anti n hn) (hb_anti n hn) (hpref_fin n hn)
      ((hb_sum n hn).trans (ha_sum n hn).symm)
    rwa [hsum_rpow_a n hn, hsum_rpow_b n] at hkar
  · refine le_of_tendsto_of_tendsto hlim₂ hlim₁ (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    have hkar := karamata_convex (strictConvexOn_rpow hα1).convexOn
      (ha_nonneg n hn) (ha_anti n hn) (hb_anti n hn) (hpref_fin n hn)
      ((hb_sum n hn).trans (ha_sum n hn).symm)
    rwa [hsum_rpow_a n hn, hsum_rpow_b n] at hkar

private lemma majorizedBy_pair_perturbation {lam : ℝ} {m : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hmid : poissonDecRearr lam (m + 1) + δ < poissonDecRearr lam m - δ) :
    TauCeti.MajorizedBy
      ![poissonDecRearr lam m - δ, poissonDecRearr lam (m + 1) + δ]
      ![poissonDecRearr lam m, poissonDecRearr lam (m + 1)] ∧
    TauCeti.decSort ![poissonDecRearr lam m - δ, poissonDecRearr lam (m + 1) + δ] ≠
      TauCeti.decSort ![poissonDecRearr lam m, poissonDecRearr lam (m + 1)] := by
  let q := poissonDecRearr lam
  have hlt : q (m + 1) < q m := by dsimp only [q]; linarith
  refine ⟨?_, ?_⟩
  · rw [TauCeti.majorizedBy_fin2_iff_between]
    refine ⟨(min_le_right _ _).trans (by linarith),
      (by linarith : q m - δ ≤ q m).trans (le_max_left _ _), by ring⟩
  · intro heq
    have h0 := congrArg (fun f : Fin 2 → ℝ ↦ f 0) heq
    rw [TauCeti.decSort_fin2, TauCeti.decSort_fin2] at h0
    simp only [Matrix.cons_val_zero] at h0
    rw [max_eq_left hmid.le, max_eq_left hlt.le] at h0
    linarith

/-- Section 3, Theorem 2 (`\label{theor2}`, case `0 < α < 1`): `poissonPsi α` is strictly
increasing on `(0, ∞)`. -/
theorem strictMonoOn_poissonPsi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMonoOn (poissonPsi α) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  obtain ⟨m, δ, hδ, hmid, hle, _⟩ := poissonPsi_perturbation_bound hα0 hlam₁ hlam₂ hlt
  obtain ⟨hmaj, hne⟩ := majorizedBy_pair_perturbation hδ hmid
  have hyI : ∀ i : Fin 2,
      (![poissonDecRearr lam₁ m, poissonDecRearr lam₁ (m + 1)] : Fin 2 → ℝ) i ∈ Set.Ici 0 := by
    intro i
    fin_cases i <;> exact (poissonDecRearr_pos hlam₁ _).le
  have hstrict := hmaj.sum_comp_gt_of_strictConcaveOn (Real.strictConcaveOn_rpow hα0 hα1) hyI hne
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hstrict
  linarith [hle hα1]

/-- Section 3, Theorem 2 (`\label{theor2}`, case `1 < α`): `poissonPsi α` is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_poissonPsi {α : ℝ} (hα : 1 < α) :
    StrictAntiOn (poissonPsi α) (Set.Ioi 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  obtain ⟨m, δ, hδ, hmid, _, hle⟩ := poissonPsi_perturbation_bound hα0 hlam₁ hlam₂ hlt
  obtain ⟨hmaj, hne⟩ := majorizedBy_pair_perturbation hδ hmid
  have hyI : ∀ i : Fin 2,
      (![poissonDecRearr lam₁ m, poissonDecRearr lam₁ (m + 1)] : Fin 2 → ℝ) i ∈ Set.Ici 0 := by
    intro i
    fin_cases i <;> exact (poissonDecRearr_pos hlam₁ _).le
  have hstrict := hmaj.sum_comp_lt_of_strictConvexOn (strictConvexOn_rpow hα) hyI hne
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hstrict
  linarith [hle hα]

/-- Section 3, Theorem 2 (`\label{theor2}`, Rényi entropy): for every `α > 0` with `α ≠ 1`, the
Poisson Rényi entropy `poissonRenyiEntropy α` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_poissonRenyiEntropy {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    StrictMonoOn (poissonRenyiEntropy α) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  rw [poissonRenyiEntropy_def, poissonRenyiEntropy_def]
  rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
  · have hinv : 0 < (1 - α)⁻¹ := inv_pos.mpr (sub_pos.mpr hlt1)
    have hpsi := strictMonoOn_poissonPsi hα0 hlt1 hlam₁ hlam₂ hlt
    have hlog := Real.log_lt_log (poissonPsi_pos α hα0 lam₁ hlam₁) hpsi
    exact mul_lt_mul_of_pos_left hlog hinv
  · have hinv : (1 - α)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hgt1)
    have hpsi := strictAntiOn_poissonPsi hgt1 hlam₁ hlam₂ hlt
    have hlog := Real.log_lt_log (poissonPsi_pos α hα0 lam₂ hlam₂) hpsi
    exact mul_lt_mul_of_neg_left hlog hinv

/-- `InformationTheory.pmfRenyiEntropy` of `poissonPMF lam` is strictly increasing in `lam > 0`
for every order `α > 0` with `α ≠ 1`. -/
theorem strictMono_pmfRenyiEntropy_poissonPMF {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    {lam₁ lam₂ : ℝ≥0} (h1 : 0 < lam₁) (h12 : lam₁ < lam₂) :
    pmfRenyiEntropy (ENNReal.ofReal α) (poissonPMF lam₁) <
      pmfRenyiEntropy (ENNReal.ofReal α) (poissonPMF lam₂) := by
  have h2 : 0 < lam₂ := h1.trans h12
  rw [pmfRenyiEntropy_poissonPMF α hα0 hα1 lam₁ h1, pmfRenyiEntropy_poissonPMF α hα0 hα1 lam₂ h2]
  have hlt : poissonRenyiEntropy α (lam₁ : ℝ) < poissonRenyiEntropy α (lam₂ : ℝ) :=
    strictMonoOn_poissonRenyiEntropy hα0 hα1 h1 h2 h12
  exact (ENNReal.ofReal_lt_ofReal_iff (poissonRenyiEntropy_pos α hα0 hα1 lam₂ h2)).mpr hlt

/-- Concrete non-vacuity witness verifying strict monotonicity of `poissonPsi` (increasing for
`α = 1 / 2`, decreasing for `α = 2`) and strict increase of `poissonRenyiEntropy` in both
regimes (`α = 1 / 2` and `α = 2`) from `lam₁ = 1` to `lam₂ = 2`. -/
theorem exists_poissonRenyi_monotonicity_witness :
    poissonPsi (1 / 2) 1 < poissonPsi (1 / 2) 2 ∧
      poissonPsi 2 2 < poissonPsi 2 1 ∧
      poissonRenyiEntropy (1 / 2) 1 < poissonRenyiEntropy (1 / 2) 2 ∧
      poissonRenyiEntropy 2 1 < poissonRenyiEntropy 2 2 :=
  ⟨strictMonoOn_poissonPsi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    strictAntiOn_poissonPsi (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    strictMonoOn_poissonRenyiEntropy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    strictMonoOn_poissonRenyiEntropy (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

end Papers.arxiv_2403_08805
