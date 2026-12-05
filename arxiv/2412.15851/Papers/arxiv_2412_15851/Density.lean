module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On the behavior of
   binary block-counting functions under addition", arXiv:2412.15851 (v1),
   https://arxiv.org/abs/2412.15851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Papers.arxiv_2412_15851.CarryPartition

import PaperLib.Combinatorics.Additive.ProgressionDensity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Asymptotic Densities, Complement Symmetry, Recurrences, and Finite Moments

Natural densities `δ^w_t(k)` and `δ^w_{t, j}(k)`, Proposition 4.3, Proposition 4.4, the dyadic
window count for constant words, and Corollary 4.6 of Bartosz Sobolewski (`arXiv:2412.15851v1`).
-/

@[expose] public section
namespace Papers.arxiv_2412_15851
open Filter Set ProbabilityTheory
open scoped Topology symmDiff

/-! ### 1. Definitions, decidability, and affine density scaling -/
/-- Constructive decidability of membership in `blockDiffSet w t k`. -/
instance instDecidableMemBlockDiffSet (w : List Bool) (t : ℕ) (k : ℤ) (n : ℕ) :
    Decidable (n ∈ blockDiffSet w t k) := inferInstanceAs (Decidable (blockDiff w t n = k))
/-- Constructive decidability of membership in `condBlockDiffSet w t j k`. -/
instance instDecidableMemCondBlockDiffSet (w : List Bool) (t j : ℕ) (k : ℤ) (n : ℕ) :
    Decidable (n ∈ condBlockDiffSet w t j k) :=
  inferInstanceAs (Decidable (blockDiff w t (2 ^ (w.length - 1) * n + j) = k))
/-- Asymptotic natural density `δ^w_t(k) = dens 𝒟^w_t(k)` of `blockDiffSet w t k`. -/
noncomputable def blockDiffDensity (w : List Bool) (t : ℕ) (k : ℤ) : ℝ :=
  setAsymptoticDensity (blockDiffSet w t k)
theorem blockDiffDensity_def (w : List Bool) (t : ℕ) (k : ℤ) :
    blockDiffDensity w t k = setAsymptoticDensity (blockDiffSet w t k) := rfl
/-- Nonnegativity `0 ≤ δ^w_t(k)`. -/
theorem blockDiffDensity_nonneg (w : List Bool) (t : ℕ) (k : ℤ) : 0 ≤ blockDiffDensity w t k :=
  setAsymptoticDensity_nonneg _
/-- Upper bound `δ^w_t(k) ≤ 1`. -/
theorem blockDiffDensity_le_one (w : List Bool) (t : ℕ) (k : ℤ) : blockDiffDensity w t k ≤ 1 :=
  setAsymptoticDensity_le_one _
/-- Residue-conditioned asymptotic natural density `δ^w_{t, j}(k) = dens 𝒟^w_{t, j}(k)`. -/
noncomputable def condBlockDiffDensity (w : List Bool) (t j : ℕ) (k : ℤ) : ℝ :=
  setAsymptoticDensity (condBlockDiffSet w t j k)
theorem condBlockDiffDensity_def (w : List Bool) (t j : ℕ) (k : ℤ) :
    condBlockDiffDensity w t j k = setAsymptoticDensity (condBlockDiffSet w t j k) := rfl
/-- Nonnegativity `0 ≤ δ^w_{t, j}(k)`. -/
theorem condBlockDiffDensity_nonneg (w : List Bool) (t j : ℕ) (k : ℤ) :
    0 ≤ condBlockDiffDensity w t j k := setAsymptoticDensity_nonneg _
/-- Upper bound `δ^w_{t, j}(k) ≤ 1`. -/
theorem condBlockDiffDensity_le_one (w : List Bool) (t j : ℕ) (k : ℤ) :
    condBlockDiffDensity w t j k ≤ 1 := setAsymptoticDensity_le_one _
private noncomputable def dyadicWeight (x : List Bool) : ℝ := (1 : ℝ) / (2 : ℝ) ^ x.length
private lemma dyadicWeight_nonneg (x) : 0 ≤ dyadicWeight x := by rw [dyadicWeight]; positivity
private lemma hasAsymptoticDensity_dyadicProg (x : List Bool) :
    HasAsymptoticDensity (dyadicProg x) (dyadicWeight x) := by
  simpa only [dyadicProg_def, dyadicWeight, Nat.cast_pow, Nat.cast_ofNat] using
    hasAsymptoticDensity_range_mul_add (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (binWordVal x)
private lemma natInitialCount_image_mul_add (A : Set ℕ) {m : ℕ} (hm : 1 ≤ m) (r q : ℕ) :
    natInitialCount ((fun n ↦ m * n + r) '' A) (m * q + r) = natInitialCount A q := by
  classical
  have hinj : Function.Injective (fun n : ℕ ↦ m * n + r) := fun _ _ h ↦
    Nat.mul_left_cancel hm (Nat.add_right_cancel h)
  have himg : ((Finset.range q).filter (· ∈ A)).image (fun n ↦ m * n + r) =
      (Finset.range (m * q + r)).filter (· ∈ (fun n ↦ m * n + r) '' A) := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Set.mem_image]
    exact ⟨fun ⟨n, ⟨_, hnA⟩, hx⟩ ↦ ⟨by nlinarith, n, hnA, hx⟩,
      fun ⟨_, n, hnA, hnx⟩ ↦ ⟨n, ⟨by nlinarith, hnA⟩, hnx⟩⟩
  rw [natInitialCount_eq_card_filter, natInitialCount_eq_card_filter, ← himg,
    Finset.card_image_of_injective _ hinj]
/-- If `A ⊆ ℕ` has asymptotic density `d`, then `m A + r` (`1 ≤ m`) has density `d / m`. -/
theorem hasAsymptoticDensity_image_mul_add {A : Set ℕ} {d : ℝ} (hA : HasAsymptoticDensity A d)
    {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    HasAsymptoticDensity ((fun n ↦ m * n + r) '' A) (d / (m : ℝ)) := by
  set B := (fun n ↦ m * n + r) '' A; let qf : ℕ → ℕ := fun N ↦ (N - r) / m
  have hsucc : ∀ q : ℕ, natInitialCount A (q + 1) ≤ natInitialCount A q + 1 := fun q ↦ by
    rw [natInitialCount_def, Finset.sum_range_succ, ← natInitialCount_def]
    by_cases hq : q ∈ A <;> simp [hq]
  have hq_top : Tendsto qf atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨m * b + r, fun N hN ↦ (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; omega)⟩
  have hrat : Tendsto (fun N : ℕ ↦ (qf N : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
    have hlo := (tendsto_const_nhds (x := 1 / (m : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat ((r + m : ℕ) : ℝ)); rw [sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (r + 1)] with N hN
      have := Nat.div_add_mod (N - r) m; have := Nat.mod_lt (N - r) hm
      have hreal : (N : ℝ) ≤ (m : ℝ) * (qf N : ℝ) + ((r + m : ℕ) : ℝ) :=
        mod_cast (by omega : N ≤ m * ((N - r) / m) + (r + m))
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
      have : (1 / (m : ℝ) - ((r + m : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) * (m : ℝ) =
          (N : ℝ) - ((r + m : ℕ) : ℝ) * (m : ℝ) := by
        have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        field_simp
      have : (1 : ℝ) ≤ (m : ℝ) := mod_cast hm; nlinarith
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hm), one_mul]
      exact_mod_cast (Nat.div_mul_le_self (N - r) m).trans (Nat.sub_le N r)
  have hmain : Tendsto (fun N : ℕ ↦ natInitialDensity A (qf N) * ((qf N : ℝ) / (N : ℝ)))
      atTop (𝓝 (d / (m : ℝ))) := by simpa [div_eq_mul_inv] using (hA.comp hq_top).mul hrat
  have hhi := hmain.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)); rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hhi ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop (m + r)] with N hN <;>
    have hq_ne : (qf N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.pos_iff_ne_zero.mp ((Nat.le_div_iff_mul_le hm).mpr (by omega)))
  · have hle_N : m * qf N + r ≤ N := by have := Nat.mul_div_le (N - r) m; dsimp [qf]; omega
    have hmono := (natInitialCount_image_mul_add A hm r (qf N)).symm.le.trans
      (Finset.sum_le_sum_of_subset fun k hk ↦
        Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hle_N))
    rw [natInitialDensity_def, natInitialDensity_def, show (natInitialCount A (qf N) : ℝ) /
      (qf N : ℝ) * ((qf N : ℝ) / (N : ℝ)) = (natInitialCount A (qf N) : ℝ) / (N : ℝ) by field_simp]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmono) (Nat.cast_nonneg _)
  · have hlt_N : N ≤ m * (qf N + 1) + r := by
      have := Nat.div_add_mod (N - r) m; have := Nat.mod_lt (N - r) hm
      rw [Nat.mul_succ]; dsimp [qf]; omega
    have hmono := (Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_range.mpr
      ((Finset.mem_range.mp hk).trans_le hlt_N)).trans
      ((natInitialCount_image_mul_add A hm r (qf N + 1)).le.trans (hsucc (qf N)))
    rw [natInitialDensity_def, natInitialDensity_def, show (natInitialCount A (qf N) : ℝ) /
      (qf N : ℝ) * ((qf N : ℝ) / (N : ℝ)) + 1 / (N : ℝ) =
      ((natInitialCount A (qf N) : ℝ) + 1) / (N : ℝ) by field_simp]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmono) (Nat.cast_nonneg _)
private lemma hasAsymptoticDensity_of_image_mul_add {A : Set ℕ} {c : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {r : ℕ} (hB : HasAsymptoticDensity ((fun n ↦ m * n + r) '' A) c) :
    HasAsymptoticDensity A ((m : ℝ) * c) := by
  have htop : Tendsto (fun q : ℕ ↦ m * q + r) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun q hq ↦ by nlinarith⟩
  have hrat : Tendsto (fun q : ℕ ↦ (m : ℝ) + (r : ℝ) / (q : ℝ)) atTop (𝓝 (m : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (m : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (r : ℝ))
  refine (hrat.mul (hB.comp htop)).congr' ?_; filter_upwards [eventually_ge_atTop 1] with q hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmq0 : (m : ℝ) * (q : ℝ) + (r : ℝ) ≠ 0 := mod_cast (by nlinarith : m * q + r ≠ 0)
  dsimp only [Function.comp_apply]; rw [natInitialDensity_def, natInitialDensity_def,
    natInitialCount_image_mul_add A hm r q]; push_cast; field_simp
private lemma hasAsymptoticDensity_shift_iff (A : Set ℕ) (d : ℝ) :
    HasAsymptoticDensity {n : ℕ | n + 1 ∈ A} d ↔ HasAsymptoticDensity A d := by
  have himg : (fun n ↦ 1 * n + 1) '' {n : ℕ | n + 1 ∈ A} = A \ {0} := by
    ext x; simp only [one_mul, Set.mem_image, Set.mem_ofPred, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, hn, hx⟩ ↦ ⟨hx ▸ hn, by omega⟩, fun ⟨hx, hx0⟩ ↦ ⟨x - 1, by rwa [Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.mpr hx0)], Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hx0)⟩⟩
  have hfin : ((A \ {0}) ∆ A).Finite := (Set.finite_singleton 0).subset fun x hx ↦ by
    rw [Set.mem_singleton_iff]; by_contra hx0
    exact hx.elim (fun ⟨⟨hxA, _⟩, hnA⟩ ↦ hnA hxA) (fun ⟨hxA, hn⟩ ↦ hn ⟨hxA, hx0⟩)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := hasAsymptoticDensity_image_mul_add h (le_refl 1) 1
    rw [himg, Nat.cast_one, div_one] at h1; exact h1.congr_symmDiff hfin
  · have h1 := (hasAsymptoticDensity_congr_symmDiff hfin).mpr h
    rw [← himg] at h1; simpa using hasAsymptoticDensity_of_image_mul_add (le_refl 1) h1
private lemma hasAsymptoticDensity_shift_add_iff (A : Set ℕ) (q : ℕ) (d : ℝ) :
    HasAsymptoticDensity {n : ℕ | n + q ∈ A} d ↔ HasAsymptoticDensity A d := by
  induction q generalizing A with
  | zero => simp
  | succ q ih => rw [show {n : ℕ | n + (q + 1) ∈ A} = {n : ℕ | n + q ∈ {m : ℕ | m + 1 ∈ A}} by
      ext; simp [add_assoc], ih, hasAsymptoticDensity_shift_iff]
private lemma setAsymptoticDensity_shift_add (A : Set ℕ) (q : ℕ) :
    setAsymptoticDensity {n : ℕ | n + q ∈ A} = setAsymptoticDensity A := by
  by_cases h : ∃ d, HasAsymptoticDensity A d
  · rcases h with ⟨d, hd⟩; rw [hd.setAsymptoticDensity_eq,
      ((hasAsymptoticDensity_shift_add_iff A q d).mpr hd).setAsymptoticDensity_eq]
  · rw [setAsymptoticDensity_of_not_exists h, setAsymptoticDensity_of_not_exists]
    exact fun ⟨d, hd⟩ ↦ h ⟨d, (hasAsymptoticDensity_shift_add_iff A q d).mp hd⟩
/-! ### 2. Dyadic partition density theorem, `blockDiffDensity`, and `condBlockDiffDensity` -/
private lemma summable_and_le_lower_of_partition {P : Set (List Bool)}
    (hpart : ∀ n : ℕ, ∃! w : List Bool, w ∈ P ∧ n ∈ dyadicProg w) {W : Set (List Bool)}
    (hW : W ⊆ P) : Summable (fun x : W ↦ dyadicWeight x.1) ∧
      (∑' x : W, dyadicWeight x.1) ≤ lowerAsymptoticDensity (⋃ x ∈ W, dyadicProg x) := by
  have hfin : ∀ F : Finset W,
      HasAsymptoticDensity (⋃ x ∈ F, dyadicProg x.1) (∑ x ∈ F, dyadicWeight x.1) := fun F ↦
    hasAsymptoticDensity_biUnion_disjoint F (fun x₁ _ x₂ _ hne ↦ Set.disjoint_left.mpr fun n h₁ h₂ ↦
      Subtype.coe_injective.ne hne ((hpart n).unique ⟨hW x₁.2, h₁⟩ ⟨hW x₂.2, h₂⟩))
      (fun x _ ↦ hasAsymptoticDensity_dyadicProg x.1)
  exact ⟨summable_of_sum_le (fun x ↦ dyadicWeight_nonneg x.1) fun F ↦ (hfin F).le_one,
    Real.tsum_le_of_sum_le (fun x ↦ dyadicWeight_nonneg x.1) fun F ↦
      (hfin F).le_lowerAsymptoticDensity_of_subset fun n hn ↦ by
        rcases Set.mem_iUnion₂.mp hn with ⟨x, _, hnx⟩; exact Set.mem_iUnion₂.mpr ⟨x.1, x.2, hnx⟩⟩
private lemma tsum_dyadicWeight_split {P A B : Set (List Bool)}
    (hpart : ∀ n : ℕ, ∃! w : List Bool, w ∈ P ∧ n ∈ dyadicProg w) (hAB : A ⊆ B) (hBP : B ⊆ P) :
    (∑' x : A, dyadicWeight x.1) + (∑' x : ↑(B \ A), dyadicWeight x.1) =
      ∑' x : B, dyadicWeight x.1 := by
  have hu := Summable.tsum_union_of_disjoint (f := dyadicWeight) disjoint_sdiff_self_right
    (summable_and_le_lower_of_partition hpart (hAB.trans hBP)).1
    (summable_and_le_lower_of_partition hpart (Set.sdiff_subset.trans hBP)).1
  rwa [Set.union_sdiff_cancel hAB, eq_comm] at hu
private lemma hasAsymptoticDensity_of_dyadic_partition {P : Set (List Bool)}
    (hpart : ∀ n : ℕ, ∃! w : List Bool, w ∈ P ∧ n ∈ dyadicProg w)
    (htot : (∑' x : P, dyadicWeight x.1) = 1) {W : Set (List Bool)} (hW : W ⊆ P) :
    HasAsymptoticDensity (⋃ x ∈ W, dyadicProg x) (∑' x : W, dyadicWeight x.1) := by
  obtain ⟨_, hlow_W⟩ := summable_and_le_lower_of_partition hpart hW
  obtain ⟨_, hlow_PW⟩ := summable_and_le_lower_of_partition hpart Set.sdiff_subset
  have hcompl : (⋃ x ∈ W, dyadicProg x)ᶜ = ⋃ x ∈ P \ W, dyadicProg x := by
    ext n; simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
    obtain ⟨w, ⟨hwP, hnw⟩, huniq⟩ := hpart n
    exact ⟨fun hnot ↦ ⟨w, ⟨hwP, fun hwW ↦ hnot ⟨w, hwW, hnw⟩⟩, hnw⟩, fun ⟨y, ⟨hyP, hyW⟩, hny⟩
      ⟨z, hzW, hnz⟩ ↦ hyW ((huniq y ⟨hyP, hny⟩).trans (huniq z ⟨hW hzW, hnz⟩).symm ▸ hzW)⟩
  have hsplit := (tsum_dyadicWeight_split hpart hW Set.Subset.rfl).trans htot
  have hc := lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity (⋃ x ∈ W, dyadicProg x)
  rw [hcompl] at hc; have := lowerAsymptoticDensity_le_upperNaturalDensity (⋃ x ∈ W, dyadicProg x)
  exact hasAsymptoticDensity_iff_lower_eq_upper.mpr ⟨by linarith, by linarith⟩
private lemma one_sub_div_le_sum_carryWordSet_le (ℓ t S : ℕ) :
    1 - (t : ℝ) / (2 : ℝ) ^ (S + binLen t) ≤
      ∑' x : {w ∈ carryWordSet ℓ t | w.length ≤ (ℓ - 1) + (S + binLen t)}, dyadicWeight x.1 := by
  classical
  let h := binLen t; let M := 2 ^ (S + h); let L := (ℓ - 1) + (S + h)
  have ht_lt : t < M := (by simpa [h, ← binLen_def] using lt_two_pow_length_canonicalBin t :
    t < 2 ^ h).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  set C : Finset (List Bool) :=
    ((Finset.range (L + 1)).biUnion (List.wordsOfLength Bool)).filter (· ∈ carryWordSet ℓ t)
  have hmem_C : ∀ w : List Bool, w ∈ C ↔ w ∈ carryWordSet ℓ t ∧ w.length ≤ L := fun w ↦ by
    simp only [C, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, List.mem_wordsOfLength]
    exact ⟨fun ⟨⟨_, hk, hwk⟩, hw⟩ ↦ ⟨hw, by omega⟩, fun ⟨hw, hle⟩ ↦ ⟨⟨w.length, by omega, rfl⟩, hw⟩⟩
  let G : Set ℕ := ⋃ r ∈ Finset.range (M - t), {n : ℕ | n % M = r % M}
  have hG_dens : HasAsymptoticDensity G (1 - (t : ℝ) / (2 : ℝ) ^ (S + h)) := by
    have hd : (Finset.range (M - t) : Set ℕ).PairwiseDisjoint
        (fun r ↦ {n : ℕ | n % M = r % M}) := fun r₁ hr₁ r₂ hr₂ hne ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      refine Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne ?_
      rw [Set.mem_ofPred, Nat.mod_eq_of_lt (a := r₁) (by omega)] at hn₁
      rw [Set.mem_ofPred, Nat.mod_eq_of_lt (a := r₂) (by omega)] at hn₂; exact hn₁.symm.trans hn₂
    have h1 := hasAsymptoticDensity_biUnion_disjoint (Finset.range (M - t)) hd fun r _ ↦
      hasAsymptoticDensity_mod (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) r
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show ((M - t : ℕ) : ℝ) * (1 / (M : ℝ)) = 1 - (t : ℝ) / (2 : ℝ) ^ (S + h) by
        rw [Nat.cast_sub ht_lt.le]; dsimp [M]; push_cast; field_simp] at h1
  have hC_dens : HasAsymptoticDensity (⋃ w ∈ C, dyadicProg w) (∑ w ∈ C, dyadicWeight w) :=
    hasAsymptoticDensity_biUnion_disjoint C (fun w₁ hw₁ w₂ hw₂ hne ↦ Set.disjoint_left.mpr
      fun n hn₁ hn₂ ↦ hne ((existsUnique_mem_carryWordSet ℓ t n).unique
        ⟨((hmem_C w₁).mp hw₁).1, hn₁⟩ ⟨((hmem_C w₂).mp hw₂).1, hn₂⟩))
      fun w _ ↦ hasAsymptoticDensity_dyadicProg w
  have hsub : G ⊆ ⋃ w ∈ C, dyadicProg w := fun n hn ↦ by
    rcases Set.mem_iUnion₂.mp hn with ⟨r, hr, hnr⟩; rw [Finset.mem_range] at hr
    rw [Set.mem_ofPred, Nat.mod_eq_of_lt (a := r) (by omega)] at hnr
    obtain ⟨w, ⟨hw_mem, hnw⟩, _⟩ := existsUnique_mem_carryWordSet ℓ t n
    refine Set.mem_iUnion₂.mpr ⟨w, (hmem_C w).mpr ⟨hw_mem, ?_⟩, hnw⟩; by_contra! hgt
    rcases hw_mem with ⟨u, x, hu, ⟨hx_len, _⟩ | ⟨s, y, hy_len, _, rfl⟩, rfl⟩
    · simp only [List.length_append, hu, hx_len] at hgt; dsimp [L, h] at hgt; omega
    · simp only [List.length_append, List.length_cons, List.length_replicate, hu, hy_len] at hgt
      have hsS : S ≤ s := by dsimp [L, h] at hgt; omega
      set pre := u ++ false :: List.replicate (s - S) true; set suf := List.replicate S true ++ y
      have hrep : u ++ false :: (List.replicate s true ++ y) = pre ++ suf := by
        rw [show List.replicate s true = List.replicate (s - S) true ++ List.replicate S true by
          rw [← List.replicate_add, Nat.sub_add_cancel hsS]]
        simp only [pre, suf, List.append_assoc, List.cons_append]
      rw [hrep] at hnw; rcases hnw with ⟨m, rfl⟩
      have hv_len : suf.length = S + h := by simp [suf, hy_len, h]
      have h1 : 2 ^ h * (2 ^ S - 1) + 2 ^ h = M :=
        (by ring : 2 ^ h * (2 ^ S - 1) + 2 ^ h = 2 ^ h * (2 ^ S - 1 + 1)).trans
          (by dsimp [M]; rw [Nat.sub_add_cancel Nat.one_le_two_pow, pow_add, mul_comm])
      have hv_val : M ≤ binWordVal suf + t := by
        rw [← h1]; simp only [suf, binWordVal_append, hy_len, binWordVal_replicate_true]
        dsimp [h] at h1 ⊢; omega
      have hmod_eq : (2 ^ (pre ++ suf).length * m + binWordVal (pre ++ suf)) % M =
          binWordVal suf := by
        dsimp [M]; rw [List.length_append, pow_add, mul_comm (2 ^ pre.length), mul_assoc,
          binWordVal_append, hv_len, ← add_assoc, ← mul_add, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (hv_len ▸ binWordVal_lt_two_pow suf)]
      dsimp only at hnr; rw [hmod_eq] at hnr; omega
  exact (hG_dens.le_of_subset hsub hC_dens).trans_eq (by
    rw [← Finset.tsum_subtype' C dyadicWeight,
      show (C : Set (List Bool)) = {w ∈ carryWordSet ℓ t | w.length ≤ L} by
        ext w; exact Finset.mem_coe.trans (hmem_C w)])
private lemma tsum_dyadicWeight_carryWordSet (ℓ t : ℕ) :
    (∑' x : carryWordSet ℓ t, dyadicWeight x.1) = 1 := by
  refine le_antisymm ((summable_and_le_lower_of_partition (existsUnique_mem_carryWordSet ℓ t)
    Set.Subset.rfl).2.trans (lowerAsymptoticDensity_le_one _)) ?_
  have htend : Tendsto (fun S : ℕ ↦ 1 - (t : ℝ) / (2 : ℝ) ^ (S + binLen t)) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((t : ℝ) / (2 : ℝ) ^ binLen t))
    rw [mul_zero, sub_zero] at hsub
    exact hsub.congr fun S ↦ by simp only [one_div, inv_pow, pow_add]; ring
  refine le_of_tendsto' htend fun S ↦ (one_sub_div_le_sum_carryWordSet_le ℓ t S).trans ?_
  set CS := {w ∈ carryWordSet ℓ t | w.length ≤ (ℓ - 1) + (S + binLen t)}
  have := tsum_dyadicWeight_split (existsUnique_mem_carryWordSet ℓ t)
    (fun _ hw ↦ hw.1 : CS ⊆ carryWordSet ℓ t) Set.Subset.rfl
  have : 0 ≤ ∑' x : ↑(carryWordSet ℓ t \ CS), dyadicWeight x.1 :=
    tsum_nonneg fun x ↦ dyadicWeight_nonneg x.1
  linarith
/-- Any union of dyadic progressions from `carryWordSet ℓ t` has density `∑' x : W, 1 / 2 ^ |x|`. -/
theorem hasAsymptoticDensity_biUnion_dyadicProg_of_subset_carryWordSet {ℓ t : ℕ}
    {W : Set (List Bool)} (hW : W ⊆ carryWordSet ℓ t) : HasAsymptoticDensity (⋃ x ∈ W, dyadicProg x)
      (∑' x : W, (1 : ℝ) / (2 : ℝ) ^ (x : List Bool).length) :=
  hasAsymptoticDensity_of_dyadic_partition (existsUnique_mem_carryWordSet ℓ t)
    (tsum_dyadicWeight_carryWordSet ℓ t) hW
private lemma blockDiff_const_on_carryWordSet {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    {x : List Bool} (hx : x ∈ carryWordSet w.length t) {n : ℕ} (hn : n ∈ dyadicProg x) :
    blockDiff w t n = blockDiff w t (binWordVal x) :=
  blockDiff_const_on_carryPartition hw ⟨x, hx, rfl⟩ hn ⟨0, by simp⟩
private lemma hasAsymptoticDensity_blockDiffSet_tsum {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    (k : ℤ) : HasAsymptoticDensity (blockDiffSet w t k)
      (∑' x : {y ∈ carryWordSet w.length t | blockDiff w t (binWordVal y) = k},
        dyadicWeight x.1) := by
  have hset : blockDiffSet w t k =
      ⋃ x ∈ {y ∈ carryWordSet w.length t | blockDiff w t (binWordVal y) = k}, dyadicProg x := by
    ext n; simp only [mem_blockDiffSet, Set.mem_iUnion, Set.mem_ofPred, exists_prop]
    exact ⟨fun hn ↦ let ⟨x, ⟨hx, hnx⟩, _⟩ := existsUnique_mem_carryWordSet w.length t n
        ⟨x, ⟨hx, (blockDiff_const_on_carryWordSet hw hx hnx).symm.trans hn⟩, hnx⟩,
      fun ⟨x, ⟨hx, hxk⟩, hnx⟩ ↦ (blockDiff_const_on_carryWordSet hw hx hnx).trans hxk⟩
  rw [hset]; exact hasAsymptoticDensity_biUnion_dyadicProg_of_subset_carryWordSet fun _ hx ↦ hx.1
/-- For `2 ≤ |w|`, `blockDiffSet w t k` has asymptotic natural density `blockDiffDensity w t k`. -/
theorem hasAsymptoticDensity_blockDiffSet {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (k : ℤ) :
    HasAsymptoticDensity (blockDiffSet w t k) (blockDiffDensity w t k) := by
  have h := hasAsymptoticDensity_blockDiffSet_tsum hw t k
  rwa [blockDiffDensity_def, h.setAsymptoticDensity_eq]
/-! ### 3. Residue-conditioned sets `𝒟^w_{t, j}(k)`, `δ^w_{t, j}(k)`, and probability mass `1` -/
private lemma mod_two_pow_eq_of_mem_carryWordSet {ℓ t n : ℕ} {x : List Bool}
    (hx : x ∈ carryWordSet ℓ t) (hn : n ∈ dyadicProg x) :
    n % 2 ^ (ℓ - 1) = binWordVal x % 2 ^ (ℓ - 1) := by
  have hr : ℓ - 1 ≤ x.length := (Nat.le_add_left _ _).trans (length_ge_of_mem_carryWordSet hx)
  rcases hn with ⟨m, rfl⟩; dsimp only
  rw [show 2 ^ x.length = 2 ^ (ℓ - 1) * 2 ^ (x.length - (ℓ - 1)) by
    rw [← pow_add, Nat.add_sub_cancel' hr], mul_assoc, Nat.mul_add_mod]
private def carryWordSetCond (ℓ t j : ℕ) : Set (List Bool) :=
  {x ∈ carryWordSet ℓ t | binWordVal x % 2 ^ (ℓ - 1) = j}
private lemma tsum_dyadicWeight_carryWordSetCond (ℓ t : ℕ) {j : ℕ} (hj : j < 2 ^ (ℓ - 1)) :
    (∑' x : carryWordSetCond ℓ t j, dyadicWeight x.1) = 1 / (2 : ℝ) ^ (ℓ - 1) := by
  have hset : (⋃ x ∈ carryWordSetCond ℓ t j, dyadicProg x) =
      {n : ℕ | n % 2 ^ (ℓ - 1) = j % 2 ^ (ℓ - 1)} := by
    ext n; simp only [Set.mem_iUnion, carryWordSetCond, Set.mem_ofPred,
      Nat.mod_eq_of_lt (a := j) hj, exists_prop]
    exact ⟨fun ⟨x, ⟨hx, hmod⟩, hnx⟩ ↦ (mod_two_pow_eq_of_mem_carryWordSet hx hnx).trans hmod,
      fun hmod ↦ let ⟨x, ⟨hx, hnx⟩, _⟩ := existsUnique_mem_carryWordSet ℓ t n
        ⟨x, ⟨hx, (mod_two_pow_eq_of_mem_carryWordSet hx hnx).symm.trans hmod⟩, hnx⟩⟩
  have hd := hasAsymptoticDensity_biUnion_dyadicProg_of_subset_carryWordSet
    (fun _ hx ↦ hx.1 : carryWordSetCond ℓ t j ⊆ carryWordSet ℓ t)
  rw [hset] at hd; simpa [dyadicWeight] using
    hd.unique (hasAsymptoticDensity_mod (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) j)
private lemma image_condBlockDiffSet_eq_biUnion {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    {j : ℕ} (hj : j < 2 ^ (w.length - 1)) (k : ℤ) :
    (fun n ↦ 2 ^ (w.length - 1) * n + j) '' condBlockDiffSet w t j k = ⋃ x ∈
      {x ∈ carryWordSetCond w.length t j | blockDiff w t (binWordVal x) = k}, dyadicProg x := by
  set M := 2 ^ (w.length - 1); ext m; simp only [Set.mem_image, mem_condBlockDiffSet,
    Set.mem_iUnion, Set.mem_ofPred, carryWordSetCond, exists_prop]
  refine ⟨fun ⟨n, hk, hm⟩ ↦ ?_, fun ⟨x, ⟨⟨hx, hx_mod⟩, hxk⟩, hmx⟩ ↦ ?_⟩
  · subst hm; obtain ⟨x, ⟨hx, hmx⟩, _⟩ := existsUnique_mem_carryWordSet w.length t (M * n + j)
    have hmod : (M * n + j) % M = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    exact ⟨x, ⟨⟨hx, (mod_two_pow_eq_of_mem_carryWordSet hx hmx).symm.trans hmod⟩,
      (blockDiff_const_on_carryWordSet hw hx hmx).symm.trans hk⟩, hmx⟩
  · have hm_eq : M * (m / M) + j = m := by
      rw [← (mod_two_pow_eq_of_mem_carryWordSet hx hmx).trans hx_mod, Nat.div_add_mod]
    exact ⟨m / M, by rw [hm_eq]; exact (blockDiff_const_on_carryWordSet hw hx hmx).trans hxk, hm_eq⟩
private lemma condBlockDiffSet_mul_add (w : List Bool) (t q r : ℕ) (k : ℤ) :
    condBlockDiffSet w t (2 ^ (w.length - 1) * q + r) k =
      {n : ℕ | n + q ∈ condBlockDiffSet w t r k} := by
  ext n; simp only [mem_condBlockDiffSet, Set.mem_ofPred]
  rw [show 2 ^ (w.length - 1) * n + (2 ^ (w.length - 1) * q + r) =
    2 ^ (w.length - 1) * (n + q) + r by ring]
/-- Periodicity of `condBlockDiffDensity w t j k` in `j` modulo `2 ^ (|w| - 1)`. -/
theorem condBlockDiffDensity_periodic_j (w : List Bool) (t j : ℕ) (k : ℤ) :
    condBlockDiffDensity w t (j + 2 ^ (w.length - 1)) k = condBlockDiffDensity w t j k := by
  rw [condBlockDiffDensity_def, show j + 2 ^ (w.length - 1) = 2 ^ (w.length - 1) * 1 + j by ring,
    condBlockDiffSet_mul_add, setAsymptoticDensity_shift_add, ← condBlockDiffDensity_def]
private lemma condBlockDiffDensity_mod_j (w : List Bool) (t j : ℕ) (k : ℤ) :
    condBlockDiffDensity w t j k = condBlockDiffDensity w t (j % 2 ^ (w.length - 1)) k := by
  conv_lhs => rw [← Nat.div_add_mod j (2 ^ (w.length - 1)), condBlockDiffDensity_def,
    condBlockDiffSet_mul_add, setAsymptoticDensity_shift_add, ← condBlockDiffDensity_def]
private lemma hasAsymptoticDensity_condBlockDiffSet_of_lt {w : List Bool} (hw : 2 ≤ w.length)
    (t : ℕ) {j : ℕ} (hj : j < 2 ^ (w.length - 1)) (k : ℤ) :
    HasAsymptoticDensity (condBlockDiffSet w t j k) (condBlockDiffDensity w t j k) ∧
      condBlockDiffDensity w t j k = (2 : ℝ) ^ (w.length - 1) *
        ∑' x : {x ∈ carryWordSetCond w.length t j | blockDiff w t (binWordVal x) = k},
          dyadicWeight x.1 := by
  set Wsub := {x ∈ carryWordSetCond w.length t j | blockDiff w t (binWordVal x) = k}
  have himg := hasAsymptoticDensity_biUnion_dyadicProg_of_subset_carryWordSet
    (fun _ hx ↦ hx.1.1 : Wsub ⊆ carryWordSet w.length t)
  rw [← image_condBlockDiffSet_eq_biUnion hw t hj k] at himg
  have hdens := hasAsymptoticDensity_of_image_mul_add Nat.one_le_two_pow himg
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hdens
  have heq : condBlockDiffDensity w t j k =
      (2 : ℝ) ^ (w.length - 1) * ∑' x : Wsub, dyadicWeight x.1 := by
    rw [condBlockDiffDensity_def, hdens.setAsymptoticDensity_eq]; rfl
  exact ⟨heq ▸ hdens, heq⟩
/-- For `2 ≤ |w|`, `condBlockDiffSet w t j k` has density `condBlockDiffDensity w t j k`. -/
theorem hasAsymptoticDensity_condBlockDiffSet {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ)
    (k : ℤ) : HasAsymptoticDensity (condBlockDiffSet w t j k) (condBlockDiffDensity w t j k) := by
  rw [condBlockDiffDensity_mod_j]; conv_lhs =>
    rw [← Nat.div_add_mod j (2 ^ (w.length - 1)), condBlockDiffSet_mul_add]
  exact (hasAsymptoticDensity_shift_add_iff _ _ _).mpr
    (hasAsymptoticDensity_condBlockDiffSet_of_lt hw t (Nat.mod_lt _ (Nat.two_pow_pos _)) k).1
/-- For `2 ≤ |w|`, `δ^w_{t, j}` has `HasSum` equal to `1` over `ℤ`. -/
theorem hasSum_condBlockDiffDensity {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    HasSum (condBlockDiffDensity w t j) 1 := by
  suffices hlt : ∀ r < 2 ^ (w.length - 1), HasSum (condBlockDiffDensity w t r) 1 from
    (hlt (j % 2 ^ (w.length - 1)) (Nat.mod_lt _ (Nat.two_pow_pos _))).congr_fun fun k ↦
      condBlockDiffDensity_mod_j w t j k
  intro r hr; let f : carryWordSetCond w.length t r → ℝ :=
    fun x ↦ (2 : ℝ) ^ (w.length - 1) * dyadicWeight x.1
  have hsub : carryWordSetCond w.length t r ⊆ carryWordSet w.length t := fun _ hx ↦ hx.1
  have hf_sum : Summable f := ((summable_and_le_lower_of_partition
    (existsUnique_mem_carryWordSet w.length t) hsub).1).mul_left _
  have hf_tot : (∑' x : carryWordSetCond w.length t r, f x) = 1 := by
    rw [tsum_mul_left, tsum_dyadicWeight_carryWordSetCond w.length t hr]; field_simp
  let p : carryWordSetCond w.length t r → ℤ := fun x ↦ blockDiff w t (binWordVal x.1)
  refine ((hf_tot ▸ hf_sum.hasSum).tsum_fiberwise p).congr_fun fun k ↦ ?_
  let e : ↑(p ⁻¹' {k}) ≃ {x ∈ carryWordSetCond w.length t r | blockDiff w t (binWordVal x) = k} :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, Set.mem_singleton_iff.mp x.2⟩,
      fun y ↦ ⟨⟨y.1, y.2.1⟩, Set.mem_singleton_iff.mpr y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [(hasAsymptoticDensity_condBlockDiffSet_of_lt hw t hr k).2, ← tsum_mul_left,
    ← e.tsum_eq fun y ↦ (2 : ℝ) ^ (w.length - 1) * dyadicWeight y.1]; rfl
/-- Summability of `condBlockDiffDensity w t j` over `ℤ` (`2 ≤ |w|`). -/
theorem summable_condBlockDiffDensity {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    Summable (condBlockDiffDensity w t j) := (hasSum_condBlockDiffDensity hw t j).summable
/-- Total probability mass identity `∑_{k ∈ ℤ} δ^w_{t, j}(k) = 1` (`2 ≤ |w|`). -/
theorem tsum_condBlockDiffDensity {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    (∑' k : ℤ, condBlockDiffDensity w t j k) = 1 := (hasSum_condBlockDiffDensity hw t j).tsum_eq
/-- Averaging `δ^w_{t, j}(k)` over `0 ≤ j < 2 ^ (|w| - 1)` recovers `δ^w_t(k)` (line 717). -/
theorem blockDiffDensity_eq_sum_condBlockDiffDensity {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    (k : ℤ) : blockDiffDensity w t k = (1 / (2 : ℝ) ^ (w.length - 1)) *
      ∑ j ∈ Finset.range (2 ^ (w.length - 1)), condBlockDiffDensity w t j k := by
  set M := 2 ^ (w.length - 1); have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint
      (fun j ↦ (fun n ↦ M * n + j) '' condBlockDiffSet w t j k) := by
    intro j₁ hj₁ j₂ hj₂ hne; rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    refine Set.disjoint_left.mpr fun _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦ hne ?_
    dsimp only at h₁ h₂; have hrem := congrArg (· % M) (h₁.trans h₂.symm)
    rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hrem
  have hdens := hasAsymptoticDensity_biUnion_disjoint (Finset.range M) hdisj fun j _ ↦
    hasAsymptoticDensity_image_mul_add (hasAsymptoticDensity_condBlockDiffSet hw t j k)
      Nat.one_le_two_pow j
  rw [← blockDiffSet_eq_biUnion_condBlockDiffSet w t k] at hdens
  rw [(hasAsymptoticDensity_blockDiffSet hw t k).unique hdens, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.cast_pow, Nat.cast_ofNat]; ring
/-- For `2 ≤ |w|` and fixed `t`, `δ^w_t` has `HasSum` equal to `1` over `ℤ`. -/
theorem hasSum_blockDiffDensity {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    HasSum (blockDiffDensity w t) 1 := by
  have hsum := (hasSum_sum (s := Finset.range (2 ^ (w.length - 1))) fun j _ ↦
    hasSum_condBlockDiffDensity hw t j).mul_left (1 / (2 : ℝ) ^ (w.length - 1))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
    one_div_mul_cancel (by positivity)] at hsum
  exact hsum.congr_fun (blockDiffDensity_eq_sum_condBlockDiffDensity hw t)
/-- Summability of `blockDiffDensity w t` over `ℤ` (`2 ≤ |w|`). -/
theorem summable_blockDiffDensity {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    Summable (blockDiffDensity w t) := (hasSum_blockDiffDensity hw t).summable
/-- Total probability mass identity `∑_{k ∈ ℤ} δ^w_t(k) = 1` (`2 ≤ |w|`). -/
theorem tsum_blockDiffDensity {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    (∑' k : ℤ, blockDiffDensity w t k) = 1 := (hasSum_blockDiffDensity hw t).tsum_eq
/-! ### 4. Density-zero length-change set and unmodified difference density -/
private lemma mul_self_le_two_pow_add_two (k : ℕ) : k * k ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases lt_or_ge k 3 with hlt | hge; · interval_cases k <;> decide
    rw [pow_succ (2 : ℕ) (k + 2)]; nlinarith
/-- `{n : ℕ | binLen (n + t) ≠ binLen n}` has asymptotic density `0` (lines 162–166, 455). -/
theorem hasAsymptoticDensity_binLen_add_ne_zero (t : ℕ) :
    HasAsymptoticDensity {n : ℕ | binLen (n + t) ≠ binLen n} 0 := by
  classical
  set E := {n : ℕ | binLen (n + t) ≠ binLen n}
  have hcount : ∀ N : ℕ, 1 ≤ N → natInitialCount E N ≤ 1 + binLen N * t := fun N _ ↦ by
    rw [natInitialCount_eq_card_filter]; let U := insert 0 ((Finset.range (binLen N)).biUnion
      (fun a ↦ Finset.Ico (2 ^ (a + 1) - t) (2 ^ (a + 1))))
    have hsub : (Finset.range N).filter (· ∈ E) ⊆ U := fun n hn ↦ by
      obtain ⟨hnN, hnE⟩ := Finset.mem_filter.mp hn; rw [Finset.mem_range] at hnN
      rcases eq_or_ne n 0 with rfl | hn0; · exact Finset.mem_insert_self 0 _
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_)
      have hbpos : 0 < binLen n := binLen_pos_iff.mpr (Nat.pos_of_ne_zero hn0)
      set a := binLen n - 1; have hlo : 2 ^ a ≤ n := two_pow_pred_le_of_ne_zero hn0
      have hhi : n < 2 ^ (a + 1) := by
        simpa [← binLen_def, show binLen n = a + 1 by omega] using lt_two_pow_length_canonicalBin n
      have haN : a < binLen N := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
        (hlo.trans_lt (hnN.trans (by rw [binLen_def]; exact lt_two_pow_length_canonicalBin N)))
      have hge : 2 ^ (a + 1) ≤ n + t := by
        by_contra! hlt; exact hnE ((binLen_eq_of_Ico (by omega) hlt).trans (by omega))
      exact ⟨a, Finset.mem_range.mpr haN, Finset.mem_Ico.mpr ⟨by omega, hhi⟩⟩
    have hbi : ((Finset.range (binLen N)).biUnion
        (fun a ↦ Finset.Ico (2 ^ (a + 1) - t) (2 ^ (a + 1)))).card ≤ binLen N * t :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ ↦
        (by rw [Nat.card_Ico]; omega : _ ≤ t)).trans_eq (by simp))
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  have hbin_div : Tendsto (fun N : ℕ ↦ (binLen N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M, hM⟩ := exists_nat_gt (8 / ε)
    refine ⟨2 ^ M, fun N hN ↦ ?_⟩
    have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.one_le_two_pow.trans hN)
    have hM_lt : M < binLen N := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (hN.trans_lt (by rw [binLen_def]; exact lt_two_pow_length_canonicalBin N))
    have hsq : (M + 1) * binLen N ≤ 8 * N := by
      calc (M + 1) * binLen N ≤ binLen N * binLen N := Nat.mul_le_mul_right _ hM_lt
        _ ≤ 2 ^ (binLen N + 2) := mul_self_le_two_pow_add_two (binLen N)
        _ = 8 * 2 ^ (binLen N - 1) := by
            rw [show binLen N + 2 = (binLen N - 1) + 3 by omega, pow_add]; ring
        _ ≤ 8 * N := Nat.mul_le_mul_left 8 (two_pow_pred_le_of_ne_zero hN0)
    have hdiv_le : (binLen N : ℝ) / (N : ℝ) ≤ 8 / ((M + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : ((M + 1 : ℕ) : ℝ) * (binLen N : ℝ) ≤ 8 * (N : ℝ) := mod_cast hsq; linarith
    have h8_lt : 8 / ((M + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hε).mp hM; push_cast; linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; exact hdiv_le.trans_lt h8_lt
  have hupper : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ) + ((binLen N : ℝ) / (N : ℝ)) * (t : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add (hbin_div.mul_const (t : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall (natInitialDensity_nonneg E)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [natInitialDensity_def, show 1 / (N : ℝ) + (binLen N : ℝ) / (N : ℝ) * (t : ℝ) =
    (1 + (binLen N : ℝ) * (t : ℝ)) / (N : ℝ) by ring]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcount N hN) (Nat.cast_nonneg _)
/-- For `2 ≤ |w|`, `{n : ℕ | N^w(n + t) - N^w(n) = k}` has density `blockDiffDensity w t k`. -/
theorem hasAsymptoticDensity_rawBlockDiffSet {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    (k : ℤ) : HasAsymptoticDensity {n : ℕ | (blockCount w (n + t) : ℤ) - blockCount w n = k}
      (blockDiffDensity w t k) := by
  set R := {n : ℕ | (blockCount w (n + t) : ℤ) - blockCount w n = k}
  set D := blockDiffSet w t k; set E := {n : ℕ | binLen (n + t) ≠ binLen n}
  have hsub1 : D ⊆ R ∪ E := fun n hn ↦
    if hlen : binLen (n + t) = binLen n then Or.inl ((blockDiff_of_binLen_eq hlen).symm.trans hn)
    else Or.inr hlen
  have hsub2 : R ⊆ D ∪ E := fun n hn ↦
    if hlen : binLen (n + t) = binLen n then Or.inl ((blockDiff_of_binLen_eq hlen).trans hn)
    else Or.inr hlen
  have hbd : ∀ {A B C : Set ℕ} (N : ℕ), A ⊆ B ∪ C →
      natInitialDensity A N ≤ natInitialDensity B N + natInitialDensity C N := fun {A B C} N h ↦ by
    rw [natInitialDensity_def, natInitialDensity_def, natInitialDensity_def, ← add_div,
      ← Nat.cast_add]; refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    rw [natInitialCount_def, natInitialCount_def, natInitialCount_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    by_cases hmA : m ∈ A <;> [rcases h hmA with hmB | hmC <;> simp [*]; simp [hmA]]
  have hD := hasAsymptoticDensity_blockDiffSet hw t k
  have hE := hasAsymptoticDensity_binLen_add_ne_zero t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hD.sub hE)
    (by simpa using hD.add hE) (fun N ↦ by linarith [hbd N hsub1]) (fun N ↦ hbd N hsub2)
/-! ### 5. Proposition 4.3 (`prop:symmetry`) and conditional refinement -/
private lemma blockDiff_symmCarryWord_iff {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    {x : List Bool} (hx : x ∈ carryWordSet w.length t) (k : ℤ) :
    blockDiff (List.bitCompl w) t (binWordVal (symmCarryWord t x)) = k ↔
      blockDiff w t (binWordVal x) = -k := by
  have h := blockDiff_symmCarryWord hw hx (n := binWordVal x)
    (m := binWordVal (symmCarryWord t x)) ⟨0, by simp⟩ ⟨0, by simp⟩; omega
private lemma tsum_dyadicWeight_symm {ℓ t : ℕ} {S T : Set (List Bool)}
    (hS : S ⊆ carryWordSet ℓ t) (hT : T ⊆ carryWordSet ℓ t)
    (hST : ∀ x ∈ S, symmCarryWord t x ∈ T) (hTS : ∀ y ∈ T, symmCarryWord t y ∈ S) :
    (∑' x : S, dyadicWeight x.1) = ∑' y : T, dyadicWeight y.1 := by
  let e : S ≃ T := ⟨fun x ↦ ⟨_, hST x.1 x.2⟩, fun y ↦ ⟨_, hTS y.1 y.2⟩,
    fun x ↦ Subtype.ext (symmCarryWord_symmCarryWord (hS x.2)),
    fun y ↦ Subtype.ext (symmCarryWord_symmCarryWord (hT y.2))⟩
  rw [← e.tsum_eq]; exact tsum_congr fun x ↦ by simp [e, dyadicWeight, length_symmCarryWord]
/-- **Proposition 4.3 (`prop:symmetry`)**: `δ^{\overline{w}}_t(k) = δ^w_t(-k)` (`2 ≤ |w|`). -/
theorem blockDiffDensity_bitCompl {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (k : ℤ) :
    blockDiffDensity (List.bitCompl w) t k = blockDiffDensity w t (-k) := by
  rw [blockDiffDensity_def, blockDiffDensity_def,
    (hasAsymptoticDensity_blockDiffSet_tsum (by simp [hw]) t k).setAsymptoticDensity_eq,
    (hasAsymptoticDensity_blockDiffSet_tsum hw t (-k)).setAsymptoticDensity_eq,
    List.length_bitCompl]
  exact tsum_dyadicWeight_symm (fun _ hx ↦ hx.1) (fun _ hy ↦ hy.1)
    (fun x hx ↦ ⟨symmCarryWord_mem_carryWordSet hx.1, (blockDiff_symmCarryWord_iff hw
      (symmCarryWord_mem_carryWordSet hx.1) k).mp
      (by simpa [symmCarryWord_symmCarryWord hx.1] using hx.2)⟩)
    (fun y hy ↦ ⟨symmCarryWord_mem_carryWordSet hy.1,
      (blockDiff_symmCarryWord_iff hw hy.1 k).mpr hy.2⟩)
/-- Refined conditional symmetry (`Block_counting.tex`, Remark, line 721). -/
theorem condBlockDiffDensity_bitCompl {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) {j : ℕ}
    (hj : j < 2 ^ (w.length - 1)) (k : ℤ) : condBlockDiffDensity w t j k =
      condBlockDiffDensity (List.bitCompl w) t
        ((2 ^ (w.length - 1) - (j + t + 1) % 2 ^ (w.length - 1)) % 2 ^ (w.length - 1)) (-k) := by
  set r := w.length - 1; set M := 2 ^ r; have hM_pos : 0 < M := Nat.two_pow_pos r
  let _ : NeZero M := ⟨hM_pos.ne'⟩; set j' := (M - (j + t + 1) % M) % M
  have hj' : j' < M := Nat.mod_lt _ hM_pos; have hlen_c := List.length_bitCompl w
  rw [(hasAsymptoticDensity_condBlockDiffSet_of_lt hw t hj k).2,
    (hasAsymptoticDensity_condBlockDiffSet_of_lt (by simp [hw]) t
      (by simpa [hlen_c] using hj') (-k)).2, hlen_c]; congr 1
  have hnat_zmod : ∀ {a b : ℕ}, b < M → (a % M = b ↔ (a : ZMod M) = (b : ZMod M)) := fun hb ↦ by
    rw [← (ZMod.val_injective M).eq_iff, ZMod.val_natCast, ZMod.val_natCast_of_lt hb]
  have hj'_zmod : (j' : ZMod M) = -((j : ZMod M) + (t : ZMod M) + 1) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hM_pos).le, ZMod.natCast_self,
      ZMod.natCast_mod]; push_cast; ring
  have hmod_symm : ∀ ux ∈ carryWordSet w.length t,
      (binWordVal (symmCarryWord t ux) % M = j' ↔ binWordVal ux % M = j) := fun ux hux ↦ by
    have hr_le : r ≤ ux.length := (Nat.le_add_left _ _).trans (length_ge_of_mem_carryWordSet hux)
    have hlt_ux : binWordVal ux + t < 2 ^ ux.length := by
      rcases hux with ⟨u, x, _, hx, rfl⟩; rw [List.length_append, pow_add, binWordVal_append]
      nlinarith [binWordVal_add_lt_of_isCarrySuffix hx, binWordVal_lt_two_pow u]
    have hsum_nat : binWordVal (symmCarryWord t ux) + (binWordVal ux + t + 1) = 2 ^ ux.length := by
      rw [symmCarryWord_def, binWordVal_bitCompl, length_wordOfNat,
        binWordVal_wordOfNat_of_lt hlt_ux]; omega
    have hsum_zmod : (binWordVal (symmCarryWord t ux) : ZMod M) +
        ((binWordVal ux : ZMod M) + (t : ZMod M) + 1) = 0 := by
      have := congrArg (Nat.cast (R := ZMod M)) hsum_nat
      rw [(ZMod.natCast_eq_zero_iff _ M).mpr (Nat.pow_dvd_pow 2 hr_le)] at this
      push_cast at this; linear_combination this
    rw [hnat_zmod hj', hnat_zmod hj, eq_neg_of_add_eq_zero_left hsum_zmod, hj'_zmod, neg_inj,
      add_left_inj, add_left_inj]
  exact tsum_dyadicWeight_symm (fun _ hx ↦ hx.1.1) (fun _ hy ↦ hy.1.1)
    (fun x hx ↦ ⟨⟨symmCarryWord_mem_carryWordSet hx.1.1, (hmod_symm x hx.1.1).mpr hx.1.2⟩,
      (blockDiff_symmCarryWord_iff hw hx.1.1 (-k)).mpr (by simp [hx.2])⟩)
    (fun y hy ↦ by
      have hsy := symmCarryWord_mem_carryWordSet hy.1.1
      have hinv := symmCarryWord_symmCarryWord hy.1.1
      exact ⟨⟨hsy, (hmod_symm _ hsy).mp (by simpa [hinv] using hy.1.2)⟩, by
        simpa using (blockDiff_symmCarryWord_iff hw hsy (-k)).mp (by simpa [hinv] using hy.2)⟩)
/-! ### 6. Initial conditions and Proposition 4.4 (`prop:set_rec`) -/
/-- Initial condition `δ^w_0(k) = [k = 0]` (`Block_counting.tex`, lines 811–815). -/
theorem blockDiffDensity_zero (w : List Bool) (k : ℤ) :
    blockDiffDensity w 0 k = if k = 0 then 1 else 0 := by
  rw [blockDiffDensity_def, blockDiffSet_zero]; split_ifs <;> simp
/-- Initial condition `δ^w_{0, j}(k) = [k = 0]` (`Block_counting.tex`, lines 811–815). -/
theorem condBlockDiffDensity_zero (w : List Bool) (j : ℕ) (k : ℤ) :
    condBlockDiffDensity w 0 j k = if k = 0 then 1 else 0 := by
  rw [condBlockDiffDensity_def, condBlockDiffSet_zero]; split_ifs <;> simp
/-- **Proposition 4.4 (`prop:set_rec`)**: parity recurrence for `δ^w_{t, j}(k)` (`2 ≤ |w|`). -/
theorem condBlockDiffDensity_recurrence {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) (k : ℤ) :
    condBlockDiffDensity w t j k =
      (1 / 2 : ℝ) * condBlockDiffDensity w (t / 2 + (t * j) % 2) (j / 2) (k - stepPhi w t j) +
        (1 / 2 : ℝ) * condBlockDiffDensity w (t / 2 + (t * j) % 2) (j / 2 + 2 ^ (w.length - 2))
          (k - stepPhi w t (2 ^ (w.length - 1) + j)) := by
  set t' := t / 2 + (t * j) % 2; set A₀ := condBlockDiffSet w t' (j / 2) (k - stepPhi w t j)
  set A₁ := condBlockDiffSet w t' (j / 2 + 2 ^ (w.length - 2))
    (k - stepPhi w t (2 ^ (w.length - 1) + j))
  have hdisj : Disjoint ((fun n ↦ 2 * n) '' A₀) ((fun n ↦ 2 * n + 1) '' A₁) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h₀⟩ ⟨_, _, h₁⟩ ↦ by dsimp only at h₀ h₁; omega
  have h0 : HasAsymptoticDensity ((fun n ↦ 2 * n) '' A₀)
      ((1 / 2 : ℝ) * condBlockDiffDensity w t' (j / 2) (k - stepPhi w t j)) := by
    simpa [div_eq_inv_mul] using hasAsymptoticDensity_image_mul_add
      (hasAsymptoticDensity_condBlockDiffSet hw t' (j / 2) (k - stepPhi w t j)) (by omega : 1 ≤ 2) 0
  have h1 : HasAsymptoticDensity ((fun n ↦ 2 * n + 1) '' A₁)
      ((1 / 2 : ℝ) * condBlockDiffDensity w t' (j / 2 + 2 ^ (w.length - 2))
        (k - stepPhi w t (2 ^ (w.length - 1) + j))) := by
    simpa [div_eq_inv_mul] using hasAsymptoticDensity_image_mul_add
      (hasAsymptoticDensity_condBlockDiffSet hw t' (j / 2 + 2 ^ (w.length - 2))
        (k - stepPhi w t (2 ^ (w.length - 1) + j))) (by omega : 1 ≤ 2) 1
  have hunion := h0.union_disjoint hdisj h1; rw [← condBlockDiffSet_recurrence hw t j k] at hunion
  exact (hasAsymptoticDensity_condBlockDiffSet hw t j k).unique hunion
/-! ### 7. Exact dyadic window count for `w ∈ {0^ℓ, 1^ℓ}`, exponential tail, and Corollary 4.6 -/
private lemma natInitialCount_dyadicProg_two_pow {x : List Bool} {L : ℕ} (hx : x.length ≤ L) :
    (natInitialCount (dyadicProg x) (2 ^ L) : ℝ) = (2 : ℝ) ^ L * dyadicWeight x := by
  classical
  have hinj : Function.Injective (fun m : ℕ ↦ 2 ^ x.length * m + binWordVal x) := fun _ _ h ↦
    Nat.mul_left_cancel (Nat.two_pow_pos x.length) (Nat.add_right_cancel h)
  have himg : (Finset.range (2 ^ (L - x.length))).image
      (fun m ↦ 2 ^ x.length * m + binWordVal x) =
      (Finset.range (2 ^ L)).filter (· ∈ dyadicProg x) := by
    ext n; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, mem_dyadicProg]
    have hb := binWordVal_lt_two_pow x; have hpow : 2 ^ L = 2 ^ x.length * 2 ^ (L - x.length) := by
      rw [← pow_add, Nat.add_sub_cancel' hx]
    refine ⟨?_, fun ⟨hn, hmod⟩ ↦ ⟨n / 2 ^ x.length, ?_, by rw [← hmod, Nat.div_add_mod]⟩⟩
    · rintro ⟨m, hm, rfl⟩; refine ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
      calc 2 ^ x.length * m + binWordVal x < 2 ^ x.length * (m + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ 2 ^ L := hpow ▸ Nat.mul_le_mul_left _ (by omega)
    · by_contra! hge; have := (Nat.mul_le_mul_left (2 ^ x.length) hge).trans
        (Nat.mul_div_le n (2 ^ x.length)); omega
  rw [natInitialCount_eq_card_filter, ← himg, Finset.card_image_of_injective _ hinj,
    Finset.card_range, show (2 : ℝ) ^ L = (2 : ℝ) ^ (L - x.length) * (2 : ℝ) ^ x.length by
      rw [← pow_add, Nat.sub_add_cancel hx], Nat.cast_pow, Nat.cast_ofNat, dyadicWeight]; field_simp
/-- Exact count `|(𝒟^w_{t, j}(k) ∩ [0, 2^λ))| = 2^λ δ^w_{t, j}(k)` for `w ∈ {0^{|w|}, 1^{|w|}}`. -/
theorem card_condBlockDiffSet_inter_range_two_pow {w : List Bool} (hw : 2 ≤ w.length)
    (hconst : w = List.replicate w.length false ∨ w = List.replicate w.length true)
    (t : ℕ) {j : ℕ} (hj : j < 2 ^ (w.length - 1)) (k : ℤ) {lam : ℕ}
    (hlam : max (2 * binLen t + k.natAbs + 2) (binLen t + k.natAbs + w.length + 1) ≤ lam) :
    (((Finset.range (2 ^ lam)).filter (· ∈ condBlockDiffSet w t j k)).card : ℝ) =
      (2 : ℝ) ^ lam * condBlockDiffDensity w t j k := by
  classical
  set M := 2 ^ (w.length - 1); set L := (w.length - 1) + lam
  obtain ⟨hfin_part, hpow_bd⟩ := blockDiffSet_finite_union_of_const_word hw hconst t k
  set Wsub := {x ∈ carryWordSetCond w.length t j | blockDiff w t (binWordVal x) = k}
  have hWsub_fin : Wsub.Finite :=
    (hfin_part.preimage fun _ _ _ _ h ↦ dyadicProg_inj.mp h).subset fun x hx ↦
      ⟨⟨x, hx.1.1, rfl⟩, fun n hn ↦ (blockDiff_const_on_carryWordSet hw hx.1.1 hn).trans hx.2⟩
  let F : Finset (List Bool) := hWsub_fin.toFinset
  have hF_len : ∀ x ∈ F, x.length ≤ L := fun x hx ↦ by
    obtain ⟨⟨hx_mem, _⟩, hxk⟩ := hWsub_fin.mem_toFinset.mp hx
    have := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp
      (hpow_bd x hx_mem fun n hn ↦ (blockDiff_const_on_carryWordSet hw hx_mem hn).trans hxk)
    dsimp [L]; omega
  have hF_disj : (F : Set (List Bool)).PairwiseDisjoint dyadicProg := fun x₁ hx₁ x₂ hx₂ hne ↦
    Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne ((existsUnique_mem_carryWordSet w.length t n).unique
      ⟨(hWsub_fin.mem_toFinset.mp hx₁).1.1, hn₁⟩ ⟨(hWsub_fin.mem_toFinset.mp hx₂).1.1, hn₂⟩)
  have hbi : (fun n ↦ M * n + j) '' condBlockDiffSet w t j k = ⋃ x ∈ F, dyadicProg x := by
    rw [image_condBlockDiffSet_eq_biUnion hw t hj k]
    ext m; simp only [Set.mem_iUnion, F, hWsub_fin.mem_toFinset]; rfl
  have hcnt : ((Finset.range (2 ^ lam)).filter (· ∈ condBlockDiffSet w t j k)).card =
      natInitialCount (⋃ x ∈ F, dyadicProg x) (2 ^ L) := by
    rw [natInitialCount_eq_card_filter, ← hbi, ← Finset.card_image_of_injective _
      (fun _ _ h ↦ Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.add_right_cancel h) :
        Function.Injective (fun n ↦ M * n + j))]; congr 1; ext m
    have hpowL : 2 ^ L = M * 2 ^ lam := by dsimp [L, M]; rw [pow_add]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Set.mem_image, hpowL]
    exact ⟨fun ⟨n, ⟨hn, hm⟩, hnm⟩ ↦ ⟨by nlinarith, n, hm, hnm⟩,
      fun ⟨hlt, n, hm, hnm⟩ ↦ ⟨n, ⟨by nlinarith, hm⟩, hnm⟩⟩
  have hd_eq : condBlockDiffDensity w t j k =
      (2 : ℝ) ^ (w.length - 1) * ∑ x ∈ F, dyadicWeight x := by
    rw [(hasAsymptoticDensity_condBlockDiffSet_of_lt hw t hj k).2,
      ← Finset.tsum_subtype' F dyadicWeight, show (F : Set (List Bool)) = Wsub by simp [F]]
  rw [hcnt, natInitialCount_biUnion_disjoint F hF_disj, Nat.cast_sum, hd_eq, ← mul_assoc,
    ← pow_add, show lam + (w.length - 1) = L by omega, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx ↦ natInitialCount_dyadicProg_two_pow (hF_len x hx)
private lemma natAbs_blockDiff_le_length_of_mem_carryWordSet {w : List Bool} (hw : 2 ≤ w.length)
    {t : ℕ} {ux : List Bool} (hux : ux ∈ carryWordSet w.length t) :
    (blockDiff w t (binWordVal ux)).natAbs ≤ ux.length := by
  have hcount_le : ∀ v : List Bool, Nat.listWordCount w v ≤ v.length := fun v ↦
    if hlt : v.length < w.length then by rw [Nat.listWordCount_eq_zero_of_lt hlt]; omega
    else by rw [Nat.listWordCount_eq_card_filter_take_drop]
            exact (Finset.card_filter_le _ _).trans (by simp; omega)
  rcases hux with ⟨u, x, hu, hx, rfl⟩; rw [blockDiff_eq_on_carryWord hw hu hx ⟨0, by simp⟩]
  have h1 := hcount_le (u ++ wordOfNat x.length (binWordVal x + t)); have h2 := hcount_le (u ++ x)
  simp only [List.length_append, length_wordOfNat] at h1 h2 ⊢; omega
private lemma blockDiffDensity_le_geometric {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (k : ℤ) :
    blockDiffDensity w t k ≤ (2 : ℝ) ^ (w.length + binLen t) * (1 / 2 : ℝ) ^ k.natAbs := by
  set ℓ := w.length; set h := binLen t
  by_cases hk : k.natAbs ≤ ℓ + h
  · have hpow : (1 / 2 : ℝ) ^ (ℓ + h) ≤ (1 / 2 : ℝ) ^ k.natAbs :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk
    have hid : (2 : ℝ) ^ (ℓ + h) * (1 / 2 : ℝ) ^ (ℓ + h) = 1 := by rw [← mul_pow]; norm_num
    exact (blockDiffDensity_le_one w t k).trans (by nlinarith [pow_pos (zero_lt_two' ℝ) (ℓ + h)])
  · push Not at hk; set S := k.natAbs - (ℓ + h)
    set CS := {x ∈ carryWordSet ℓ t | x.length ≤ (ℓ - 1) + (S + h)}; set DS := carryWordSet ℓ t \ CS
    set Wk := {y ∈ carryWordSet ℓ t | blockDiff w t (binWordVal y) = k}
    have hWk_sub : Wk ⊆ DS := fun y ⟨hy, hyk⟩ ↦ ⟨hy, fun ⟨_, hle⟩ ↦ by
      have hge := natAbs_blockDiff_le_length_of_mem_carryWordSet hw hy; rw [hyk] at hge; omega⟩
    have hsplit1 := (tsum_dyadicWeight_split (existsUnique_mem_carryWordSet ℓ t)
      (fun _ hx ↦ hx.1 : CS ⊆ carryWordSet ℓ t) Set.Subset.rfl).trans
      (tsum_dyadicWeight_carryWordSet ℓ t)
    have hsplit2 := tsum_dyadicWeight_split (existsUnique_mem_carryWordSet ℓ t) hWk_sub
      Set.sdiff_subset
    have hbd_eq : blockDiffDensity w t k = ∑' x : Wk, dyadicWeight x.1 := by
      rw [blockDiffDensity_def,
        (hasAsymptoticDensity_blockDiffSet_tsum hw t k).setAsymptoticDensity_eq]
    have ht_le : (t : ℝ) ≤ (2 : ℝ) ^ h := mod_cast
      (by simpa [h, ← binLen_def] using lt_two_pow_length_canonicalBin t : t < 2 ^ h).le
    have hgeom : (t : ℝ) / (2 : ℝ) ^ (S + h) ≤ (2 : ℝ) ^ (ℓ + h) * (1 / 2 : ℝ) ^ k.natAbs :=
      (div_le_div_of_nonneg_right ht_le (by positivity)).trans_eq (by
        rw [show k.natAbs = S + (ℓ + h) by omega]
        simp only [one_div, inv_pow, pow_add]; field_simp)
    have : 0 ≤ ∑' x : ↑(DS \ Wk), dyadicWeight x.1 := tsum_nonneg fun x ↦ dyadicWeight_nonneg x.1
    linarith [one_sub_div_le_sum_carryWordSet_le ℓ t S]
/-- Geometric tail bound `δ^w_{t, j}(k) ≤ C (1 / 2)^{|k|}` (`2 ≤ |w|`). -/
theorem exists_condBlockDiffDensity_geometric_bound {w : List Bool} (hw : 2 ≤ w.length)
    (t j : ℕ) : ∃ C > 0, ∀ k : ℤ, condBlockDiffDensity w t j k ≤ C * (1 / 2 : ℝ) ^ k.natAbs := by
  refine ⟨(2 : ℝ) ^ (w.length - 1) * (2 : ℝ) ^ (w.length + binLen t), by positivity, fun k ↦ ?_⟩
  rw [condBlockDiffDensity_mod_j w t j k]
  have hle_sum : condBlockDiffDensity w t (j % 2 ^ (w.length - 1)) k ≤
      (2 : ℝ) ^ (w.length - 1) * blockDiffDensity w t k :=
    (Finset.single_le_sum (fun i _ ↦ condBlockDiffDensity_nonneg w t i k)
      (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))).trans_eq
      (by rw [blockDiffDensity_eq_sum_condBlockDiffDensity hw t k]; field_simp)
  exact (hle_sum.trans (mul_le_mul_of_nonneg_left
    (blockDiffDensity_le_geometric hw t k) (by positivity))).trans_eq (by ring)
private lemma summable_int_abs_pow_mul_half_pow (r : ℕ) :
    Summable (fun k : ℤ ↦ |(k : ℝ)| ^ r * (1 / 2 : ℝ) ^ k.natAbs) := by
  have hnat := summable_pow_mul_geometric_of_norm_lt_one r (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  exact Summable.of_nat_of_neg
    (hnat.congr fun n ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)])
    (hnat.congr fun n ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)])
/-- **Corollary 4.6** (absolute moments of `δ^w_{t, j}`): `∑_{k ∈ ℤ} |k|^r δ^w_{t, j}(k) < ∞`. -/
theorem summable_abs_pow_mul_condBlockDiffDensity {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ)
    (r : ℕ) : Summable (fun k : ℤ ↦ |(k : ℝ)| ^ r * condBlockDiffDensity w t j k) := by
  obtain ⟨C, _, hbd⟩ := exists_condBlockDiffDensity_geometric_bound hw t j
  refine ((summable_int_abs_pow_mul_half_pow r).mul_left C).of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (condBlockDiffDensity_nonneg w t j k)) fun k ↦
    (mul_le_mul_of_nonneg_left (hbd k) (by positivity)).trans_eq (by ring)
/-- **Corollary 4.6** (signed moments of `δ^w_{t, j}`): `k ↦ k^r δ^w_{t, j}(k)` is summable. -/
theorem summable_pow_mul_condBlockDiffDensity {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ)
    (r : ℕ) : Summable (fun k : ℤ ↦ (k : ℝ) ^ r * condBlockDiffDensity w t j k) := by
  refine ((summable_abs_pow_mul_condBlockDiffDensity hw t j r).congr fun k ↦ ?_).of_norm
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (condBlockDiffDensity_nonneg w t j k)]
/-- **Corollary 4.6** (absolute moments of `δ^w_t`): `∑_{k ∈ ℤ} |k|^r δ^w_t(k) < ∞`. -/
theorem summable_abs_pow_mul_blockDiffDensity {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    (r : ℕ) : Summable (fun k : ℤ ↦ |(k : ℝ)| ^ r * blockDiffDensity w t k) :=
  ((summable_int_abs_pow_mul_half_pow r).mul_left ((2 : ℝ) ^ (w.length + binLen t))).of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (blockDiffDensity_nonneg w t k)) fun k ↦
    (mul_le_mul_of_nonneg_left (blockDiffDensity_le_geometric hw t k) (by positivity)).trans_eq
      (by ring)
/-- **Corollary 4.6** (signed moments of `δ^w_t`): `k ↦ k^r δ^w_t(k)` is summable. -/
theorem summable_pow_mul_blockDiffDensity {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (r : ℕ) :
    Summable (fun k : ℤ ↦ (k : ℝ) ^ r * blockDiffDensity w t k) := by
  refine ((summable_abs_pow_mul_blockDiffDensity hw t r).congr fun k ↦ ?_).of_norm
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (blockDiffDensity_nonneg w t k)]
end Papers.arxiv_2412_15851
