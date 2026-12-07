module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.MainResultsCore
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Hardness Theorems & Corollaries: Hamming Weights, Small Image & All-Even (Sections 4.4–5)

This module completes the main hardness theorems and corollaries of Curticapean and Neuen
(`arXiv:2407.07051v3`), building on `MainResultsCore`:

* `counterexample_intro_hardness_hw_zero`, `thm_intro_hardness_hw`, `cor_hardness_hw`:
  Theorem 1.5 (`thm:intro-hardness-hw`, with zero-invariant counterexample and sharp repair) and
  Corollary 4.25 (`cor:hardness-hw`).
* `cor_hardness_monotone_small_image`: Corollary 4.29 (`cor:hardness-monotone-small-image`).
* `cor_hardness_alleven`, `thm_intro_hardness_alleven`, `cor_hardness_alleven_small`:
  Corollary 5.4, Theorem 1.6 (`thm:intro-hardness-alleven-small`), and Corollary 5.10
  (`cor:hardness-alleven-small`).
* Unconditional non-degenerate joint-hypothesis non-vacuity witnesses (`nonvacuity_*`).
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph Finset Cslib.BitString
open scoped BigOperators

/-! ### Section 5: Avoided Hamming Weights & Small Image (Corollaries 4.25 & 4.29, Theorem 1.5) -/

section HammingWeightsAndSmallImage

/-- Extract a treewidth lower bound `w ≤ H.treewidth` from `(w + 1) * k ≤ #H.edgeFinset` (with
`1 ≤ k`). -/
private theorem le_treewidth_of_mul_le_card_edgeFinset {k w : ℕ} (hk : 1 ≤ k)
    (H : SimpleGraph (Fin k)) (h : (w + 1) * k ≤ (by classical exact #H.edgeFinset)) :
    w ≤ H.treewidth := by
  classical
  have htw_edge := card_edgeFinset_le_treewidth_mul H
  have h' : (w + 1) * k ≤ #H.edgeFinset := by convert h
  nlinarith

/-- Lift an unbounded-treewidth family of nonzero alternating enumerators to `#W[1]`-hardness. -/
private theorem sharpW1Hard_of_exists_tw_altEnum {Φ : GraphInvariant ℚ}
    (hcomp : ComputableGraphInvariantRat Φ)
    (hex : ∀ w : ℕ, ∃ (k : ℕ) (H : SimpleGraph (Fin k)), w ≤ H.treewidth ∧ Φ.altEnum H ≠ 0) :
    SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst := by
  let kSeq : ℕ → ℕ := fun t => (hex t).choose
  let HSeq : ∀ t, SimpleGraph (Fin (kSeq t)) := fun t => (hex t).choose_spec.choose
  exact hardness_w_rat hcomp HSeq
    (fun w => ⟨w, (hex w).choose_spec.choose_spec.1⟩)
    (fun t => (hex t).choose_spec.choose_spec.2)

/-- **Counterexample to literal `thm:intro-hardness-hw` when `β_Φ = 0` (`indsub-fourier.tex:459`)**:
For every `δ : ℝ` and every `k : ℕ`, the identically zero `k`-vertex graph invariant
`Φ₀ := ⟨fun _ _ => 0, ...⟩` satisfies `Φ₀.IsKVertex k` and `Φ₀.avoidedHW k = 0`, yet
`#IndSub(Φ₀ → G) = 0` is computable in constant `O(1) = O((n + 1)^(δ · 0 / k))` time on a
multi-tape Turing machine (unconditionally, under standard Lean axioms). Hence the hypothesis
`0 < Φ.avoidedHW k` (implicit in `cor:hardness-hw` via `0 < d` and `d · k ≤ β_Φ`) is necessary for
Theorem 1.5. -/
theorem counterexample_intro_hardness_hw_zero (δ : ℝ) (k : ℕ) :
    ∃ Φ₀ : GraphInvariant ℚ,
      Φ₀.IsKVertex k ∧
      Φ₀.avoidedHW k = 0 ∧
      ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ₀.indSubCount G.induced)
        encGraph encRat
        (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * (Φ₀.avoidedHW k : ℝ) / (k : ℝ))) := by
  let Φ₀ : GraphInvariant ℚ := ⟨fun _ _ => 0, fun _ => rfl⟩
  have hK : Φ₀.IsKVertex k := GraphInvariant.isKVertex_iff.mpr fun _ _ _ => rfl
  have hβ : Φ₀.avoidedHW k = 0 := by
    classical
    have hemp : Φ₀.hwSet k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases GraphInvariant.mem_hwSet_iff.mp hw with ⟨_, hne, _⟩
      exact hne rfl
    rw [GraphInvariant.avoidedHW_eq, hemp, Finset.card_empty, ite_eq_left rfl]
  have hind0 : (fun G : Cslib.Complexity.Graph => Φ₀.indSubCount G.induced) =
    Function.const _ 0 := by
    classical
    funext G
    rw [GraphInvariant.indSubCount_eq_sum_powersetCard hK]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [Φ₀.eval_congr (SimpleGraph.Iso.map (Fintype.equivFin _) _), GraphInvariant.eval_fin]
  obtain ⟨c, hc⟩ := computableInTimeAndSpace_of_const (α := Cslib.Complexity.Graph)
    (encIn := encGraph) (encOut := encRat) (0 : ℚ)
  refine ⟨Φ₀, hK, hβ, c, fun _ => c, fun _ => 0, fun G => ?_, hind0 ▸ hc⟩
  rw [hβ]
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) c]

/-- **Theorem 1.5 (`thm:intro-hardness-hw`, sharp repair with `0 < β_Φ(k)`)**:
1. Assuming `ETH`, there is `δ > 0` such that for every `k ≥ 1` and every `k`-vertex graph
   invariant `Φ : GraphInvariant ℚ` with `0 < Φ.avoidedHW k`, no deterministic TM computes
   `#IndSub(Φ → G)` in time `O((n + 1)^(δ · β_Φ(k) / k))`.
2. For every computable `Φ : GraphInvariant ℚ` with `β_Φ ∈ ω_inf(k)`, `#ParIndSub(Φ)` is
   `#W[1]`-hard. -/
theorem thm_intro_hardness_hw :
    (ETH → ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : ℕ}, 1 ≤ k → ∀ (Φ : GraphInvariant ℚ), Φ.IsKVertex k →
        0 < Φ.avoidedHW k →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph encRat
            (fun G => (G.distinctVertices.length + 1 : ℝ) ^
              (δ * (Φ.avoidedHW k : ℝ) / (k : ℝ)))) ∧
    (∀ (Φ : GraphInvariant ℚ), ComputableGraphInvariantRat Φ →
      IsOmegaInf (fun k => (Φ.avoidedHW k : ℚ)) (fun k => (k : ℚ)) →
      SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst) := by
  constructor
  · intro hETH
    obtain ⟨α_ind, hα_pos, N_eth, hN_eth, hETH_hard⟩ := hardness_eth_rat hETH
    set δ : ℝ := min (1 / (8 * (N_eth : ℝ))) (α_ind / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨δ, hδ_pos, fun {k} hk Φ hΦ hβ_pos => ?_⟩
    have hnt : ¬Φ.IsKTrivial k := not_isKTrivial_of_avoidedHW_pos hβ_pos
    set d : ℝ := (Φ.avoidedHW k : ℝ) / (k : ℝ)
    have hd_pos : 0 < d := div_pos (Nat.cast_pos.mpr hβ_pos) (Nat.cast_pos.mpr hk)
    by_cases hreg : δ * d ≤ 1 / 2
    · have hex := (exists_edge_pos_altEnum_of_not_isKTrivial hnt).2
      have heq : δ * (Φ.avoidedHW k : ℝ) / (k : ℝ) = δ * d := by dsimp only [d]; ring
      rw [heq]
      exact indSub_not_sublinear_rat hΦ hex hreg
    · push Not at hreg
      have hd_gt : 4 * (N_eth : ℝ) < d := by
        have h1 : (1 / 2 : ℝ) < (1 / (8 * (N_eth : ℝ))) * d :=
          lt_of_lt_of_le hreg (mul_le_mul_of_nonneg_right (min_le_left _ _) hd_pos.le)
        have hNpos : (0 : ℝ) < (N_eth : ℝ) := Nat.cast_pos.mpr hN_eth
        have h2 : (1 / (8 * (N_eth : ℝ))) * d = d / (8 * (N_eth : ℝ)) := by ring
        rw [h2, lt_div_iff₀ (by positivity)] at h1
        linarith
      set ℓ : ℕ := ⌊d / 2⌋₊
      have hℓ_ge_N : 2 * N_eth ≤ ℓ := by
        refine Nat.le_floor ?_
        push_cast
        linarith
      have hℓ_ge1 : 1 ≤ ℓ := by omega
      have hℓ_ge_d4 : d / 4 ≤ (ℓ : ℝ) := by
        have hfl := Nat.lt_floor_add_one (d / 2)
        have hN1 : (1 : ℝ) ≤ (N_eth : ℝ) := by exact_mod_cast hN_eth
        linarith
      obtain ⟨H, hHedge, hHne⟩ := alternating_enumerator_hw Φ hnt
      have hkl_le_H : k * ℓ ≤ (by classical exact #H.edgeFinset) := by
        have hfl : (ℓ : ℝ) ≤ d / 2 := Nat.floor_le (by positivity)
        have hmul : (k : ℝ) * (ℓ : ℝ) ≤ (Φ.avoidedHW k : ℝ) / 2 := by
          have h1 := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg k)
          have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h2 : (k : ℝ) * (d / 2) = (Φ.avoidedHW k : ℝ) / 2 := by
            dsimp only [d]; field_simp [hkne]
          linarith
        exact_mod_cast hmul.trans hHedge
      have hN_le : N_eth ≤ k * ℓ :=
        le_trans (by omega : N_eth ≤ ℓ) (Nat.le_mul_of_pos_left ℓ hk)
      have hnot := hETH_hard hk hℓ_ge1 hN_le Φ hΦ ⟨H, hkl_le_H, hHne⟩
      refine not_computableInTimeO_rpow_of_le ?_ hnot
      have h1 : δ * d ≤ (α_ind / 4) * d :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
      have h2 : (α_ind / 4) * d ≤ α_ind * (ℓ : ℝ) := by
        have := mul_le_mul_of_nonneg_left hℓ_ge_d4 hα_pos.le
        linarith
      have heq : δ * (Φ.avoidedHW k : ℝ) / (k : ℝ) = δ * d := by dsimp only [d]; ring
      linarith
  · intro Φ hcomp hom
    obtain ⟨n, hn_unb, hn_om⟩ := isOmegaInf_iff.mp hom
    have hex_tw (w : ℕ) : ∃ (k : ℕ) (H : SimpleGraph (Fin k)),
        w ≤ H.treewidth ∧ Φ.altEnum H ≠ 0 := by
      obtain ⟨i₁, hi₁⟩ := hn_unb 2
      obtain ⟨i₂, hi₂⟩ := hn_om (2 * ((w + 1 : ℕ) : ℚ))
      set i := max i₁ i₂
      set k := n i
      have hk2 : 2 ≤ k := hi₁ i (le_max_left _ _)
      have hboundQ := hi₂ i (le_max_right _ _)
      rw [abs_of_nonneg (Nat.cast_nonneg k)] at hboundQ
      rw [abs_of_nonneg (Nat.cast_nonneg (Φ.avoidedHW k))] at hboundQ
      have hbound : 2 * (w + 1) * k ≤ Φ.avoidedHW k := by
        have h1 : ((2 * (w + 1) * k : ℕ) : ℚ) ≤ (Φ.avoidedHW k : ℚ) := by
          push_cast at hboundQ ⊢
          linarith
        exact_mod_cast h1
      have hβ_pos : 0 < Φ.avoidedHW k := by nlinarith
      obtain ⟨H, hHedge, hHne⟩ :=
        alternating_enumerator_hw Φ (not_isKTrivial_of_avoidedHW_pos hβ_pos)
      classical
      have hHedge_nat : (w + 1) * k ≤ #H.edgeFinset := by
        have h1 : (((w + 1) * k : ℕ) : ℝ) ≤ (Φ.avoidedHW k : ℝ) / 2 := by
          have h2 : ((2 * (w + 1) * k : ℕ) : ℝ) ≤ (Φ.avoidedHW k : ℝ) := by exact_mod_cast hbound
          push_cast at h2 ⊢
          linarith
        exact_mod_cast h1.trans hHedge
      exact ⟨k, H, le_treewidth_of_mul_le_card_edgeFinset (by omega) H (by convert hHedge_nat),
        hHne⟩
    exact sharpW1Hard_of_exists_tw_altEnum hcomp hex_tw

/-- **Corollary 4.25 (`cor:hardness-hw`)**:
1. Assuming `ETH`, there exist `N₀ ≥ 1` and `δ > 0` such that for all `k ≥ N₀`, `0 < d ≤ k / 2`,
   and every `k`-vertex graph invariant `Φ : GraphInvariant ℚ` with `β_Φ ≥ d · k`, no deterministic
   TM computes `#IndSub(Φ → G)` in time `O((n + 1)^(δ · d))`.
2. For every computable `Φ : GraphInvariant ℚ` with `β_Φ ∈ ω_inf(k)`, `#ParIndSub(Φ)` is
   `#W[1]`-hard. -/
theorem cor_hardness_hw :
    (ETH → ∃ (N₀ : ℕ) (δ : ℝ), 1 ≤ N₀ ∧ 0 < δ ∧
      ∀ {k : ℕ} {d : ℝ}, N₀ ≤ k → 0 < d → d ≤ (k : ℝ) / 2 →
        ∀ (Φ : GraphInvariant ℚ), Φ.IsKVertex k → d * (k : ℝ) ≤ (Φ.avoidedHW k : ℝ) →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * d))) ∧
    (∀ (Φ : GraphInvariant ℚ), ComputableGraphInvariantRat Φ →
      IsOmegaInf (fun k => (Φ.avoidedHW k : ℚ)) (fun k => (k : ℚ)) →
      SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst) := by
  obtain ⟨hETH_hw, hW_hw⟩ := thm_intro_hardness_hw
  refine ⟨fun hETH => ?_, hW_hw⟩
  obtain ⟨δ, hδ_pos, hhard⟩ := hETH_hw hETH
  refine ⟨1, δ, le_rfl, hδ_pos, fun {k} {d} hk hd _ Φ hΦ hdk => ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hβ_pos : 0 < Φ.avoidedHW k := by
    have : (0 : ℝ) < (Φ.avoidedHW k : ℝ) := lt_of_lt_of_le (mul_pos hd hkpos) hdk
    exact_mod_cast this
  refine not_computableInTimeO_rpow_of_le ?_ (hhard hk Φ hΦ hβ_pos)
  have hd_le : d ≤ (Φ.avoidedHW k : ℝ) / (k : ℝ) := (le_div_iff₀ hkpos).mpr hdk
  have hmul := mul_le_mul_of_nonneg_left hd_le hδ_pos.le
  linarith [show δ * ((Φ.avoidedHW k : ℝ) / (k : ℝ)) = δ * (Φ.avoidedHW k : ℝ) / (k : ℝ) by ring]

/-- **Corollary 4.29 (`cor:hardness-monotone-small-image`)**:
1. Assuming `ETH`, there exist `N₀ ≥ 1` and `δ > 0` such that for all `k ≥ N₀` and every `k`-vertex
   graph invariant `Φ : GraphInvariant ℚ` that is monotone and not `k`-trivial, no deterministic TM
   computes `#IndSub(Φ → G)` in time `O((n + 1)^(δ · k / ι_Φ(k)))`.
2. For every computable `Φ : GraphInvariant ℚ` that is infinitely often monotone with sublinear
   image, `#ParIndSub(Φ)` is `#W[1]`-hard. -/
theorem cor_hardness_monotone_small_image :
    (ETH → ∃ (N₀ : ℕ) (δ : ℝ), 1 ≤ N₀ ∧ 0 < δ ∧
      ∀ {k : ℕ}, N₀ ≤ k → ∀ (Φ : GraphInvariant ℚ), Φ.IsKVertex k →
        Φ.IsMonotoneInvOn k → ¬Φ.IsKTrivial k →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph encRat
            (fun G => (G.distinctVertices.length + 1 : ℝ) ^
              (δ * (k : ℝ) / (Φ.imageSizeSubOne k : ℝ)))) ∧
    (∀ (Φ : GraphInvariant ℚ), ComputableGraphInvariantRat Φ →
      IsInfOftenMonotoneSublinearImage Φ →
      SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst) := by
  constructor
  · intro hETH
    obtain ⟨α_ind, hα_pos, N_eth, hN_eth, hETH_hard⟩ := hardness_eth_rat hETH
    set δ : ℝ := min (1 / (64 * (N_eth : ℝ))) (α_ind / 32)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨1, δ, le_rfl, hδ_pos, fun {k} hk Φ hΦ hmono hnt => ?_⟩
    have hiota_pos : 0 < Φ.imageSizeSubOne k :=
      GraphInvariant.imageSizeSubOne_pos_of_not_isKTrivial hnt
    have hiotaR : (0 : ℝ) < (Φ.imageSizeSubOne k : ℝ) := Nat.cast_pos.mpr hiota_pos
    set q : ℝ := (k : ℝ) / (Φ.imageSizeSubOne k : ℝ)
    have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hk) hiotaR
    by_cases hreg : δ * q ≤ 1 / 2
    · have hex := (exists_edge_pos_altEnum_of_not_isKTrivial hnt).2
      have heq : δ * (k : ℝ) / (Φ.imageSizeSubOne k : ℝ) = δ * q := by dsimp only [q]; ring
      rw [heq]
      exact indSub_not_sublinear_rat hΦ hex hreg
    · push Not at hreg
      have hq_gt : 32 * (N_eth : ℝ) < q := by
        have h1 : (1 / 2 : ℝ) < (1 / (64 * (N_eth : ℝ))) * q :=
          lt_of_lt_of_le hreg (mul_le_mul_of_nonneg_right (min_le_left _ _) hq_pos.le)
        have h2 : (1 / (64 * (N_eth : ℝ))) * q = q / (64 * (N_eth : ℝ)) := by ring
        rw [h2, lt_div_iff₀ (by positivity)] at h1
        linarith
      set ℓ : ℕ := ⌊q / 16⌋₊
      have hℓ_ge_N : 2 * N_eth ≤ ℓ := by
        refine Nat.le_floor ?_
        push_cast
        linarith
      have hℓ_ge1 : 1 ≤ ℓ := by omega
      have hℓ_ge_q32 : q / 32 ≤ (ℓ : ℝ) := by
        have hfl := Nat.lt_floor_add_one (q / 16)
        have hN1 : (1 : ℝ) ≤ (N_eth : ℝ) := by exact_mod_cast hN_eth
        linarith
      obtain ⟨H, hHne, hHedge⟩ := alternating_enumerator_monotone_small_image hk Φ hmono hnt
      have hkl_le_H : k * ℓ ≤ (by classical exact #H.edgeFinset) := by
        have hfl : (ℓ : ℝ) ≤ q / 16 := Nat.floor_le (by positivity)
        have hmul : (k : ℝ) * (ℓ : ℝ) ≤ (k : ℝ) ^ 2 / (16 * (Φ.imageSizeSubOne k : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg k)
          have h2 : (k : ℝ) * (q / 16) = (k : ℝ) ^ 2 / (16 * (Φ.imageSizeSubOne k : ℝ)) := by
            dsimp only [q]; field_simp [hiotaR.ne']
          linarith
        exact_mod_cast hmul.trans hHedge
      have hN_le : N_eth ≤ k * ℓ :=
        le_trans (by omega : N_eth ≤ ℓ) (Nat.le_mul_of_pos_left ℓ hk)
      have hnot := hETH_hard hk hℓ_ge1 hN_le Φ hΦ ⟨H, hkl_le_H, hHne⟩
      refine not_computableInTimeO_rpow_of_le ?_ hnot
      have h1 : δ * q ≤ (α_ind / 32) * q :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hq_pos.le
      have h2 : (α_ind / 32) * q ≤ α_ind * (ℓ : ℝ) := by
        have := mul_le_mul_of_nonneg_left hℓ_ge_q32 hα_pos.le
        linarith
      have heq : δ * (k : ℝ) / (Φ.imageSizeSubOne k : ℝ) = δ * q := by dsimp only [q]; ring
      linarith
  · intro Φ hcomp hsub
    have hex_tw (w : ℕ) : ∃ (k : ℕ) (H : SimpleGraph (Fin k)),
        w ≤ H.treewidth ∧ Φ.altEnum H ≠ 0 := by
      set ε : ℝ := 1 / (16 * ((w + 1 : ℕ) : ℝ))
      obtain ⟨k, hk, hmono, hnt, hiota_le⟩ :=
        isInfOftenMonotoneSublinearImage_iff.mp hsub ε (by positivity)
      have hiota_pos : 0 < Φ.imageSizeSubOne k :=
        GraphInvariant.imageSizeSubOne_pos_of_not_isKTrivial hnt
      have hiotaR : (0 : ℝ) < (Φ.imageSizeSubOne k : ℝ) := Nat.cast_pos.mpr hiota_pos
      obtain ⟨H, hHne, hHedge⟩ := alternating_enumerator_monotone_small_image hk Φ hmono hnt
      classical
      have hkw_le : (w + 1) * k ≤ #H.edgeFinset := by
        have h1 : ((w + 1 : ℕ) : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 / (16 * (Φ.imageSizeSubOne k : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hiota_le
            (by positivity : 0 ≤ 16 * ((w + 1 : ℕ) : ℝ) * (k : ℝ))
          have hsimp : 16 * ((w + 1 : ℕ) : ℝ) * (k : ℝ) * (ε * (k : ℝ)) = (k : ℝ) ^ 2 := by
            dsimp only [ε]
            have hwne : ((w + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero w)
            field_simp [hwne]
          linarith [show ((w + 1 : ℕ) : ℝ) * (k : ℝ) * (16 * (Φ.imageSizeSubOne k : ℝ)) =
            16 * ((w + 1 : ℕ) : ℝ) * (k : ℝ) * (Φ.imageSizeSubOne k : ℝ) by ring]
        exact_mod_cast h1.trans hHedge
      have htw : w ≤ H.treewidth :=
        le_treewidth_of_mul_le_card_edgeFinset (by omega) H (by convert hkw_le)
      exact ⟨k, H, htw, hHne⟩
    exact sharpW1Hard_of_exists_tw_altEnum hcomp hex_tw

end HammingWeightsAndSmallImage

/-! ### Section 6: The All-Even Property & Filtering (Corollaries 5.4 & 5.10, Theorem 1.6) -/

section AllEvenHardness

/-- **Corollary 5.4 (`cor:hardness-alleven`)**:
1. Assuming `ETH`, there exist `N₀ ≥ 1` and `δ > 0` such that for every `k ≥ N₀`, no deterministic
   TM computes `#IndSub(Φ_even^{(k)} → G)` in time `O((n + 1)^(δ · k))`.
2. `#ParIndSub(Φ_even)` is `#W[1]`-hard. -/
theorem cor_hardness_alleven :
    (ETH → ∃ (N₀ : ℕ) (δ : ℝ), 1 ≤ N₀ ∧ 0 < δ ∧
      ∀ {k : ℕ}, N₀ ≤ k →
        ¬ ComputableInTimeO
            (fun G : Cslib.Complexity.Graph =>
              ((GraphInvariant.allEvenProp ℚ).slice k).indSubCount G.induced)
            encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
    SharpW1Hard (parIndSub (GraphInvariant.allEvenProp ℚ))
      (encPair encNat encGraph) encRat Prod.fst := by
  constructor
  · intro hETH
    obtain ⟨α_ind, hα_pos, N_eth, _, hETH_hard⟩ := hardness_eth_rat hETH
    set N₀ : ℕ := max 8 N_eth
    set δ : ℝ := α_ind / 16
    refine ⟨N₀, δ, le_trans (by decide : 1 ≤ 8) (le_max_left _ _), by positivity, fun {k} hk => ?_⟩
    have hk8 : 8 ≤ k := le_trans (le_max_left _ _) hk
    obtain ⟨B, hB_bip, hB_edges, _⟩ := exists_balanced_bipartite k
    have hB_ne : ((GraphInvariant.allEvenProp ℚ).slice k).altEnum B ≠ 0 := by
      rw [GraphInvariant.altEnum_slice_eq _ B (Fintype.card_fin k)]
      exact (alternating_enumerator_alleven_ne_zero_iff B).mpr hB_bip
    set ℓ : ℕ := k / 8
    have hℓ_ge1 : 1 ≤ ℓ := by dsimp only [ℓ]; omega
    have hkl_le_B : k * ℓ ≤ (by classical exact #B.edgeFinset) := by
      have h1 : k * ℓ ≤ (k / 2) * (k - k / 2) := by
        have h2l : 2 * ℓ ≤ k / 2 := by dsimp only [ℓ]; omega
        have h2b : k ≤ 2 * (k - k / 2) := by omega
        nlinarith
      exact h1.trans hB_edges
    have hN_le : N_eth ≤ k * ℓ :=
      le_trans (le_trans (le_max_right 8 N_eth) hk) (Nat.le_mul_of_pos_right k hℓ_ge1)
    have hnot := hETH_hard (by omega : 1 ≤ k) hℓ_ge1 hN_le
      ((GraphInvariant.allEvenProp ℚ).slice k) ((GraphInvariant.allEvenProp ℚ).slice_isKVertex k)
      ⟨B, hkl_le_B, hB_ne⟩
    refine not_computableInTimeO_rpow_of_le ?_ hnot
    have hk16 : (k : ℝ) ≤ 16 * (ℓ : ℝ) := by
      have : k ≤ 16 * ℓ := by dsimp only [ℓ]; omega
      exact_mod_cast this
    dsimp only [δ]
    nlinarith
  · let kSeq : ℕ → ℕ := fun t => 2 * t + 2
    let HSeq : ∀ t, SimpleGraph (Fin (kSeq t)) :=
      fun t => (exists_balanced_bipartite (kSeq t)).choose
    exact hardness_w_rat computableGraphInvariantRat_allEvenProp HSeq
      (fun w => ⟨w, by
        have htw := (exists_balanced_bipartite (kSeq w)).choose_spec.2.2
        have : w ≤ kSeq w / 2 := by dsimp only [kSeq]; omega
        exact this.trans htw⟩)
      (fun t => (alternating_enumerator_alleven_ne_zero_iff (HSeq t)).mpr
        (exists_balanced_bipartite (kSeq t)).choose_spec.1)

/-- **Theorem 1.6 (`thm:intro-hardness-alleven-small`)**: All-`k` (`k ≥ 1`) fine-grained (`ETH`)
and parameterized (`#W[1]`) hardness for the all-even property `Φ_even`. -/
theorem thm_intro_hardness_alleven :
    (ETH → ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : ℕ}, 1 ≤ k →
        ¬ ComputableInTimeO
            (fun G : Cslib.Complexity.Graph =>
              ((GraphInvariant.allEvenProp ℚ).slice k).indSubCount G.induced)
            encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
    SharpW1Hard (parIndSub (GraphInvariant.allEvenProp ℚ))
      (encPair encNat encGraph) encRat Prod.fst := by
  obtain ⟨hETH_ev, hW_ev⟩ := cor_hardness_alleven
  refine ⟨fun hETH => ?_, hW_ev⟩
  obtain ⟨N₀, δ₀, hN₀, hδ₀, hhard⟩ := hETH_ev hETH
  set δ : ℝ := min δ₀ (1 / (2 * (N₀ : ℝ)))
  refine ⟨δ, lt_min hδ₀ (by positivity), fun {k} hk => ?_⟩
  by_cases hkN : N₀ ≤ k
  · exact not_computableInTimeO_rpow_of_le
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg k)) (hhard hkN)
  · have hδk_le : δ * (k : ℝ) ≤ 1 / 2 := by
      have hkR : (k : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (show k ≤ N₀ by omega)
      have h1 : δ * (k : ℝ) ≤ (1 / (2 * (N₀ : ℝ))) * (N₀ : ℝ) :=
        mul_le_mul (min_le_right _ _) hkR (Nat.cast_nonneg k) (by positivity)
      have hNne : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : (1 / (2 * (N₀ : ℝ))) * (N₀ : ℝ) = 1 / 2 := by field_simp [hNne]
      linarith
    by_cases hk1 : k = 1
    · subst hk1
      have hne1 : ((GraphInvariant.allEvenProp ℚ).slice 1).toFun 1 ⊥ ≠ 0 := by
        classical
        rw [GraphInvariant.slice_toFun_self, ← GraphInvariant.eval_fin,
          GraphInvariant.allEvenProp_eval]
        have hall : ∀ v : Fin 1, Even ((⊥ : SimpleGraph (Fin 1)).degree v) := fun v => by
          simp
        rw [ite_eq_left hall]
        exact one_ne_zero
      exact indSub_not_sublinear_k1_rat ((GraphInvariant.allEvenProp ℚ).slice_isKVertex 1)
        hne1 hδk_le
    · obtain ⟨B, hB_bip, hB_edges, _⟩ := exists_balanced_bipartite k
      have hB_ne : ((GraphInvariant.allEvenProp ℚ).slice k).altEnum B ≠ 0 := by
        rw [GraphInvariant.altEnum_slice_eq _ B (Fintype.card_fin k)]
        exact (alternating_enumerator_alleven_ne_zero_iff B).mpr hB_bip
      have hB_pos : 1 ≤ (by classical exact #B.edgeFinset) := by
        have : 1 ≤ (k / 2) * (k - k / 2) := Nat.mul_pos (by omega) (by omega)
        exact this.trans hB_edges
      exact indSub_not_sublinear_rat ((GraphInvariant.allEvenProp ℚ).slice_isKVertex k)
        ⟨B, hB_pos, hB_ne⟩ hδk_le

/-- Logarithmic conversion for `cor:hardness-alleven-small`: for `0 < ε < 1`, there exists
`c ∈ (0, 1/2]` such that for every `k ≥ 2` and `d : ℕ` with `(d : ℝ) ≤ c * (k.choose 2) - k / 4`,
we have `k * k / 4 + d ≤ k.choose 2` and
`(√2 - ε)^(k.choose 2) ≤ 2^(k.choose 2 - (k * k / 4 + d))`. -/
private theorem sqrt_two_sub_eps_pow_le_two_pow_sub {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ {k d : ℕ}, 2 ≤ k → (d : ℝ) ≤ c * (k.choose 2 : ℝ) - (k : ℝ) / 4 →
        k * k / 4 + d ≤ k.choose 2 ∧
        (Real.sqrt 2 - ε) ^ (k.choose 2) ≤ ((2 ^ (k.choose 2 - (k * k / 4 + d)) : ℕ) : ℝ) := by
  have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    have : (1 : ℝ) < 2 := by norm_num
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) this
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := by linarith
  have hdiff_pos : (0 : ℝ) < Real.sqrt 2 - ε := by linarith
  set b : ℝ := max (Real.sqrt 2 - ε) 1
  have hb_ge1 : (1 : ℝ) ≤ b := le_max_right _ _
  have hb_lt : b < Real.sqrt 2 := max_lt (by linarith) hsq2_gt1
  have hb_pos : (0 : ℝ) < b := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogsq2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
    rw [Real.log_sqrt (by norm_num)]
  have hratio_gt1 : (1 : ℝ) < Real.sqrt 2 / b := by rw [one_lt_div hb_pos]; exact hb_lt
  have hratio_le : Real.sqrt 2 / b ≤ Real.sqrt 2 := div_le_self hsq2_pos.le hb_ge1
  set c : ℝ := Real.log (Real.sqrt 2 / b) / Real.log 2
  have hc0 : 0 < c := div_pos (Real.log_pos hratio_gt1) hlog2_pos
  have hc_le : c ≤ 1 / 2 := by
    rw [div_le_iff₀ hlog2_pos]
    have h1 : Real.log (Real.sqrt 2 / b) ≤ Real.log (Real.sqrt 2) :=
      Real.log_le_log (by positivity) hratio_le
    linarith
  refine ⟨c, hc0, hc_le, fun {k d} hk hd_le => ?_⟩
  have h2ch : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hkk4 : ((k * k / 4 : ℕ) : ℝ) ≤ (k.choose 2 : ℝ) / 2 + (k : ℝ) / 4 := by
    have hnat : 4 * (k * k / 4) ≤ 2 * k.choose 2 + k := by
      have h1 : 4 * (k * k / 4) ≤ k * k := Nat.mul_div_le (k * k) 4
      have h2 : k * (k - 1) + k = k * k := by
        cases k with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    have hR : ((4 * (k * k / 4) : ℕ) : ℝ) ≤ ((2 * k.choose 2 + k : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    linarith
  have hsum_le_R : ((k * k / 4 + d : ℕ) : ℝ) ≤ (k.choose 2 : ℝ) := by
    have h1 : (k * k / 4 : ℕ) + (d : ℝ) ≤ (1 / 2 + c) * (k.choose 2 : ℝ) := by linarith
    have h2 : (1 / 2 + c) * (k.choose 2 : ℝ) ≤ (k.choose 2 : ℝ) := by nlinarith
    push_cast; linarith
  have hsum_le : k * k / 4 + d ≤ k.choose 2 := by exact_mod_cast hsum_le_R
  refine ⟨hsum_le, ?_⟩
  have hb_eq : b = (2 : ℝ) ^ (1 / 2 - c) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp : Real.log 2 * (1 / 2 - c) = Real.log b := by
      dsimp only [c]
      have hne : Real.log 2 ≠ 0 := hlog2_pos.ne'
      rw [Real.log_div hsq2_pos.ne' hb_pos.ne', hlogsq2]
      field_simp [hne]
      ring
    rw [hexp, Real.exp_log hb_pos]
  calc (Real.sqrt 2 - ε) ^ (k.choose 2)
      ≤ b ^ (k.choose 2) := pow_le_pow_left₀ hdiff_pos.le (le_max_left _ _) _
    _ = ((2 : ℝ) ^ (1 / 2 - c)) ^ (k.choose 2) := by rw [hb_eq]
    _ = (2 : ℝ) ^ ((1 / 2 - c) * (k.choose 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (2 : ℝ) ^ (((k.choose 2 - (k * k / 4 + d) : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [Nat.cast_sub hsum_le, Nat.cast_add]
        linarith
    _ = ((2 ^ (k.choose 2 - (k * k / 4 + d)) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]

/-- **Corollary 5.10 (`cor:hardness-alleven-small`)**: For every `0 < ε < 1`:
1. Assuming `ETH`, there exist `N₀ ≥ 1` and `δ > 0` such that for every `k ≥ N₀` and every
   `k`-vertex graph invariant `Φ : GraphInvariant ℚ` with
   `1 ≤ |supp_k(Φ · Φ_even)| ≤ (√2 - ε)^(k.choose 2)`, no deterministic TM computes
   `#IndSub(Φ → G)` in time `O((n + 1)^(δ · k))`.
2. For every computable `Φ : GraphInvariant ℚ` such that
   `1 ≤ |supp_k(Φ · Φ_even)| ≤ (√2 - ε)^(k.choose 2)` holds for infinitely many `k`,
   `#ParIndSub(Φ)` is `#W[1]`-hard. -/
theorem cor_hardness_alleven_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (ETH → ∃ (N₀ : ℕ) (δ : ℝ), 1 ≤ N₀ ∧ 0 < δ ∧
      ∀ {k : ℕ}, N₀ ≤ k → ∀ (Φ : GraphInvariant ℚ), Φ.IsKVertex k →
        1 ≤ ((Φ.mul (GraphInvariant.allEvenProp ℚ)).supp k).card →
        (((Φ.mul (GraphInvariant.allEvenProp ℚ)).supp k).card : ℝ) ≤
          (Real.sqrt 2 - ε) ^ (k.choose 2) →
        ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
            encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (δ * k))) ∧
    (∀ (Φ : GraphInvariant ℚ), ComputableGraphInvariantRat Φ →
      (∀ K : ℕ, ∃ k ≥ K,
        1 ≤ ((Φ.mul (GraphInvariant.allEvenProp ℚ)).supp k).card ∧
        (((Φ.mul (GraphInvariant.allEvenProp ℚ)).supp k).card : ℝ) ≤
          (Real.sqrt 2 - ε) ^ (k.choose 2)) →
      SharpW1Hard (parIndSub Φ) (encPair encNat encGraph) encRat Prod.fst) := by
  obtain ⟨c, hc0, _, hpow_le⟩ := sqrt_two_sub_eps_pow_le_two_pow_sub hε0 hε1
  constructor
  · intro hETH
    obtain ⟨α_ind, hα_pos, N_eth, _, hETH_hard⟩ := hardness_eth_rat hETH
    set N₀ : ℕ := max (max 2 N_eth) (⌈16 / c⌉₊ + 1)
    set δ : ℝ := α_ind * (c / 16)
    refine ⟨N₀, δ, le_trans (by omega) (le_trans (le_max_left 2 N_eth) (le_max_left _ _)),
      by positivity, fun {k} hk Φ hΦ hpos hle => ?_⟩
    have hk2 : 2 ≤ k := le_trans (le_max_left 2 N_eth) (le_trans (le_max_left _ _) hk)
    have hk_c : (16 : ℝ) / c ≤ (k : ℝ) := by
      have h1 : ⌈16 / c⌉₊ ≤ k := le_trans (by omega) (le_trans (le_max_right _ _) hk)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hck8 : (2 : ℝ) ≤ (c / 8) * (k : ℝ) := by
      have : (16 : ℝ) ≤ c * (k : ℝ) := by rwa [div_le_iff₀ hc0, mul_comm] at hk_c
      linarith
    set ℓ : ℕ := ⌊(c / 8) * (k : ℝ)⌋₊
    have hℓ_ge1 : 1 ≤ ℓ := by
      have : 2 ≤ ℓ := Nat.le_floor hck8
      omega
    have hℓ_ge_ck16 : (c / 16) * (k : ℝ) ≤ (ℓ : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((c / 8) * (k : ℝ))
      linarith
    have hkl_le_rhs : ((k * ℓ : ℕ) : ℝ) ≤ c * (k.choose 2 : ℝ) - (k : ℝ) / 4 := by
      have hfl : (ℓ : ℝ) ≤ (c / 8) * (k : ℝ) := Nat.floor_le (by positivity)
      have hch := sq_div_four_le_choose_two hk2
      have hk_ck : (k : ℝ) / 4 ≤ (c / 8) * (k : ℝ) ^ 2 := by
        have h1 : (16 : ℝ) ≤ c * (k : ℝ) := by rwa [div_le_iff₀ hc0, mul_comm] at hk_c
        nlinarith [show (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) by ring]
      have hmul : (k : ℝ) * (ℓ : ℝ) ≤ (c / 8) * (k : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg k)
        linarith [show (k : ℝ) * ((c / 8) * (k : ℝ)) = (c / 8) * (k : ℝ) ^ 2 by ring]
      have hcm : (c / 4) * (k : ℝ) ^ 2 ≤ c * (k.choose 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hch hc0.le
        linarith
      push_cast
      linarith
    obtain ⟨hsum_le, h2le⟩ := hpow_le hk2 hkl_le_rhs
    have hsupp_nat : ((Φ.mul (GraphInvariant.allEvenProp ℚ)).supp k).card ≤
        2 ^ (k.choose 2 - (k * k / 4 + k * ℓ)) := by
      exact_mod_cast hle.trans h2le
    obtain ⟨H, hHcard, hHne⟩ := alternating_enumerator_alleven_small hsum_le Φ hpos hsupp_nat
    have hN_le : N_eth ≤ k * ℓ :=
      le_trans (le_trans (le_max_right 2 N_eth) (le_trans (le_max_left _ _) hk))
        (Nat.le_mul_of_pos_right k hℓ_ge1)
    have hnot := hETH_hard (by omega : 1 ≤ k) hℓ_ge1 hN_le Φ hΦ ⟨H, hHcard, hHne⟩
    refine not_computableInTimeO_rpow_of_le ?_ hnot
    have := mul_le_mul_of_nonneg_left hℓ_ge_ck16 hα_pos.le
    dsimp only [δ]
    linarith
  · intro Φ hcomp hinf
    have hex_tw (w : ℕ) : ∃ (k : ℕ) (H : SimpleGraph (Fin k)),
        w ≤ H.treewidth ∧ Φ.altEnum H ≠ 0 := by
      set K : ℕ := max 2 (⌈4 * ((w + 2 : ℕ) : ℝ) / c⌉₊ + 1)
      obtain ⟨k, hk, hpos, hle⟩ := hinf K
      have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
      have hk_w : 4 * ((w + 2 : ℕ) : ℝ) / c ≤ (k : ℝ) := by
        have h1 : ⌈4 * ((w + 2 : ℕ) : ℝ) / c⌉₊ ≤ k :=
          le_trans (by omega) (le_trans (le_max_right _ _) hk)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hkw_le_rhs : ((k * (w + 1) : ℕ) : ℝ) ≤ c * (k.choose 2 : ℝ) - (k : ℝ) / 4 := by
        have h1 : 4 * ((w + 2 : ℕ) : ℝ) ≤ c * (k : ℝ) := by
          rw [div_le_iff₀ hc0] at hk_w
          linarith
        have hch := sq_div_four_le_choose_two hk2
        have hcm : (c / 4) * (k : ℝ) ^ 2 ≤ c * (k.choose 2 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hch hc0.le
          linarith
        have hmul : ((w + 2 : ℕ) : ℝ) * (k : ℝ) ≤ (c / 4) * (k : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k)
          nlinarith [show (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) by ring]
        push_cast at hmul ⊢
        linarith
      obtain ⟨hsum_le, h2le⟩ := hpow_le hk2 hkw_le_rhs
      have hsupp_nat : ((Φ.mul (GraphInvariant.allEvenProp ℚ)).supp k).card ≤
          2 ^ (k.choose 2 - (k * k / 4 + k * (w + 1))) := by
        exact_mod_cast hle.trans h2le
      obtain ⟨H, hHcard, hHne⟩ := alternating_enumerator_alleven_small hsum_le Φ hpos hsupp_nat
      have htw : w ≤ H.treewidth :=
        le_treewidth_of_mul_le_card_edgeFinset (by omega) H
          (by rw [Nat.mul_comm]; exact hHcard)
      exact ⟨k, H, htw, hHne⟩
    exact sharpW1Hard_of_exists_tw_altEnum hcomp hex_tw

end AllEvenHardness

/-! ### Section 7: Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-degenerate monotone & fully symmetric graph property `Φ_le1(G) = [|E(G)| ≤ 1]`. -/
private noncomputable def atMostOneEdgeProp : GraphInvariant ℚ where
  toFun _ G := by classical exact if #G.edgeFinset ≤ 1 then 1 else 0
  map_iso := by
    intro k G H ⟨e⟩
    classical
    have hcard : #G.edgeFinset = #H.edgeFinset := by
      refine Finset.card_bij (fun ed _ => Sym2.map e ed) ?_ ?_ ?_
      · intro ed hed
        induction ed using Sym2.ind with
        | _ u v =>
          simpa [SimpleGraph.mem_edgeFinset] using
            e.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp hed)
      · intro ed₁ _ ed₂ _ hEq
        exact Sym2.map.injective e.injective hEq
      · intro ed hed
        induction ed using Sym2.ind with
        | _ u v =>
          refine ⟨s(e.symm u, e.symm v), SimpleGraph.mem_edgeFinset.mpr
            (e.symm.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp hed)), by simp⟩
    rw [hcard]

private theorem atMostOneEdgeProp_toFun {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    atMostOneEdgeProp.toFun k G = if #G.edgeFinset ≤ 1 then 1 else 0 := by
  unfold atMostOneEdgeProp
  dsimp only
  exact if_congr (by convert Iff.rfl) rfl rfl

private theorem atMostOneEdgeProp_bot (k : ℕ) : atMostOneEdgeProp.toFun k ⊥ = 1 := by
  unfold atMostOneEdgeProp
  dsimp only
  split_ifs with h
  · rfl
  · exfalso
    apply h
    convert (by simp : #(⊥ : SimpleGraph (Fin k)).edgeFinset ≤ 1)

/-- Unconditional non-degenerate joint-hypothesis witness for Theorems 1.3, 1.4, 1.5, and
Corollary 4.29: on `k = 3`, the slice `Φ = atMostOneEdgeProp.slice 3` is a `3`-vertex graph
property that is simultaneously monotone (`IsMonotonePropOn 3`, `IsMonotoneInvOn 3`), fully
symmetric (`IsFullySymmetricOn 3`), non-`3`-trivial, avoids strictly positive Hamming weights
(`Φ.avoidedHW 3 = 2 > 0`), and has small image (`Φ.imageSizeSubOne 3 = 1`). -/
theorem nonvacuity_monotone_symmetric_hw :
    ∃ Φ : GraphInvariant ℚ,
      Φ.IsKVertex 3 ∧
      Φ.IsGraphProperty ∧
      Φ.IsMonotonePropOn 3 ∧
      Φ.IsMonotoneInvOn 3 ∧
      Φ.IsFullySymmetricOn 3 ∧
      ¬Φ.IsKTrivial 3 ∧
      Φ.avoidedHW 3 = 2 ∧
      Φ.imageSizeSubOne 3 = 1 := by
  classical
  let Φ := atMostOneEdgeProp.slice 3
  have hK : Φ.IsKVertex 3 := atMostOneEdgeProp.slice_isKVertex 3
  have hprop_base : atMostOneEdgeProp.IsGraphProperty := by
    rw [GraphInvariant.isGraphProperty_iff]
    intro k G
    rw [atMostOneEdgeProp_toFun]
    split_ifs <;> simp
  have hprop : Φ.IsGraphProperty := hprop_base.slice 3
  have hmono_inv : Φ.IsMonotoneInvOn 3 := by
    rw [GraphInvariant.isMonotoneInvOn_iff]
    intro G₁ G₂ hle
    rw [GraphInvariant.slice_toFun_self, GraphInvariant.slice_toFun_self,
      atMostOneEdgeProp_toFun, atMostOneEdgeProp_toFun]
    have hcard : #G₂.edgeFinset ≤ #G₁.edgeFinset :=
      Finset.card_le_card fun e he =>
        SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp he))
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  have hmono_prop : Φ.IsMonotonePropOn 3 := by
    rw [GraphInvariant.isMonotonePropOn_iff]
    intro G₁ G₂ hle h1
    have hge := (GraphInvariant.isMonotoneInvOn_iff.mp hmono_inv) G₁ G₂ hle
    rcases (GraphInvariant.isGraphProperty_iff.mp hprop) 3 G₂ with h0 | h2
    · rw [h1, h0] at hge; norm_num at hge
    · exact h2
  have hsym : Φ.IsFullySymmetricOn 3 := by
    rw [GraphInvariant.isFullySymmetricOn_iff]
    intro G₁ G₂ _ _ hcard
    rw [GraphInvariant.slice_toFun_self, GraphInvariant.slice_toFun_self,
      atMostOneEdgeProp_toFun, atMostOneEdgeProp_toFun, hcard]
  have hbot : Φ.toFun 3 ⊥ = 1 := by
    rw [GraphInvariant.slice_toFun_self, atMostOneEdgeProp_bot]
  have htop : Φ.toFun 3 ⊤ = 0 := by
    rw [GraphInvariant.slice_toFun_self, atMostOneEdgeProp_toFun]
    have h3 : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 3)
    rw [ite_eq_right]
    omega
  have hnt : ¬Φ.IsKTrivial 3 := by
    rw [GraphInvariant.not_isKTrivial_iff]
    exact ⟨⊥, ⊤, by rw [hbot, htop]; exact one_ne_zero⟩
  have hhw : Φ.hwSet 3 = {0, 1} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton, GraphInvariant.mem_hwSet_iff]
    constructor
    · rintro ⟨G, hGne, rfl⟩
      rw [GraphInvariant.slice_toFun_self, atMostOneEdgeProp_toFun] at hGne
      split_ifs at hGne with hle
      · omega
      · exact (hGne rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨⊥, by rw [hbot]; exact one_ne_zero, by simp⟩
      · obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
          (s := (Finset.univ : Finset (EdgeIdx 3))) (n := 1)
          (by rw [Finset.card_univ, card_edgeIdx]; decide)
        refine ⟨graphOfEdgeSet S, ?_, ?_⟩
        · rw [GraphInvariant.slice_toFun_self, atMostOneEdgeProp_toFun]
          have hc : #(graphOfEdgeSet S).edgeFinset = 1 :=
            (card_edgeFinset_graphOfEdgeSet S).trans hScard
          rw [ite_eq_left (by omega)]
          exact one_ne_zero
        · convert (card_edgeFinset_graphOfEdgeSet S).trans hScard
  have hβ : Φ.avoidedHW 3 = 2 := by
    rw [GraphInvariant.avoidedHW_eq, hhw]
    decide
  have hiota : Φ.imageSizeSubOne 3 = 1 := by
    have himg : Φ.imageFinset 3 = {0, 1} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, GraphInvariant.mem_imageFinset_iff]
      constructor
      · rintro ⟨G, rfl⟩
        exact (GraphInvariant.isGraphProperty_iff.mp hprop) 3 G
      · rintro (rfl | rfl)
        · exact ⟨⊤, htop⟩
        · exact ⟨⊥, hbot⟩
    rw [GraphInvariant.imageSizeSubOne_eq, himg]
    decide
  exact ⟨Φ, hK, hprop, hmono_prop, hmono_inv, hsym, hnt, hβ, hiota⟩

/-- Concrete non-degenerate triangle-free hereditary graph property `Φ_{K_3-free}`. -/
private noncomputable def triangleFreeProp : GraphInvariant ℚ where
  toFun _ G := by classical exact if HasInducedCopy (⊤ : SimpleGraph (Fin 3)) G then 0 else 1
  map_iso := by
    intro k G H ⟨e⟩
    classical
    have hiff : HasInducedCopy (⊤ : SimpleGraph (Fin 3)) G ↔
        HasInducedCopy (⊤ : SimpleGraph (Fin 3)) H := by
      rw [hasInducedCopy_iff, hasInducedCopy_iff]
      constructor <;> rintro ⟨f⟩
      · exact ⟨e.toEmbedding.comp f⟩
      · exact ⟨e.symm.toEmbedding.comp f⟩
    simp [hiff]

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 1.2
(`thm_intro_hardness_small` and `thm_intro_hardness_hereditary`): there exists a graph invariant
`Φ : GraphInvariant ℚ` (triangle-freeness) that is hereditary (`IsHereditary`), not meager
(`¬ IsMeager`), and whose `k = 4` slice satisfies `1 ≤ |supp_4| ≤ (2 - 1/50)^6`
(`|supp_4| ≤ 56 ≤ 60.25...`). -/
theorem nonvacuity_hereditary_and_sparse :
    ∃ Φ : GraphInvariant ℚ,
      Φ.IsHereditary ∧
      ¬Φ.IsMeager ∧
      1 ≤ (Φ.supp 4).card ∧
      ((Φ.supp 4).card : ℝ) ≤ (2 - (1 / 50 : ℝ)) ^ ((4 : ℕ).choose 2) := by
  classical
  have hprop : triangleFreeProp.IsGraphProperty := by
    rw [GraphInvariant.isGraphProperty_iff]
    intro k G
    simp only [triangleFreeProp]
    split_ifs <;> simp
  have hher : triangleFreeProp.IsHereditary := by
    rw [GraphInvariant.isHereditary_iff]
    refine ⟨hprop, fun {k m} G H hsub hG => ?_⟩
    simp only [triangleFreeProp] at hG ⊢
    split_ifs at hG with htriG
    · exact (zero_ne_one hG).elim
    · rw [ite_eq_right]
      intro htriH
      obtain ⟨f₁⟩ := hasInducedCopy_iff.mp htriH
      obtain ⟨f₂⟩ := hasInducedCopy_iff.mp hsub
      exact htriG (hasInducedCopy_iff.mpr ⟨f₂.comp f₁⟩)
  have hbot_one (k : ℕ) : triangleFreeProp.toFun k ⊥ = 1 := by
    simp only [triangleFreeProp]
    rw [ite_eq_right]
    intro htri
    obtain ⟨f⟩ := hasInducedCopy_iff.mp htri
    have hadj : (⊥ : SimpleGraph (Fin k)).Adj (f 0) (f 1) :=
      f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    exact hadj
  have htop_zero {k : ℕ} (hk : 3 ≤ k) : triangleFreeProp.toFun k ⊤ = 0 := by
    simp only [triangleFreeProp]
    rw [ite_eq_left]
    refine hasInducedCopy_iff.mpr ⟨⟨Fin.castLEEmb hk, fun {a b} => ?_⟩⟩
    simp [Fin.castLE_injective hk |>.ne_iff]
  have hnm : ¬triangleFreeProp.IsMeager := by
    rw [GraphInvariant.isMeager_iff]
    push Not
    intro K
    refine ⟨max K 3, le_max_left _ _, ?_⟩
    rw [GraphInvariant.not_isKTrivial_iff]
    exact ⟨⊥, ⊤, by rw [hbot_one, htop_zero (le_max_right K 3)]; exact one_ne_zero⟩
  have hpos4 : 1 ≤ (triangleFreeProp.supp 4).card :=
    Finset.card_pos.mpr ⟨⊥, GraphInvariant.mem_supp_iff.mpr (by rw [hbot_one]; exact one_ne_zero)⟩
  have hle56 : (triangleFreeProp.supp 4).card ≤ 56 := by
    -- Eight distinct graphs on `Fin 4` containing the triangle `{0, 1, 2}` lie outside `supp 4`.
    let g (b : Fin 3 → Bool) : SimpleGraph (Fin 4) :=
      SimpleGraph.fromRel fun u v =>
        (u.1 < 3 ∧ v.1 < 3) ∨
        (u = 0 ∧ v = 3 ∧ b 0 = true) ∨
        (u = 1 ∧ v = 3 ∧ b 1 = true) ∨
        (u = 2 ∧ v = 3 ∧ b 2 = true)
    have hg_tri (b : Fin 3 → Bool) : HasInducedCopy (⊤ : SimpleGraph (Fin 3)) (g b) := by
      refine hasInducedCopy_iff.mpr ⟨⟨Fin.castLEEmb (by decide : 3 ≤ 4), fun {u v} => ?_⟩⟩
      simp only [SimpleGraph.top_adj, g, SimpleGraph.fromRel_adj, Fin.castLEEmb_apply,
        Fin.val_castLE, (Fin.castLE_injective _).ne_iff]
      exact ⟨fun h => h.1, fun hne => ⟨hne, Or.inl (Or.inl ⟨u.2, v.2⟩)⟩⟩
    have hg_not_mem (b : Fin 3 → Bool) : g b ∉ triangleFreeProp.supp 4 := by
      rw [GraphInvariant.mem_supp_iff]
      simp [triangleFreeProp, hg_tri b]
    have hg_inj : Function.Injective g := by
      intro b₁ b₂ hEq
      have h0 : b₁ 0 = true ↔ b₂ 0 = true := by
        have h := congrArg (fun G : SimpleGraph (Fin 4) => G.Adj 0 3) hEq
        simpa [g, SimpleGraph.fromRel_adj] using h
      have h1 : b₁ 1 = true ↔ b₂ 1 = true := by
        have h := congrArg (fun G : SimpleGraph (Fin 4) => G.Adj 1 3) hEq
        simpa [g, SimpleGraph.fromRel_adj] using h
      have h2 : b₁ 2 = true ↔ b₂ 2 = true := by
        have h := congrArg (fun G : SimpleGraph (Fin 4) => G.Adj 2 3) hEq
        simpa [g, SimpleGraph.fromRel_adj] using h
      funext i
      fin_cases i
      · exact Bool.eq_iff_iff.mpr h0
      · exact Bool.eq_iff_iff.mpr h1
      · exact Bool.eq_iff_iff.mpr h2
    have hdisj : Disjoint (triangleFreeProp.supp 4) (Finset.univ.image g) := by
      rw [Finset.disjoint_right]
      intro G hG
      rcases Finset.mem_image.mp hG with ⟨b, _, rfl⟩
      exact hg_not_mem b
    have hcard_img : (Finset.univ.image g).card = 8 := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      rfl
    have hcard_univ : (Finset.univ : Finset (SimpleGraph (Fin 4))).card = 64 := by
      rw [Finset.card_univ]
      have heq : Fintype.card (SimpleGraph (Fin 4)) = Fintype.card (EdgeIdx 4 → Bool) :=
        Fintype.card_congr
          { toFun := fun G => bitsOfGraph G
            invFun := graphOfBits
            left_inv := fun G => graphOfBits_bitsOfGraph G
            right_inv := fun a => by convert bitsOfGraph_graphOfBits a }
      rw [heq, Fintype.card_fun, Fintype.card_bool, card_edgeIdx]
      decide
    have hle_univ : (triangleFreeProp.supp 4 ∪ Finset.univ.image g).card ≤ 64 := by
      rw [← hcard_univ]
      exact Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hcard_img] at hle_univ
    omega
  refine ⟨triangleFreeProp, hher, hnm, hpos4, ?_⟩
  have h56R : ((triangleFreeProp.supp 4).card : ℝ) ≤ 56 := by exact_mod_cast hle56
  have hch6 : (4 : ℕ).choose 2 = 6 := by decide
  rw [hch6]
  have hpow : (56 : ℝ) ≤ (2 - (1 / 50 : ℝ)) ^ 6 := by norm_num
  exact h56R.trans hpow

/-- Unconditional non-degenerate joint-hypothesis witness for Corollary 5.10
(`cor_hardness_alleven_small`): on `k = 4`, `Φ = atMostOneEdgeProp.slice 4` satisfies
`1 ≤ |supp_4(Φ · Φ_even)| = 1 ≤ (√2 - 1/10)^6`. -/
theorem nonvacuity_alleven_small :
    ∃ Φ : GraphInvariant ℚ,
      Φ.IsKVertex 4 ∧
      1 ≤ ((Φ.mul (GraphInvariant.allEvenProp ℚ)).supp 4).card ∧
      (((Φ.mul (GraphInvariant.allEvenProp ℚ)).supp 4).card : ℝ) ≤
        (Real.sqrt 2 - (1 / 10 : ℝ)) ^ ((4 : ℕ).choose 2) := by
  classical
  let Φ := atMostOneEdgeProp.slice 4
  have hK : Φ.IsKVertex 4 := atMostOneEdgeProp.slice_isKVertex 4
  have hsupp : (Φ.mul (GraphInvariant.allEvenProp ℚ)).supp 4 = {⊥} := by
    ext G
    rw [Finset.mem_singleton, GraphInvariant.mem_supp_iff, GraphInvariant.mul_toFun,
      GraphInvariant.slice_toFun_self]
    constructor
    · intro hne
      rw [atMostOneEdgeProp_toFun, ← GraphInvariant.eval_fin, GraphInvariant.allEvenProp_eval]
        at hne
      by_contra hGne
      have hpos : 0 < #G.edgeFinset := by
        rw [Finset.card_pos]
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hGne
        ext u v
        simp only [SimpleGraph.bot_adj, iff_false]
        intro huv
        have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      by_cases hle1 : #G.edgeFinset ≤ 1
      · have hcard1 : #G.edgeFinset = 1 := by omega
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard1
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (he ▸ Finset.mem_singleton_self _)
          have hdeg : G.degree u = 1 := by
            have hnf : G.neighborFinset u = {v} := by
              ext w
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              constructor
              · intro huw
                have hm : s(u, w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huw
                rw [he, Finset.mem_singleton, Sym2.eq_iff] at hm
                rcases hm with ⟨_, rfl⟩ | ⟨_, h2⟩
                · rfl
                · exact (huw.ne h2.symm).elim
              · rintro rfl; exact huv
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
          have hnot_even : ¬∀ x : Fin 4, Even (G.degree x) := fun hall => by
            have := hall u
            rw [hdeg] at this
            exact (by decide : ¬Even 1) this
          rw [ite_eq_left hle1, ite_eq_right hnot_even] at hne
          simp at hne
      · rw [ite_eq_right hle1] at hne
        simp at hne
    · rintro rfl
      rw [atMostOneEdgeProp_bot, ← GraphInvariant.eval_fin, GraphInvariant.allEvenProp_eval]
      have hall : ∀ v : Fin 4, Even ((⊥ : SimpleGraph (Fin 4)).degree v) := fun v => by simp
      split_ifs
      norm_num
  refine ⟨Φ, hK, by rw [hsupp]; simp, ?_⟩
  rw [hsupp, Finset.card_singleton, Nat.cast_one]
  have h1le : (1 : ℝ) ≤ Real.sqrt 2 - (1 / 10 : ℝ) := by
    have hsq : (11 / 10 : ℝ) ≤ Real.sqrt 2 := by
      have : (11 / 10 : ℝ) ^ 2 ≤ 2 := by norm_num
      have := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_sq (by norm_num)] at this
    linarith
  exact one_le_pow₀ h1le

end NonVacuityWitnesses

end Papers.arxiv_2407_07051
