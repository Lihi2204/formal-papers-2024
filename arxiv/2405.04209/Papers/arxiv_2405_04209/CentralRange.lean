module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abror Khudoyberdiyev, Doston Jumaniyozov,
   "Local derivations and automorphisms of nilpotent Lie algebras", arXiv:2405.04209,
   https://arxiv.org/abs/2405.04209. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.LocalMaps
public import PaperLib.Algebra.Lie.NilpotentGeneration
public import Mathlib.Analysis.Complex.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Central-Range Local Derivations of Nilpotent Lie Algebras

This module formalizes Section 3 (from Theorem 3.5 through Example 3.8) of Abror Khudoyberdiyev
and Doston Jumaniyozov, *"Local derivations and automorphisms of nilpotent Lie algebras"*
(`arXiv:2405.04209`), over arbitrary fields under standard Lean axioms.

## Main declarations

* `exists_isProperLocalDerivation_of_derivation_lowerCentralSeries_le_center`:
  Theorem 3.5 (TeX label `mainthm2`).
* `exists_isProperLocalDerivation_of_nilindex_eq_four`:
  Proposition 3.6.
* `exists_isProperLocalDerivation_of_bracket_lowerCentralSeries_ne_bot`:
  Corollary 3.7 (TeX label `cor0`).
* `FiliformWittAlg`, `nilindex_filiformWittAlg`,
  `bracket_lowerCentralSeries_filiformWittAlg_eq_bot`, `filiformWittOuterDeriv`,
  `filiformWittLocalDeriv`, `isProperLocalDerivation_filiformWittLocalDeriv`,
  `isProperLocalDerivation_filiformWittLocalDeriv_complex`:
  Example 3.8 (TeX label `exam2`).
-/

public section

namespace Papers.arxiv_2405_04209

section Helpers

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Inner Lie derivation `y ↦ ⁅x, y⁆` associated to an element `x : L`. -/
@[expose] def adDeriv (x : L) : LieDerivation K L L where
  toLinearMap := LieAlgebra.ad K L x
  leibniz' a b := by
    change ⁅x, ⁅a, b⁆⁆ = ⁅a, ⁅x, b⁆⁆ - ⁅b, ⁅x, a⁆⁆
    rw [leibniz_lie, ← lie_skew b ⁅x, a⁆, sub_neg_eq_add, add_comm]

lemma adDeriv_apply (x y : L) : adDeriv (K := K) x y = ⁅x, y⁆ := rfl

lemma exists_dual_eq_one_of_notMem (W : Submodule K L) {v : L} (hvW : v ∉ W) :
    ∃ f : Module.Dual K L, (∀ w ∈ W, f w = 0) ∧ f v = 1 := by
  classical
  have hv0 : v ≠ 0 := fun h ↦ hvW (h ▸ W.zero_mem)
  have hdisj1 : Disjoint (K ∙ v) W := by
    rw [Submodule.disjoint_def]; intro x hxv hxW
    rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; apply hvW; have hmem := W.smul_mem c⁻¹ hxW
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl ((K ∙ v) ⊔ W)
  have hcompl : IsCompl (K ∙ v) (W ⊔ U) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]; intro x hxv hxWU
      rcases Submodule.mem_sup.mp hxWU with ⟨w, hw, u, hu, rfl⟩
      have hu0 : u = 0 := (Submodule.mem_bot K).mp (hU.inf_eq_bot ▸
        ⟨by simpa using sub_mem (Submodule.mem_sup_left hxv) (Submodule.mem_sup_right hw), hu⟩)
      rw [hu0, add_zero] at hxv ⊢
      exact (Submodule.mem_bot K).mp (hdisj1.le_bot ⟨hxv, hw⟩)
    · rw [codisjoint_iff, ← sup_assoc]; exact hU.sup_eq_top
  let proj : L →ₗ[K] (K ∙ v) := (K ∙ v).projectionOnto (W ⊔ U) hcompl
  let equiv : K ≃ₗ[K] (K ∙ v) := LinearEquiv.toSpanNonzeroSingleton K L v hv0
  refine ⟨equiv.symm.toLinearMap.comp proj, fun w hw ↦ ?_, ?_⟩
  · simp [proj,
      Submodule.projectionOnto_apply_right hcompl (⟨w, Submodule.mem_sup_left hw⟩ : (W ⊔ U : _))]
  · have hv_mem : v ∈ K ∙ v := Submodule.mem_span_singleton_self v
    have heq1 : equiv 1 = ⟨v, hv_mem⟩ := by ext; simp [equiv]
    simp [proj, Submodule.projectionOnto_apply_left hcompl ⟨v, hv_mem⟩, ← heq1]

lemma exists_decomp_of_isCompl {W V : Submodule K L} (hWV : IsCompl W V) (x : L) :
    ∃ v ∈ V, ∃ w ∈ W, x = v + w := by
  have hx : x ∈ V ⊔ W := by rw [hWV.symm.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨v, hv, w, hw, rfl⟩; exact ⟨v, hv, w, hw, rfl⟩

lemma exists_max_lcs_derivation_ne_zero [LieRing.IsNilpotent L]
    (D : LieDerivation K L L) (hDne : ∃ y ∈ LieModule.lowerCentralSeries K L L 1, D y ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ (∃ z ∈ LieModule.lowerCentralSeries K L L k, D z ≠ 0) ∧
      (∀ u ∈ LieModule.lowerCentralSeries K L L (k + 1), D u = 0) := by
  classical
  have hnilp_bot_raw := LieAlgebra.lowerCentralSeries_nilindex_sub_one_eq_bot (R := K) (L := L)
  have h1_raw : 1 ≤ LieAlgebra.nilindex K L :=
    LieAlgebra.one_le_nilindex_iff_isNilpotent.mpr inferInstance
  generalize hp_eq : LieAlgebra.nilindex K L = p at hnilp_bot_raw h1_raw; clear hp_eq
  have h2 : 2 ≤ p := by
    rcases p with _ | _ | p
    · exact absurd h1_raw (by decide)
    · rcases hDne with ⟨y, hy, hDy⟩
      have hy0 := LieModule.antitone_lowerCentralSeries K L L (Nat.zero_le 1) hy
      rw [Nat.add_sub_cancel] at hnilp_bot_raw; rw [hnilp_bot_raw, LieSubmodule.mem_bot] at hy0
      exact False.elim (hDy (hy0 ▸ map_zero D))
    · exact Nat.le_add_left 2 p
  let P : ℕ → Prop := fun k ↦ ∃ z ∈ LieModule.lowerCentralSeries K L L k, D z ≠ 0
  have hex_van : ∃ m : ℕ, ¬ P (m + 1) := ⟨p - 2, by
    rw [show p - 2 + 1 = p - 1 by omega]; rintro ⟨z, hz, hDz⟩
    rw [hnilp_bot_raw, LieSubmodule.mem_bot] at hz; exact hDz (hz ▸ map_zero D)⟩
  let m₀ := Nat.find hex_van
  have hm₀_spec : ¬ P (m₀ + 1) := Nat.find_spec hex_van
  have hm₀_pos : 1 ≤ m₀ := Nat.pos_of_ne_zero fun hm0 ↦ (hm0 ▸ hm₀_spec) hDne
  have hm₀_prev : P m₀ := by
    have hmin := Nat.find_min hex_van (Nat.sub_lt hm₀_pos Nat.one_pos)
    push Not at hmin; rwa [Nat.sub_add_cancel hm₀_pos] at hmin
  refine ⟨m₀, hm₀_pos, hm₀_prev, fun u hu ↦ by_contra fun hDu ↦ hm₀_spec ⟨u, hu, hDu⟩⟩

lemma exists_bracket_derivation_ne_zero {k : ℕ} (hk : 1 ≤ k) (D : LieDerivation K L L)
    (hDz : ∃ z ∈ LieModule.lowerCentralSeries K L L k, D z ≠ 0) :
    ∃ a : L, ∃ b ∈ LieModule.lowerCentralSeries K L L (k - 1), D ⁅a, b⁆ ≠ 0 := by
  by_contra hall; push Not at hall; rcases hDz with ⟨z, hz, hDz⟩
  have hle : (LieModule.lowerCentralSeries K L L k).toSubmodule ≤ LinearMap.ker D.toLinearMap := by
    rw [show k = (k - 1) + 1 by omega, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨a, -, b, hb, rfl⟩; exact hall a b hb
  exact hDz (hle hz)

lemma exists_bracket_ne_zero_of_lie_ne_bot {I J : LieIdeal K L}
    (hbr : ⁅I, J⁆ ≠ ⊥) : ∃ x ∈ I, ∃ y ∈ J, ⁅x, y⁆ ≠ 0 := by
  by_contra hall; push Not at hall; apply hbr
  rw [eq_bot_iff, LieSubmodule.lie_le_iff]
  intro x hx y hy; rw [LieSubmodule.mem_bot]; exact hall x hx y hy

lemma exists_bracket_ne_bot_of_lcs_succ_ne_bot {k : ℕ}
    (hk : LieModule.lowerCentralSeries K L L (k + 1) ≠ ⊥) :
    ∃ x : L, ∃ y ∈ LieModule.lowerCentralSeries K L L k, ⁅x, y⁆ ≠ 0 := by
  rw [LieModule.lowerCentralSeries_succ] at hk
  obtain ⟨x, -, y, hy, hxy⟩ := exists_bracket_ne_zero_of_lie_ne_bot hk
  exact ⟨x, y, hy, hxy⟩

lemma lcs_sub_two_le_center_of_nilindex_eq {p : ℕ} (hp2 : 2 ≤ p)
    (hp : LieAlgebra.nilindex K L = p) :
    LieModule.lowerCentralSeries K L L (p - 2) ≤ LieAlgebra.center K L := by
  obtain ⟨hp1, _⟩ := (LieAlgebra.nilindex_eq_iff (R := K) (L := L) hp2).mp hp
  have hsucc : p - 2 + 1 = p - 1 := by omega
  exact LieModule.lowerCentralSeries_le_center_of_succ_eq_bot (k := p - 2) (hsucc ▸ hp1)

end Helpers

/-! ### Section 3: Theorem 3.5, Proposition 3.6, Corollary 3.7 -/

section CentralRangeDerivations

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private lemma center_bracket_left {z : L} (hz : z ∈ LieAlgebra.center K L) (x : L) :
    ⁅z, x⁆ = 0 := by
  rw [LieModule.mem_maxTrivSubmodule] at hz; rw [← lie_skew, hz x, neg_zero]

private lemma center_bracket_right {z : L} (hz : z ∈ LieAlgebra.center K L) (x : L) :
    ⁅x, z⁆ = 0 := by
  rw [LieModule.mem_maxTrivSubmodule] at hz; exact hz x

/-- **Theorem 3.5** (`\label{mainthm2}`): Let `L` be a nilpotent Lie algebra over a field `K`
with `4 ≤ LieAlgebra.nilindex K L`. If there exists a derivation `D : LieDerivation K L L` mapping
`[L, L]` into `LieAlgebra.center K L` and not vanishing on `[L, L]`, then `L` admits a proper
local Lie derivation. -/
theorem exists_isProperLocalDerivation_of_derivation_lowerCentralSeries_le_center
    (hp : 4 ≤ LieAlgebra.nilindex K L)
    (D : LieDerivation K L L)
    (hDZ : ∀ y ∈ LieModule.lowerCentralSeries K L L 1, D y ∈ LieAlgebra.center K L)
    (hDne : ∃ y ∈ LieModule.lowerCentralSeries K L L 1, D y ≠ 0) :
    ∃ Δ : L →ₗ[K] L, LieDerivation.IsProperLocalDerivation Δ := by
  classical
  have hp1 : 1 ≤ LieAlgebra.nilindex K L := le_trans (by decide : 1 ≤ 4) hp
  have hnilp : LieRing.IsNilpotent L := LieAlgebra.isNilpotent_of_one_le_nilindex hp1
  let W : Submodule K L := (LieModule.lowerCentralSeries K L L 1).toSubmodule
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl W
  let projW : L →ₗ[K] L := W.subtype.comp (W.projectionOnto V hV)
  let Δ : L →ₗ[K] L := D.toLinearMap.comp projW
  have hprojW_v : ∀ {v : L}, v ∈ V → projW v = 0 := fun hv ↦ by
    simp [projW, Submodule.projectionOnto_apply_right hV (⟨_, hv⟩ : V)]
  have hprojW_w : ∀ {w : L}, w ∈ LieModule.lowerCentralSeries K L L 1 → projW w = w :=
    fun {w} hw ↦ by
      have hw' : w ∈ W := hw; simp [projW, Submodule.projectionOnto_apply_left hV (⟨w, hw'⟩ : W)]
  have hΔ_v : ∀ {v : L}, v ∈ V → Δ v = 0 := fun hv ↦ by simp [Δ, hprojW_v hv]
  have hΔ_w : ∀ {w : L}, w ∈ LieModule.lowerCentralSeries K L L 1 → Δ w = D w := fun hw ↦ by
    simp [Δ, hprojW_w hw]
  have hΔ_center : ∀ x : L, Δ x ∈ LieAlgebra.center K L := fun x ↦
    hDZ (projW x) (W.projectionOnto V hV x).2
  refine ⟨Δ, LieDerivation.isProperLocalDerivation_iff.mpr ⟨?_, ?_⟩⟩
  · rw [LieDerivation.isLocalDerivation_iff]; intro x
    obtain ⟨v, hv, w, hw, rfl⟩ := exists_decomp_of_isCompl hV x
    by_cases hv0 : v = 0
    · refine ⟨D, ?_⟩; rw [hv0, zero_add, hΔ_w hw]
    · have hvW : v ∉ W := fun hvW ↦ hv0 <| by
        have hmem : v ∈ W ⊓ V := ⟨hvW, hv⟩
        rwa [hV.inf_eq_bot, Submodule.mem_bot] at hmem
      obtain ⟨f, hfW, hfv⟩ := exists_dual_eq_one_of_notMem W hvW
      have hf : ∀ y ∈ LieModule.lowerCentralSeries K L L 1, f y = 0 := fun y hy ↦ hfW y hy
      refine ⟨LieDerivation.rankOne f (D w) hf (hDZ w hw), ?_⟩
      rw [LieDerivation.rankOne_apply, map_add, map_add, hΔ_v hv, hΔ_w hw, zero_add,
        hfv, hf w hw, add_zero, one_smul]
  · rintro ⟨D', hD'⟩
    have hD'_eq : ∀ x : L, D' x = Δ x := fun x ↦ LinearMap.congr_fun hD' x
    obtain ⟨k, hk1, hDz, hDvan⟩ := exists_max_lcs_derivation_ne_zero D hDne
    obtain ⟨a, b, hb, hDab⟩ := exists_bracket_derivation_ne_zero hk1 D hDz
    have hab_lcs1 : ⁅a, b⁆ ∈ LieModule.lowerCentralSeries K L L 1 :=
      LieModule.lie_mem_lowerCentralSeries_succ a (LieSubmodule.mem_top b)
    have hΔab : Δ ⁅a, b⁆ = D ⁅a, b⁆ := hΔ_w hab_lcs1
    by_cases hk_eq : k = 1
    · obtain ⟨v₁, hv₁, w₁, hw₁, rfl⟩ := exists_decomp_of_isCompl hV a
      obtain ⟨v₂, hv₂, w₂, hw₂, rfl⟩ := exists_decomp_of_isCompl hV b
      have hw₁' : w₁ ∈ LieModule.lowerCentralSeries K L L 1 := hw₁
      have hw₂' : w₂ ∈ LieModule.lowerCentralSeries K L L 1 := hw₂
      have hexp : ⁅v₁ + w₁, v₂ + w₂⁆ =
          ⁅v₁, v₂⁆ + (⁅v₁, w₂⁆ + ⁅w₁, v₂⁆ + ⁅w₁, w₂⁆) := by
        simp only [add_lie, lie_add]; abel
      have hrem_lcs2 : ⁅v₁, w₂⁆ + ⁅w₁, v₂⁆ + ⁅w₁, w₂⁆ ∈
          LieModule.lowerCentralSeries K L L (k + 1) := by
        rw [hk_eq]
        refine add_mem (add_mem (LieModule.lie_mem_lowerCentralSeries_succ v₁ hw₂') ?_)
          (LieModule.lie_mem_lowerCentralSeries_succ w₁ hw₂')
        rw [← lie_skew]; exact neg_mem (LieModule.lie_mem_lowerCentralSeries_succ v₂ hw₁')
      have hDv1v2 : D ⁅v₁, v₂⁆ ≠ 0 := by
        rw [hexp, map_add, hDvan _ hrem_lcs2, add_zero] at hDab; exact hDab
      have hv1v2_lcs1 : ⁅v₁, v₂⁆ ∈ LieModule.lowerCentralSeries K L L 1 :=
        LieModule.lie_mem_lowerCentralSeries_succ v₁ (LieSubmodule.mem_top v₂)
      have hder := D'.apply_lie_eq_add v₁ v₂
      rw [hD'_eq ⁅v₁, v₂⁆, hD'_eq v₁, hD'_eq v₂, hΔ_w hv1v2_lcs1, hΔ_v hv₁, hΔ_v hv₂,
        zero_lie, lie_zero, add_zero] at hder
      exact hDv1v2 hder
    · have hb_lcs1 : b ∈ LieModule.lowerCentralSeries K L L 1 :=
        LieModule.antitone_lowerCentralSeries K L L (by omega) hb
      have hΔb_center : Δ b ∈ LieAlgebra.center K L := by
        rw [hΔ_w hb_lcs1]; exact hDZ b hb_lcs1
      have hder := D'.apply_lie_eq_add a b
      rw [hD'_eq ⁅a, b⁆, hD'_eq a, hD'_eq b, hΔab,
        center_bracket_left (hΔ_center a) b, center_bracket_right hΔb_center a, add_zero] at hder
      exact hDab hder

/-- **Proposition 3.6**: Every nilpotent Lie algebra `L` over a field `K` with nilindex `4`
admits a proper local Lie derivation. -/
theorem exists_isProperLocalDerivation_of_nilindex_eq_four
    (hp : LieAlgebra.nilindex K L = 4) :
    ∃ Δ : L →ₗ[K] L, LieDerivation.IsProperLocalDerivation Δ := by
  obtain ⟨_, h2⟩ := (LieAlgebra.nilindex_eq_iff (R := K) (L := L) (by omega)).mp hp
  obtain ⟨x, y, hy, hxy⟩ := exists_bracket_ne_bot_of_lcs_succ_ne_bot (k := 1) h2
  have hcenter := lcs_sub_two_le_center_of_nilindex_eq (K := K) (L := L) (by omega) hp
  refine exists_isProperLocalDerivation_of_derivation_lowerCentralSeries_le_center
    (by omega) (adDeriv x) (fun z hz ↦ ?_) ⟨y, hy, hxy⟩
  rw [adDeriv_apply]; exact hcenter (LieModule.lie_mem_lowerCentralSeries_succ x hz)

/-- **Corollary 3.7** (`\label{cor0}`): Let `L` be a nilpotent Lie algebra over a field `K`
with `LieAlgebra.nilindex K L = p` (`5 ≤ p`). If `[L^{p-3}, L^2] ≠ 0` (in 0-indexed lower
central series notation, `⁅lowerCentralSeries K L L (p - 4), lowerCentralSeries K L L 1⁆ ≠ ⊥`),
then `L` admits a proper local Lie derivation. -/
theorem exists_isProperLocalDerivation_of_bracket_lowerCentralSeries_ne_bot
    {p : ℕ} (hp5 : 5 ≤ p) (hp : LieAlgebra.nilindex K L = p)
    (hbr : ⁅LieModule.lowerCentralSeries K L L (p - 4),
      LieModule.lowerCentralSeries K L L 1⁆ ≠ ⊥) :
    ∃ Δ : L →ₗ[K] L, LieDerivation.IsProperLocalDerivation Δ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_bracket_ne_zero_of_lie_ne_bot hbr
  have hcenter := lcs_sub_two_le_center_of_nilindex_eq (K := K) (L := L) (by omega) hp
  refine exists_isProperLocalDerivation_of_derivation_lowerCentralSeries_le_center
    (by omega) (adDeriv x) (fun z hz ↦ ?_) ⟨y, hy, hxy⟩
  rw [adDeriv_apply]
  have hmem := LieModule.lowerCentralSeries_bracket_le (p - 4) 1 (LieSubmodule.lie_mem_lie hx hz)
  have hidx : (p - 4) + 1 + 1 = p - 2 := by omega
  rw [hidx] at hmem; exact hcenter hmem

end CentralRangeDerivations

/-! ### Section 3: Example 3.8 (Filiform / Nilpotent Witt Lie Algebra) -/

section FiliformWittExample

/-- **Example 3.8** (`\label{exam2}`): The `n`-dimensional filiform (nilpotent Witt) Lie algebra
over `K` on `Fin n → K`, where the `i`-th basis vector `basis K i` (`0 ≤ i < n`) represents
`e_{i+1}` and `⁅basis K i, basis K j⁆ = ((j : K) - (i : K)) • basis K (i + j + 1)` whenever
`i + j + 1 < n`. -/
@[ext]
structure FiliformWittAlg (K : Type*) (n : ℕ) where
  /-- Coordinate vector in the standard basis `e₁, ..., eₙ` (`0`-indexed as `0, ..., n - 1`). -/
  coords : Fin n → K

namespace FiliformWittAlg

/-- The `i`-th standard basis element (`0`-indexed, corresponding to `e_{i+1}`). -/
@[expose] def basis (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) : FiliformWittAlg K n :=
  ⟨Pi.single (M := fun _ : Fin n ↦ K) i 1⟩

@[simp] theorem basis_coords (K : Type*) [CommRing K] {n : ℕ} (i j : Fin n) :
    (basis K i : FiliformWittAlg K n).coords j = Pi.single (M := fun _ : Fin n ↦ K) i 1 j := rfl

section RingStructure
variable {K : Type*} [CommRing K] {n : ℕ}

instance : Zero (FiliformWittAlg K n) := ⟨⟨0⟩⟩
instance : Add (FiliformWittAlg K n) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance : Neg (FiliformWittAlg K n) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance : Sub (FiliformWittAlg K n) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance : SMul ℕ (FiliformWittAlg K n) := ⟨fun m x ↦ ⟨m • x.coords⟩⟩
instance : SMul ℤ (FiliformWittAlg K n) := ⟨fun m x ↦ ⟨m • x.coords⟩⟩
instance : SMul K (FiliformWittAlg K n) := ⟨fun c x ↦ ⟨c • x.coords⟩⟩

instance : AddCommGroup (FiliformWittAlg K n) where
  add_assoc a b c := by ext i; exact add_assoc (a.coords i) (b.coords i) (c.coords i)
  zero_add a := by ext i; exact zero_add (a.coords i)
  add_zero a := by ext i; exact add_zero (a.coords i)
  nsmul m a := m • a
  nsmul_zero a := by ext i; exact zero_nsmul (a.coords i)
  nsmul_succ m a := by ext i; exact succ_nsmul (a.coords i) m
  zsmul m a := m • a
  zsmul_zero' a := by ext i; exact zero_zsmul (a.coords i)
  zsmul_succ' m a := by ext i; exact SubNegMonoid.zsmul_succ' m (a.coords i)
  zsmul_neg' m a := by ext i; exact SubNegMonoid.zsmul_neg' m (a.coords i)
  neg_add_cancel a := by ext i; exact neg_add_cancel (a.coords i)
  add_comm a b := by ext i; exact add_comm (a.coords i) (b.coords i)
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg (a.coords i) (b.coords i)

instance : Module K (FiliformWittAlg K n) where
  one_smul x := by ext i; exact one_smul K (x.coords i)
  mul_smul c d x := by ext i; exact mul_smul c d (x.coords i)
  smul_zero c := by ext i; exact smul_zero c
  smul_add c x y := by ext i; exact smul_add c (x.coords i) (y.coords i)
  add_smul c d x := by ext i; exact add_smul c d (x.coords i)
  zero_smul x := by ext i; exact zero_smul K (x.coords i)

@[simp] theorem zero_coords (i : Fin n) : (0 : FiliformWittAlg K n).coords i = 0 := rfl
@[simp] theorem add_coords (x y : FiliformWittAlg K n) (i : Fin n) :
    (x + y).coords i = x.coords i + y.coords i := rfl
@[simp] theorem neg_coords (x : FiliformWittAlg K n) (i : Fin n) :
    (-x).coords i = -x.coords i := rfl
@[simp] theorem sub_coords (x y : FiliformWittAlg K n) (i : Fin n) :
    (x - y).coords i = x.coords i - y.coords i := rfl
@[simp] theorem smul_coords (c : K) (x : FiliformWittAlg K n) (i : Fin n) :
    (c • x).coords i = c * x.coords i := rfl

end RingStructure

/-- The `i`-th coordinate linear functional on `FiliformWittAlg K n`. -/
@[expose] def coord (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) :
    Module.Dual K (FiliformWittAlg K n) where
  toFun x := x.coords i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coord_apply (K : Type*) [CommRing K] {n : ℕ} (i : Fin n)
    (x : FiliformWittAlg K n) : coord K i x = x.coords i := rfl

section LieStructure
variable {K : Type*} [CommRing K] {n : ℕ}

theorem eq_sum_smul_basis (x : FiliformWittAlg K n) :
    x = ∑ i : Fin n, x.coords i • basis K i := by
  ext m
  have hsum : ∀ s : Finset (Fin n),
      (∑ i ∈ s, x.coords i • basis K i).coords m =
        ∑ i ∈ s, x.coords i * (basis K i).coords m := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (x.coords a • basis K a).coords m + (∑ i ∈ s, x.coords i • basis K i).coords m = _
      rw [ih]; rfl
  rw [hsum]; simp [Pi.single_apply]

instance : Bracket (FiliformWittAlg K n) (FiliformWittAlg K n) where
  bracket x y := ⟨fun m ↦ ∑ i : Fin n, ∑ j : Fin n,
    if i.1 + j.1 + 1 = m.1 then ((j.1 : K) - (i.1 : K)) * x.coords i * y.coords j else 0⟩

theorem bracket_coords (x y : FiliformWittAlg K n) (m : Fin n) :
    ⁅x, y⁆.coords m = ∑ i : Fin n, ∑ j : Fin n,
      if i.1 + j.1 + 1 = m.1 then ((j.1 : K) - (i.1 : K)) * x.coords i * y.coords j else 0 := rfl

lemma bracket_add_left (x y z : FiliformWittAlg K n) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  ext m; change ⁅x + y, z⁆.coords m = ⁅x, z⁆.coords m + ⁅y, z⁆.coords m
  simp only [bracket_coords, add_coords, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

lemma bracket_add_right (x y z : FiliformWittAlg K n) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  ext m; change ⁅x, y + z⁆.coords m = ⁅x, y⁆.coords m + ⁅x, z⁆.coords m
  simp only [bracket_coords, add_coords, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

lemma bracket_smul_left (c : K) (x y : FiliformWittAlg K n) : ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
  ext m; change ⁅c • x, y⁆.coords m = c * ⁅x, y⁆.coords m
  simp only [bracket_coords, smul_coords, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

lemma bracket_smul_right (c : K) (x y : FiliformWittAlg K n) : ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  ext m; change ⁅x, c • y⁆.coords m = c * ⁅x, y⁆.coords m
  simp only [bracket_coords, smul_coords, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

lemma bracket_self (x : FiliformWittAlg K n) : ⁅x, x⁆ = 0 := by
  ext m; change ⁅x, x⁆.coords m = 0; rw [bracket_coords]
  let f : Fin n → Fin n → K := fun i j ↦
    if i.1 + j.1 + 1 = m.1 then ((j.1 : K) - (i.1 : K)) * x.coords i * x.coords j else 0
  change ∑ i : Fin n, ∑ j : Fin n, f i j = 0
  have hdiag : ∀ i : Fin n, f i i = 0 := fun i ↦ by dsimp only [f]; split_ifs <;> ring
  have hanti : ∀ i j : Fin n, f i j + f j i = 0 := fun i j ↦ by
    dsimp only [f]; split_ifs with h1 h2 h3 <;> first | omega | ring
  have hsplit : ∀ i : Fin n, (∑ j : Fin n, f i j) =
      (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i j) +
      (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j) := fun i ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ i < j)]; congr 1
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ ¬ i < j) =
        insert i (Finset.univ.filter (fun j : Fin n ↦ j < i)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; omega
    rw [hfilt, Finset.sum_insert (by simp), hdiag i, zero_add]
  simp_rw [hsplit]; rw [Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), f i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f j i := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) (fun p hp ↦ by simpa using hp)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; injection h with h1 h2; subst h1; subst h2; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩) (fun _ _ ↦ rfl)
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ hanti i j

end LieStructure

@[simp] theorem bracket_basis_basis (K : Type*) [CommRing K] {n : ℕ} (i j : Fin n) :
    ⁅(basis K i : FiliformWittAlg K n), basis K j⁆ =
      if h : i.1 + j.1 + 1 < n then
        ((j.1 : K) - (i.1 : K)) • basis K ⟨i.1 + j.1 + 1, h⟩
      else 0 := by
  ext m; rw [bracket_coords]; simp only [basis_coords]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · split_ifs with h1 h2 h3
    · have hm : (⟨i.1 + j.1 + 1, h2⟩ : Fin n) = m := Fin.ext h1
      rw [← hm, Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one]
      change ((j.1 : K) - (i.1 : K)) = ((j.1 : K) - (i.1 : K)) *
        Pi.single (M := fun _ : Fin n ↦ K) ⟨i.1 + j.1 + 1, h2⟩ 1 ⟨i.1 + j.1 + 1, h2⟩
      rw [Pi.single_eq_same, mul_one]
    · omega
    · have hm : (⟨i.1 + j.1 + 1, h3⟩ : Fin n) ≠ m := fun h ↦ h1 (congrArg Fin.val h)
      change 0 = ((j.1 : K) - (i.1 : K)) *
        Pi.single (M := fun _ : Fin n ↦ K) ⟨i.1 + j.1 + 1, h3⟩ 1 m
      rw [Pi.single_eq_of_ne hm.symm, mul_zero]
    · rfl
  · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
  · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Pi.single_eq_of_ne hai]
  · intro h; exact absurd (Finset.mem_univ i) h

section LieRingInst
variable {K : Type*} [CommRing K] {n : ℕ}

private lemma bracket_zero_left (y : FiliformWittAlg K n) :
    ⁅(0 : FiliformWittAlg K n), y⁆ = 0 := by
  have h1 := bracket_smul_left (0 : K) (0 : FiliformWittAlg K n) y
  rwa [zero_smul, zero_smul] at h1

private lemma bracket_zero_right (x : FiliformWittAlg K n) :
    ⁅x, (0 : FiliformWittAlg K n)⁆ = 0 := by
  have h1 := bracket_smul_right (0 : K) x (0 : FiliformWittAlg K n)
  rwa [zero_smul, zero_smul] at h1

private lemma leibniz_basis (i j k : Fin n) :
    ⁅(basis K i : FiliformWittAlg K n), ⁅basis K j, basis K k⁆⁆ =
      ⁅⁅(basis K i : FiliformWittAlg K n), basis K j⁆, basis K k⁆ +
        ⁅(basis K j : FiliformWittAlg K n), ⁅basis K i, basis K k⁆⁆ := by
  simp only [bracket_basis_basis]
  by_cases h : i.1 + j.1 + k.1 + 2 < n
  · have hjk : j.1 + k.1 + 1 < n := by omega
    have hij : i.1 + j.1 + 1 < n := by omega
    have hik : i.1 + k.1 + 1 < n := by omega
    have h1 : i.1 + (j.1 + k.1 + 1) + 1 < n := by omega
    have h2 : (i.1 + j.1 + 1) + k.1 + 1 < n := by omega
    have h3 : j.1 + (i.1 + k.1 + 1) + 1 < n := by omega
    simp only [hjk, hij, hik, h1, h2, h3, ↓reduceDIte,
      bracket_smul_right, bracket_smul_left, bracket_basis_basis, smul_smul]
    have hi1 : (⟨i.1 + (j.1 + k.1 + 1) + 1, h1⟩ : Fin n) = ⟨i.1 + j.1 + k.1 + 2, h⟩ := by
      apply Fin.ext; dsimp only; omega
    have hi2 : (⟨(i.1 + j.1 + 1) + k.1 + 1, h2⟩ : Fin n) = ⟨i.1 + j.1 + k.1 + 2, h⟩ := by
      apply Fin.ext; dsimp only; omega
    have hi3 : (⟨j.1 + (i.1 + k.1 + 1) + 1, h3⟩ : Fin n) = ⟨i.1 + j.1 + k.1 + 2, h⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hi1, hi2, hi3, ← add_smul]; congr 1; push_cast; ring
  · have hr : ∀ a b c : Fin n, ¬ (a.1 + b.1 + c.1 + 2 < n) →
        ⁅(basis K a : FiliformWittAlg K n), if hbc : b.1 + c.1 + 1 < n then
          ((c.1 : K) - (b.1 : K)) • basis K ⟨b.1 + c.1 + 1, hbc⟩ else 0⁆ = 0 := by
      intro a b c habc; split_ifs with hbc
      · rw [bracket_smul_right, bracket_basis_basis]
        split_ifs with h1
        · dsimp only at h1; omega
        · exact smul_zero _
      · exact bracket_zero_right _
    have hl : ⁅if hij : i.1 + j.1 + 1 < n then
          ((j.1 : K) - (i.1 : K)) • (basis K ⟨i.1 + j.1 + 1, hij⟩ : FiliformWittAlg K n) else 0,
        basis K k⁆ = 0 := by
      split_ifs with hij
      · rw [bracket_smul_left, bracket_basis_basis]
        split_ifs with h2
        · dsimp only at h2; omega
        · exact smul_zero _
      · exact bracket_zero_left _
    rw [hr i j k h, hl, hr j i k (by omega), add_zero]

private lemma bracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → FiliformWittAlg K n)
    (y : FiliformWittAlg K n) : ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bracket_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, bracket_add_left, ih]

private lemma bracket_sum_right {ι : Type*} (s : Finset ι) (x : FiliformWittAlg K n)
    (f : ι → FiliformWittAlg K n) : ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bracket_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, bracket_add_right, ih]

instance : LieRing (FiliformWittAlg K n) where
  add_lie x y z := bracket_add_left x y z
  lie_add x y z := bracket_add_right x y z
  lie_self x := bracket_self x
  leibniz_lie x y z := by
    rw [eq_sum_smul_basis x, eq_sum_smul_basis y, eq_sum_smul_basis z]
    simp only [bracket_sum_left, bracket_sum_right, bracket_smul_left, bracket_smul_right,
      Finset.smul_sum]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [leibniz_basis k j i, smul_add, smul_add, smul_add]
    congr 1; rw [smul_comm (y.coords j) (x.coords k)]

instance : LieAlgebra K (FiliformWittAlg K n) where
  lie_smul c x y := bracket_smul_right c x y

end LieRingInst
end FiliformWittAlg

section WittProperties
variable (K : Type*) [Field K] [CharZero K]

private lemma basis_mem_lcs_step {n : ℕ} (hn : 3 ≤ n) (r : ℕ) {m' : Fin n} (hm' : 2 ≤ m'.1)
    (hprev : FiliformWittAlg.basis K ⟨m'.1 - 1, by omega⟩ ∈
      LieModule.lowerCentralSeries K (FiliformWittAlg K n) (FiliformWittAlg K n) r) :
    FiliformWittAlg.basis K m' ∈
      LieModule.lowerCentralSeries K (FiliformWittAlg K n) (FiliformWittAlg K n) (r + 1) := by
  have hn0 : 0 < n := by omega
  let e0 : Fin n := ⟨0, hn0⟩
  let ej : Fin n := ⟨m'.1 - 1, by omega⟩
  have hj_ne : ((ej.1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [ej]; omega)
  have hbr : ⁅FiliformWittAlg.basis K e0, FiliformWittAlg.basis K ej⁆ =
      ((ej.1 : ℕ) : K) • FiliformWittAlg.basis K m' := by
    rw [FiliformWittAlg.bracket_basis_basis]
    split_ifs with hlt
    · have hidx : (⟨e0.1 + ej.1 + 1, hlt⟩ : Fin n) = m' := by
        apply Fin.ext; dsimp only [e0, ej]; omega
      rw [hidx]; congr 1; dsimp only [e0]; simp
    · exfalso; dsimp only [e0, ej] at hlt; omega
  have hmem_br := LieModule.lie_mem_lowerCentralSeries_succ (FiliformWittAlg.basis K e0) hprev
  have hsmul := Submodule.smul_mem
    (LieModule.lowerCentralSeries K (FiliformWittAlg K n) (FiliformWittAlg K n) (r + 1)).toSubmodule
    (((ej.1 : ℕ) : K)⁻¹) hmem_br
  rwa [hbr, smul_smul, inv_mul_cancel₀ hj_ne, one_smul] at hsmul

private lemma basis_mem_lcs_of_le {n k : ℕ} (hk : 1 ≤ k) {m : Fin n} (hm : k + 1 ≤ m.1) :
    FiliformWittAlg.basis K m ∈
      LieModule.lowerCentralSeries K (FiliformWittAlg K n) (FiliformWittAlg K n) k := by
  have hn3 : 3 ≤ n := by omega
  induction k, hk using Nat.le_induction generalizing m with
  | base =>
    have htop : FiliformWittAlg.basis K ⟨m.1 - 1, by omega⟩ ∈
        LieModule.lowerCentralSeries K (FiliformWittAlg K n) (FiliformWittAlg K n) 0 := by
      rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top _
    exact basis_mem_lcs_step K hn3 0 (by omega) htop
  | succ k hk ih =>
    have hk1 : k + 1 ≤ (⟨m.1 - 1, by omega⟩ : Fin n).1 := by dsimp only; omega
    exact basis_mem_lcs_step K hn3 k (by omega) (ih hk1)

private lemma coords_eq_zero_of_mem_lcs {n k : ℕ} (hk : 1 ≤ k) {x : FiliformWittAlg K n}
    (hx : x ∈ LieModule.lowerCentralSeries K (FiliformWittAlg K n) (FiliformWittAlg K n) k)
    {m : Fin n} (hm : m.1 < k + 1) : x.coords m = 0 := by
  induction k, hk using Nat.le_induction generalizing x m with
  | base =>
    rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction ?_ rfl
      (fun u v _ _ hu hv ↦ by change u.coords m + v.coords m = 0; rw [hu, hv, add_zero])
      (fun c u _ hu ↦ by change c * u.coords m = 0; rw [hu, mul_zero]) hx
    rintro _ ⟨a, -, b, -, rfl⟩; rw [FiliformWittAlg.bracket_coords]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · have hi0 : (i.1 : K) = 0 := by exact_mod_cast (by omega : i.1 = 0)
      have hj0 : (j.1 : K) = 0 := by exact_mod_cast (by omega : j.1 = 0)
      simp [hi0, hj0]
    · rfl
  | succ k hk ih =>
    rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction ?_ rfl
      (fun u v _ _ hu hv ↦ by change u.coords m + v.coords m = 0; rw [hu, hv, add_zero])
      (fun c u _ hu ↦ by change c * u.coords m = 0; rw [hu, mul_zero]) hx
    rintro _ ⟨a, -, b, hb, rfl⟩; rw [FiliformWittAlg.bracket_coords]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · rw [ih hb (by omega), mul_zero]
    · rfl

/-- **Example 3.8 (nilindex)**: Over a field `K` of characteristic zero, the `n`-dimensional
filiform Witt Lie algebra (`3 ≤ n`) has nilpotency index `n`. -/
theorem nilindex_filiformWittAlg {n : ℕ} (hn : 3 ≤ n) :
    LieAlgebra.nilindex K (FiliformWittAlg K n) = n := by
  rw [LieAlgebra.nilindex_eq_iff (by omega : 2 ≤ n)]; refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]; intro x hx; rw [LieSubmodule.mem_bot]; ext m
    exact coords_eq_zero_of_mem_lcs K (by omega : 1 ≤ n - 1) hx (by omega)
  · intro hbot
    have hmem := basis_mem_lcs_of_le K (by omega : 1 ≤ n - 2)
      (m := (⟨n - 1, by omega⟩ : Fin n)) (by dsimp only; omega)
    rw [hbot, LieSubmodule.mem_bot] at hmem
    have hc := congrArg (fun v ↦ v.coords ⟨n - 1, by omega⟩) hmem
    rw [FiliformWittAlg.basis_coords, Pi.single_eq_same] at hc; exact one_ne_zero hc

/-- **Example 3.8 (vanishing of `[w^{n-3}, w^2]`)**: For `5 ≤ n`, the bracket
`⁅lowerCentralSeries K (FiliformWittAlg K n) _ (n - 4), lowerCentralSeries K _ _ 1⁆` is `⊥`, so
no inner derivation satisfies Theorem 3.5. -/
theorem bracket_lowerCentralSeries_filiformWittAlg_eq_bot {n : ℕ} (hn : 5 ≤ n) :
    ⁅LieModule.lowerCentralSeries K (FiliformWittAlg K n) (FiliformWittAlg K n) (n - 4),
      LieModule.lowerCentralSeries K (FiliformWittAlg K n) (FiliformWittAlg K n) 1⁆ = ⊥ := by
  rw [eq_bot_iff, LieSubmodule.lie_le_iff]; intro x hx y hy; rw [LieSubmodule.mem_bot]; ext m
  rw [FiliformWittAlg.bracket_coords]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hij
  · by_cases hi : i.1 < n - 3
    · rw [coords_eq_zero_of_mem_lcs K (by omega : 1 ≤ n - 4) hx (by omega), mul_zero, zero_mul]
    · rw [coords_eq_zero_of_mem_lcs K (by omega : 1 ≤ 1) hy (by omega), mul_zero]
  · rfl

/-- **Example 3.8 (outer derivation `d`)**: For `3 ≤ n`, the linear map sending
`e₂ ↦ e_{n-1}`, `e₃ ↦ (n - 2) eₙ`, and `eᵢ ↦ 0` for `i ≠ 2, 3` (`0`-indexed: `1 ↦ n - 2`,
`2 ↦ (n - 2) • basis (n - 1)`) is a global Lie derivation of `FiliformWittAlg K n`. -/
@[expose] def filiformWittOuterDeriv (n : ℕ) (hn : 3 ≤ n) :
    LieDerivation K (FiliformWittAlg K n) (FiliformWittAlg K n) where
  toLinearMap :=
    (FiliformWittAlg.coord K ⟨1, by omega⟩).smulRight (FiliformWittAlg.basis K ⟨n - 2, by omega⟩) +
      (((n - 2 : ℕ) : K) • FiliformWittAlg.coord K ⟨2, by omega⟩).smulRight
        (FiliformWittAlg.basis K ⟨n - 1, by omega⟩)
  leibniz' a b := by
    let idx1 : Fin n := ⟨1, by omega⟩
    let idx2 : Fin n := ⟨2, by omega⟩
    let topIdx : Fin n := ⟨n - 1, by omega⟩
    let sub2Idx : Fin n := ⟨n - 2, by omega⟩
    let d : FiliformWittAlg K n →ₗ[K] FiliformWittAlg K n :=
      (FiliformWittAlg.coord K idx1).smulRight (FiliformWittAlg.basis K sub2Idx) +
        (((n - 2 : ℕ) : K) • FiliformWittAlg.coord K idx2).smulRight
          (FiliformWittAlg.basis K topIdx)
    change d ⁅a, b⁆ = ⁅a, d b⁆ - ⁅b, d a⁆
    have hd_basis : ∀ i : Fin n, d (FiliformWittAlg.basis K i) =
        (if i.1 = 1 then FiliformWittAlg.basis K sub2Idx else 0) +
        (if i.1 = 2 then ((n - 2 : ℕ) : K) • FiliformWittAlg.basis K topIdx else 0) := by
      intro i; dsimp only [d, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smul_apply]
      rw [FiliformWittAlg.coord_apply, FiliformWittAlg.basis_coords,
        FiliformWittAlg.coord_apply, FiliformWittAlg.basis_coords]
      congr 1
      · split_ifs with hi
        · rw [show i = idx1 from Fin.ext hi, Pi.single_eq_same, one_smul]
        · rw [Pi.single_eq_of_ne (fun h ↦ hi (congrArg Fin.val h.symm)), zero_smul]
      · split_ifs with hi
        · rw [show i = idx2 from Fin.ext hi, Pi.single_eq_same, smul_eq_mul, mul_one]
        · rw [Pi.single_eq_of_ne (fun h ↦ hi (congrArg Fin.val h.symm)),
            smul_eq_mul, mul_zero, zero_smul]
    have hterm : ∀ i j : Fin n, ⁅FiliformWittAlg.basis K i, d (FiliformWittAlg.basis K j)⁆ =
        if i.1 = 0 ∧ j.1 = 1 then ((n - 2 : ℕ) : K) • FiliformWittAlg.basis K topIdx
        else 0 := by
      intro i j; rw [hd_basis j, lie_add]
      have h2 : ⁅FiliformWittAlg.basis K i,
          if j.1 = 2 then ((n - 2 : ℕ) : K) • FiliformWittAlg.basis K topIdx else 0⁆ = 0 := by
        split_ifs with hj2
        · rw [lie_smul, FiliformWittAlg.bracket_basis_basis]
          split_ifs with hlt
          · dsimp only [topIdx] at hlt; omega
          · exact smul_zero _
        · exact lie_zero _
      rw [h2, add_zero]; split_ifs with hj1 h01 h01'
      · rw [FiliformWittAlg.bracket_basis_basis]; split_ifs with hlt
        · have hidx : (⟨i.1 + sub2Idx.1 + 1, hlt⟩ : Fin n) = topIdx := by
            apply Fin.ext; dsimp only [sub2Idx, topIdx]; omega
          rw [hidx, h01.1]; simp [sub2Idx]
        · exfalso; dsimp only [sub2Idx] at hlt; omega
      · rw [FiliformWittAlg.bracket_basis_basis]
        split_ifs with hlt
        · dsimp only [sub2Idx] at hlt; omega
        · rfl
      · omega
      · exact lie_zero _
    have hd_pair : ∀ i j : Fin n, d ⁅FiliformWittAlg.basis K i, FiliformWittAlg.basis K j⁆ =
        ⁅FiliformWittAlg.basis K i, d (FiliformWittAlg.basis K j)⁆ -
          ⁅FiliformWittAlg.basis K j, d (FiliformWittAlg.basis K i)⁆ := by
      intro i j; rw [FiliformWittAlg.bracket_basis_basis, hterm i j, hterm j i]
      by_cases hlt : i.1 + j.1 + 1 < n
      · simp only [hlt, ↓reduceDIte, map_smul, hd_basis]
        by_cases h01 : i.1 = 0 ∧ j.1 = 1
        · rcases h01 with ⟨hi, hj⟩; simp [hi, hj]
        · by_cases h10 : i.1 = 1 ∧ j.1 = 0
          · rcases h10 with ⟨hi, hj⟩; simp [hi, hj]
          · by_cases h00 : i.1 = 0 ∧ j.1 = 0
            · rcases h00 with ⟨hi, hj⟩; simp [hi, hj]
            · have hji : ¬ (j.1 = 0 ∧ i.1 = 1) := fun h ↦ h10 ⟨h.2, h.1⟩
              have hne1 : i.1 + j.1 + 1 ≠ 1 := by omega
              have hne2 : i.1 + j.1 + 1 ≠ 2 := by omega
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hji), sub_zero,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), add_zero, smul_zero]
      · have hij : ¬ (i.1 = 0 ∧ j.1 = 1) := by omega
        have hji : ¬ (j.1 = 0 ∧ i.1 = 1) := by omega
        simp [hlt, hij, hji]
    rw [FiliformWittAlg.eq_sum_smul_basis a, FiliformWittAlg.eq_sum_smul_basis b]
    simp only [map_sum, map_smul, sum_lie, lie_sum, smul_lie, lie_smul, Finset.smul_sum]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hd_pair j i, smul_sub, smul_sub]
    congr 1; exact smul_comm (b.coords i) (a.coords j) _

/-- Evaluation of `filiformWittOuterDeriv K n hn` on `x`. -/
@[simp] theorem filiformWittOuterDeriv_apply (n : ℕ) (hn : 3 ≤ n) (x : FiliformWittAlg K n) :
    filiformWittOuterDeriv K n hn x =
      x.coords ⟨1, by omega⟩ • FiliformWittAlg.basis K ⟨n - 2, by omega⟩ +
        (((n - 2 : ℕ) : K) * x.coords ⟨2, by omega⟩) •
          FiliformWittAlg.basis K ⟨n - 1, by omega⟩ := by
  change (((FiliformWittAlg.coord K ⟨1, by omega⟩).smulRight
      (FiliformWittAlg.basis K ⟨n - 2, by omega⟩) +
      (((n - 2 : ℕ) : K) • FiliformWittAlg.coord K ⟨2, by omega⟩).smulRight
        (FiliformWittAlg.basis K ⟨n - 1, by omega⟩)) :
      FiliformWittAlg K n →ₗ[K] FiliformWittAlg K n) x = _
  simp

/-- **Example 3.8 (proper local derivation `Δ`)**: For `3 ≤ n`, the linear map sending
`e₃ ↦ (n - 2) eₙ` and `eᵢ ↦ 0` for `i ≠ 3` (`0`-indexed: `2 ↦ (n - 2) • basis (n - 1)`) is a
proper local Lie derivation of `FiliformWittAlg K n`. -/
@[expose] def filiformWittLocalDeriv (n : ℕ) (hn : 3 ≤ n) :
    FiliformWittAlg K n →ₗ[K] FiliformWittAlg K n :=
  (((n - 2 : ℕ) : K) • FiliformWittAlg.coord K ⟨2, by omega⟩).smulRight
    (FiliformWittAlg.basis K ⟨n - 1, by omega⟩)

omit [CharZero K] in
/-- Evaluation of `filiformWittLocalDeriv K n hn` on `x`. -/
@[simp] theorem filiformWittLocalDeriv_apply (n : ℕ) (hn : 3 ≤ n) (x : FiliformWittAlg K n) :
    filiformWittLocalDeriv K n hn x =
      (((n - 2 : ℕ) : K) * x.coords ⟨2, by omega⟩) •
        FiliformWittAlg.basis K ⟨n - 1, by omega⟩ := by
  change ((((n - 2 : ℕ) : K) • FiliformWittAlg.coord K ⟨2, by omega⟩).smulRight
    (FiliformWittAlg.basis K ⟨n - 1, by omega⟩)) x = _
  simp

/-- Verification that `filiformWittLocalDeriv K n hn` is a proper local Lie derivation for
`3 ≤ n` over a field `K` of characteristic zero. -/
theorem isProperLocalDerivation_filiformWittLocalDeriv (n : ℕ) (hn : 3 ≤ n) :
    LieDerivation.IsProperLocalDerivation (filiformWittLocalDeriv K n hn) := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  let idx2 : Fin n := ⟨2, by omega⟩
  let topIdx : Fin n := ⟨n - 1, by omega⟩
  have htop_center : FiliformWittAlg.basis K topIdx ∈
      LieAlgebra.center K (FiliformWittAlg K n) := by
    rw [LieModule.mem_maxTrivSubmodule]; intro y
    rw [FiliformWittAlg.eq_sum_smul_basis y, sum_lie]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_lie, FiliformWittAlg.bracket_basis_basis]
    split_ifs with hlt
    · exfalso; dsimp only [topIdx] at hlt; omega
    · exact smul_zero (y.coords i)
  have hne_zero :
      (((n - 2 : ℕ) : K) • (FiliformWittAlg.basis K topIdx : FiliformWittAlg K n)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun v ↦ v.coords topIdx) h0
    change ((n - 2 : ℕ) : K) * (FiliformWittAlg.basis K topIdx).coords topIdx = 0 at hc
    rw [FiliformWittAlg.basis_coords, Pi.single_eq_same, mul_one] at hc
    exact Nat.cast_ne_zero.mpr (by omega) hc
  have hrank : ∀ (x : FiliformWittAlg K n) (idx : Fin n), idx.1 < 2 → x.coords idx ≠ 0 →
      ∃ D : LieDerivation K (FiliformWittAlg K n) (FiliformWittAlg K n),
        filiformWittLocalDeriv K n hn x = D x := by
    intro x idx hidx hxidx
    let z : FiliformWittAlg K n :=
      (((n - 2 : ℕ) : K) * x.coords idx2 * (x.coords idx)⁻¹) • FiliformWittAlg.basis K topIdx
    refine ⟨LieDerivation.rankOne (FiliformWittAlg.coord K idx) z
      (fun y hy ↦ by
        rw [FiliformWittAlg.coord_apply]
        exact coords_eq_zero_of_mem_lcs K (by omega : 1 ≤ 1) hy hidx)
      (Submodule.smul_mem _ _ htop_center), ?_⟩
    rw [LieDerivation.rankOne_apply, filiformWittLocalDeriv_apply]
    change (((n - 2 : ℕ) : K) * x.coords idx2) • FiliformWittAlg.basis K topIdx = x.coords idx • z
    dsimp only [z]; rw [smul_smul, mul_left_comm, mul_inv_cancel₀ hxidx, mul_one]
  rw [LieDerivation.isProperLocalDerivation_iff]; refine ⟨?_, ?_⟩
  · rw [LieDerivation.isLocalDerivation_iff]; intro x
    by_cases hx0 : x.coords idx0 ≠ 0
    · exact hrank x idx0 (by dsimp only [idx0]; omega) hx0
    · push Not at hx0
      by_cases hx1 : x.coords idx1 ≠ 0
      · exact hrank x idx1 (by dsimp only [idx1]; omega) hx1
      · push Not at hx1
        refine ⟨filiformWittOuterDeriv K n hn, ?_⟩
        rw [filiformWittLocalDeriv_apply, filiformWittOuterDeriv_apply]
        have hx1' : x.coords ⟨1, by omega⟩ = 0 := hx1
        rw [hx1', zero_smul, zero_add]
  · rintro ⟨D, hD⟩
    have hDeq : ∀ y : FiliformWittAlg K n, D y = filiformWittLocalDeriv K n hn y :=
      fun y ↦ LinearMap.congr_fun hD y
    let e0 : FiliformWittAlg K n := FiliformWittAlg.basis K idx0
    let e1 : FiliformWittAlg K n := FiliformWittAlg.basis K idx1
    have hbr : ⁅e0, e1⁆ = FiliformWittAlg.basis K idx2 := by
      dsimp only [e0, e1]; rw [FiliformWittAlg.bracket_basis_basis]
      split_ifs with hlt
      · have hidx : (⟨idx0.1 + idx1.1 + 1, hlt⟩ : Fin n) = idx2 := by
          apply Fin.ext; rfl
        rw [hidx]; simp [idx0, idx1]
      · exfalso; dsimp only [idx0, idx1] at hlt; omega
    have hbasis_val : ∀ k : Fin n, filiformWittLocalDeriv K n hn (FiliformWittAlg.basis K k) =
        if k.1 = 2 then ((n - 2 : ℕ) : K) • FiliformWittAlg.basis K topIdx else 0 := by
      intro k; rw [filiformWittLocalDeriv_apply]
      change (((n - 2 : ℕ) : K) * (FiliformWittAlg.basis K k).coords idx2) •
          FiliformWittAlg.basis K topIdx = _
      rw [FiliformWittAlg.basis_coords]
      split_ifs with hk
      · have hk' : k = idx2 := Fin.ext hk; rw [hk', Pi.single_eq_same, mul_one]
      · have hne : k ≠ idx2 := fun h ↦ hk (congrArg Fin.val h)
        rw [Pi.single_eq_of_ne hne.symm, mul_zero, zero_smul]
    have hder := D.apply_lie_eq_add e0 e1
    rw [hDeq ⁅e0, e1⁆, hDeq e0, hDeq e1, hbr,
      hbasis_val idx2, hbasis_val idx0, hbasis_val idx1] at hder
    have h22 : idx2.1 = 2 := rfl
    have h02 : idx0.1 ≠ 2 := by dsimp only [idx0]; decide
    have h12 : idx1.1 ≠ 2 := by dsimp only [idx1]; decide
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h22 h), ite_eq_right_iff.mpr (fun h ↦ absurd h h02),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h12), zero_lie, lie_zero, add_zero] at hder
    exact hne_zero hder

/-- Over `ℂ`, `filiformWittLocalDeriv ℂ n hn` (`3 ≤ n`) is a proper local Lie derivation of
`FiliformWittAlg ℂ n`. -/
theorem isProperLocalDerivation_filiformWittLocalDeriv_complex (n : ℕ) (hn : 3 ≤ n) :
    LieDerivation.IsProperLocalDerivation (filiformWittLocalDeriv ℂ n hn) :=
  isProperLocalDerivation_filiformWittLocalDeriv ℂ n hn

end WittProperties

end FiliformWittExample

end Papers.arxiv_2405_04209
