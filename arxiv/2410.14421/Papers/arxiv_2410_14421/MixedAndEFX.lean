module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14421.Defs
public import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Mixed Manna EF1-Restoration and EFX-Restoration (Appendix B)

This file formalizes Appendix B of Chandramouleeswaran, Nimbhorkar, and Rathi
("Fair Division in a Variable Setting", arXiv:2410.14421):

- **Appendix B.1 (`sec:ef1_mixed_manna`)**: the `n = 4, m = 17` mixed-manna identical additive
  instance (`mixedMannaVal`, `mixedMannaAlloc`). We prove that `mixedMannaAlloc` is near-EF1 with
  agent `0` as the sole unhappy agent, has **no** pointwise envy-monotone valid transfer
  (`mixedManna_no_pointwise_valid_transfer`), and has **no** near-EF1-preserving transfer involving
  agent `0` that avoids increasing agent `0`'s maximum EF1-envy
  (`mixedManna_no_transfer_involving_unhappy`). We also record exact compiling witnesses clarifying
  the literal prose claim in Appendix B.1: transferring a `-1` chore from agent `2` to agent `1`
  reaches a `MixedIsEF1` allocation in 1 step (`mixedManna_transfer_reaches_isEF1`), and exchanging
  item `0` (`+3`) with item `2` (`+10`) between agents `0` and `1` reaches a `MixedIsEF1`
  allocation in 1 step while strictly decreasing `mixedEF1EnvyAmount` toward every other agent
  (`mixedManna_exchange_reaches_isEF1`).
- **Appendix B.2 (`sec:efx_restoration`)**:
  1. The `n = 2, m = 6` identical additive EFX dead-end instance (`efxDeadEndVal`,
     `efxDeadEndAlloc`), proving that no valid EFX transfer (`efxDeadEnd_no_valid_transfer`) and
     no valid EFX exchange (`efxDeadEnd_no_valid_exchange`) exist.
  2. The parameterized `n ≥ 2, m ≥ n` lower-bound family (`efxLowerBoundVal`, `efxLowerBoundAlloc`),
     proving that restoring EFX via arbitrary single-item transfers requires at least
     `(n - 1) * (m - n) / n` transfers (strictly: `(n - 1) * (m - n) + 1 ≤ n * k`,
     `efx_lower_bound_transfers`), and that for `m ≥ n + 2` no sequence of valid EFX transfers can
     ever restore EFX (`efx_lower_bound_not_restorable_via_valid_transfers`).
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Appendix B.1: Mixed Manna (`sec:ef1_mixed_manna`) -/

section MixedManna

/-- Item weights for the `n = 4, m = 17` mixed-manna instance of Appendix B.1 (`main.tex:827`):
`v(g₁) = 3, v(g₂) = -10, v(g₃) = 10, v(g₄..g₉) = -1, v(g₁₀) = 6, v(g₁₁..g₁₅) = -1, v(g₁₆) = -2,
v(g₁₇) = -1`. -/
@[expose] def mixedMannaWeight (g : Fin 17) : ℤ :=
  match g.val with
  | 0 => 3
  | 1 => -10
  | 2 => 10
  | 9 => 6
  | 15 => -2
  | _ => -1

/-- Identical mixed-manna additive valuation of Appendix B.1 (`main.tex:827`). -/
@[expose] def mixedMannaVal : MixedAdditiveValuation 17 ℤ :=
  ⟨mixedMannaWeight⟩

/-- Initial item-to-agent ownership for Appendix B.1 (`main.tex:829`):
`X₁ = {g₁, g₂}`, `X₂ = {g₃..g₉}`, `X₃ = {g₁₀..g₁₅}`, `X₄ = {g₁₆, g₁₇}`. -/
@[expose] def mixedMannaOwner (g : Fin 17) : Fin 4 :=
  if g.val < 2 then 0
  else if g.val < 9 then 1
  else if g.val < 15 then 2
  else 3

/-- Initial allocation `X` of Appendix B.1 (`main.tex:829`). -/
@[expose] def mixedMannaAlloc : BundleAllocation 4 17 :=
  BundleAllocation.ofAssignment mixedMannaOwner

/-- Pointwise valid single-item transfer for mixed manna: preserves `MixedIsNearEF1` and does not
increase `u`'s `mixedEF1EnvyAmount` toward any other agent. -/
@[expose] def MixedIsValidTransfer {n m : ℕ} (W : MixedAdditiveValuation m ℤ) (u : Fin n)
    (A B : BundleAllocation n m) : Prop :=
  MixedIsNearEF1 W u A ∧ IsSingleTransfer A B ∧ MixedIsNearEF1 W u B ∧
    ∀ j : Fin n, j ≠ u → mixedEF1EnvyAmount W B u j ≤ mixedEF1EnvyAmount W A u j

/-- `mixedMannaAlloc` is complete, near-EF1 with unhappy agent `0`, and not EF1 (agent `0`
EF1-envies agent `1` with `mixedEF1EnvyAmount = 1`). -/
theorem mixedManna_initial_properties :
    mixedMannaAlloc.IsComplete ∧
      MixedIsNearEF1 mixedMannaVal 0 mixedMannaAlloc ∧
      ¬ MixedIsEF1 mixedMannaVal mixedMannaAlloc ∧
      mixedEF1EnvyAmount mixedMannaVal mixedMannaAlloc 0 1 = 1 := by
  refine ⟨BundleAllocation.isComplete_ofAssignment _, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- Under pointwise envy-monotonicity (`MixedIsValidTransfer`), no single-item transfer exists from
`mixedMannaAlloc` (Appendix B.1, `main.tex:825-831`). -/
theorem mixedManna_no_pointwise_valid_transfer :
    ∀ B : BundleAllocation 4 17, ¬ MixedIsValidTransfer mixedMannaVal 0 mixedMannaAlloc B := by
  rintro B ⟨_, ⟨a, b, g, hg, hab, rfl⟩, hNearB, hEnvyLe⟩
  have hcheck :
      ∀ (a b : Fin 4) (g : Fin 17),
        (h : g ∈ mixedMannaAlloc.bundle a) → a ≠ b →
          ¬ (MixedIsNearEF1 mixedMannaVal 0 (mixedMannaAlloc.transferGood a b g h) ∧
              ∀ j : Fin 4, j ≠ 0 →
                mixedEF1EnvyAmount mixedMannaVal (mixedMannaAlloc.transferGood a b g h) 0 j ≤
                  mixedEF1EnvyAmount mixedMannaVal mixedMannaAlloc 0 j) := by
    decide
  exact hcheck a b g hg hab ⟨hNearB, hEnvyLe⟩

/-- Even if only maximum nonnegative EF1-envy is monitored (rather than pointwise envy toward all
agents), no single-item transfer involving the unhappy agent `0` preserves `MixedIsNearEF1`
without increasing agent `0`'s EF1-envy toward some agent. -/
theorem mixedManna_no_transfer_involving_unhappy :
    ∀ (a b : Fin 4) (g : Fin 17) (hg : g ∈ mixedMannaAlloc.bundle a),
      a ≠ b → (a = 0 ∨ b = 0) →
      ¬ (MixedIsNearEF1 mixedMannaVal 0 (mixedMannaAlloc.transferGood a b g hg) ∧
          ∀ j : Fin 4, j ≠ 0 →
            mixedEF1EnvyAmount mixedMannaVal (mixedMannaAlloc.transferGood a b g hg) 0 j ≤ 1) := by
  decide

/-- **Formalization note witness (Appendix B.1, `main.tex:831`)**: transferring chore `g₁₁`
(index `10`, value `-1`) from agent `2` (`X₃`) to agent `1` (`X₂`) reaches a `MixedIsEF1`
allocation in one single-item transfer (creating no new EF1-envy and reducing maximum EF1-envy
from `1` to `0`). -/
theorem mixedManna_transfer_reaches_isEF1 :
    ∃ B : BundleAllocation 4 17,
      IsSingleTransfer mixedMannaAlloc B ∧ MixedIsEF1 mixedMannaVal B := by
  refine ⟨mixedMannaAlloc.transferGood 2 1 ⟨10, by omega⟩ (by decide),
    ⟨2, 1, ⟨10, by omega⟩, by decide, by decide, rfl⟩, ?_⟩
  decide

/-- **Formalization note witness (Appendix B.1, `main.tex:831`)**: exchanging good `g₁` (index `0`,
value `+3`) of agent `0` (`X₁`) with good `g₃` (index `2`, value `+10`) of agent `1` (`X₂`)
reaches a `MixedIsEF1` allocation in one single-item exchange while strictly decreasing agent `0`'s
`mixedEF1EnvyAmount` toward every other agent. -/
theorem mixedManna_exchange_reaches_isEF1 :
    ∃ B : BundleAllocation 4 17,
      IsSingleExchange mixedMannaAlloc B ∧
      MixedIsEF1 mixedMannaVal B ∧
      ∀ j : Fin 4, j ≠ 0 →
        mixedEF1EnvyAmount mixedMannaVal B 0 j <
          mixedEF1EnvyAmount mixedMannaVal mixedMannaAlloc 0 j := by
  refine ⟨exchangeGood mixedMannaAlloc 0 1 (by decide) ⟨0, by omega⟩ (by decide)
      ⟨2, by omega⟩ (by decide),
    ⟨0, 1, by decide, ⟨0, by omega⟩, by decide, ⟨2, by omega⟩, by decide, rfl⟩, ?_, ?_⟩
  · decide
  · decide

end MixedManna

/-! ### Appendix B.2: EFX-Restoration (`sec:efx_restoration`) -/

section EFXDeadEnd

/-- Identical additive valuation for the `n = 2, m = 6` EFX dead-end instance (`main.tex:839`):
`v(g₁) = v(g₂) = v(g₃) = v(g₄) = 1` and `v(g₅) = v(g₆) = 6`. -/
@[expose] def efxDeadEndVal : AdditiveValuation 2 6 ℤ where
  weight _ g := if g.val < 4 then 1 else 6
  weight_nonneg _ g := by split_ifs <;> omega

/-- Initial item-to-agent assignment for the `n = 2, m = 6` EFX dead-end (`main.tex:839`):
`X₁ = {g₁, g₂, g₃, g₄}` and `X₂ = {g₅, g₆}`. -/
@[expose] def efxDeadEndOwner (g : Fin 6) : Fin 2 :=
  if g.val < 4 then 0 else 1

/-- Initial allocation `X` for the `n = 2, m = 6` EFX dead-end (`main.tex:839`). -/
@[expose] def efxDeadEndAlloc : BundleAllocation 2 6 :=
  BundleAllocation.ofAssignment efxDeadEndOwner

/-- `efxDeadEndAlloc` is complete, near-EFX with unhappy agent `0`, and not EFX. -/
theorem efxDeadEnd_initial_properties :
    efxDeadEndAlloc.IsComplete ∧
      IsNearEFX efxDeadEndVal.toMonotoneValuation 0 efxDeadEndAlloc ∧
      ¬ efxDeadEndVal.toMonotoneValuation.IsEFX efxDeadEndAlloc := by
  refine ⟨BundleAllocation.isComplete_ofAssignment _, ?_, ?_⟩
  · decide
  · rw [isEFX_iff_not_efxEnvies]; decide

/-- **Appendix B.2, Example 1 (`main.tex:837-841`)**: no valid EFX transfer exists from
`efxDeadEndAlloc`. -/
theorem efxDeadEnd_no_valid_transfer :
    ∀ B : BundleAllocation 2 6,
      ¬ IsValidEFXTransfer efxDeadEndVal.toMonotoneValuation 0 efxDeadEndAlloc B := by
  rintro B ⟨_, ⟨a, b, g, hg, hab, rfl⟩, hNearB, hEnvyLe⟩
  have hcheck :
      ∀ (a b : Fin 2) (g : Fin 6) (h : g ∈ efxDeadEndAlloc.bundle a), a ≠ b →
        ¬ (IsNearEFX efxDeadEndVal.toMonotoneValuation 0 (efxDeadEndAlloc.transferGood a b g h) ∧
            ∀ j : Fin 2, j ≠ 0 →
              efxEnvyAmount efxDeadEndVal.toMonotoneValuation
                  (efxDeadEndAlloc.transferGood a b g h) 0 j ≤
                efxEnvyAmount efxDeadEndVal.toMonotoneValuation efxDeadEndAlloc 0 j) := by
    decide
  exact hcheck a b g hg hab ⟨hNearB, hEnvyLe⟩

/-- **Appendix B.2, Example 1 (`main.tex:837-841`)**: no valid EFX exchange exists from
`efxDeadEndAlloc`. -/
theorem efxDeadEnd_no_valid_exchange :
    ∀ B : BundleAllocation 2 6,
      ¬ IsValidEFXExchange efxDeadEndVal.toMonotoneValuation 0 efxDeadEndAlloc B := by
  rintro B ⟨_, ⟨a, b, hab, ga, hga, gb, hgb, rfl⟩, hNearB, hEnvyLe⟩
  have hcheck :
      ∀ (a b : Fin 2) (hab : a ≠ b) (ga gb : Fin 6)
        (hga : ga ∈ efxDeadEndAlloc.bundle a) (hgb : gb ∈ efxDeadEndAlloc.bundle b),
        ¬ (IsNearEFX efxDeadEndVal.toMonotoneValuation 0
              (exchangeGood efxDeadEndAlloc a b hab ga hga gb hgb) ∧
            ∀ j : Fin 2, j ≠ 0 →
              efxEnvyAmount efxDeadEndVal.toMonotoneValuation
                  (exchangeGood efxDeadEndAlloc a b hab ga hga gb hgb) 0 j ≤
                efxEnvyAmount efxDeadEndVal.toMonotoneValuation efxDeadEndAlloc 0 j) := by
    decide
  exact hcheck a b hab ga gb hga hgb ⟨hNearB, hEnvyLe⟩

end EFXDeadEnd

section EFXLowerBound

/-- Identical additive valuation for the parameterized EFX transfer lower bound
(`main.tex:843-847`): items `0..m-n-1` have value `1` ("small"), and items `m-n..m-1` have value
`m - n + 1` ("big"). -/
@[expose] def efxLowerBoundVal (n m : ℕ) : AdditiveValuation n m ℤ where
  weight _ g := if g.val < m - n then 1 else (m - n + 1 : ℕ)
  weight_nonneg _ g := by split_ifs <;> omega

/-- Initial item-to-agent assignment for the parameterized EFX lower bound (`main.tex:845`):
agent `0` receives all `m - n` small items, agent `1` receives the first two big items, and each
agent `i ≥ 2` receives one big item. -/
@[expose] def efxLowerBoundOwner (n m : ℕ) (hn : 2 ≤ n) (g : Fin m) : Fin n :=
  if g.val < m - n then ⟨0, by omega⟩
  else if g.val < m - n + 2 then ⟨1, by omega⟩
  else ⟨g.val - (m - n), by omega⟩

/-- Initial allocation `X` for the parameterized EFX lower bound (`main.tex:845`). -/
@[expose] def efxLowerBoundAlloc (n m : ℕ) (hn : 2 ≤ n) : BundleAllocation n m :=
  BundleAllocation.ofAssignment (efxLowerBoundOwner n m hn)

private def efxSmallSet (n m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun g : Fin m => g.val < m - n

private def efxBigSet (n m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun g : Fin m => m - n ≤ g.val

private theorem efxSmallSet_card (n m : ℕ) (hnm : n ≤ m) :
    (efxSmallSet n m).card = m - n := by
  have hbij : Finset.card (efxSmallSet n m) = Finset.card (Finset.univ : Finset (Fin (m - n))) := by
    refine Finset.card_bij (fun g hg => ⟨g.val, (Finset.mem_filter.1 hg).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun x _ => ⟨⟨x.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.isLt⟩,
        Fin.ext rfl⟩)
  simpa using hbij

private theorem efxBigSet_card (n m : ℕ) (hnm : n ≤ m) :
    (efxBigSet n m).card = n := by
  have hdisj : Disjoint (efxSmallSet n m) (efxBigSet n m) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    have := (Finset.mem_filter.1 h1).2
    have := (Finset.mem_filter.1 h2).2
    omega
  have hunion : efxSmallSet n m ∪ efxBigSet n m = Finset.univ := by
    ext g; simp only [efxSmallSet, efxBigSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]; omega
  have hcard : (efxSmallSet n m).card + (efxBigSet n m).card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hs := efxSmallSet_card n m hnm
  omega

private theorem efxLowerBoundVal_bundleVal (n m : ℕ) (i : Fin n) (S : Finset (Fin m)) :
    (efxLowerBoundVal n m).bundleVal i S =
      ((S ∩ efxSmallSet n m).card : ℤ) +
        ((S ∩ efxBigSet n m).card : ℤ) * ((m - n + 1 : ℕ) : ℤ) := by
  unfold AdditiveValuation.bundleVal
  have hdisj : Disjoint (S ∩ efxSmallSet n m) (S ∩ efxBigSet n m) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    have := (Finset.mem_filter.1 (Finset.mem_inter.1 h1).2).2
    have := (Finset.mem_filter.1 (Finset.mem_inter.1 h2).2).2
    omega
  have hunion : (S ∩ efxSmallSet n m) ∪ (S ∩ efxBigSet n m) = S := by
    ext g
    simp only [efxSmallSet, efxBigSet, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : g.val < m - n
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
  conv_lhs => rw [← hunion, Finset.sum_union hdisj]
  have h1 : ∑ g ∈ S ∩ efxSmallSet n m, (efxLowerBoundVal n m).weight i g =
      ((S ∩ efxSmallSet n m).card : ℤ) := by
    have hc : ∀ g ∈ S ∩ efxSmallSet n m, (efxLowerBoundVal n m).weight i g = 1 := by
      intro g hg
      have hlt := (Finset.mem_filter.1 (Finset.mem_inter.1 hg).2).2
      simp [efxLowerBoundVal, hlt]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : ∑ g ∈ S ∩ efxBigSet n m, (efxLowerBoundVal n m).weight i g =
      ((S ∩ efxBigSet n m).card : ℤ) * ((m - n + 1 : ℕ) : ℤ) := by
    have hc : ∀ g ∈ S ∩ efxBigSet n m,
        (efxLowerBoundVal n m).weight i g = ((m - n + 1 : ℕ) : ℤ) := by
      intro g hg
      have hge := (Finset.mem_filter.1 (Finset.mem_inter.1 hg).2).2
      simp only [efxLowerBoundVal]
      rw [ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]

private theorem efxLowerBoundAlloc_bundle0 (n m : ℕ) (hn : 2 ≤ n) :
    (efxLowerBoundAlloc n m hn).bundle ⟨0, by omega⟩ = efxSmallSet n m := by
  ext g
  simp only [efxLowerBoundAlloc, BundleAllocation.mem_ofAssignment, efxLowerBoundOwner,
    efxSmallSet, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h1 h2
  · simp [h1]
  · constructor
    · intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
    · intro hlt; exact absurd hlt h1
  · constructor
    · intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
    · intro hlt; exact absurd hlt h1

private theorem efxLowerBoundAlloc_bundle1 (n m : ℕ) (hn : 2 ≤ n) (hnm : n ≤ m) :
    (efxLowerBoundAlloc n m hn).bundle ⟨1, by omega⟩ =
      {⟨m - n, by omega⟩, ⟨m - n + 1, by omega⟩} := by
  ext g
  simp only [efxLowerBoundAlloc, BundleAllocation.mem_ofAssignment, efxLowerBoundOwner,
    Finset.mem_insert, Finset.mem_singleton]
  split_ifs with h1 h2
  · constructor
    · intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
    · rintro (rfl | rfl) <;> dsimp at h1 <;> omega
  · constructor
    · intro _
      by_cases h0 : g.val = m - n
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (by dsimp; omega))
    · intro _; rfl
  · constructor
    · intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
    · rintro (rfl | rfl) <;> dsimp at h2 <;> omega

private theorem efxLowerBoundAlloc_bundle_ge2 (n m : ℕ) (hn : 2 ≤ n) (hnm : n ≤ m)
    (i : Fin n) (hi : 2 ≤ i.val) :
    (efxLowerBoundAlloc n m hn).bundle i = {⟨m - n + i.val, by omega⟩} := by
  ext g
  simp only [efxLowerBoundAlloc, BundleAllocation.mem_ofAssignment, efxLowerBoundOwner,
    Finset.mem_singleton]
  split_ifs with h1 h2
  · constructor
    · intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
    · rintro rfl; dsimp at h1; omega
  · constructor
    · intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
    · rintro rfl; dsimp at h2; omega
  · constructor
    · intro hEq; have := congrArg Fin.val hEq; dsimp at this; exact Fin.ext (by dsimp; omega)
    · rintro rfl; exact Fin.ext (by dsimp; omega)

/-- The parameterized EFX lower-bound allocation `efxLowerBoundAlloc` is complete, near-EFX with
unhappy agent `0`, and not EFX for all `n ≥ 2` and `m ≥ n`. -/
theorem efxLowerBound_initial_properties (n m : ℕ) (hn : 2 ≤ n) (hnm : n ≤ m) :
    (efxLowerBoundAlloc n m hn).IsComplete ∧
      IsNearEFX (efxLowerBoundVal n m).toMonotoneValuation ⟨0, by omega⟩
        (efxLowerBoundAlloc n m hn) ∧
      ¬ (efxLowerBoundVal n m).toMonotoneValuation.IsEFX (efxLowerBoundAlloc n m hn) := by
  let V := (efxLowerBoundVal n m).toMonotoneValuation
  let X := efxLowerBoundAlloc n m hn
  have hval0 : (efxLowerBoundVal n m).bundleVal ⟨0, by omega⟩ (X.bundle ⟨0, by omega⟩) =
      (m - n : ℕ) := by
    rw [efxLowerBoundVal_bundleVal, efxLowerBoundAlloc_bundle0]
    have h1 : efxSmallSet n m ∩ efxSmallSet n m = efxSmallSet n m := Finset.inter_self _
    have h2 : efxSmallSet n m ∩ efxBigSet n m = ∅ := by
      ext g; simp only [efxSmallSet, efxBigSet, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
    rw [h1, h2, efxSmallSet_card n m hnm, Finset.card_empty]
    simp
  have hval1 (a : Fin n) :
      (efxLowerBoundVal n m).bundleVal a (X.bundle ⟨1, by omega⟩) =
        2 * ((m - n + 1 : ℕ) : ℤ) := by
    rw [efxLowerBoundAlloc_bundle1 n m hn hnm, AdditiveValuation.bundleVal,
      Finset.sum_pair (by intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega)]
    simp only [efxLowerBoundVal, ite_eq_right (show ¬ m - n < m - n by omega),
      ite_eq_right (show ¬ m - n + 1 < m - n by omega)]
    ring
  have hval_ge2 (a i : Fin n) (hi : 2 ≤ i.val) :
      (efxLowerBoundVal n m).bundleVal a (X.bundle i) = ((m - n + 1 : ℕ) : ℤ) := by
    rw [efxLowerBoundAlloc_bundle_ge2 n m hn hnm i hi, AdditiveValuation.bundleVal,
      Finset.sum_singleton]
    simp only [efxLowerBoundVal, ite_eq_right (show ¬ m - n + i.val < m - n by omega)]
  refine ⟨BundleAllocation.isComplete_ofAssignment _, ?_, ?_⟩
  · intro i hi0 j ⟨g, hg, hlt⟩
    have hi_pos : 1 ≤ i.val := by
      by_contra h0; exact hi0 (Fin.ext (by dsimp; omega))
    have hvi : ((m - n + 1 : ℕ) : ℤ) ≤ (efxLowerBoundVal n m).bundleVal i (X.bundle i) := by
      by_cases hi1 : i.val = 1
      · have hEq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hEq, hval1]; omega
      · rw [hval_ge2 i i (by omega)]
    have hvj : (efxLowerBoundVal n m).bundleVal i (X.bundle j \ {g}) ≤ ((m - n + 1 : ℕ) : ℤ) := by
      by_cases hj0 : j.val = 0
      · have hEq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hsub : (efxLowerBoundVal n m).bundleVal i (X.bundle j \ {g}) ≤
            (efxLowerBoundVal n m).bundleVal i (X.bundle j) := by
          simpa [AdditiveValuation.toMonotoneValuation_val] using
            (efxLowerBoundVal n m).toMonotoneValuation.mono i (Finset.sdiff_subset (s := X.bundle j)
              (t := {g}))
        have hsame : (efxLowerBoundVal n m).bundleVal i (X.bundle ⟨0, by omega⟩) =
            (efxLowerBoundVal n m).bundleVal ⟨0, by omega⟩ (X.bundle ⟨0, by omega⟩) := by
          simp [AdditiveValuation.bundleVal, efxLowerBoundVal]
        rw [hEq] at hsub ⊢
        rw [hsame, hval0] at hsub
        omega
      · by_cases hj1 : j.val = 1
        · have hEq : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hEq] at hg ⊢
          have hpair := efxLowerBoundAlloc_bundle1 n m hn hnm
          have hsum := Finset.sum_sdiff (s₁ := {g}) (s₂ := X.bundle ⟨1, by omega⟩)
            (f := (efxLowerBoundVal n m).weight i) (Finset.singleton_subset_iff.2 hg)
          rw [Finset.sum_singleton] at hsum
          have hwg : (efxLowerBoundVal n m).weight i g = ((m - n + 1 : ℕ) : ℤ) := by
            rw [hpair] at hg
            rcases Finset.mem_insert.1 hg with rfl | hg2
            · simp only [efxLowerBoundVal, ite_eq_right (show ¬ m - n < m - n by omega)]
            · rw [Finset.mem_singleton.1 hg2]
              simp only [efxLowerBoundVal, ite_eq_right (show ¬ m - n + 1 < m - n by omega)]
          have htot : ∑ x ∈ X.bundle ⟨1, by omega⟩, (efxLowerBoundVal n m).weight i x =
              2 * ((m - n + 1 : ℕ) : ℤ) := hval1 i
          dsimp [AdditiveValuation.bundleVal]
          omega
        · have hsub : (efxLowerBoundVal n m).bundleVal i (X.bundle j \ {g}) ≤
              (efxLowerBoundVal n m).bundleVal i (X.bundle j) := by
            simpa [AdditiveValuation.toMonotoneValuation_val] using
              (efxLowerBoundVal n m).toMonotoneValuation.mono i
                (Finset.sdiff_subset (s := X.bundle j) (t := {g}))
          rw [hval_ge2 i j (by omega)] at hsub
          exact hsub
    simp only [AdditiveValuation.toMonotoneValuation_val] at hlt
    dsimp only [X] at hvi hvj
    omega
  · rw [isEFX_iff_not_efxEnvies]
    intro hAll
    apply hAll ⟨0, by omega⟩ ⟨1, by omega⟩
    let g0 : Fin m := ⟨m - n, by omega⟩
    have hg0 : g0 ∈ X.bundle ⟨1, by omega⟩ := by
      rw [efxLowerBoundAlloc_bundle1 n m hn hnm]
      exact Finset.mem_insert_self _ _
    refine ⟨g0, hg0, ?_⟩
    simp only [AdditiveValuation.toMonotoneValuation_val]
    have hsum := Finset.sum_sdiff (s₁ := {g0}) (s₂ := X.bundle ⟨1, by omega⟩)
      (f := (efxLowerBoundVal n m).weight ⟨0, by omega⟩) (Finset.singleton_subset_iff.2 hg0)
    rw [Finset.sum_singleton] at hsum
    have hwg0 : (efxLowerBoundVal n m).weight ⟨0, by omega⟩ g0 = ((m - n + 1 : ℕ) : ℤ) := by
      simp only [efxLowerBoundVal, g0, ite_eq_right (show ¬ m - n < m - n by omega)]
    have htot := hval1 ⟨0, by omega⟩
    dsimp only [X, AdditiveValuation.bundleVal] at hval0 hsum htot ⊢
    omega

private theorem efx_complete_big_sum {n m : ℕ} {Y : BundleAllocation n m} (hComp : Y.IsComplete)
    (hnm : n ≤ m) :
    ∑ i : Fin n, (Y.bundle i ∩ efxBigSet n m).card = n := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i => Y.bundle i ∩ efxBigSet n m) := by
    intro i _ j _ hij
    exact (Y.pairwiseDisjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_biUnion hdisj]
  have hunion : Finset.univ.biUnion (fun i : Fin n => Y.bundle i ∩ efxBigSet n m) =
      efxBigSet n m := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, hg⟩; exact hg
    · intro hg
      obtain ⟨i, hi⟩ := hComp g
      exact ⟨i, hi, hg⟩
  rw [hunion, efxBigSet_card n m hnm]

private theorem efx_complete_small_sum {n m : ℕ} {Y : BundleAllocation n m} (hComp : Y.IsComplete)
    (hnm : n ≤ m) :
    ∑ i : Fin n, (Y.bundle i ∩ efxSmallSet n m).card = m - n := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i => Y.bundle i ∩ efxSmallSet n m) := by
    intro i _ j _ hij
    exact (Y.pairwiseDisjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_biUnion hdisj]
  have hunion : Finset.univ.biUnion (fun i : Fin n => Y.bundle i ∩ efxSmallSet n m) =
      efxSmallSet n m := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, hg⟩; exact hg
    · intro hg
      obtain ⟨i, hi⟩ := hComp g
      exact ⟨i, hi, hg⟩
  rw [hunion, efxSmallSet_card n m hnm]

private theorem stepPath_singleTransfer_isComplete {n m k : ℕ} {A Y : BundleAllocation n m}
    (hComp : A.IsComplete) (hPath : StepPath IsSingleTransfer k A Y) : Y.IsComplete := by
  induction hPath with
  | zero _ => exact hComp
  | tail _ hstep ih => exact hstep.isComplete (ih hComp)

/-- Every EFX complete allocation for `efxLowerBoundVal n m` gives each agent exactly one big item
and balances the small items to within `1`. -/
private theorem efxLowerBound_efx_structure {n m : ℕ} (hnm : n ≤ m)
    {Y : BundleAllocation n m} (hComp : Y.IsComplete)
    (hEFX : (efxLowerBoundVal n m).toMonotoneValuation.IsEFX Y) :
    (∀ i : Fin n, (Y.bundle i ∩ efxBigSet n m).card = 1) ∧
      ∀ i j : Fin n,
        (Y.bundle j ∩ efxSmallSet n m).card ≤ (Y.bundle i ∩ efxSmallSet n m).card + 1 := by
  have hsumB := efx_complete_big_sum hComp hnm
  have hbig_le1 : ∀ j : Fin n, (Y.bundle j ∩ efxBigSet n m).card ≤ 1 := by
    intro j
    by_contra hgt
    push Not at hgt
    -- Since `∑_i b_i = n` and `b_j ≥ 2`, some `i` must have `b_i = 0`.
    have hex0 : ∃ i : Fin n, (Y.bundle i ∩ efxBigSet n m).card = 0 := by
      by_contra hall
      push Not at hall
      have hge : ∑ i : Fin n, (if i = j then 2 else 1) ≤
          ∑ i : Fin n, (Y.bundle i ∩ efxBigSet n m).card := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with hij
        · subst hij; omega
        · have := hall i; omega
      have hsum_lhs : ∑ i : Fin n, (if i = j then 2 else 1) = n + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_eq_left rfl,
          Finset.sum_congr rfl (fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk)),
          Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        have : 1 ≤ n := Fin.pos j
        omega
      omega
    obtain ⟨i, hi0⟩ := hex0
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (Y.bundle j ∩ efxBigSet n m).card by omega)
    have hgY : g ∈ Y.bundle j := (Finset.mem_inter.1 hg).1
    have hnot := (isEFX_iff_not_efxEnvies _ _).1 hEFX i j
    apply hnot
    refine ⟨g, hgY, ?_⟩
    simp only [AdditiveValuation.toMonotoneValuation_val]
    rw [efxLowerBoundVal_bundleVal, efxLowerBoundVal_bundleVal, hi0]
    have hsi_le : (Y.bundle i ∩ efxSmallSet n m).card ≤ m - n := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Y.bundle i)
        (s₂ := efxSmallSet n m))
      rwa [efxSmallSet_card n m hnm] at this
    have hbj_rem : 1 ≤ ((Y.bundle j \ {g}) ∩ efxBigSet n m).card := by
      have hsub : (Y.bundle j ∩ efxBigSet n m) \ {g} ⊆ (Y.bundle j \ {g}) ∩ efxBigSet n m := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton] at hx ⊢
        exact ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg),
        Finset.card_singleton] at hcard
      omega
    have hmul : ((m - n + 1 : ℕ) : ℤ) ≤
        (((Y.bundle j \ {g}) ∩ efxBigSet n m).card : ℤ) * ((m - n + 1 : ℕ) : ℤ) := by
      have hnat : (m - n + 1) ≤ ((Y.bundle j \ {g}) ∩ efxBigSet n m).card * (m - n + 1) := by
        simpa using Nat.mul_le_mul_right (m - n + 1) hbj_rem
      exact_mod_cast hnat
    omega
  have hbig_eq1 : ∀ i : Fin n, (Y.bundle i ∩ efxBigSet n m).card = 1 := by
    intro i
    by_contra hne
    have h0 : (Y.bundle i ∩ efxBigSet n m).card = 0 := by have := hbig_le1 i; omega
    have hle : ∑ k : Fin n, (Y.bundle k ∩ efxBigSet n m).card ≤
        ∑ k : Fin n, (if k = i then 0 else 1) := by
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with hki
      · subst hki; omega
      · exact hbig_le1 k
    have hsum_rhs : ∑ k : Fin n, (if k = i then 0 else 1) = n - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add,
        Finset.sum_congr rfl (fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk)),
        Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have : 1 ≤ n := Fin.pos i
    omega
  refine ⟨hbig_eq1, fun i j => ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (Y.bundle j ∩ efxSmallSet n m).card by omega)
  have hgY : g ∈ Y.bundle j := (Finset.mem_inter.1 hg).1
  have hgSmall : g ∈ efxSmallSet n m := (Finset.mem_inter.1 hg).2
  have hgNotBig : g ∉ efxBigSet n m := by
    intro hB
    have := (Finset.mem_filter.1 hgSmall).2
    have := (Finset.mem_filter.1 hB).2
    omega
  have hnot := (isEFX_iff_not_efxEnvies _ _).1 hEFX i j
  apply hnot
  refine ⟨g, hgY, ?_⟩
  simp only [AdditiveValuation.toMonotoneValuation_val]
  rw [efxLowerBoundVal_bundleVal, efxLowerBoundVal_bundleVal, hbig_eq1 i]
  have hbig_same : (Y.bundle j \ {g}) ∩ efxBigSet n m = Y.bundle j ∩ efxBigSet n m := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hx, _⟩, hb⟩ => ⟨hx, hb⟩,
      fun ⟨hx, hb⟩ => ⟨⟨hx, fun hEq => hgNotBig (hEq ▸ hb)⟩, hb⟩⟩
  have hsmall_rem : ((Y.bundle j \ {g}) ∩ efxSmallSet n m).card =
      (Y.bundle j ∩ efxSmallSet n m).card - 1 := by
    have hEq : (Y.bundle j \ {g}) ∩ efxSmallSet n m = (Y.bundle j ∩ efxSmallSet n m) \ {g} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]; tauto
    rw [hEq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg), Finset.card_singleton]
  rw [hbig_same, hbig_eq1 j, hsmall_rem]
  omega

/-- Each single-item transfer changes the symmetric difference of any single agent `u`'s bundle
against a fixed target `Y` by at most `1`. -/
private theorem singleTransfer_symmDiff_step {n m : ℕ} (u : Fin n) {A B Y : BundleAllocation n m}
    (hStep : IsSingleTransfer A B) :
    (A.bundle u \ Y.bundle u).card + (Y.bundle u \ A.bundle u).card ≤
      (B.bundle u \ Y.bundle u).card + (Y.bundle u \ B.bundle u).card + 1 := by
  obtain ⟨a, b, g, hg, hab, rfl⟩ := hStep
  rcases eq_or_ne u a with rfl | hua
  · rw [BundleAllocation.transferGood_bundle_source A g hg hab]
    have h1 : (A.bundle u \ Y.bundle u).card ≤
        ((A.bundle u \ {g}) \ Y.bundle u).card + 1 := by
      have hsub : A.bundle u \ Y.bundle u ⊆ insert g ((A.bundle u \ {g}) \ Y.bundle u) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hx ⊢
        by_cases hxg : x = g
        · exact Or.inl hxg
        · exact Or.inr ⟨⟨hx.1, hxg⟩, hx.2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h2 : (Y.bundle u \ A.bundle u).card ≤ (Y.bundle u \ (A.bundle u \ {g})).card := by
      refine Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_sdiff] at hx ⊢
      exact ⟨hx.1, fun h => hx.2 h.1⟩
    omega
  · rcases eq_or_ne u b with rfl | hub
    · rw [BundleAllocation.transferGood_bundle_target]
      have h1 : (A.bundle u \ Y.bundle u).card ≤ (insert g (A.bundle u) \ Y.bundle u).card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
        exact ⟨Or.inr hx.1, hx.2⟩
      have h2 : (Y.bundle u \ A.bundle u).card ≤
          (Y.bundle u \ insert g (A.bundle u)).card + 1 := by
        have hsub : Y.bundle u \ A.bundle u ⊆ insert g (Y.bundle u \ insert g (A.bundle u)) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_sdiff] at hx ⊢
          by_cases hxg : x = g
          · exact Or.inl hxg
          · exact Or.inr ⟨hx.1, by
              rintro (rfl | h)
              · exact hxg rfl
              · exact hx.2 h⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
    · rw [BundleAllocation.transferGood_bundle_other A g hg hub hua]
      omega

/-- **Appendix B.2, Example 2 (`main.tex:843-847`)**: for every `n ≥ 2` and `m ≥ n`, any sequence
of `k` arbitrary single-item transfers (even without maintaining near-EFX) from
`efxLowerBoundAlloc n m hn` to an EFX allocation `Y` requires at least
`(n - 1) * (m - n) / n` transfers — strictly `(n - 1) * (m - n) + 1 ≤ n * k`. -/
theorem efx_lower_bound_transfers (n m : ℕ) (hn : 2 ≤ n) (hnm : n ≤ m)
    {k : ℕ} {Y : BundleAllocation n m}
    (hPath : StepPath IsSingleTransfer k (efxLowerBoundAlloc n m hn) Y)
    (hEFX : (efxLowerBoundVal n m).toMonotoneValuation.IsEFX Y) :
    (n - 1) * (m - n) + 1 ≤ n * k := by
  let u₀ : Fin n := ⟨0, by omega⟩
  have hCompY : Y.IsComplete :=
    stepPath_singleTransfer_isComplete (BundleAllocation.isComplete_ofAssignment _) hPath
  obtain ⟨hBig1, hSmallBal⟩ := efxLowerBound_efx_structure hnm hCompY hEFX
  -- Induct cleanly along `hPath` to bound `symmDiff(A_0, Y_0) ≤ k`.
  have hSymm : ∀ {r : ℕ} {A B : BundleAllocation n m},
      StepPath IsSingleTransfer r A B →
      (A.bundle u₀ \ B.bundle u₀).card + (B.bundle u₀ \ A.bundle u₀).card ≤ r := by
    intro r A B hp
    induction hp with
    | zero _ => simp
    | @tail t A' M N _ hstep ih =>
      have hstep' : (M.bundle u₀ \ N.bundle u₀).card + (N.bundle u₀ \ M.bundle u₀).card ≤ 1 := by
        simpa using singleTransfer_symmDiff_step u₀ (Y := N) hstep
      have htri1 : (A'.bundle u₀ \ N.bundle u₀).card ≤
          (A'.bundle u₀ \ M.bundle u₀).card + (M.bundle u₀ \ N.bundle u₀).card := by
        have hsub : A'.bundle u₀ \ N.bundle u₀ ⊆
            (A'.bundle u₀ \ M.bundle u₀) ∪ (M.bundle u₀ \ N.bundle u₀) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
          by_cases hxM : x ∈ M.bundle u₀
          · exact Or.inr ⟨hxM, hx.2⟩
          · exact Or.inl ⟨hx.1, hxM⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have htri2 : (N.bundle u₀ \ A'.bundle u₀).card ≤
          (N.bundle u₀ \ M.bundle u₀).card + (M.bundle u₀ \ A'.bundle u₀).card := by
        have hsub : N.bundle u₀ \ A'.bundle u₀ ⊆
            (N.bundle u₀ \ M.bundle u₀) ∪ (M.bundle u₀ \ A'.bundle u₀) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
          by_cases hxM : x ∈ M.bundle u₀
          · exact Or.inr ⟨hxM, hx.2⟩
          · exact Or.inl ⟨hx.1, hxM⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
  have hk_ge := hSymm hPath
  have hX0 : (efxLowerBoundAlloc n m hn).bundle u₀ = efxSmallSet n m :=
    efxLowerBoundAlloc_bundle0 n m hn
  rw [hX0] at hk_ge
  -- Lower bound `(efxSmallSet n m \ Y.bundle u₀).card` and `(Y.bundle u₀ \ efxSmallSet n m).card`.
  have hSmallLost : (efxSmallSet n m \ Y.bundle u₀).card =
      (m - n) - (Y.bundle u₀ ∩ efxSmallSet n m).card := by
    have hEq : efxSmallSet n m \ Y.bundle u₀ =
        efxSmallSet n m \ (Y.bundle u₀ ∩ efxSmallSet n m) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hEq, Finset.card_sdiff_of_subset Finset.inter_subset_right, efxSmallSet_card n m hnm]
  have hBigGain : 1 ≤ (Y.bundle u₀ \ efxSmallSet n m).card := by
    have hsub : Y.bundle u₀ ∩ efxBigSet n m ⊆ Y.bundle u₀ \ efxSmallSet n m := by
      intro g hg
      have hgY := (Finset.mem_inter.1 hg).1
      have hgB := (Finset.mem_filter.1 (Finset.mem_inter.1 hg).2).2
      refine Finset.mem_sdiff.2 ⟨hgY, fun hS => ?_⟩
      have := (Finset.mem_filter.1 hS).2
      omega
    have := Finset.card_le_card hsub
    rw [hBig1 u₀] at this
    exact this
  -- Upper bound `s₀ = (Y.bundle u₀ ∩ efxSmallSet n m).card` via `s₀ ≤ s_j + 1` for all `j ≠ u₀`.
  set s₀ := (Y.bundle u₀ ∩ efxSmallSet n m).card
  have hs0_le : s₀ ≤ m - n := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Y.bundle u₀)
      (s₂ := efxSmallSet n m))
    rwa [efxSmallSet_card n m hnm] at this
  have hsumS := efx_complete_small_sum hCompY hnm
  have hbound_s0 : n * s₀ ≤ (m - n) + (n - 1) := by
    have hle : ∑ j : Fin n, (if j = u₀ then s₀ else s₀ - 1) ≤
        ∑ j : Fin n, (Y.bundle j ∩ efxSmallSet n m).card := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hju
      · subst hju; exact le_rfl
      · have := hSmallBal j u₀; omega
    by_cases hs0_pos : s₀ = 0
    · rw [hs0_pos, mul_zero]; omega
    · have hlhs : ∑ j : Fin n, (if j = u₀ then s₀ else s₀ - 1) = n * s₀ - (n - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀), ite_eq_left rfl,
          Finset.sum_congr rfl (fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk)),
          Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_fin]
        have h1 : (n - 1) * (s₀ - 1) + (n - 1) = (n - 1) * s₀ := by
          have : (s₀ - 1) + 1 = s₀ := by omega
          calc (n - 1) * (s₀ - 1) + (n - 1) = (n - 1) * ((s₀ - 1) + 1) := by ring
            _ = (n - 1) * s₀ := by rw [this]
        have h2 : s₀ + (n - 1) * s₀ = n * s₀ := by
          have : 1 + (n - 1) = n := by omega
          calc s₀ + (n - 1) * s₀ = (1 + (n - 1)) * s₀ := by ring
            _ = n * s₀ := by rw [this]
        omega
      omega
  have hk_bound : (m - n) - s₀ + 1 ≤ k := by omega
  have hmul_k : n * ((m - n) - s₀ + 1) ≤ n * k := Nat.mul_le_mul_left n hk_bound
  have halg : n * ((m - n) - s₀ + 1) + n * s₀ = n * (m - n) + n := by
    have hsub : (m - n) - s₀ + s₀ = m - n := Nat.sub_add_cancel hs0_le
    calc n * ((m - n) - s₀ + 1) + n * s₀
        = n * ((m - n) - s₀ + s₀) + n := by ring
      _ = n * (m - n) + n := by rw [hsub]
  have halg2 : (n - 1) * (m - n) + (m - n) = n * (m - n) := by
    have : (n - 1) + 1 = n := by omega
    calc (n - 1) * (m - n) + (m - n) = ((n - 1) + 1) * (m - n) := by ring
      _ = n * (m - n) := by rw [this]
  omega

/-- **Appendix B.2, Example 2 (`main.tex:847`)**: for every `n ≥ 2` and `m ≥ n + 2`, no sequence
of valid EFX transfers (`IsValidEFXTransfer`) from `efxLowerBoundAlloc n m hn` can ever reach an
EFX allocation. -/
theorem efx_lower_bound_not_restorable_via_valid_transfers (n m : ℕ) (hn : 2 ≤ n)
    (hnm : n + 2 ≤ m) {k : ℕ} {Y : BundleAllocation n m}
    (hPath : StepPath (IsValidEFXTransfer (efxLowerBoundVal n m).toMonotoneValuation ⟨0, by omega⟩)
      k (efxLowerBoundAlloc n m hn) Y) :
    ¬ (efxLowerBoundVal n m).toMonotoneValuation.IsEFX Y := by
  let u₀ : Fin n := ⟨0, by omega⟩
  let V := (efxLowerBoundVal n m).toMonotoneValuation
  let Inv (A : BundleAllocation n m) : Prop :=
    A.bundle u₀ = efxSmallSet n m ∧
    (∀ i : Fin n, i ≠ u₀ → A.bundle i ⊆ efxBigSet n m) ∧
    ∃ jStar : Fin n, jStar ≠ u₀ ∧ (A.bundle jStar).card = 2 ∧
      ∀ i : Fin n, i ≠ u₀ → i ≠ jStar → (A.bundle i).card = 1
  have hInv0 : Inv (efxLowerBoundAlloc n m hn) := by
    refine ⟨efxLowerBoundAlloc_bundle0 n m hn, ?_, ⟨⟨1, by omega⟩, ?_, ?_, ?_⟩⟩
    · intro i hi0 g hg
      have hi_pos : 1 ≤ i.val := by
        by_contra h
        exact hi0 (Fin.ext (by dsimp [u₀]; omega))
      by_cases hi1 : i.val = 1
      · have hEq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hEq, efxLowerBoundAlloc_bundle1 n m hn (by omega)] at hg
        rcases Finset.mem_insert.1 hg with rfl | hg2
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩
        · rw [Finset.mem_singleton.1 hg2]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩
      · rw [efxLowerBoundAlloc_bundle_ge2 n m hn (by omega) i (by omega)] at hg
        rw [Finset.mem_singleton.1 hg]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro hEq; have := congrArg Fin.val hEq; dsimp [u₀] at this; omega
    · rw [efxLowerBoundAlloc_bundle1 n m hn (by omega), Finset.card_pair]
      intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
    · intro i hi0 hi1
      have hi_ge2 : 2 ≤ i.val := by
        have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        omega
      rw [efxLowerBoundAlloc_bundle_ge2 n m hn (by omega) i hi_ge2, Finset.card_singleton]
  have hBigVal : ∀ (A : BundleAllocation n m) (i : Fin n) (S : Finset (Fin m)),
      S ⊆ efxBigSet n m →
      (efxLowerBoundVal n m).bundleVal i S = (S.card : ℤ) * ((m - n + 1 : ℕ) : ℤ) := by
    intro A i S hsub
    rw [efxLowerBoundVal_bundleVal]
    have hS : S ∩ efxSmallSet n m = ∅ := by
      ext g
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
      rintro ⟨hgS, hgSmall⟩
      have h1 := (Finset.mem_filter.1 (hsub hgS)).2
      have h2 := (Finset.mem_filter.1 hgSmall).2
      omega
    have hB : S ∩ efxBigSet n m = S := Finset.inter_eq_left.2 hsub
    rw [hS, hB, Finset.card_empty]; simp
  have hSmallVal : ∀ (i : Fin n),
      (efxLowerBoundVal n m).bundleVal i (efxSmallSet n m) = ((m - n : ℕ) : ℤ) := by
    intro i
    rw [efxLowerBoundVal_bundleVal, Finset.inter_self]
    have hB : efxSmallSet n m ∩ efxBigSet n m = ∅ := by
      ext g; simp only [efxSmallSet, efxBigSet, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
    rw [hB, efxSmallSet_card n m (by omega), Finset.card_empty]; simp
  have hInvStep : ∀ {A B : BundleAllocation n m}, Inv A →
      IsValidEFXTransfer V u₀ A B → Inv B := by
    rintro A B ⟨hA0, hAbig, jStar, hjStar0, hjStar2, hOther1⟩
      ⟨_, ⟨a, b, g, hgA, hab, rfl⟩, hNearB, hEnvyLe⟩
    -- Compute `efxEnvyAmount V A u₀ jStar = 1`.
    have hEnvyA : efxEnvyAmount V A u₀ jStar = 1 := by
      have hne : (A.bundle jStar).Nonempty := Finset.card_pos.1 (by omega)
      rw [efxEnvyAmount_of_nonempty hne]
      have hconst : ∀ x ∈ A.bundle jStar,
          V.val u₀ (A.bundle jStar \ {x}) - V.val u₀ (A.bundle u₀) = 1 := by
        intro x hx
        simp only [V, AdditiveValuation.toMonotoneValuation_val]
        rw [hBigVal A u₀ (A.bundle jStar \ {x}) (Finset.sdiff_subset.trans (hAbig jStar hjStar0)),
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hx),
          Finset.card_singleton, hjStar2, hA0, hSmallVal]
        omega
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact le_of_eq (hconst x hx)
      · obtain ⟨x, hx⟩ := hne
        exact (hconst x hx) ▸ Finset.le_max' _ _
          (Finset.mem_image_of_mem
            (fun g => V.val u₀ (A.bundle jStar \ {g}) - V.val u₀ (A.bundle u₀)) hx)
    -- Case 1: `a = u₀` is impossible because agent `u₀`'s EFX-envy toward `jStar` strictly rises.
    by_cases ha0 : a = u₀
    · subst ha0
      exfalso
      have hEnvyJ := hEnvyLe jStar hjStar0
      rw [hEnvyA] at hEnvyJ
      have hB0_val : V.val u₀ ((A.transferGood u₀ b g hgA).bundle u₀) = ((m - n : ℕ) : ℤ) - 1 := by
        simp only [V, AdditiveValuation.toMonotoneValuation_val,
          BundleAllocation.transferGood_bundle_source A g hgA hab, hA0]
        rw [efxLowerBoundVal_bundleVal]
        have hgSmall : g ∈ efxSmallSet n m := hA0 ▸ hgA
        have hS : (efxSmallSet n m \ {g}) ∩ efxSmallSet n m = efxSmallSet n m \ {g} :=
          Finset.inter_eq_left.2 Finset.sdiff_subset
        have hB : (efxSmallSet n m \ {g}) ∩ efxBigSet n m = ∅ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hxS, _⟩, hxB⟩
          have := (Finset.mem_filter.1 hxS).2; have := (Finset.mem_filter.1 hxB).2; omega
        rw [hS, hB, Finset.card_empty,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hgSmall),
          Finset.card_singleton, efxSmallSet_card n m (by omega)]
        omega
      -- Pick any `x ∈ A.bundle jStar`; removing `x` from `B.bundle jStar` leaves at least `1` big.
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < (A.bundle jStar).card by omega)
      have hxB : x ∈ (A.transferGood u₀ b g hgA).bundle jStar := by
        rcases eq_or_ne jStar b with rfl | hjb
        · rw [BundleAllocation.transferGood_bundle_target]; exact Finset.mem_insert_of_mem hx
        · rw [BundleAllocation.transferGood_bundle_other A g hgA hjb hjStar0]; exact hx
      have hneB : ((A.transferGood u₀ b g hgA).bundle jStar).Nonempty := ⟨x, hxB⟩
      have hge2 : (2 : ℤ) ≤ efxEnvyAmount V (A.transferGood u₀ b g hgA) u₀ jStar := by
        rw [efxEnvyAmount_of_nonempty hneB]
        refine le_trans ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hxB))
        rw [hB0_val]
        have hsubBig : A.bundle jStar \ {x} ⊆
            (A.transferGood u₀ b g hgA).bundle jStar \ {x} := by
          intro y hy
          simp only [Finset.mem_sdiff, Finset.mem_singleton] at hy ⊢
          refine ⟨?_, hy.2⟩
          rcases eq_or_ne jStar b with rfl | hjb
          · rw [BundleAllocation.transferGood_bundle_target]; exact Finset.mem_insert_of_mem hy.1
          · rw [BundleAllocation.transferGood_bundle_other A g hgA hjb hjStar0]; exact hy.1
        have hmono : V.val u₀ (A.bundle jStar \ {x}) ≤
            V.val u₀ ((A.transferGood u₀ b g hgA).bundle jStar \ {x}) := V.mono u₀ hsubBig
        have hval1 : V.val u₀ (A.bundle jStar \ {x}) = ((m - n + 1 : ℕ) : ℤ) := by
          simp only [V, AdditiveValuation.toMonotoneValuation_val]
          rw [hBigVal A u₀ _ (Finset.sdiff_subset.trans (hAbig jStar hjStar0)),
            Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hx),
            Finset.card_singleton, hjStar2]
          omega
        omega
      omega
    -- Case 2: `a ≠ u₀` and `a ≠ jStar` is impossible (`B.bundle a = ∅`, so `a` EFX-envies `jStar`).
    · rcases eq_or_ne a jStar with rfl | haJ
      · -- Case 2a: `b = u₀` is impossible because `a = jStar` EFX-envies `u₀` in `B`!
        by_cases hb0 : b = u₀
        · subst hb0
          exfalso
          have hnot := hNearB a hjStar0 u₀
          apply hnot
          obtain ⟨s, hs⟩ := Finset.card_pos.1
            (show 0 < (efxSmallSet n m).card by rw [efxSmallSet_card n m (by omega)]; omega)
          have hsB : s ∈ (A.transferGood a u₀ g hgA).bundle u₀ := by
            rw [BundleAllocation.transferGood_bundle_target, hA0]
            exact Finset.mem_insert_of_mem hs
          refine ⟨s, hsB, ?_⟩
          simp only [V, AdditiveValuation.toMonotoneValuation_val]
          have hBJ : (efxLowerBoundVal n m).bundleVal a
              ((A.transferGood a u₀ g hgA).bundle a) = ((m - n + 1 : ℕ) : ℤ) := by
            rw [BundleAllocation.transferGood_bundle_source A g hgA hab,
              hBigVal A a _ (Finset.sdiff_subset.trans (hAbig a hjStar0)),
              Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hgA),
              Finset.card_singleton, hjStar2]
            omega
          have hB0rem : (efxLowerBoundVal n m).bundleVal a
              ((A.transferGood a u₀ g hgA).bundle u₀ \ {s}) =
                ((m - n - 1 : ℕ) : ℤ) + ((m - n + 1 : ℕ) : ℤ) := by
            rw [BundleAllocation.transferGood_bundle_target, hA0, efxLowerBoundVal_bundleVal]
            have hgBig : g ∈ efxBigSet n m := hAbig a hjStar0 hgA
            have hgNotSmall : g ∉ efxSmallSet n m := fun h => by
              have := (Finset.mem_filter.1 h).2; have := (Finset.mem_filter.1 hgBig).2; omega
            have hgs : g ≠ s := fun hEq => hgNotSmall (hEq ▸ hs)
            have hSmallInter : (insert g (efxSmallSet n m) \ {s}) ∩ efxSmallSet n m =
                efxSmallSet n m \ {s} := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨⟨rfl | hxS, hxs⟩, hxS'⟩
                · exact ⟨hxS', hxs⟩
                · exact ⟨hxS, hxs⟩
              · rintro ⟨hxS, hxs⟩
                exact ⟨⟨Or.inr hxS, hxs⟩, hxS⟩
            have hBigInter : (insert g (efxSmallSet n m) \ {s}) ∩ efxBigSet n m = {g} := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨⟨rfl | hxS, _⟩, hxB⟩
                · rfl
                · exfalso
                  have := (Finset.mem_filter.1 hxS).2
                  have := (Finset.mem_filter.1 hxB).2
                  omega
              · rintro rfl
                exact ⟨⟨Or.inl rfl, hgs⟩, hgBig⟩
            rw [hSmallInter, hBigInter,
              Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hs),
              Finset.card_singleton, Finset.card_singleton, efxSmallSet_card n m (by omega)]
            omega
          rw [hBJ, hB0rem]
          omega
        · -- Case 2b: `a = jStar, b ≠ u₀` preserves `Inv` with new `jStar' = b`!
          have hgBig : g ∈ efxBigSet n m := hAbig a hjStar0 hgA
          have hg_not_b : g ∉ A.bundle b := fun h =>
            Finset.disjoint_left.1 (A.pairwiseDisjoint hab.symm) h hgA
          refine ⟨?_, ?_, ⟨b, hb0, ?_, ?_⟩⟩
          · rw [BundleAllocation.transferGood_bundle_other A g hgA (Ne.symm hb0) (Ne.symm hjStar0),
              hA0]
          · intro i hi0
            rcases eq_or_ne i b with rfl | hib
            · rw [BundleAllocation.transferGood_bundle_target]
              exact Finset.insert_subset hgBig (hAbig i hi0)
            · rcases eq_or_ne i a with rfl | hij
              · rw [BundleAllocation.transferGood_bundle_source A g hgA hab]
                exact Finset.sdiff_subset.trans (hAbig i hi0)
              · rw [BundleAllocation.transferGood_bundle_other A g hgA hib hij]
                exact hAbig i hi0
          · rw [BundleAllocation.transferGood_bundle_target,
              Finset.card_insert_of_notMem hg_not_b, hOther1 b hb0 hab.symm]
          · intro i hi0 hib
            rcases eq_or_ne i a with rfl | hij
            · rw [BundleAllocation.transferGood_bundle_source A g hgA hab,
                Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hgA),
                Finset.card_singleton, hjStar2]
            · rw [BundleAllocation.transferGood_bundle_other A g hgA hib hij]
              exact hOther1 i hi0 hij
      · -- Case 2c: `a ≠ u₀` and `a ≠ jStar`: `B.bundle a = ∅`, so `a` EFX-envies `jStar`!
        exfalso
        have hnot := hNearB a ha0 jStar
        apply hnot
        have hBa_empty : (A.transferGood a b g hgA).bundle a = ∅ := by
          rw [BundleAllocation.transferGood_bundle_source A g hgA hab]
          have hcard1 := hOther1 a ha0 haJ
          have hsub : {g} ⊆ A.bundle a := Finset.singleton_subset_iff.2 hgA
          have hcard0 : (A.bundle a \ {g}).card = 0 := by
            rw [Finset.card_sdiff_of_subset hsub, Finset.card_singleton, hcard1]
          exact Finset.card_eq_zero.1 hcard0
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < (A.bundle jStar).card by omega)
        have hxB : x ∈ (A.transferGood a b g hgA).bundle jStar := by
          rcases eq_or_ne jStar b with rfl | hjb
          · rw [BundleAllocation.transferGood_bundle_target]; exact Finset.mem_insert_of_mem hx
          · rw [BundleAllocation.transferGood_bundle_other A g hgA hjb (Ne.symm haJ)]; exact hx
        refine ⟨x, hxB, ?_⟩
        simp only [V, AdditiveValuation.toMonotoneValuation_val]
        rw [hBa_empty, AdditiveValuation.bundleVal_empty]
        have hsubBig : A.bundle jStar \ {x} ⊆
            (A.transferGood a b g hgA).bundle jStar \ {x} := by
          intro y hy
          simp only [Finset.mem_sdiff, Finset.mem_singleton] at hy ⊢
          refine ⟨?_, hy.2⟩
          rcases eq_or_ne jStar b with rfl | hjb
          · rw [BundleAllocation.transferGood_bundle_target]; exact Finset.mem_insert_of_mem hy.1
          · rw [BundleAllocation.transferGood_bundle_other A g hgA hjb (Ne.symm haJ)]; exact hy.1
        have hmono : V.val a (A.bundle jStar \ {x}) ≤
            V.val a ((A.transferGood a b g hgA).bundle jStar \ {x}) := V.mono a hsubBig
        have hval1 : V.val a (A.bundle jStar \ {x}) = ((m - n + 1 : ℕ) : ℤ) := by
          simp only [V, AdditiveValuation.toMonotoneValuation_val]
          rw [hBigVal A a _ (Finset.sdiff_subset.trans (hAbig jStar hjStar0)),
            Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hx),
            Finset.card_singleton, hjStar2]
          omega
        simp only [V, AdditiveValuation.toMonotoneValuation_val] at hmono hval1
        omega
  have hInvPath : ∀ {r : ℕ} {A B : BundleAllocation n m},
      StepPath (IsValidEFXTransfer V u₀) r A B → Inv A → Inv B := by
    intro r A B hp
    induction hp with
    | zero _ => exact id
    | tail _ hstep ih => exact fun hI => hInvStep (ih hI) hstep
  obtain ⟨hY0, hYbig, jStar, hjStar0, hjStar2, _⟩ := hInvPath hPath hInv0
  intro hEFX
  have hnot := (isEFX_iff_not_efxEnvies V Y).1 hEFX u₀ jStar
  apply hnot
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < (Y.bundle jStar).card by omega)
  refine ⟨x, hx, ?_⟩
  simp only [V, AdditiveValuation.toMonotoneValuation_val]
  rw [hY0, hSmallVal, hBigVal Y u₀ _ (Finset.sdiff_subset.trans (hYbig jStar hjStar0)),
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hx),
    Finset.card_singleton, hjStar2]
  omega

end EFXLowerBound

end Papers.arxiv_2410_14421
