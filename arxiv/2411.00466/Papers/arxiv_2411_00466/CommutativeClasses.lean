module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Dolinka, D. G. FitzGerald, James D.
   Mitchell, "Semirigidity and the enumeration of nilpotent semigroups of index three",
   arXiv:2411.00466v1, https://arxiv.org/abs/2411.00466, DOI:
   https://doi.org/10.1007/s00233-025-10608-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00466.IsoBounds
public import PaperLib.Combinatorics.Enumerative.FriezePartition.Basic
public import PaperLib.Combinatorics.Enumerative.FriezePartition.Stabilized

import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Commutative Semirigid Classes and Symmetric Cycle Bounds

Formalization of Section 7 (`Semirigid_rev1.tex`, lines 760–800) from Igor Dolinka,
D. G. FitzGerald, and James D. Mitchell, *Semirigidity and the enumeration of nilpotent
semigroups of index three* (`arXiv:2411.00466v1`), under standard Lean axioms.

## Main declarations

- **Swap involution & Lemma `\label{sym}`**: `cCycleSwap`, `cCycleSwap_involutive`,
  `swapSetoid`, `isSymm_nonDiag_cCycle_iff`, `cycleFinset_eq_image_pow_of_symm_nonDiag`.
- **Symmetric cycle counts & swap-orbit bijection**: `card_diag_cCycles_eq`,
  `card_symm_nonDiag_cCycles_eq`, `card_symm_cCycles_eq_delta`,
  `card_quotient_swapSetoid_eq_gamma`, `actSemirigid_symmEquiv_swapQuotient`,
  `card_actSemirigid_symm_rank_eq_stirlingSecond`, `card_semirigid_symm_rank_stabilized_le`.
- **Theorem `\label{comm}`**: `commSemirigidCount`, `commUpperBound`, `IsSymmOrbit`,
  `commSemirigidCount_le_commUpperBound`.
- **Example `\label{ex13-more}` & erratum witness**: `listDelta`, `listGamma`,
  `ex13_more_orderFour_orderFive`, `ex13_more_erratum_witness`.
-/

public section

namespace Papers.arxiv_2411_00466

open scoped Finset Nat Equiv.Perm
open Semigroup

/-! ### 1. Swap Involution on c-Cycles and Lemma `\label{sym}` -/

section SymmetricCCycles

private lemma cAction_zpow_apply {X : Type*} (π : Equiv.Perm X) (k : ℤ) (x y : X) :
    ((cAction X π ^ k : Equiv.Perm (X × X)) (x, y)) = ((π ^ k) x, (π ^ k) y) := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [Int.add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, zpow_add, zpow_one]
    simp [cAction_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      ih, zpow_add, zpow_neg_one]
    simp

private lemma cAction_pow_apply {X : Type*} (π : Equiv.Perm X) (k : ℕ) (x y : X) :
    ((cAction X π ^ k : Equiv.Perm (X × X)) (x, y)) = ((π ^ k) x, (π ^ k) y) := by
  simpa using cAction_zpow_apply π (k : ℤ) x y

/-- Swap involution `Γ ↦ Γτ` on the cycle quotient of `cAction X π`. -/
def cCycleSwap {X : Type*} (π : Equiv.Perm X)
    (Γ : Equiv.Perm.CycleQuotient (cAction X π)) :
    Equiv.Perm.CycleQuotient (cAction X π) :=
  Quotient.liftOn Γ (fun p ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid (cAction X π)) p.swap)
    fun p q ⟨k, hk⟩ ↦ Quotient.sound ⟨k, by
      rcases p with ⟨x, y⟩; rcases q with ⟨u, v⟩
      rw [cAction_zpow_apply, Prod.mk.injEq] at hk
      simp only [Prod.swap_prod_mk, cAction_zpow_apply, Prod.mk.injEq]
      exact ⟨hk.2, hk.1⟩⟩

/-- Definitional unfolding of `cCycleSwap` on a pair representative. -/
@[simp, grind =]
theorem cCycleSwap_mk {X : Type*} (π : Equiv.Perm X) (p : X × X) :
    cCycleSwap π (Quotient.mk (Equiv.Perm.SameCycle.setoid (cAction X π)) p) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid (cAction X π)) p.swap := by
  unfold cCycleSwap; rfl

/-- `cCycleSwap π` is an involution on `Equiv.Perm.CycleQuotient (cAction X π)`. -/
theorem cCycleSwap_involutive {X : Type*} (π : Equiv.Perm X) :
    Function.Involutive (cCycleSwap π) := fun Γ ↦
  Quotient.inductionOn Γ fun p ↦ by rw [cCycleSwap_mk, cCycleSwap_mk, Prod.swap_swap]

@[simp, grind =]
theorem cCycleSwap_cCycleSwap {X : Type*} (π : Equiv.Perm X)
    (Γ : Equiv.Perm.CycleQuotient (cAction X π)) :
    cCycleSwap π (cCycleSwap π Γ) = Γ :=
  cCycleSwap_involutive π Γ

/-- The cycle finset of `cCycleSwap π Γ` is the coordinate-swap image of `cycleFinset _ Γ`. -/
theorem cycleFinset_cCycleSwap {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (Γ : Equiv.Perm.CycleQuotient (cAction X π)) :
    Equiv.Perm.cycleFinset (cAction X π) (cCycleSwap π Γ) =
      (Equiv.Perm.cycleFinset (cAction X π) Γ).image Prod.swap := by
  ext p
  simp only [Equiv.Perm.mem_cycleFinset, Finset.mem_image]
  constructor
  · intro hp
    refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    have h := congrArg (cCycleSwap π) hp
    rwa [cCycleSwap_mk, cCycleSwap_cCycleSwap] at h
  · rintro ⟨q, hq, rfl⟩
    rw [← hq, cCycleSwap_mk]

/-- A c-cycle `Γ` is swap-invariant iff `cCycleSwap π Γ = Γ`. -/
theorem cCycleSwap_eq_self_iff {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (Γ : Equiv.Perm.CycleQuotient (cAction X π)) :
    cCycleSwap π Γ = Γ ↔
      (Equiv.Perm.cycleFinset (cAction X π) Γ).image Prod.swap =
        Equiv.Perm.cycleFinset (cAction X π) Γ := by
  constructor
  · intro h; rw [← cycleFinset_cCycleSwap, h]
  · intro h
    obtain ⟨p, hp⟩ := Equiv.Perm.cycleFinset_nonempty (cAction X π) Γ
    have hswap : p.swap ∈ Equiv.Perm.cycleFinset (cAction X π) Γ := by
      rw [← h]; exact Finset.mem_image_of_mem _ hp
    rw [Equiv.Perm.mem_cycleFinset] at hp hswap
    exact ((congrArg (cCycleSwap π) hp.symm).trans (cCycleSwap_mk π p)).trans hswap

/-- Equivalence relation on c-cycles identifying matched skew pairs `{Γ, Γτ}`. -/
def swapSetoid {X : Type*} (π : Equiv.Perm X) :
    Setoid (Equiv.Perm.CycleQuotient (cAction X π)) :=
  (cCycleSwap_involutive π).orbitSetoid

/-- Definitional unfolding of `swapSetoid`. -/
theorem swapSetoid_rel_iff {X : Type*} (π : Equiv.Perm X)
    {Γ₁ Γ₂ : Equiv.Perm.CycleQuotient (cAction X π)} :
    (swapSetoid π).r Γ₁ Γ₂ ↔ Γ₁ = Γ₂ ∨ Γ₂ = cCycleSwap π Γ₁ := by
  unfold swapSetoid
  exact (cCycleSwap_involutive π).orbitRel_iff

instance instDecidableEqQuotientSwapSetoid {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) : DecidableEq (Quotient (swapSetoid π)) :=
  @Quotient.decidableEq _ (swapSetoid π) fun Γ₁ Γ₂ ↦
    decidable_of_iff (Γ₁ = Γ₂ ∨ Γ₂ = cCycleSwap π Γ₁) (swapSetoid_rel_iff π).symm

instance instFintypeQuotientSwapSetoid {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) : Fintype (Quotient (swapSetoid π)) :=
  @Quotient.fintype _ _ (swapSetoid π) fun Γ₁ Γ₂ ↦
    decidable_of_iff (Γ₁ = Γ₂ ∨ Γ₂ = cCycleSwap π Γ₁) (swapSetoid_rel_iff π).symm

/-- **Lemma (`\label{sym}`, lines 767–774)**: A non-diagonal c-cycle `Γ` of length `s` in
`cAction X π` is swap-invariant iff `Even s` and there exists `x : X` lying in an `x`-cycle of
`π` of length `s` such that `(x, (π ^ (s / 2)) x) ∈ Equiv.Perm.cycleFinset (cAction X π) Γ`. -/
theorem isSymm_nonDiag_cCycle_iff {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (Γ : Equiv.Perm.CycleQuotient (cAction X π))
    (hnd : ∀ p ∈ Equiv.Perm.cycleFinset (cAction X π) Γ, p.1 ≠ p.2) :
    (Equiv.Perm.cycleFinset (cAction X π) Γ).image Prod.swap =
        Equiv.Perm.cycleFinset (cAction X π) Γ ↔
      Even (Equiv.Perm.cycleLen (cAction X π) Γ) ∧
        ∃ x : X,
          Equiv.Perm.cycleLen π (Quotient.mk (Equiv.Perm.SameCycle.setoid π) x) =
              Equiv.Perm.cycleLen (cAction X π) Γ ∧
            (x, (π ^ (Equiv.Perm.cycleLen (cAction X π) Γ / 2)) x) ∈
              Equiv.Perm.cycleFinset (cAction X π) Γ := by
  set s := Equiv.Perm.cycleLen (cAction X π) Γ
  have hs_pos : 0 < s := Equiv.Perm.cycleLen_pos (cAction X π) Γ
  constructor
  · intro hsym
    obtain ⟨⟨x, y⟩, hxy⟩ := Equiv.Perm.cycleFinset_nonempty (cAction X π) Γ
    have hyx : (y, x) ∈ Equiv.Perm.cycleFinset (cAction X π) Γ := by
      rw [← hsym]; exact Finset.mem_image.2 ⟨(x, y), hxy, rfl⟩
    obtain ⟨i, ⟨hi_lt, hi_eq⟩, _⟩ := Equiv.Perm.existsUnique_lt_cycleLen_pow_eq hxy hyx
    rw [cAction_pow_apply, Prod.mk.injEq] at hi_eq
    have hi_ne0 : i ≠ 0 := by
      rintro rfl
      exact hnd (x, y) hxy (by simpa using hi_eq.1)
    have hx2 : (π ^ (2 * i)) x = x := by
      rw [two_mul, pow_add, Equiv.Perm.mul_apply, hi_eq.1, hi_eq.2]
    have hy2 : (π ^ (2 * i)) y = y := by
      rw [two_mul, pow_add, Equiv.Perm.mul_apply, hi_eq.2, hi_eq.1]
    have h2i_pow : ((cAction X π ^ (2 * i) : Equiv.Perm (X × X)) (x, y)) = (x, y) := by
      rw [cAction_pow_apply, hx2, hy2]
    have hmod : 2 * i ≡ 0 [MOD s] :=
      (Equiv.Perm.pow_apply_eq_pow_apply_iff_modEq hxy).1 h2i_pow
    have hdvd : s ∣ 2 * i := Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨m, hm⟩ := hdvd
    have hm1 : m = 1 := by
      rcases m with _ | _ | m
      · simp at hm; exact absurd hm.symm (by omega)
      · rfl
      · nlinarith
    have hs_eq : s = 2 * i := by rw [hm, hm1, mul_one]
    have hs_even : Even s := ⟨i, by omega⟩
    have hi_half : i = s / 2 := by omega
    have hΓx : Equiv.Perm.cycleFinset (cAction X π) Γ ⊆
        Equiv.Perm.cycleFinset π (Quotient.mk (Equiv.Perm.SameCycle.setoid π) x) ×ˢ
          Equiv.Perm.cycleFinset π (Quotient.mk (Equiv.Perm.SameCycle.setoid π) x) := by
      obtain ⟨⟨Γ₁, Γ₂⟩, hpanel, _⟩ := cCycle_mem_panel π Γ
      obtain ⟨hx1, hy2⟩ := Finset.mem_product.1 (hpanel hxy)
      have hΓ₁ : Γ₁ = Quotient.mk (Equiv.Perm.SameCycle.setoid π) x :=
        (Equiv.Perm.mem_cycleFinset.1 hx1).symm
      have hΓ₂ : Γ₂ = Quotient.mk (Equiv.Perm.SameCycle.setoid π) x := by
        have hy_same : Quotient.mk (Equiv.Perm.SameCycle.setoid π) y =
            Quotient.mk (Equiv.Perm.SameCycle.setoid π) x := by
          rw [← hi_eq.1]
          exact Equiv.Perm.mem_cycleFinset.1
            ((Equiv.Perm.pow_apply_mem_cycleFinset_iff π _ i x).2
              (Equiv.Perm.mem_cycleFinset.2 rfl))
        exact (Equiv.Perm.mem_cycleFinset.1 hy2).symm.trans hy_same
      rwa [hΓ₁, hΓ₂] at hpanel
    have hlen_x : Equiv.Perm.cycleLen π (Quotient.mk (Equiv.Perm.SameCycle.setoid π) x) = s := by
      have h := Equiv.Perm.cycleLen_prodCongr_self (π := π) (Γ := Γ) hΓx
      change Equiv.Perm.cycleLen (cAction X π) Γ = _ at h
      rw [Nat.lcm_self] at h
      exact h.symm
    refine ⟨hs_even, x, hlen_x, ?_⟩
    rwa [← hi_half, hi_eq.1]
  · rintro ⟨hs_even, x, hlen_x, hxmem⟩
    let y := (π ^ (s / 2)) x
    have hy_eq : (π ^ (s / 2)) y = x := by
      dsimp only [y]
      rw [← Equiv.Perm.mul_apply, ← pow_add,
        show s / 2 + s / 2 = s by obtain ⟨k, hk⟩ := hs_even; omega, ← hlen_x]
      exact Equiv.Perm.pow_cycleLen_apply (Equiv.Perm.mem_cycleFinset.2 rfl)
    have hpow_swap : ((cAction X π ^ (s / 2) : Equiv.Perm (X × X)) (x, y)) = (y, x) := by
      rw [cAction_pow_apply, hy_eq]
    have hsame : (cAction X π).SameCycle (x, y) (y, x) := ⟨(s / 2 : ℕ), hpow_swap⟩
    have hswap_mem : (y, x) ∈ Equiv.Perm.cycleFinset (cAction X π) Γ := by
      rw [Equiv.Perm.mem_cycleFinset] at hxmem ⊢
      exact (Quotient.sound hsame).symm.trans hxmem
    exact (cCycleSwap_eq_self_iff π Γ).1 <|
      (congrArg (cCycleSwap π) (Equiv.Perm.mem_cycleFinset.1 hxmem).symm).trans
        ((cCycleSwap_mk π (x, y)).trans (Equiv.Perm.mem_cycleFinset.1 hswap_mem))

/-- Explicit orbit parametrization of a symmetric non-diagonal c-cycle (`\label{sym}`, line 769):
`cycleFinset (cAction X π) Γ = {(x, (π ^ (s / 2)) x) • π ^ i | 1 ≤ i ≤ s}`. -/
theorem cycleFinset_eq_image_pow_of_symm_nonDiag {X : Type*} [Fintype X] [DecidableEq X]
    {π : Equiv.Perm X} {Γ : Equiv.Perm.CycleQuotient (cAction X π)} {x : X}
    (hx : (x, (π ^ (Equiv.Perm.cycleLen (cAction X π) Γ / 2)) x) ∈
      Equiv.Perm.cycleFinset (cAction X π) Γ) :
    Equiv.Perm.cycleFinset (cAction X π) Γ =
      (Finset.Icc 1 (Equiv.Perm.cycleLen (cAction X π) Γ)).image
        fun i ↦ ((cAction X π ^ i) (x, (π ^ (Equiv.Perm.cycleLen (cAction X π) Γ / 2)) x)) := by
  set p := (x, (π ^ (Equiv.Perm.cycleLen (cAction X π) Γ / 2)) x)
  set s := Equiv.Perm.cycleLen (cAction X π) Γ
  ext q
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · intro hq
    obtain ⟨i, ⟨hi_lt, hi_eq⟩, _⟩ := Equiv.Perm.existsUnique_lt_cycleLen_pow_eq hx hq
    by_cases hi0 : i = 0
    · refine ⟨s, ⟨Equiv.Perm.cycleLen_pos (cAction X π) Γ, le_rfl⟩, ?_⟩
      rw [Equiv.Perm.pow_cycleLen_apply hx, ← hi_eq, hi0]; rfl
    · exact ⟨i, ⟨Nat.pos_of_ne_zero hi0, hi_lt.le⟩, hi_eq⟩
  · rintro ⟨i, _, rfl⟩
    exact (Equiv.Perm.pow_apply_mem_cycleFinset_iff (cAction X π) Γ i p).2 hx

end SymmetricCCycles

/-! ### 2. Symmetric Cycle Counts (`δ`, `γ`) and Swap-Orbit Stirling Bounds -/

section DeltaGammaAndStirlingBound

private def diagCycle {X : Type*} (π : Equiv.Perm X)
    (Γ₀ : Equiv.Perm.CycleQuotient π) : Equiv.Perm.CycleQuotient (cAction X π) :=
  Quotient.liftOn Γ₀
    (fun x ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid (cAction X π)) (x, x))
    fun x y ⟨k, hk⟩ ↦ Quotient.sound ⟨k, by rw [cAction_zpow_apply, hk]⟩

private lemma diagCycle_mk {X : Type*} (π : Equiv.Perm X) (x : X) :
    diagCycle π (Quotient.mk (Equiv.Perm.SameCycle.setoid π) x) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid (cAction X π)) (x, x) := rfl

private lemma diagCycle_injective {X : Type*} (π : Equiv.Perm X) :
    Function.Injective (diagCycle π) := by
  intro Γ₁ Γ₂ h
  obtain ⟨x₁, rfl⟩ := Quotient.mk_surjective Γ₁
  obtain ⟨x₂, rfl⟩ := Quotient.mk_surjective Γ₂
  rw [diagCycle_mk, diagCycle_mk] at h
  obtain ⟨k, hk⟩ := Quotient.exact h
  rw [cAction_zpow_apply, Prod.mk.injEq] at hk
  exact Quotient.sound ⟨k, hk.1⟩

/-- The number of diagonal c-cycles of `cAction X π` equals `π.partition.parts.card`. -/
theorem card_diag_cCycles_eq {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X) :
    #{Γ : Equiv.Perm.CycleQuotient (cAction X π) |
        ∃ x : X, (x, x) ∈ Equiv.Perm.cycleFinset (cAction X π) Γ} =
      π.partition.parts.card := by
  rw [← Equiv.Perm.map_cycleLen_eq_parts_partition π, Multiset.card_map, Finset.card_val]
  symm
  refine Finset.card_bij (fun Γ₀ _ ↦ diagCycle π Γ₀) (fun Γ₀ _ ↦ ?_)
    (fun _ _ _ _ h ↦ diagCycle_injective π h) fun Γ hΓ ↦ ?_
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective Γ₀
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, Equiv.Perm.mem_cycleFinset.2 rfl⟩
  · obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hΓ).2
    refine ⟨Quotient.mk _ x, Finset.mem_univ _, ?_⟩
    rw [diagCycle_mk, Equiv.Perm.mem_cycleFinset.1 hx]

private noncomputable def antiDiagCycle {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (Γ₀ : Equiv.Perm.CycleQuotient π) :
    Equiv.Perm.CycleQuotient (cAction X π) :=
  let x := (Equiv.Perm.cycleFinset_nonempty π Γ₀).choose
  Quotient.mk (Equiv.Perm.SameCycle.setoid (cAction X π))
    (x, (π ^ (Equiv.Perm.cycleLen π Γ₀ / 2)) x)

private lemma antiDiagCycle_eq_mk {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    {Γ₀ : Equiv.Perm.CycleQuotient π} {x : X} (hx : x ∈ Equiv.Perm.cycleFinset π Γ₀) :
    antiDiagCycle π Γ₀ =
      Quotient.mk (Equiv.Perm.SameCycle.setoid (cAction X π))
        (x, (π ^ (Equiv.Perm.cycleLen π Γ₀ / 2)) x) := by
  let x₀ := (Equiv.Perm.cycleFinset_nonempty π Γ₀).choose
  have hx₀ : x₀ ∈ Equiv.Perm.cycleFinset π Γ₀ :=
    (Equiv.Perm.cycleFinset_nonempty π Γ₀).choose_spec
  obtain ⟨k, ⟨_, hk⟩, _⟩ := Equiv.Perm.existsUnique_lt_cycleLen_pow_eq hx₀ hx
  change Quotient.mk _ (x₀, (π ^ (Equiv.Perm.cycleLen π Γ₀ / 2)) x₀) = _
  refine Quotient.sound ⟨(k : ℤ), ?_⟩
  rw [cAction_zpow_apply, zpow_natCast, Prod.mk.injEq]
  refine ⟨hk, ?_⟩
  rw [← hk, ← Equiv.Perm.mul_apply, ← pow_add, add_comm k, pow_add, Equiv.Perm.mul_apply]

private lemma antiDiagCycle_nonDiag {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    {Γ₀ : Equiv.Perm.CycleQuotient π} (heven : Even (Equiv.Perm.cycleLen π Γ₀)) :
    ∀ p ∈ Equiv.Perm.cycleFinset (cAction X π) (antiDiagCycle π Γ₀), p.1 ≠ p.2 := by
  let x₀ := (Equiv.Perm.cycleFinset_nonempty π Γ₀).choose
  have hx₀ : x₀ ∈ Equiv.Perm.cycleFinset π Γ₀ :=
    (Equiv.Perm.cycleFinset_nonempty π Γ₀).choose_spec
  rintro ⟨a, b⟩ hab heq
  change a = b at heq; subst heq
  rw [antiDiagCycle_eq_mk π hx₀, Equiv.Perm.mem_cycleFinset] at hab
  obtain ⟨k, hk⟩ := (Quotient.exact hab.symm).exists_nat_pow_eq
  rw [cAction_pow_apply, Prod.mk.injEq] at hk
  have hpow : (π ^ k) x₀ = (π ^ (k + Equiv.Perm.cycleLen π Γ₀ / 2)) x₀ := by
    rw [pow_add, Equiv.Perm.mul_apply, hk.1, hk.2]
  have hmod : k ≡ k + Equiv.Perm.cycleLen π Γ₀ / 2 [MOD Equiv.Perm.cycleLen π Γ₀] :=
    (Equiv.Perm.pow_apply_eq_pow_apply_iff_modEq hx₀).1 hpow
  have hdvd : Equiv.Perm.cycleLen π Γ₀ ∣ Equiv.Perm.cycleLen π Γ₀ / 2 := by
    have hz : ((Equiv.Perm.cycleLen π Γ₀ : ℕ) : ℤ) ∣
        (k : ℤ) - ((k + Equiv.Perm.cycleLen π Γ₀ / 2 : ℕ) : ℤ) := Nat.ModEq.dvd hmod.symm
    have hz' : ((Equiv.Perm.cycleLen π Γ₀ : ℕ) : ℤ) ∣
        -((Equiv.Perm.cycleLen π Γ₀ / 2 : ℕ) : ℤ) := by
      convert hz using 1; push_cast; ring
    exact Int.natCast_dvd_natCast.1 (dvd_neg.1 hz')
  have hpos : 0 < Equiv.Perm.cycleLen π Γ₀ := Equiv.Perm.cycleLen_pos π Γ₀
  obtain ⟨m, hm⟩ := heven
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma antiDiagCycle_panel {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (Γ₀ : Equiv.Perm.CycleQuotient π) :
    Equiv.Perm.cycleFinset (cAction X π) (antiDiagCycle π Γ₀) ⊆
      Equiv.Perm.cycleFinset π Γ₀ ×ˢ Equiv.Perm.cycleFinset π Γ₀ := by
  let x₀ := (Equiv.Perm.cycleFinset_nonempty π Γ₀).choose
  have hx₀ : x₀ ∈ Equiv.Perm.cycleFinset π Γ₀ :=
    (Equiv.Perm.cycleFinset_nonempty π Γ₀).choose_spec
  intro ⟨a, b⟩ hab
  rw [antiDiagCycle_eq_mk π hx₀, Equiv.Perm.mem_cycleFinset] at hab
  obtain ⟨k, hk⟩ := (Quotient.exact hab.symm).exists_nat_pow_eq
  rw [cAction_pow_apply, Prod.mk.injEq] at hk
  refine Finset.mem_product.2 ⟨?_, ?_⟩
  · rw [← hk.1]; exact (Equiv.Perm.pow_apply_mem_cycleFinset_iff π Γ₀ k x₀).2 hx₀
  · rw [← hk.2, ← Equiv.Perm.mul_apply, ← pow_add]
    exact (Equiv.Perm.pow_apply_mem_cycleFinset_iff π Γ₀ _ x₀).2 hx₀

private lemma antiDiagCycle_symm {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    {Γ₀ : Equiv.Perm.CycleQuotient π} (heven : Even (Equiv.Perm.cycleLen π Γ₀)) :
    cCycleSwap π (antiDiagCycle π Γ₀) = antiDiagCycle π Γ₀ := by
  let x₀ := (Equiv.Perm.cycleFinset_nonempty π Γ₀).choose
  have hx₀ : x₀ ∈ Equiv.Perm.cycleFinset π Γ₀ :=
    (Equiv.Perm.cycleFinset_nonempty π Γ₀).choose_spec
  rw [cCycleSwap_eq_self_iff, isSymm_nonDiag_cCycle_iff π _ (antiDiagCycle_nonDiag π heven)]
  have hlen :
      Equiv.Perm.cycleLen (cAction X π) (antiDiagCycle π Γ₀) = Equiv.Perm.cycleLen π Γ₀ := by
    have h := Equiv.Perm.cycleLen_prodCongr_self (antiDiagCycle_panel π Γ₀)
    change Equiv.Perm.cycleLen (cAction X π) (antiDiagCycle π Γ₀) = _ at h
    rwa [Nat.lcm_self] at h
  rw [hlen]
  refine ⟨heven, x₀, by rw [Equiv.Perm.mem_cycleFinset.1 hx₀], ?_⟩
  rw [antiDiagCycle_eq_mk π hx₀, Equiv.Perm.mem_cycleFinset]

private lemma antiDiagCycle_injOn {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    {Γ₁ Γ₂ : Equiv.Perm.CycleQuotient π} (h : antiDiagCycle π Γ₁ = antiDiagCycle π Γ₂) :
    Γ₁ = Γ₂ := by
  obtain ⟨p, hp⟩ := Equiv.Perm.cycleFinset_nonempty (cAction X π) (antiDiagCycle π Γ₁)
  have h1 := Finset.mem_product.1 (antiDiagCycle_panel π Γ₁ hp)
  have h2 := Finset.mem_product.1 (antiDiagCycle_panel π Γ₂ (h ▸ hp))
  exact (Equiv.Perm.mem_cycleFinset.1 h1.1).symm.trans (Equiv.Perm.mem_cycleFinset.1 h2.1)

/-- The number of non-diagonal swap-invariant c-cycles of `cAction X π` equals the number of
even-length cycles of `π`. -/
theorem card_symm_nonDiag_cCycles_eq {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X) :
    #{Γ : Equiv.Perm.CycleQuotient (cAction X π) |
        (∀ p ∈ Equiv.Perm.cycleFinset (cAction X π) Γ, p.1 ≠ p.2) ∧ cCycleSwap π Γ = Γ} =
      #{Γ₀ : Equiv.Perm.CycleQuotient π | Even (Equiv.Perm.cycleLen π Γ₀)} := by
  symm
  refine Finset.card_bij (fun Γ₀ _ ↦ antiDiagCycle π Γ₀) (fun Γ₀ hΓ₀ ↦ ?_)
    (fun _ _ _ _ h ↦ antiDiagCycle_injOn π h) fun Γ hΓ ↦ ?_
  · have hev : Even (Equiv.Perm.cycleLen π Γ₀) := (Finset.mem_filter.1 hΓ₀).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, antiDiagCycle_nonDiag π hev,
      antiDiagCycle_symm π hev⟩
  · obtain ⟨hnd, hsym⟩ := (Finset.mem_filter.1 hΓ).2
    rw [cCycleSwap_eq_self_iff, isSymm_nonDiag_cCycle_iff π Γ hnd] at hsym
    obtain ⟨hs_even, x, hlen, hxmem⟩ := hsym
    refine ⟨Quotient.mk _ x, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hlen]⟩, ?_⟩
    rw [antiDiagCycle_eq_mk π (Equiv.Perm.mem_cycleFinset.2 rfl), hlen]
    exact Equiv.Perm.mem_cycleFinset.1 hxmem

/-- Total number of swap-invariant c-cycles of `cAction X π` equals `π.partition.delta`. -/
theorem card_symm_cCycles_eq_delta {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X) :
    #{Γ : Equiv.Perm.CycleQuotient (cAction X π) |
        (Equiv.Perm.cycleFinset (cAction X π) Γ).image Prod.swap =
          Equiv.Perm.cycleFinset (cAction X π) Γ} = π.partition.delta := by
  have heq :
      (Finset.univ.filter fun Γ : Equiv.Perm.CycleQuotient (cAction X π) ↦
          (Equiv.Perm.cycleFinset (cAction X π) Γ).image Prod.swap =
            Equiv.Perm.cycleFinset (cAction X π) Γ) =
        (Finset.univ.filter fun Γ : Equiv.Perm.CycleQuotient (cAction X π) ↦
            ∃ x : X, (x, x) ∈ Equiv.Perm.cycleFinset (cAction X π) Γ) ∪
          (Finset.univ.filter fun Γ : Equiv.Perm.CycleQuotient (cAction X π) ↦
            (∀ p ∈ Equiv.Perm.cycleFinset (cAction X π) Γ, p.1 ≠ p.2) ∧
              cCycleSwap π Γ = Γ) := by
    ext Γ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ← cCycleSwap_eq_self_iff]
    constructor
    · intro h
      by_cases hdiag : ∃ x : X, (x, x) ∈ Equiv.Perm.cycleFinset (cAction X π) Γ
      · exact Or.inl hdiag
      · refine Or.inr ⟨fun ⟨a, b⟩ hab heq ↦ hdiag ⟨a, ?_⟩, h⟩
        dsimp only at heq; rwa [← heq] at hab
    · rintro (⟨x, hx⟩ | ⟨_, h⟩)
      · rw [← Equiv.Perm.mem_cycleFinset.1 hx, cCycleSwap_mk]; rfl
      · exact h
  have hdisj : Disjoint
      (Finset.univ.filter fun Γ : Equiv.Perm.CycleQuotient (cAction X π) ↦
        ∃ x : X, (x, x) ∈ Equiv.Perm.cycleFinset (cAction X π) Γ)
      (Finset.univ.filter fun Γ : Equiv.Perm.CycleQuotient (cAction X π) ↦
        (∀ p ∈ Equiv.Perm.cycleFinset (cAction X π) Γ, p.1 ≠ p.2) ∧ cCycleSwap π Γ = Γ) := by
    rw [Finset.disjoint_left]
    intro Γ h1 h2
    obtain ⟨x, hx⟩ := (Finset.mem_filter.1 h1).2
    exact (Finset.mem_filter.1 h2).2.1 (x, x) hx rfl
  rw [heq, Finset.card_union_of_disjoint hdisj, card_diag_cCycles_eq, card_symm_nonDiag_cCycles_eq,
    Nat.Partition.delta_def, ← Equiv.Perm.map_cycleLen_eq_parts_partition π, Multiset.card_map,
    Finset.card_val, Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum]
  calc (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)).card +
        #{Γ₀ : Equiv.Perm.CycleQuotient π | Even (Equiv.Perm.cycleLen π Γ₀)}
      = ∑ _Γ₀ : Equiv.Perm.CycleQuotient π, 1 +
          ∑ Γ₀ : Equiv.Perm.CycleQuotient π, if Even (Equiv.Perm.cycleLen π Γ₀) then 1 else 0 := by
        rw [Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ Γ₀ : Equiv.Perm.CycleQuotient π,
          (1 + if Even (Equiv.Perm.cycleLen π Γ₀) then 1 else 0) :=
        Finset.sum_add_distrib.symm
    _ = ∑ Γ₀ : Equiv.Perm.CycleQuotient π,
          if Even (Equiv.Perm.cycleLen π Γ₀) then 2 else 1 :=
        Finset.sum_congr rfl fun Γ₀ _ ↦ by split_ifs <;> omega

/-- The quotient of `CycleQuotient (cAction X π)` under `swapSetoid π` has cardinality
`π.partition.gamma`. -/
theorem card_quotient_swapSetoid_eq_gamma {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) :
    Fintype.card (Quotient (swapSetoid π)) = π.partition.gamma := by
  classical
  have hburn := (cCycleSwap_involutive π).two_mul_totalOrbitCount_eq_card_add_achiralCount
  have htot : (cCycleSwap_involutive π).totalOrbitCount =
      Fintype.card (Quotient (swapSetoid π)) := by
    rw [Function.Involutive.totalOrbitCount_def, Fintype.card_eq_nat_card]
    exact Nat.card_congr (Quotient.congr (Equiv.refl _) fun _ _ ↦
      (cCycleSwap_involutive π).orbitRel_iff.trans (swapSetoid_rel_iff π).symm)
  have hcard : Nat.card (Equiv.Perm.CycleQuotient (cAction X π)) = π.partition.beta := by
    rw [Nat.card_eq_fintype_card, card_cCycles_eq_beta]
  have hach : (cCycleSwap_involutive π).achiralCount = π.partition.delta := by
    rw [Function.Involutive.achiralCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← card_symm_cCycles_eq_delta π]
    congr 1; ext Γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.isAchiral_iff,
      cCycleSwap_eq_self_iff]
  rw [htot, hcard, hach] at hburn
  rw [Nat.Partition.gamma_def]; omega

private def swapOrbitMk {X : Type*} (π : Equiv.Perm X) (p : X × X) :
    Quotient (swapSetoid π) :=
  Quotient.mk (swapSetoid π) (Quotient.mk (Equiv.Perm.SameCycle.setoid (cAction X π)) p)

private lemma swapOrbitMk_surjective {X : Type*} (π : Equiv.Perm X) :
    Function.Surjective (swapOrbitMk π) := fun q ↦ by
  obtain ⟨Γ, rfl⟩ := Quotient.mk_surjective q
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective Γ
  exact ⟨p, rfl⟩

private lemma swapOrbitMk_cAction {X : Type*} (π : Equiv.Perm X) (p : X × X) :
    swapOrbitMk π (cAction X π p) = swapOrbitMk π p := by
  dsimp only [swapOrbitMk]
  congr 1
  exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (.refl _ p))

private lemma swapOrbitMk_swap {X : Type*} (π : Equiv.Perm X) (p : X × X) :
    swapOrbitMk π p.swap = swapOrbitMk π p := by
  dsimp only [swapOrbitMk]
  refine Quotient.sound ((swapSetoid_rel_iff π).2 (Or.inr ?_))
  rw [cCycleSwap_mk, Prod.swap_swap]

private lemma swapOrbitMk_eq_iff {X : Type*} [Finite X] (π : Equiv.Perm X) (p₁ p₂ : X × X) :
    swapOrbitMk π p₁ = swapOrbitMk π p₂ ↔
      ∃ k : ℕ, ((cAction X π ^ k : Equiv.Perm (X × X)) p₁ = p₂ ∨
        (cAction X π ^ k : Equiv.Perm (X × X)) p₁.swap = p₂) := by
  change Quotient.mk (swapSetoid π) _ = Quotient.mk (swapSetoid π) _ ↔ _
  rw [Quotient.eq, swapSetoid_rel_iff]
  constructor
  · rintro (h | h)
    · obtain ⟨k, hk⟩ := (Quotient.exact h).exists_nat_pow_eq
      exact ⟨k, Or.inl hk⟩
    · rw [cCycleSwap_mk] at h
      obtain ⟨k, hk⟩ := (Quotient.exact h.symm).exists_nat_pow_eq
      exact ⟨k, Or.inr hk⟩
  · rintro ⟨k, hk | hk⟩
    · left; exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid (cAction X π)) ⟨(k : ℤ), hk⟩
    · right; rw [cCycleSwap_mk]
      exact (Quotient.sound (s := Equiv.Perm.SameCycle.setoid (cAction X π))
        ⟨(k : ℤ), hk⟩).symm

private lemma filter_swapOrbitMk_image {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    {A : Finset (X × X)} (hact : A.image (cAction X π) = A) (hsym : A.image Prod.swap = A) :
    (Finset.univ.filter fun p : X × X ↦ swapOrbitMk π p ∈ A.image (swapOrbitMk π)) = A := by
  have hpow : ∀ (k : ℕ) (p : X × X), p ∈ A → (cAction X π ^ k : Equiv.Perm (X × X)) p ∈ A := by
    intro k
    induction k with
    | zero => intro p hp; exact hp
    | succ k ih =>
      intro p hp
      rw [pow_succ', Equiv.Perm.mul_apply, ← hact]
      exact Finset.mem_image_of_mem _ (ih p hp)
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨?_, fun hp ↦ ⟨p, hp, rfl⟩⟩
  rintro ⟨q, hq, hEq⟩
  obtain ⟨k, hk | hk⟩ := (swapOrbitMk_eq_iff π q p).1 hEq
  · rw [← hk]; exact hpow k q hq
  · rw [← hk]; exact hpow k q.swap (hsym ▸ Finset.mem_image_of_mem _ hq)

private lemma image_swapOrbitMk_filter {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (B : Finset (Quotient (swapSetoid π))) :
    (Finset.univ.filter fun p : X × X ↦ swapOrbitMk π p ∈ B).image (swapOrbitMk π) = B := by
  ext q
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hmem, heq⟩ ↦ heq ▸ hmem, fun hq ↦ ?_⟩
  obtain ⟨p, hp⟩ := swapOrbitMk_surjective π q
  exact ⟨p, hp ▸ hq, hp⟩

/-- Canonical bijection between symmetric `π`-act-semirigid rank-`k` partial partitions of `X × X`
and rank-`k` partial partitions of the swap-orbit quotient `Quotient (swapSetoid π)`. -/
def actSemirigid_symmEquiv_swapQuotient {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (k : ℕ) :
    {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
        IsActSemirigid π P ∧ P.IsSymm ∧ #P.parts = k} ≃
      {G : PartialFinpartition (Finset.univ : Finset (Quotient (swapSetoid π))) //
        #G.parts = k} where
  toFun P :=
    ⟨{ parts := P.1.parts.image (Finset.image (swapOrbitMk π))
       supIndep := by
         rw [Finset.supIndep_iff_pairwiseDisjoint]; intro B₁ hB₁ B₂ hB₂ hne
         obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
         obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
         refine Finset.disjoint_left.2 fun q hq₁ hq₂ ↦ hne ?_
         obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.1 hq₁
         obtain ⟨p₂, hp₂, hpq⟩ := Finset.mem_image.1 hq₂
         have hp₂A₁ : p₂ ∈ A₁ := by
           have hmem := (Finset.mem_filter.2 ⟨Finset.mem_univ p₂,
             hpq ▸ Finset.mem_image_of_mem _ hp₁⟩ :
               p₂ ∈ Finset.univ.filter fun p ↦ swapOrbitMk π p ∈ A₁.image (swapOrbitMk π))
           rwa [filter_swapOrbitMk_image π (P.2.1 A₁ hA₁) (P.2.2.1 A₁ hA₁)] at hmem
         exact congrArg (Finset.image (swapOrbitMk π)) (P.1.eq_of_mem_parts hA₁ hA₂ hp₂A₁ hp₂)
       sup_le := Finset.subset_univ _
       bot_notMem := by
         rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨A, hA, hAe⟩
         obtain ⟨p, hp⟩ := P.1.nonempty_of_mem_parts hA
         exact Finset.notMem_empty (swapOrbitMk π p) (hAe ▸ Finset.mem_image_of_mem _ hp) },
     by
       dsimp only
       refine (Finset.card_image_of_injOn fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_).trans P.2.2.2
       have := congrArg (fun B ↦ Finset.univ.filter fun p : X × X ↦ swapOrbitMk π p ∈ B) hEq
       rwa [filter_swapOrbitMk_image π (P.2.1 A₁ hA₁) (P.2.2.1 A₁ hA₁),
         filter_swapOrbitMk_image π (P.2.1 A₂ hA₂) (P.2.2.1 A₂ hA₂)] at this⟩
  invFun G :=
    ⟨{ parts := G.1.parts.image fun B ↦ Finset.univ.filter fun p : X × X ↦ swapOrbitMk π p ∈ B
       supIndep := by
         rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A₁ hA₁ A₂ hA₂ hne
         obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA₁)
         obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA₂)
         refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ hne ?_
         rw [G.1.eq_of_mem_parts hB₁ hB₂ (Finset.mem_filter.1 hp₁).2 (Finset.mem_filter.1 hp₂).2]
       sup_le := Finset.subset_univ _
       bot_notMem := by
         rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨B, hB, hBe⟩
         obtain ⟨q, hq⟩ := G.1.nonempty_of_mem_parts hB
         obtain ⟨p, rfl⟩ := swapOrbitMk_surjective π q
         exact Finset.notMem_empty p (hBe ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩) },
     ⟨fun A hA ↦ by
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hA; ext p
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ by rwa [swapOrbitMk_cAction],
          fun hp ↦ ⟨(cAction X π).symm p, by
            have := swapOrbitMk_cAction π ((cAction X π).symm p)
            rw [Equiv.apply_symm_apply] at this
            rwa [← this], Equiv.apply_symm_apply _ _⟩⟩,
      fun A hA ↦ by
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hA; ext p
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ by rwa [swapOrbitMk_swap],
          fun hp ↦ ⟨p.swap, by rwa [swapOrbitMk_swap], Prod.swap_swap p⟩⟩,
      by
        dsimp only
        refine (Finset.card_image_of_injOn fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_).trans G.2
        have := congrArg (Finset.image (swapOrbitMk π)) hEq
        rwa [image_swapOrbitMk_filter π B₁, image_swapOrbitMk_filter π B₂] at this⟩⟩
  left_inv P := Subtype.ext <| PartialFinpartition.ext_parts fun A ↦ by
    dsimp only; rw [Finset.image_image, Finset.mem_image]
    simp only [Function.comp_apply]
    exact ⟨fun ⟨A₀, hA₀, hEq⟩ ↦
        (filter_swapOrbitMk_image π (P.2.1 A₀ hA₀) (P.2.2.1 A₀ hA₀) ▸ hEq) ▸ hA₀,
      fun hA ↦ ⟨A, hA, filter_swapOrbitMk_image π (P.2.1 A hA) (P.2.2.1 A hA)⟩⟩
  right_inv G := Subtype.ext <| PartialFinpartition.ext_parts fun B ↦ by
    dsimp only; rw [Finset.image_image, Finset.mem_image]
    simp only [Function.comp_apply, image_swapOrbitMk_filter]
    exact ⟨fun ⟨B₀, hB₀, hEq⟩ ↦ hEq ▸ hB₀, fun hB ↦ ⟨B, hB, rfl⟩⟩

/-- Exact enumeration of symmetric `π`-act-semirigid rank-`k` partial partitions of `X × X`:
`(π.partition.gamma + 1).stirlingSecond (k + 1)`. -/
theorem card_actSemirigid_symm_rank_eq_stirlingSecond {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        IsActSemirigid π P ∧ P.IsSymm ∧ #P.parts = k} =
      (π.partition.gamma + 1).stirlingSecond (k + 1) := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (actSemirigid_symmEquiv_swapQuotient π k),
    Fintype.card_subtype, PartialFinpartition.card_filter_card_parts_eq, Finset.card_univ,
    card_quotient_swapSetoid_eq_gamma]

/-- Rank-`k` symmetric semirigid bound under `π`:
`#{P | IsSemirigidPart P ∧ P.IsSymm ∧ cAction X π • P = P ∧ #P.parts = k} ≤
(π.partition.gamma + 1).stirlingSecond (k + 1)`. -/
theorem card_semirigid_symm_rank_stabilized_le {X : Type*} [Fintype X] [DecidableEq X]
    (π : Equiv.Perm X) (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset (X × X)) |
        IsSemirigidPart P ∧ P.IsSymm ∧ cAction X π • P = P ∧ #P.parts = k} ≤
      (π.partition.gamma + 1).stirlingSecond (k + 1) := by
  rw [← card_actSemirigid_symm_rank_eq_stirlingSecond π k]
  refine Finset.card_le_card fun P hP ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  exact ⟨isActSemirigid_of_isSemirigidPart hP.1 hP.2.2.1, hP.2.1, hP.2.2.2⟩

end DeltaGammaAndStirlingBound

/-! ### 3. Commutative Semirigid Classes and Theorem `\label{comm}` -/

section TheoremComm

/-- Number of isomorphism classes of commutative semirigid $3$-nilpotent semigroups of order
`n`. -/
@[expose] noncomputable def commSemirigidCount (n : ℕ) : ℕ :=
  Nat.card {c : ThreeNilpSemigroup.IsoClass n //
    ThreeNilpSemigroup.IsSemirigidClass c ∧ IsCommClass c}

/-- Definitional unfolding of `commSemirigidCount`. -/
theorem commSemirigidCount_def (n : ℕ) :
    commSemirigidCount n =
      Nat.card {c : ThreeNilpSemigroup.IsoClass n //
        ThreeNilpSemigroup.IsSemirigidClass c ∧ IsCommClass c} := rfl

/-- The rational bounding sum of Theorem `\label{comm}`:
`∑ r ∈ Finset.Icc 1 (n - 2), ∑ p : Nat.Partition r, ((p.gamma + 1).stirlingSecond (n - r) : ℚ) /
(p.weight : ℚ)`. -/
@[expose] def commUpperBound (n : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 (n - 2),
    ∑ p : Nat.Partition r, ((p.gamma + 1).stirlingSecond (n - r) : ℚ) / (p.weight : ℚ)

/-- Definitional unfolding of `commUpperBound`. -/
theorem commUpperBound_def (n : ℕ) :
    commUpperBound n =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        ∑ p : Nat.Partition r, ((p.gamma + 1).stirlingSecond (n - r) : ℚ) / (p.weight : ℚ) := rfl

/-- Swap symmetry on `X × X` is invariant under the p-action of `cAction X π`. -/
theorem isSymm_smul_cAction {X : Type*} [Fintype X] [DecidableEq X] (π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    (cAction X π • P).IsSymm ↔ P.IsSymm := by
  rw [cAction_def]
  exact PartialFinpartition.isSymm_prodCongr π P

/-- Orbit-level swap-symmetry predicate on `Quotient (pOrbitSetoid X k)`. -/
def IsSymmOrbit {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (q : Quotient (pOrbitSetoid X k)) : Prop :=
  Quotient.liftOn q (fun P ↦ P.1.IsSymm) fun P₁ P₂ ⟨π, h⟩ ↦
    propext (by rw [← h, isSymm_smul_cAction])

@[simp]
theorem isSymmOrbit_mk {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (P : {P : PartialFinpartition (Finset.univ : Finset (X × X)) // #P.parts = k}) :
    IsSymmOrbit (Quotient.mk (pOrbitSetoid X k) P) ↔ P.1.IsSymm := Iff.rfl

private def meSymm {A B : Type*} (mA : Mul A) (mB : Mul B) (e : @MulEquiv A B mA mB) :
    @MulEquiv B A mB mA := @MulEquiv.symm A B mA mB e

private def meTrans {A B C : Type*} (mA : Mul A) (mB : Mul B) (mC : Mul C)
    (e₁ : @MulEquiv A B mA mB) (e₂ : @MulEquiv B C mB mC) :
    @MulEquiv A C mA mC := @MulEquiv.trans A B C mA mB mC e₁ e₂

private def mapPartition {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    PartialFinpartition (Finset.univ : Finset (Y × Y)) where
  parts := P.parts.image (Finset.image (Equiv.prodCongr e e))
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun B₁ hB₁ B₂ hB₂ hne ↦ by
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 hp₁
    obtain ⟨q₂, hq₂, hqeq⟩ := Finset.mem_image.1 hp₂
    rw [P.eq_of_mem_parts hA₁ hA₂ hq₁ (((Equiv.prodCongr e e).injective hqeq.symm) ▸ hq₂)]
  sup_le := Finset.subset_univ _
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨B, hB, hBe⟩
    obtain ⟨p, hp⟩ := P.nonempty_of_mem_parts hB
    exact Finset.notMem_empty (Equiv.prodCongr e e p)
      (hBe ▸ Finset.mem_image_of_mem (Equiv.prodCongr e e) hp)

private lemma mem_mapPartition_parts {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    {P : PartialFinpartition (Finset.univ : Finset (X × X))} {B : Finset (Y × Y)} :
    B ∈ (mapPartition e P).parts ↔ B.image (Equiv.prodCongr e.symm e.symm) ∈ P.parts := by
  have hinv : ∀ A : Finset (X × X),
      (A.image (Equiv.prodCongr e e)).image (Equiv.prodCongr e.symm e.symm) = A := fun A ↦ by
    ext ⟨x, y⟩; simp
  have hfwd : ∀ A : Finset (Y × Y),
      (A.image (Equiv.prodCongr e.symm e.symm)).image (Equiv.prodCongr e e) = A := fun A ↦ by
    ext ⟨x, y⟩; simp
  change B ∈ P.parts.image (Finset.image (Equiv.prodCongr e e)) ↔ _; rw [Finset.mem_image]
  exact ⟨fun ⟨A, hA, h⟩ ↦ h ▸ (hinv A).symm ▸ hA, fun hB ↦ ⟨_, hB, hfwd B⟩⟩

private lemma card_parts_mapPartition {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    #(mapPartition e P).parts = #P.parts :=
  Finset.card_image_of_injective P.parts (Finset.image_injective (Equiv.prodCongr e e).injective)

private def presentationSemigroupMapEquiv {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    presentationSemigroup P ≃* presentationSemigroup (mapPartition e P) :=
  let eK : P.parts ≃ (mapPartition e P).parts :=
    { toFun := fun B ↦ ⟨B.1.image (Equiv.prodCongr e e), Finset.mem_image_of_mem _ B.2⟩
      invFun := fun B ↦ ⟨B.1.image (Equiv.prodCongr e.symm e.symm),
        (mem_mapPartition_parts e).1 B.2⟩
      left_inv := fun B ↦ Subtype.ext (by ext ⟨x, y⟩; simp)
      right_inv := fun B ↦ Subtype.ext (by ext ⟨x, y⟩; simp) }
  { toFun := fun u ↦ match u.val with
      | none => 0 | some (Sum.inl x) => ThreeNilpExt.gen (e x)
      | some (Sum.inr B) => ThreeNilpExt.prod (eK B)
    invFun := fun v ↦ match v.val with
      | none => 0 | some (Sum.inl y) => ThreeNilpExt.gen (e.symm y)
      | some (Sum.inr B) => ThreeNilpExt.prod (eK.symm B)
    left_inv := fun u ↦ by
      induction u using ThreeNilpExt.cases <;> simp [ThreeNilpExt.val_gen, ThreeNilpExt.val_prod]
    right_inv := fun v ↦ by
      induction v using ThreeNilpExt.cases <;> simp [ThreeNilpExt.val_gen, ThreeNilpExt.val_prod]
    map_mul' := fun u v ↦ by
      induction u using ThreeNilpExt.cases with
      | h0 => simp [ThreeNilpExt.val_zero_eq]
      | hgen x =>
        induction v using ThreeNilpExt.cases with
        | h0 => simp [ThreeNilpExt.val_zero_eq, ThreeNilpExt.val_gen]
        | hgen y =>
          dsimp only [ThreeNilpExt.val_gen]
          rw [ThreeNilpExt.gen_mul_gen, ThreeNilpExt.gen_mul_gen]
          cases hm : presentationMap P (x, y) with
          | none =>
            have hm' : presentationMap (mapPartition e P) (e x, e y) = none := by
              rw [presentationMap_eq_none_iff] at hm ⊢; intro B hB hxy
              exact hm _ ((mem_mapPartition_parts e).1 hB)
                (Finset.mem_image.2 ⟨(e x, e y), hxy, by simp⟩)
            rw [hm']; rfl
          | some B =>
            have hm' : presentationMap (mapPartition e P) (e x, e y) = some (eK B) := by
              rw [presentationMap_eq_some_iff] at hm ⊢
              exact Finset.mem_image.2 ⟨(x, y), hm, rfl⟩
            rw [hm']; rfl
        | hprod _ => simp [ThreeNilpExt.val_gen, ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq]
      | hprod _ => simp [ThreeNilpExt.val_prod, ThreeNilpExt.val_zero_eq] }

private lemma isSemirigidPart_mapPartition {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsSemirigidPart (mapPartition e P) ↔ IsSemirigidPart P := by
  rw [← isSemirigid_presentationSemigroup_iff, ← isSemirigid_presentationSemigroup_iff]
  exact (isSemirigid_mulEquiv_iff (presentationSemigroupMapEquiv e P)).symm

private lemma isSymm_mapPartition {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    (mapPartition e P).IsSymm ↔ P.IsSymm := by
  rw [← isCommutative_presentationSemigroup_iff, ← isCommutative_presentationSemigroup_iff]
  exact (isCommutative_mulEquiv_iff (presentationSemigroupMapEquiv e P)).symm

private lemma mulEquiv_mem_setMulPow_two {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) {a : S} :
    a ∈ setMulPow (Set.univ : Set S) 2 ↔ e a ∈ setMulPow (Set.univ : Set T) 2 := by
  rw [mem_setMulPow_two_iff, mem_setMulPow_two_iff]
  exact ⟨fun ⟨u, v, huv⟩ ↦ ⟨e u, e v, by rw [← map_mul, huv]⟩,
    fun ⟨u, v, huv⟩ ↦ ⟨e.symm u, e.symm v, e.injective (by simp [huv])⟩⟩

private lemma semigroupRank_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    Nat.card {x : S // x ∉ setMulPow (Set.univ : Set S) 2} =
      Nat.card {y : T // y ∉ setMulPow (Set.univ : Set T) 2} :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, fun hmem ↦ x.2 ((mulEquiv_mem_setMulPow_two e).2 hmem)⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun hmem ↦
        y.2 (by simpa using (mulEquiv_mem_setMulPow_two e).1 hmem)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

private lemma presentation_semigroupRank {X : Type*} [Fintype X] [DecidableEq X]
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    Nat.card {a : presentationSemigroup P //
      a ∉ setMulPow (Set.univ : Set (presentationSemigroup P)) 2} = Fintype.card X := by
  have hiff := fun a ↦ threeNilpExt_notMem_setMulPow_two_iff
    (presentationMap_surjective_some P) (a := a)
  exact (Nat.card_congr
    { toFun := fun a ↦ (hiff a.1).1 a.2 |>.choose
      invFun := fun x ↦ ⟨ThreeNilpExt.gen x, (hiff (ThreeNilpExt.gen x)).2 ⟨x, rfl⟩⟩
      left_inv := fun a ↦ Subtype.ext ((hiff a.1).1 a.2 |>.choose_spec).symm
      right_inv := fun x ↦ ThreeNilpExt.gen_inj.1 ((hiff (ThreeNilpExt.gen x)).1
        ((hiff (ThreeNilpExt.gen x)).2 ⟨x, rfl⟩) |>.choose_spec).symm }).trans
    Nat.card_eq_fintype_card

private lemma semigroupRank_eq_card_repGens {n : ℕ} (S : Semigroup.ThreeNilpSemigroup n) :
    semigroupRank S = #(threeNilpSemigroupEquiv n S).1.1 := by
  let d := threeNilpSemigroupEquiv n S
  let φ := threeNilpSemigroupEquiv_mulEquiv_presentation S
  exact (@semigroupRank_of_mulEquiv (Fin n) (presentationSemigroup d.2.2.1.1) S.1
    ThreeNilpExt.instSemigroupWithZero.toSemigroup φ).trans
    ((presentation_semigroupRank d.2.2.1.1).trans (Fintype.card_coe d.1.1))

private noncomputable def presentationToThreeNilpSemigroup {X : Type*} [Fintype X] [DecidableEq X]
    {n : ℕ} (P : PartialFinpartition (Finset.univ : Finset (X × X))) (hP : P.parts.Nonempty)
    (hcard : Fintype.card X + #P.parts + 1 = n) : Semigroup.ThreeNilpSemigroup n :=
  let φ : Fin n ≃ presentationSemigroup P :=
    (Fintype.equivFinOfCardEq (by rw [card_presentationSemigroup, hcard])).symm
  let S : Semigroup (Fin n) := @Semigroup.mk (Fin n) ⟨fun a b ↦ φ.symm (φ a * φ b)⟩
    fun a b c ↦ congrArg φ.symm (by
      change φ (φ.symm (φ a * φ b)) * φ c = φ a * φ (φ.symm (φ b * φ c))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, mul_assoc])
  let eInv := @MulEquiv.mk (presentationSemigroup P) (Fin n)
    ThreeNilpExt.instSemigroupWithZero.toMul S.toMul φ.symm fun u v ↦ by
      change φ.symm (u * v) = φ.symm (φ (φ.symm u) * φ (φ.symm v))
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
  ⟨S, @IsThreeNilpotent.of_mulEquiv (presentationSemigroup P) (Fin n)
    ThreeNilpExt.instSemigroupWithZero.toSemigroup S eInv
    ((isThreeNilpotent_presentationSemigroup_iff P).2 hP)⟩

private lemma presentationToThreeNilpSemigroup_mulEquiv {X : Type*} [Fintype X] [DecidableEq X]
    (n : ℕ) (P : PartialFinpartition (Finset.univ : Finset (X × X))) (hP : P.parts.Nonempty)
    (hcard : Fintype.card X + #P.parts + 1 = n) :
    Nonempty (@MulEquiv (Fin n) (presentationSemigroup P)
      (presentationToThreeNilpSemigroup P hP hcard).1.toMul
      ThreeNilpExt.instSemigroupWithZero.toMul) := by
  let φ : Fin n ≃ presentationSemigroup P :=
    (Fintype.equivFinOfCardEq (by rw [card_presentationSemigroup, hcard])).symm
  exact ⟨@MulEquiv.mk (Fin n) (presentationSemigroup P)
    (presentationToThreeNilpSemigroup P hP hcard).1.toMul
    ThreeNilpExt.instSemigroupWithZero.toMul φ fun _ _ ↦ φ.apply_symm_apply _⟩

private lemma isoMk_presentation_eq_of_mulEquiv {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    {S : Semigroup.ThreeNilpSemigroup n}
    {P : PartialFinpartition (Finset.univ : Finset (X × X))}
    (hP : P.parts.Nonempty) (hcard : Fintype.card X + #P.parts + 1 = n)
    (e : @MulEquiv (Fin n) (presentationSemigroup P)
      S.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul) :
    Semigroup.ThreeNilpSemigroup.isoMk (presentationToThreeNilpSemigroup P hP hcard) =
      Semigroup.ThreeNilpSemigroup.isoMk S := by
  rw [Semigroup.ThreeNilpSemigroup.isoMk_eq_iff_mulEquiv]
  obtain ⟨eP⟩ := presentationToThreeNilpSemigroup_mulEquiv n P hP hcard
  exact ⟨meTrans _ ThreeNilpExt.instSemigroupWithZero.toMul _ eP
    (meSymm S.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul e)⟩

private lemma sigma_pOrbit_eq_of_mulEquiv {n r₁ r₂ : ℕ} {hr₁ : r₁ ∈ Finset.Icc 1 (n - 2)}
    {hr₂ : r₂ ∈ Finset.Icc 1 (n - 2)}
    {P₁ : {P : PartialFinpartition (Finset.univ : Finset (Fin r₁ × Fin r₁)) //
      #P.parts = n - r₁ - 1}}
    {P₂ : {P : PartialFinpartition (Finset.univ : Finset (Fin r₂ × Fin r₂)) //
      #P.parts = n - r₂ - 1}} (hr : r₁ = r₂)
    (hmul : Nonempty (presentationSemigroup (mapPartition (finCongr hr) P₁.1) ≃*
      presentationSemigroup P₂.1)) :
    (⟨⟨r₁, hr₁⟩, Quotient.mk (pOrbitSetoid (Fin r₁) (n - r₁ - 1)) P₁⟩ :
        Σ r : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin r) (n - r - 1))) =
      ⟨⟨r₂, hr₂⟩, Quotient.mk (pOrbitSetoid (Fin r₂) (n - r₂ - 1)) P₂⟩ := by
  subst hr
  have hmap : mapPartition (finCongr (rfl : r₁ = r₁)) P₁.1 = P₁.1 :=
    PartialFinpartition.ext_parts fun B ↦ by simp [mapPartition, finCongr]
  rw [hmap, presentationSemigroup_mulEquiv_iff_sameOrbit] at hmul
  exact congrArg (Sigma.mk (⟨r₁, hr₁⟩ : Finset.Icc 1 (n - 2)))
    (@Quotient.sound _ (pOrbitSetoid (Fin r₁) (n - r₁ - 1)) P₁ P₂ hmul)

private noncomputable def semigroupToPOrbit (n : ℕ) (S : Semigroup.ThreeNilpSemigroup n) :
    Σ r : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin r) (n - r - 1)) :=
  let d := threeNilpSemigroupEquiv n S
  let eX : d.1.1 ≃ Fin #d.1.1 := Fintype.equivFinOfCardEq (Fintype.card_coe d.1.1)
  ⟨⟨#d.1.1, Finset.mem_Icc.2 d.1.2⟩, Quotient.mk (pOrbitSetoid (Fin #d.1.1) (n - #d.1.1 - 1))
    ⟨mapPartition eX d.2.2.1.1, (card_parts_mapPartition eX d.2.2.1.1).trans d.2.2.1.2⟩⟩

private lemma semigroupToPOrbit_eq_mk {n r : ℕ} {S : Semigroup.ThreeNilpSemigroup n}
    (hr : r ∈ Finset.Icc 1 (n - 2))
    (P : {P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) // #P.parts = n - r - 1})
    (eS : @MulEquiv (Fin n) (presentationSemigroup P.1)
      S.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul) :
    semigroupToPOrbit n S = ⟨⟨r, hr⟩, Quotient.mk (pOrbitSetoid (Fin r) (n - r - 1)) P⟩ := by
  let d := threeNilpSemigroupEquiv n S
  let eX : d.1.1 ≃ Fin #d.1.1 := Fintype.equivFinOfCardEq (Fintype.card_coe d.1.1)
  have hrank : #d.1.1 = r := by
    rw [← semigroupRank_eq_card_repGens S]
    exact (@semigroupRank_of_mulEquiv (Fin n) (presentationSemigroup P.1) S.1
      ThreeNilpExt.instSemigroupWithZero.toSemigroup eS).trans
      ((presentation_semigroupRank P.1).trans (Fintype.card_fin r))
  refine sigma_pOrbit_eq_of_mulEquiv hrank ?_
  let mP : Mul (presentationSemigroup P.1) := ThreeNilpExt.instSemigroupWithZero.toMul
  let mD : Mul (presentationSemigroup d.2.2.1.1) := ThreeNilpExt.instSemigroupWithZero.toMul
  let φDP : presentationSemigroup d.2.2.1.1 ≃* presentationSemigroup P.1 :=
    meTrans mD S.1.toMul mP
      (meSymm S.1.toMul mD (threeNilpSemigroupEquiv_mulEquiv_presentation S)) eS
  exact ⟨((presentationSemigroupMapEquiv eX d.2.2.1.1).trans
    (presentationSemigroupMapEquiv (finCongr hrank) (mapPartition eX d.2.2.1.1))).symm.trans φDP⟩

private lemma semigroupToPOrbit_eq_of_mulEquiv {n : ℕ} {S₁ S₂ : Semigroup.ThreeNilpSemigroup n}
    (φ : @MulEquiv (Fin n) (Fin n) S₁.1.toMul S₂.1.toMul) :
    semigroupToPOrbit n S₁ = semigroupToPOrbit n S₂ := by
  let d₂ := threeNilpSemigroupEquiv n S₂
  let eX₂ : d₂.1.1 ≃ Fin #d₂.1.1 := Fintype.equivFinOfCardEq (Fintype.card_coe d₂.1.1)
  let P₂ : {P : PartialFinpartition (Finset.univ : Finset (Fin #d₂.1.1 × Fin #d₂.1.1)) //
      #P.parts = n - #d₂.1.1 - 1} :=
    ⟨mapPartition eX₂ d₂.2.2.1.1, (card_parts_mapPartition eX₂ d₂.2.2.1.1).trans d₂.2.2.1.2⟩
  let mD₂ : Mul (presentationSemigroup d₂.2.2.1.1) := ThreeNilpExt.instSemigroupWithZero.toMul
  let mP₂ : Mul (presentationSemigroup P₂.1) := ThreeNilpExt.instSemigroupWithZero.toMul
  let e12 := meTrans S₁.1.toMul S₂.1.toMul mD₂ φ (threeNilpSemigroupEquiv_mulEquiv_presentation S₂)
  exact semigroupToPOrbit_eq_mk (Finset.mem_Icc.2 d₂.1.2) P₂
    (meTrans S₁.1.toMul mD₂ mP₂ e12 (presentationSemigroupMapEquiv eX₂ d₂.2.2.1.1))

private noncomputable def pOrbitSigmaToIsoClassLocal (n : ℕ)
    (x : Σ r : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin r) (n - r - 1))) :
    Semigroup.ThreeNilpSemigroup.IsoClass n :=
  let ⟨⟨r, hr⟩, q⟩ := x
  have hr1 := (Finset.mem_Icc.1 hr).1; have hr2 := (Finset.mem_Icc.1 hr).2
  Quotient.liftOn q
    (fun P ↦
      have hP : #P.1.parts = n - r - 1 := P.2
      Semigroup.ThreeNilpSemigroup.isoMk (presentationToThreeNilpSemigroup P.1
        (Finset.card_pos.1 (by omega)) (by rw [Fintype.card_fin, hP]; omega)))
    (fun P₁ P₂ ⟨π, hπ⟩ ↦ by
      dsimp only
      have hP₁ : #P₁.1.parts = n - r - 1 := P₁.2
      have hP₂ : #P₂.1.parts = n - r - 1 := P₂.2
      have hc₁ : Fintype.card (Fin r) + #P₁.1.parts + 1 = n := by
        rw [Fintype.card_fin, hP₁]; omega
      have hc₂ : Fintype.card (Fin r) + #P₂.1.parts + 1 = n := by
        rw [Fintype.card_fin, hP₂]; omega
      obtain ⟨e₂⟩ := presentationToThreeNilpSemigroup_mulEquiv n P₂.1
        (Finset.card_pos.1 (by omega)) hc₂
      let φ : presentationSemigroup P₂.1 ≃* presentationSemigroup P₁.1 :=
        ((presentationSemigroupCongr π P₁.1).trans (by rw [hπ])).symm
      exact isoMk_presentation_eq_of_mulEquiv (Finset.card_pos.1 (by omega)) hc₁
        (meTrans _ ThreeNilpExt.instSemigroupWithZero.toMul _ e₂ φ))

private noncomputable def isoClassEquivPOrbitsLocal (n : ℕ) :
    Semigroup.ThreeNilpSemigroup.IsoClass n ≃
      Σ r : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin r) (n - r - 1)) where
  toFun c := Quotient.liftOn' c (semigroupToPOrbit n) fun _ _ h ↦
    let ⟨φ⟩ := Semigroup.ThreeNilpSemigroup.mulEquiv_iff_orbitRel.mpr h
    semigroupToPOrbit_eq_of_mulEquiv φ
  invFun := pOrbitSigmaToIsoClassLocal n
  left_inv c := Semigroup.ThreeNilpSemigroup.isoClass_inductionOn c fun S ↦ by
    let d := threeNilpSemigroupEquiv n S
    let eX : d.1.1 ≃ Fin #d.1.1 := Fintype.equivFinOfCardEq (Fintype.card_coe d.1.1)
    let P' := mapPartition eX d.2.2.1.1
    have hP'card : #P'.parts = n - #d.1.1 - 1 :=
      (card_parts_mapPartition eX d.2.2.1.1).trans d.2.2.1.2
    have h1 := d.1.2.1; have h2 := d.1.2.2
    change pOrbitSigmaToIsoClassLocal n ⟨⟨#d.1.1, Finset.mem_Icc.2 d.1.2⟩,
      Quotient.mk _ ⟨P', hP'card⟩⟩ = Semigroup.ThreeNilpSemigroup.isoMk S
    dsimp only [pOrbitSigmaToIsoClassLocal]; rw [Quotient.liftOn_mk]
    exact isoMk_presentation_eq_of_mulEquiv (Finset.card_pos.1 (by rw [hP'card]; omega))
      (by rw [Fintype.card_fin, hP'card]; omega)
      (meTrans S.1.toMul ThreeNilpExt.instSemigroupWithZero.toMul
        ThreeNilpExt.instSemigroupWithZero.toMul
        (threeNilpSemigroupEquiv_mulEquiv_presentation S)
        (presentationSemigroupMapEquiv eX d.2.2.1.1))
  right_inv x := by
    rcases x with ⟨⟨r, hr⟩, q⟩
    induction q using Quotient.inductionOn with | h P =>
    have hP : #P.1.parts = n - r - 1 := P.2
    have h1 := (Finset.mem_Icc.1 hr).1; have h2 := (Finset.mem_Icc.1 hr).2
    obtain ⟨eS⟩ := presentationToThreeNilpSemigroup_mulEquiv n P.1
      (Finset.card_pos.1 (by omega)) (by rw [Fintype.card_fin, hP]; omega)
    exact semigroupToPOrbit_eq_mk hr P eS

private lemma isoClassEquivPOrbitsLocal_mk {n : ℕ} (S : ThreeNilpSemigroup n) :
    isoClassEquivPOrbitsLocal n (ThreeNilpSemigroup.isoMk S) = semigroupToPOrbit n S := rfl

private lemma comm_semirigid_iff_orbit {n : ℕ} (c : ThreeNilpSemigroup.IsoClass n) :
    (ThreeNilpSemigroup.IsSemirigidClass c ∧ IsCommClass c) ↔
      IsSemirigidOrbit (isoClassEquivPOrbitsLocal n c).2 ∧
        IsSymmOrbit (isoClassEquivPOrbitsLocal n c).2 :=
  ThreeNilpSemigroup.isoClass_inductionOn c fun S ↦ by
    let d := threeNilpSemigroupEquiv n S
    let eX : d.1.1 ≃ Fin #d.1.1 := Fintype.equivFinOfCardEq (Fintype.card_coe d.1.1)
    let P' : {P : PartialFinpartition (Finset.univ : Finset (Fin #d.1.1 × Fin #d.1.1)) //
        #P.parts = n - #d.1.1 - 1} :=
      ⟨mapPartition eX d.2.2.1.1, (card_parts_mapPartition eX d.2.2.1.1).trans d.2.2.1.2⟩
    have hsemi : ThreeNilpSemigroup.IsSemirigidClass (ThreeNilpSemigroup.isoMk S) ↔
        IsSemirigidPart d.2.2.1.1 :=
      (ThreeNilpSemigroup.isSemirigidClass_mk S).trans
        ((@isSemirigid_mulEquiv_iff (Fin n) (presentationSemigroup d.2.2.1.1) S.1
            ThreeNilpExt.instSemigroupWithZero.toSemigroup
            (threeNilpSemigroupEquiv_mulEquiv_presentation S)).trans
          (isSemirigid_presentationSemigroup_iff _))
    have hcomm : IsCommClass (ThreeNilpSemigroup.isoMk S) ↔ d.2.2.1.1.IsSymm :=
      (isCommClass_mk S).trans (threeNilpSemigroupEquiv_isCommutative_iff S)
    rw [hsemi, hcomm, isoClassEquivPOrbitsLocal_mk]
    unfold semigroupToPOrbit; dsimp only
    exact and_congr
      ((isSemirigidPart_mapPartition eX d.2.2.1.1).symm.trans (isSemirigidOrbit_mk P').symm)
      ((isSymm_mapPartition eX d.2.2.1.1).symm.trans (isSymmOrbit_mk P').symm)

/-- Canonical bijection between commutative semirigid $3$-nilpotent isomorphism classes of
order `n` and symmetric semirigid p-action orbits summed over `r ∈ Finset.Icc 1 (n - 2)`. -/
noncomputable def commSemirigidClassEquiv_pOrbits (n : ℕ) :
    {c : ThreeNilpSemigroup.IsoClass n //
        ThreeNilpSemigroup.IsSemirigidClass c ∧ IsCommClass c} ≃
      Σ r : Finset.Icc 1 (n - 2),
        {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) //
          IsSemirigidOrbit q ∧ IsSymmOrbit q} :=
  let e1 : {c : ThreeNilpSemigroup.IsoClass n //
        ThreeNilpSemigroup.IsSemirigidClass c ∧ IsCommClass c} ≃
      {x : Σ r : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin r) (n - r - 1)) //
        IsSemirigidOrbit x.2 ∧ IsSymmOrbit x.2} :=
    (Equiv.subtypeEquivRight comm_semirigid_iff_orbit).trans
      (Equiv.subtypeEquiv (isoClassEquivPOrbitsLocal n) fun _ ↦ Iff.rfl)
  let e2 : {x : Σ r : Finset.Icc 1 (n - 2), Quotient (pOrbitSetoid (Fin r) (n - r - 1)) //
        IsSemirigidOrbit x.2 ∧ IsSymmOrbit x.2} ≃
      Σ r : Finset.Icc 1 (n - 2),
        {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) //
          IsSemirigidOrbit q ∧ IsSymmOrbit q} :=
    ⟨fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  e1.trans e2

/-- Orbit-sum decomposition of `commSemirigidCount n`. -/
theorem commSemirigidCount_eq_sum_orbits (n : ℕ) :
    commSemirigidCount n =
      ∑ r ∈ Finset.Icc 1 (n - 2),
        Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) //
          IsSemirigidOrbit q ∧ IsSymmOrbit q} := by
  rw [commSemirigidCount_def, Nat.card_congr (commSemirigidClassEquiv_pOrbits n), Nat.card_sigma]
  exact Finset.sum_coe_sort (Finset.Icc 1 (n - 2))
    (fun r ↦ Nat.card {q : Quotient (pOrbitSetoid (Fin r) (n - r - 1)) //
      IsSemirigidOrbit q ∧ IsSymmOrbit q})

/-- Burnside orbit-counting formula on the subact of symmetric semirigid rank-`k` partial
partitions of `Fin r × Fin r`. -/
theorem card_semirigid_symm_pOrbits_mul_factorial (r k : ℕ) :
    Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) // IsSemirigidOrbit q ∧ IsSymmOrbit q} *
        r ! =
      ∑ π : Equiv.Perm (Fin r),
        #{P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) |
          IsSemirigidPart P ∧ P.IsSymm ∧ cAction (Fin r) π • P = P ∧ #P.parts = k} := by
  classical
  let instMA : MulAction (Equiv.Perm (Fin r))
      (PartialFinpartition (Finset.univ : Finset (Fin r × Fin r))) :=
    MulAction.compHom _ (cAction (Fin r))
  let S : SubMulAction (Equiv.Perm (Fin r))
      (PartialFinpartition (Finset.univ : Finset (Fin r × Fin r))) :=
    ⟨{P | IsSemirigidPart P ∧ P.IsSymm ∧ #P.parts = k}, fun π P hP ↦
      ⟨(isSemirigidPart_smul π P).2 hP.1, (isSymm_smul_cAction π P).2 hP.2.1,
        (smul_cAction_card_parts π P).trans hP.2.2⟩⟩
  have hburn : (∑ π : Equiv.Perm (Fin r), Nat.card (MulAction.fixedBy (↥S) π)) =
      Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin r)) (↥S)) * r ! := by
    have hcard : Nat.card (Equiv.Perm (Fin r)) = r ! := by simp [Fintype.card_perm]
    simpa only [Fintype.card_eq_nat_card, hcard] using
      MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin r)) (↥S)
  have hinv {π : Equiv.Perm (Fin r)} {P₁ P₂ : PartialFinpartition
      (Finset.univ : Finset (Fin r × Fin r))} (h : cAction (Fin r) π • P₂ = P₁) :
      cAction (Fin r) π⁻¹ • P₁ = P₂ := by
    rw [← h, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  let eQuot : MulAction.orbitRel.Quotient (Equiv.Perm (Fin r)) (↥S) ≃
      {q : Quotient (pOrbitSetoid (Fin r) k) // IsSemirigidOrbit q ∧ IsSymmOrbit q} :=
    ⟨fun q ↦ Quotient.liftOn q
        (fun P ↦ ⟨Quotient.mk (pOrbitSetoid (Fin r) k) ⟨P.1, P.2.2.2⟩,
          (isSemirigidOrbit_mk ⟨P.1, P.2.2.2⟩).2 P.2.1,
          (isSymmOrbit_mk ⟨P.1, P.2.2.2⟩).2 P.2.2.1⟩)
        fun _ _ h ↦ Subtype.ext (Quotient.sound <|
          let ⟨π, hπ⟩ := MulAction.orbitRel_apply.1 h; ⟨π⁻¹, hinv (congrArg Subtype.val hπ)⟩),
     fun q ↦ Quotient.mk _ ⟨q.1.out.1,
       (isSemirigidOrbit_mk q.1.out).1 ((Quotient.out_eq q.1).symm ▸ q.2.1),
       (isSymmOrbit_mk q.1.out).1 ((Quotient.out_eq q.1).symm ▸ q.2.2), q.1.out.2⟩,
     fun q ↦ Quotient.inductionOn q fun P ↦ Quotient.sound <| by
       obtain ⟨π, hπ⟩ := quotient_pOrbitSetoid_mk_eq_iff.1
         (Quotient.out_eq (Quotient.mk (pOrbitSetoid (Fin r) k) ⟨P.1, P.2.2.2⟩))
       exact MulAction.mem_orbit_iff.2 ⟨π⁻¹, Subtype.ext (hinv hπ)⟩,
     fun q ↦ Subtype.ext (Quotient.out_eq q.1)⟩
  rw [← Nat.card_congr eQuot, ← hburn]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  let e : MulAction.fixedBy (↥S) π ≃
      {P : PartialFinpartition (Finset.univ : Finset (Fin r × Fin r)) //
        IsSemirigidPart P ∧ P.IsSymm ∧ cAction (Fin r) π • P = P ∧ #P.parts = k} :=
    ⟨fun P ↦ ⟨P.1.1, P.1.2.1, P.1.2.2.1, congrArg Subtype.val (MulAction.mem_fixedBy.1 P.2),
        P.1.2.2.2⟩,
     fun P ↦ ⟨⟨P.1, P.2.1, P.2.2.1, P.2.2.2.2⟩,
       MulAction.mem_fixedBy.2 (Subtype.ext P.2.2.2.1)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Rank-`k` bound on symmetric semirigid p-action orbits:
`Nat.card {q // IsSemirigidOrbit q ∧ IsSymmOrbit q} ≤ (∑ π, S(γ(π) + 1, k + 1)) / r !`. -/
theorem card_semirigid_symm_orbits_rank_le (r k : ℕ) :
    (Nat.card {q : Quotient (pOrbitSetoid (Fin r) k) //
        IsSemirigidOrbit q ∧ IsSymmOrbit q} : ℚ) ≤
      (∑ π : Equiv.Perm (Fin r), ((π.partition.gamma + 1).stirlingSecond (k + 1) : ℚ)) /
        (r ! : ℚ) := by
  refine (le_div_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos r))).2 ?_
  exact_mod_cast (card_semirigid_symm_pOrbits_mul_factorial r k).symm ▸
    Finset.sum_le_sum fun π _ ↦ card_semirigid_symm_rank_stabilized_le π k

private lemma inner_commUpperBound_eq_perm_avg {n r : ℕ} (hr : r ∈ Finset.Icc 1 (n - 2)) :
    (∑ p : Nat.Partition r, ((p.gamma + 1).stirlingSecond (n - r) : ℚ) / (p.weight : ℚ)) =
      (∑ π : Equiv.Perm (Fin r),
        ((π.partition.gamma + 1).stirlingSecond (n - r - 1 + 1) : ℚ)) / (r ! : ℚ) := by
  obtain ⟨_, _⟩ := Finset.mem_Icc.1 hr
  rw [← sum_perm_partition_div_factorial
    (fun p : Nat.Partition r ↦ ((p.gamma + 1).stirlingSecond (n - r) : ℚ)),
    show n - r - 1 + 1 = n - r by omega]; rfl

/-- **Theorem (`\label{comm}`)**: The number `commSemirigidCount n` of non-isomorphic
commutative semirigid $3$-nilpotent semigroups of order `n` is bounded above by
`commUpperBound n`. -/
theorem commSemirigidCount_le_commUpperBound (n : ℕ) :
    (commSemirigidCount n : ℚ) ≤ commUpperBound n := by
  rw [commSemirigidCount_eq_sum_orbits, Nat.cast_sum, commUpperBound_def]
  exact Finset.sum_le_sum fun r hr ↦
    (inner_commUpperBound_eq_perm_avg hr).symm ▸
      card_semirigid_symm_orbits_rank_le r (n - r - 1)

end TheoremComm

/-! ### 4. Example `\label{ex13-more}` and Section 7 Erratum Witness -/

section ExamplesAndErratum

/-- Computable list-level `δ` invariant. -/
@[expose] def listDelta (l : List ℕ) : ℕ :=
  (l.map fun a ↦ if a % 2 = 0 then 2 else 1).sum

/-- Computable list-level `γ` invariant. -/
@[expose] def listGamma (l : List ℕ) : ℕ :=
  (listBeta l + listDelta l) / 2

/-- Agreement between `Nat.Partition.delta` and `listDelta` along `(l : Multiset ℕ) = p.parts`. -/
theorem delta_eq_listDelta_of_coe {r : ℕ} (p : Nat.Partition r) (l : List ℕ)
    (hl : (l : Multiset ℕ) = p.parts) : p.delta = listDelta l := by
  rw [Nat.Partition.delta_def, ← hl]
  simp only [Multiset.map_coe, Multiset.sum_coe, listDelta]
  congr 1
  exact List.map_congr_left fun a _ ↦ by simp only [Nat.even_iff]

/-- Agreement between `Nat.Partition.gamma` and `listGamma` along `(l : Multiset ℕ) = p.parts`. -/
theorem gamma_eq_listGamma_of_coe {r : ℕ} (p : Nat.Partition r) (l : List ℕ)
    (hl : (l : Multiset ℕ) = p.parts) : p.gamma = listGamma l := by
  rw [Nat.Partition.gamma_def, beta_eq_listBeta_of_coe p l hl,
    delta_eq_listDelta_of_coe p l hl, listGamma]

private def commUpperBoundNum (n : ℕ) : ℕ :=
  ((List.range (n - 2)).map fun i ↦
    ((enumPartitionLists (i + 1)).map fun l ↦
      ((n - 2)! / listWeight l) * stirlingSecondFast (listGamma l + 1) (n - (i + 1))).sum).sum

private lemma commUpperBound_eq_num_div_factorial (n : ℕ) :
    commUpperBound n = (commUpperBoundNum n : ℚ) / ((n - 2)! : ℚ) := by
  refine (eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))).2 ?_
  have hIcc : Finset.Icc 1 (n - 2) = ((List.range (n - 2)).map (· + 1)).toFinset := by
    ext r; simp only [Finset.mem_Icc, List.mem_toFinset, List.mem_map, List.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [commUpperBound_def, Finset.sum_mul, hIcc,
    List.sum_toFinset _ (List.nodup_range.map fun _ _ h ↦ by omega), commUpperBoundNum,
    List.map_map, Nat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
  dsimp only [Function.comp_apply]; rw [Finset.sum_mul]
  simpa [Nat.cast_list_sum, List.map_map, Function.comp_def] using
    sum_partition_eq_enumPartitionLists_sum (i + 1)
      (fun p ↦ ((p.gamma + 1).stirlingSecond (n - (i + 1)) : ℚ) / (p.weight : ℚ) *
        ((n - 2)! : ℚ))
      (fun l ↦ ((((n - 2)! / listWeight l) *
        stirlingSecondFast (listGamma l + 1) (n - (i + 1)) : ℕ) : ℚ))
      fun p l hl ↦ by
        have hmul : (((n - 2)! / p.weight : ℕ) : ℚ) * (p.weight : ℚ) = ((n - 2)! : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel (p.weight_dvd_factorial.trans
            (Nat.factorial_dvd_factorial (by have := List.mem_range.1 hi; omega)))
        rw [← gamma_eq_listGamma_of_coe p l hl, ← weight_eq_listWeight_of_coe p l hl,
          ← stirlingSecond_eq_of_alternating_sum, ← hmul, Nat.cast_mul]
        field_simp [Nat.cast_ne_zero.2 p.weight_pos.ne']

private lemma commUpperBound_eval_rat {n a b : ℕ} (hb : 0 < b)
    (hnum : commUpperBoundNum n * b = (n - 2)! * a) :
    commUpperBound n = (a : ℚ) / (b : ℚ) := by
  have hb0 : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.2 hb
  rw [commUpperBound_eq_num_div_factorial,
    div_eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hb0.ne']
  exact_mod_cast hnum.trans (mul_comm _ _)

private def ex1CommIdx : Fin 5 → Fin 15
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 9 | ⟨3, _⟩ => 10 | ⟨4, _⟩ => 14

private def ex1CommRep : Fin 5 → Fin 9
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 6 | ⟨4, _⟩ => 8

/-- Exact count `commSemirigidCount 4 = 5` of non-isomorphic commutative semirigid $3$-nilpotent
semigroups of order `4`. -/
theorem commSemirigidCount_four_eq_five : commSemirigidCount 4 = 5 := by
  have hr1 : Nat.card {q : Quotient (pOrbitSetoid (Fin 1) (4 - 1 - 1)) //
      IsSemirigidOrbit q ∧ IsSymmOrbit q} = 0 := by
    have : IsEmpty {q : Quotient (pOrbitSetoid (Fin 1) (4 - 1 - 1)) //
        IsSemirigidOrbit q ∧ IsSymmOrbit q} := ⟨fun q ↦ Quotient.inductionOn q.1 fun P ↦ by
      have hle := P.1.card_parts_le_card
      have hc : #(Finset.univ : Finset (Fin 1 × Fin 1)) = 1 := by decide
      have := P.2; omega⟩
    exact Nat.card_of_isEmpty
  have hpart_semi : ∀ i : Fin 15, IsSemirigidPart (ex1Partition i) := fun i ↦ by
    by_cases hi : i ∈ ({4, 9, 14} : Finset (Fin 15))
    · exact (ex1_orderFour_semirigidity.1 i hi).2.2.2.1
    · exact (ex1_orderFour_semirigidity.2.1 i hi).1.isSemirigidPart
  let f : Fin 5 → {q : Quotient (pOrbitSetoid (Fin 2) (4 - 2 - 1)) //
      IsSemirigidOrbit q ∧ IsSymmOrbit q} := fun j ↦
    ⟨Quotient.mk (pOrbitSetoid (Fin 2) (4 - 2 - 1))
        ⟨ex1Partition (ex1CommIdx j), by rw [ex1Partition_parts, Finset.card_singleton]⟩,
      (isSemirigidOrbit_mk _).2 (hpart_semi _),
      (isSymmOrbit_mk _).2 ((isCommutative_presentationSemigroup_iff _).1
        ((ex1_orderFour_classification.2.2.1 (ex1CommIdx j)).2 (by fin_cases j <;> decide)))⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    have hq : Quotient.mk (pOrbitSetoid (Fin 2) (4 - 2 - 1))
        ⟨ex1Partition (ex1CommIdx a), by rw [ex1Partition_parts, Finset.card_singleton]⟩ =
        Quotient.mk (pOrbitSetoid (Fin 2) (4 - 2 - 1))
        ⟨ex1Partition (ex1CommIdx b), by rw [ex1Partition_parts, Finset.card_singleton]⟩ :=
      congrArg Subtype.val hab
    rw [quotient_pOrbitSetoid_mk_eq_iff, ← presentationSemigroup_mulEquiv_iff_sameOrbit] at hq
    have hrep : ∀ j : Fin 5, ex1Rep (ex1CommRep j) = ex1CommIdx j := by decide
    have hrep_inj : Function.Injective ex1CommRep := by decide
    by_contra hne
    exact ex1_orderFour_classification.2.1 (ex1CommRep a) (ex1CommRep b)
      (fun h ↦ hne (hrep_inj h)) (by rw [← hrep a, ← hrep b] at hq; exact hq)
  have hsurj : Function.Surjective f := fun ⟨q, hsemi, hsym⟩ ↦ by
    induction q using Quotient.inductionOn with | h P =>
    obtain ⟨i, hi⟩ := (mem_range_ex1Partition_iff P.1).1 P.2
    have hcomm : IsCommutative (presentationSemigroup (ex1Partition i)) :=
      (isCommutative_presentationSemigroup_iff (ex1Partition i)).2
        (hi ▸ (isSymmOrbit_mk P).1 hsym)
    have himem := (ex1_orderFour_classification.2.2.1 i).1 hcomm
    have hmk_eq : ∀ j : Fin 5,
        Nonempty (presentationSemigroup (ex1Partition (ex1CommIdx j)) ≃*
          presentationSemigroup (ex1Partition i)) → f j = ⟨Quotient.mk _ P, hsemi, hsym⟩ :=
      fun j hmul ↦ Subtype.ext <| quotient_pOrbitSetoid_mk_eq_iff.2 <| by
        rw [← hi]
        exact (presentationSemigroup_mulEquiv_iff_sameOrbit _ _).1 hmul
    fin_cases i
    · exact ⟨0, hmk_eq 0 ⟨MulEquiv.refl _⟩⟩
    · exact ⟨0, hmk_eq 0 (ex1_orderFour_classification.1.1 (0, 1) (by simp)).2⟩
    all_goals
      first
      | (exacts [absurd himem (by decide)])
      | (exact ⟨1, hmk_eq 1 ⟨MulEquiv.refl _⟩⟩)
      | (exact ⟨2, hmk_eq 2 ⟨MulEquiv.refl _⟩⟩)
      | (exact ⟨3, hmk_eq 3 ⟨MulEquiv.refl _⟩⟩)
      | (exact ⟨3, hmk_eq 3 (ex1_orderFour_classification.1.1 (10, 11) (by simp)).2⟩)
      | (exact ⟨4, hmk_eq 4 ⟨MulEquiv.refl _⟩⟩)
  have hr2 : Nat.card {q : Quotient (pOrbitSetoid (Fin 2) (4 - 2 - 1)) //
      IsSemirigidOrbit q ∧ IsSymmOrbit q} = 5 := by
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [commSemirigidCount_eq_sum_orbits, show Finset.Icc 1 (4 - 2) = {1, 2} by decide,
    Finset.sum_pair (by decide), hr1, hr2]

/-- **Example `\label{ex13-more}` (`Semirigid_rev1.tex`, lines 797–800)**:
- At `n = 4`, `γ(1^2) = 3, γ(2^1) = 2` and `commUpperBound 4 = 5 = commSemirigidCount 4`.
- At `n = 5`, for `(1^2, 2^1, 1^3, 1^1 2^1, 3^1)`, the true invariants are
  `β = (4, 2, 9, 5, 3)`, `δ = (2, 2, 3, 3, 1)`, `γ = (3, 2, 6, 4, 2)`,
  weights `w = (2, 2, 6, 2, 3)`, and `commUpperBound 5 = 45 / 2`. -/
theorem ex13_more_orderFour_orderFive :
    (oneTwoPartition 2 0).gamma = 3 ∧ (oneTwoPartition 0 1).gamma = 2 ∧
    ((3 + 1).stirlingSecond 2 : ℚ) / 2 + ((2 + 1).stirlingSecond 2 : ℚ) / 2 = 5 ∧
    commUpperBound 4 = 5 ∧ commSemirigidCount 4 = 5 ∧
    ((oneTwoPartition 2 0).beta = 4 ∧ (oneTwoPartition 0 1).beta = 2 ∧
      (oneTwoPartition 3 0).beta = 9 ∧ (oneTwoPartition 1 1).beta = 5 ∧
      (Nat.Partition.indiscrete 3).beta = 3) ∧
    ((oneTwoPartition 2 0).delta = 2 ∧ (oneTwoPartition 0 1).delta = 2 ∧
      (oneTwoPartition 3 0).delta = 3 ∧ (oneTwoPartition 1 1).delta = 3 ∧
      (Nat.Partition.indiscrete 3).delta = 1) ∧
    ((oneTwoPartition 3 0).gamma = 6 ∧ (oneTwoPartition 1 1).gamma = 4 ∧
      (Nat.Partition.indiscrete 3).gamma = 2) ∧
    ((oneTwoPartition 2 0).weight = 2 ∧ (oneTwoPartition 0 1).weight = 2 ∧
      (oneTwoPartition 3 0).weight = 6 ∧ (oneTwoPartition 1 1).weight = 2 ∧
      (Nat.Partition.indiscrete 3).weight = 3) ∧
    ((3 + 1).stirlingSecond 3 : ℚ) / 2 + ((2 + 1).stirlingSecond 3 : ℚ) / 2 +
      ((6 + 1).stirlingSecond 2 : ℚ) / 6 + ((4 + 1).stirlingSecond 2 : ℚ) / 2 +
      ((2 + 1).stirlingSecond 2 : ℚ) / 3 = 45 / 2 ∧
    commUpperBound 5 = 45 / 2 := by
  have h11 : ([1, 1] : Multiset ℕ) = (oneTwoPartition 2 0).parts := by
    rw [oneTwoPartition_parts]; decide
  have h2 : ([2] : Multiset ℕ) = (oneTwoPartition 0 1).parts := by
    rw [oneTwoPartition_parts]; decide
  have h111 : ([1, 1, 1] : Multiset ℕ) = (oneTwoPartition 3 0).parts := by
    rw [oneTwoPartition_parts]; decide
  have h12 : ([1, 2] : Multiset ℕ) = (oneTwoPartition 1 1).parts := by
    rw [oneTwoPartition_parts]; decide
  have h3 : ([3] : Multiset ℕ) = (Nat.Partition.indiscrete 3).parts := by simp
  have hcub4 : commUpperBound 4 = 5 := by
    simpa using commUpperBound_eval_rat (n := 4) (a := 5) (b := 1) (by decide) (by decide)
  have hcub5 : commUpperBound 5 = 45 / 2 :=
    commUpperBound_eval_rat (n := 5) (a := 45) (b := 2) (by decide) (by decide)
  refine ⟨by rw [gamma_eq_listGamma_of_coe _ _ h11]; decide,
    by rw [gamma_eq_listGamma_of_coe _ _ h2]; decide,
    by simp_rw [stirlingSecond_eq_of_alternating_sum,
          show stirlingSecondFast (3 + 1) 2 = 7 by decide,
          show stirlingSecondFast (2 + 1) 2 = 3 by decide]
       norm_num,
    hcub4, commSemirigidCount_four_eq_five,
    ⟨by rw [beta_eq_listBeta_of_coe _ _ h11]; decide,
      by rw [beta_eq_listBeta_of_coe _ _ h2]; decide,
      by rw [beta_eq_listBeta_of_coe _ _ h111]; decide,
      by rw [beta_eq_listBeta_of_coe _ _ h12]; decide,
      by rw [beta_eq_listBeta_of_coe _ _ h3]; decide⟩,
    ⟨by rw [delta_eq_listDelta_of_coe _ _ h11]; decide,
      by rw [delta_eq_listDelta_of_coe _ _ h2]; decide,
      by rw [delta_eq_listDelta_of_coe _ _ h111]; decide,
      by rw [delta_eq_listDelta_of_coe _ _ h12]; decide,
      by rw [delta_eq_listDelta_of_coe _ _ h3]; decide⟩,
    ⟨by rw [gamma_eq_listGamma_of_coe _ _ h111]; decide,
      by rw [gamma_eq_listGamma_of_coe _ _ h12]; decide,
      by rw [gamma_eq_listGamma_of_coe _ _ h3]; decide⟩,
    ⟨by rw [weight_eq_listWeight_of_coe _ _ h11]; decide,
      by rw [weight_eq_listWeight_of_coe _ _ h2]; decide,
      by rw [weight_eq_listWeight_of_coe _ _ h111]; decide,
      by rw [weight_eq_listWeight_of_coe _ _ h12]; decide,
      by rw [weight_eq_listWeight_of_coe _ _ h3]; decide⟩,
    by simp_rw [stirlingSecond_eq_of_alternating_sum,
          show stirlingSecondFast (3 + 1) 3 = 6 by decide,
          show stirlingSecondFast (2 + 1) 3 = 1 by decide,
          show stirlingSecondFast (6 + 1) 2 = 63 by decide,
          show stirlingSecondFast (4 + 1) 2 = 15 by decide,
          show stirlingSecondFast (2 + 1) 2 = 3 by decide]
       norm_num,
    hcub5⟩

/-- **Erratum witness for Example `\label{ex13-more}` (`Semirigid_rev1.tex`, line 799)**:
The paper prints `δ = 3, 2, 6, 4, 2` and `γ = 3, 2, 3, 3, 1` for `(1^2, 2^1, 1^3, 1^1 2^1, 3^1)`.
In fact the true `δ` values are `(2, 2, 3, 3, 1)` (disproving `3, 6, 4, 2` on `1^2, 1^3, 1^1 2^1,
3^1`) and the true `γ` values are `(3, 2, 6, 4, 2)` (disproving `3, 3, 1` on `1^3, 1^1 2^1, 3^1`).
Even so, line 799 substitutes the true `γ` values `(3, 2, 6, 4, 2)` into Theorem `\label{comm}` to
obtain `45 / 2 = 22.5`. -/
theorem ex13_more_erratum_witness :
    (oneTwoPartition 2 0).delta = 2 ∧ (oneTwoPartition 2 0).delta ≠ 3 ∧
    (oneTwoPartition 0 1).delta = 2 ∧
    (oneTwoPartition 3 0).delta = 3 ∧ (oneTwoPartition 3 0).delta ≠ 6 ∧
    (oneTwoPartition 1 1).delta = 3 ∧ (oneTwoPartition 1 1).delta ≠ 4 ∧
    (Nat.Partition.indiscrete 3).delta = 1 ∧ (Nat.Partition.indiscrete 3).delta ≠ 2 ∧
    (oneTwoPartition 3 0).gamma = 6 ∧ (oneTwoPartition 3 0).gamma ≠ 3 ∧
    (oneTwoPartition 1 1).gamma = 4 ∧ (oneTwoPartition 1 1).gamma ≠ 3 ∧
    (Nat.Partition.indiscrete 3).gamma = 2 ∧ (Nat.Partition.indiscrete 3).gamma ≠ 1 := by
  have hd := ex13_more_orderFour_orderFive.2.2.2.2.2.2.1
  have hg := ex13_more_orderFour_orderFive.2.2.2.2.2.2.2.1
  omega

end ExamplesAndErratum

end Papers.arxiv_2411_00466

end
