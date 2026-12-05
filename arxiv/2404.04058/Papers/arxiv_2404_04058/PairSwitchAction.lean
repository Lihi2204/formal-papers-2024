module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Chen, "Alternative Proof of the Determinant of Complete Non-Ambiguous Trees",
arXiv:2404.04058 (v1), https://arxiv.org/abs/2404.04058v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Papers.arxiv_2404_04058.SubsetSumParity
import Mathlib.Data.Finset.Max

/-!
# Pair-Switching Group Action and Subset-Complementation Parity

Combinatorial pair-switching action of $C_2^{n-1}$ on subsets of $\{1, \dots, 2n - 1\}$ and
subset-complementation parity identities from Section 4 of Daniel Chen, *Alternative Proof of the
Determinant of Complete Non-Ambiguous Trees* (`arXiv:2404.04058v1`), under standard Lean axioms.

## Source correspondence

- Section 4, Lemma `\label{lem:dets_evenminusodd}` (`main.tex` lines 197–205): `pairSwitchPerm`,
  `pairGen`, `instMulActionPairSwitch`, `IsPairSymmetric`, `isPairSymmetric_iff_mem_fixedPoints`,
  `togglePair`, `even_sum_togglePair_iff_odd_sum`, `pairSwitchOrbit`,
  `card_even_pairSwitchOrbit_eq_card_odd`, `toggleMinMixedPair`,
  `card_nonPairSymmetric_even_eq_odd`, `pairSymmetricEvenEquiv`, `pairSymmetricOddEquiv`,
  `evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_even_by_action`,
  `evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_odd_by_action`.
- Section 4, complementation argument for $e^{n-1}_{n-2} = o^{n-1}_{n-2}$ (`main.tex` line 219):
  `subsetComplEquiv`, `sum_sdiff_Icc_add_sum`, `evenSumSubsetCount_sub_eq_of_even_total`,
  `evenSumSubsetCount_sub_eq_odd_of_odd_total`,
  `evenSumSubsetCount_sub_eq_oddSumSubsetCount_of_eq`,
  `evenSumSubsetCount_pred_sub_two_eq_oddSumSubsetCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04058

/-! ### Elementary abelian 2-group action switching consecutive pairs -/

private def pairSwitchFun (m : ℕ) (g : Fin m → Multiplicative (ZMod 2)) (x : ℕ) : ℕ :=
  if hx : 1 ≤ x ∧ x ≤ 2 * m then
    if g ⟨(x - 1) / 2, by omega⟩ = 1 then x else if (x - 1) % 2 = 0 then x + 1 else x - 1
  else x
private lemma mult_zmod2_cases (u v : Multiplicative (ZMod 2)) :
    (u = 1 ∧ v = 1 ∧ u * v = 1) ∨ (u = 1 ∧ v ≠ 1 ∧ u * v ≠ 1) ∨
    (u ≠ 1 ∧ v = 1 ∧ u * v ≠ 1) ∨ (u ≠ 1 ∧ v ≠ 1 ∧ u * v = 1) := by revert u v; decide
private lemma pairSwitchFun_outside {m : ℕ} (g : Fin m → Multiplicative (ZMod 2)) {x : ℕ}
    (hx : ¬ (1 ≤ x ∧ x ≤ 2 * m)) : pairSwitchFun m g x = x := by simp [pairSwitchFun, hx]
private lemma pairSwitchFun_pair (m : ℕ) (g : Fin m → Multiplicative (ZMod 2)) (t : Fin m) :
    pairSwitchFun m g (2 * t.val + 1) = (if g t = 1 then 2 * t.val + 1 else 2 * t.val + 2) ∧
      pairSwitchFun m g (2 * t.val + 2) = (if g t = 1 then 2 * t.val + 2 else 2 * t.val + 1) := by
  have f1 : (⟨((2 * t.val + 1) - 1) / 2, by omega⟩ : Fin m) = t := by ext; dsimp; omega
  have f2 : (⟨((2 * t.val + 2) - 1) / 2, by omega⟩ : Fin m) = t := by ext; dsimp; omega
  exact ⟨by rw [pairSwitchFun, dite_eq_left_of_eq_true (eq_true (by omega)), f1]; simp,
    by rw [pairSwitchFun, dite_eq_left_of_eq_true (eq_true (by omega)), f2]; simp⟩
private lemma pairSwitchFun_comp (m : ℕ) (g h : Fin m → Multiplicative (ZMod 2)) (x : ℕ) :
    pairSwitchFun m g (pairSwitchFun m h x) = pairSwitchFun m (g * h) x := by
  by_cases hx : 1 ≤ x ∧ x ≤ 2 * m
  · let t : Fin m := ⟨(x - 1) / 2, by omega⟩; have ht : t.val = (x - 1) / 2 := rfl
    rcases mult_zmod2_cases (g t) (h t) with ⟨hg, hh, hgh⟩ | ⟨hg, hh, hgh⟩ |
      ⟨hg, hh, hgh⟩ | ⟨hg, hh, hgh⟩ <;>
      rcases (by omega : x = 2 * t.val + 1 ∨ x = 2 * t.val + 2) with hx' | hx' <;> rw [hx'] <;>
      simp [(pairSwitchFun_pair m _ t).1, (pairSwitchFun_pair m _ t).2, Pi.mul_apply, hg, hh, hgh]
  · simp [pairSwitchFun_outside _ hx]
private lemma pairSwitchFun_involutive (m : ℕ) (g : Fin m → Multiplicative (ZMod 2)) :
    Function.Involutive (pairSwitchFun m g) := fun x ↦ by
  have hsq : g * g = 1 := by
    ext t; rcases mult_zmod2_cases (g t) (g t) with ⟨_, _, h⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, h2, _⟩ | ⟨_, _, h⟩; exacts [h, (h2 h1).elim, (h1 h2).elim, h]
  rw [pairSwitchFun_comp, hsq]; simp [pairSwitchFun]
/-- Pair-switching permutation of `ℕ` associated to `g : Fin m → Multiplicative (ZMod 2)`. -/
def pairSwitchPerm (m : ℕ) (g : Fin m → Multiplicative (ZMod 2)) : Equiv.Perm ℕ :=
  ⟨pairSwitchFun m g, pairSwitchFun m g,
    pairSwitchFun_involutive m g, pairSwitchFun_involutive m g⟩
/-- Standard basis generator in `Fin m → Multiplicative (ZMod 2)` switching pair `t`. -/
def pairGen (m : ℕ) (t : Fin m) : Fin m → Multiplicative (ZMod 2) :=
  Pi.mulSingle t (Multiplicative.ofAdd (1 : ZMod 2))
/-- The identity group element acts as the identity permutation of `ℕ`. -/
@[simp] theorem pairSwitchPerm_one (m : ℕ) : pairSwitchPerm m 1 = 1 := by
  ext x; change pairSwitchFun m 1 x = x; simp [pairSwitchFun]
/-- Group multiplication corresponds to composition of pair-switching permutations. -/
theorem pairSwitchPerm_mul (m : ℕ) (g h : Fin m → Multiplicative (ZMod 2)) :
    pairSwitchPerm m (g * h) = pairSwitchPerm m g * pairSwitchPerm m h := by
  ext x; exact (pairSwitchFun_comp m g h x).symm
/-- Every pair-switching permutation is an involution on `ℕ`. -/
@[simp] theorem pairSwitchPerm_self_apply (m : ℕ) (g : Fin m → Multiplicative (ZMod 2)) (x : ℕ) :
    pairSwitchPerm m g (pairSwitchPerm m g x) = x := pairSwitchFun_involutive m g x
/-- Numbers outside `{1, ..., 2 * m}` (in particular `0` and `> 2 * m`) are fixed. -/
theorem pairSwitchPerm_of_outside (m : ℕ) (g : Fin m → Multiplicative (ZMod 2)) {x : ℕ}
    (hx : x = 0 ∨ 2 * m < x) : pairSwitchPerm m g x = x := pairSwitchFun_outside g (by omega)
/-- Action of `pairSwitchPerm m g` on `2 * t.val + 1` and `2 * t.val + 2`. -/
theorem pairSwitchPerm_pair (m : ℕ) (g : Fin m → Multiplicative (ZMod 2)) (t : Fin m) :
    pairSwitchPerm m g (2 * t.val + 1) = (if g t = 1 then 2 * t.val + 1 else 2 * t.val + 2) ∧
      pairSwitchPerm m g (2 * t.val + 2) = (if g t = 1 then 2 * t.val + 2 else 2 * t.val + 1) :=
  pairSwitchFun_pair m g t
/-- Generator `pairGen m t` acts on `ℕ` as `Equiv.swap (2 * t.val + 1) (2 * t.val + 2)`. -/
theorem pairSwitchPerm_pairGen (m : ℕ) (t : Fin m) :
    pairSwitchPerm m (pairGen m t) = Equiv.swap (2 * t.val + 1) (2 * t.val + 2) := by
  have hne1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  ext x; by_cases hx1 : x = 2 * t.val + 1
  · subst hx1; simp [(pairSwitchPerm_pair m _ t).1, pairGen, hne1]
  · by_cases hx2 : x = 2 * t.val + 2
    · subst hx2; simp [(pairSwitchPerm_pair m _ t).2, pairGen, hne1]
    · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]; by_cases hx : 1 ≤ x ∧ x ≤ 2 * m
      · let s : Fin m := ⟨(x - 1) / 2, by omega⟩; have hs : s.val = (x - 1) / 2 := rfl
        have hne : s ≠ t := fun h ↦ by have := congrArg Fin.val h; omega
        rcases (by omega : x = 2 * s.val + 1 ∨ x = 2 * s.val + 2) with h | h <;> rw [h] <;>
          simp [(pairSwitchPerm_pair m _ s).1, (pairSwitchPerm_pair m _ s).2, pairGen,
            Pi.mulSingle_eq_of_ne hne]
      · exact pairSwitchFun_outside _ hx
/-- Scalar multiplication of `Fin m → Multiplicative (ZMod 2)` on `Finset ℕ`. -/
scoped instance instSMulPairSwitch (m : ℕ) : SMul (Fin m → Multiplicative (ZMod 2)) (Finset ℕ) :=
  ⟨fun g s ↦ s.map (pairSwitchPerm m g).toEmbedding⟩
/-- Explicit map formula for the pair-switching action on `Finset ℕ`. -/
theorem smul_finset_def (m : ℕ) (g : Fin m → Multiplicative (ZMod 2)) (s : Finset ℕ) :
    g • s = s.map (pairSwitchPerm m g).toEmbedding := by rfl
/-- Elementary abelian 2-group action of `Fin m → Multiplicative (ZMod 2)` on `Finset ℕ`. -/
scoped instance instMulActionPairSwitch (m : ℕ) :
    MulAction (Fin m → Multiplicative (ZMod 2)) (Finset ℕ) where
  one_smul s := by rw [smul_finset_def, pairSwitchPerm_one]; exact Finset.map_refl
  mul_smul g h s := by simp only [smul_finset_def, Finset.map_map, pairSwitchPerm_mul]; rfl
/-- Membership in `g • s` is tested via the involutive permutation `pairSwitchPerm m g`. -/
@[simp] theorem mem_smul_finset_iff (m : ℕ) (g : Fin m → Multiplicative (ZMod 2)) (s : Finset ℕ)
    (x : ℕ) : x ∈ g • s ↔ pairSwitchPerm m g x ∈ s := by
  rw [smul_finset_def, Finset.mem_map]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa using hy,
    fun hx ↦ ⟨pairSwitchPerm m g x, hx, pairSwitchPerm_self_apply m g x⟩⟩
/-- Acting twice by the same group element restores the subset. -/
@[simp] theorem self_smul_smul_finset (m : ℕ) (g : Fin m → Multiplicative (ZMod 2))
    (s : Finset ℕ) : g • (g • s) = s := by ext x; simp
/-- The `Fin (n - 1) → Multiplicative (ZMod 2)` action preserves `r`-subsets of
`{1, ..., 2n - 1}`. -/
theorem smul_mem_powersetCard_Icc_two_mul_sub_one {n r : ℕ}
    (g : Fin (n - 1) → Multiplicative (ZMod 2)) {s : Finset ℕ}
    (hs : s ∈ (Finset.Icc 1 (2 * n - 1)).powersetCard r) :
    g • s ∈ (Finset.Icc 1 (2 * n - 1)).powersetCard r := by
  rw [Finset.mem_powersetCard] at hs ⊢
  refine ⟨fun x hx ↦ Finset.mem_Icc.mpr ?_, by rw [smul_finset_def, Finset.card_map, hs.2]⟩
  have hmem := Finset.mem_Icc.mp (hs.1 ((mem_smul_finset_iff _ _ _ _).mp hx))
  by_cases hle : 1 ≤ x ∧ x ≤ 2 * (n - 1); · omega
  · rwa [pairSwitchPerm_of_outside _ _ (by omega)] at hmem

/-! ### Pair-symmetric fixed points, orbit parity balance, and global cancellation -/

/-- A subset `s` is pair-symmetric up to `m` if each pair `(2t + 1, 2t + 2)` is unsplit. -/
def IsPairSymmetric (m : ℕ) (s : Finset ℕ) : Prop :=
  ∀ t : Fin m, (2 * t.val + 1 ∈ s ↔ 2 * t.val + 2 ∈ s)
/-- Unfolding characterization of `IsPairSymmetric`. -/
theorem isPairSymmetric_iff (m : ℕ) (s : Finset ℕ) :
    IsPairSymmetric m s ↔ ∀ t : Fin m, (2 * t.val + 1 ∈ s ↔ 2 * t.val + 2 ∈ s) := by rfl
/-- Decidability of `IsPairSymmetric m`. -/
instance instDecidablePredIsPairSymmetric (m : ℕ) : DecidablePred (IsPairSymmetric m) :=
  fun s ↦ decidable_of_iff (∀ t : Fin m, (2 * t.val + 1 ∈ s ↔ 2 * t.val + 2 ∈ s)) (by rfl)
/-- `IsPairSymmetric m s` holds iff `s` is a fixed point of `Fin m → Multiplicative (ZMod 2)`. -/
theorem isPairSymmetric_iff_mem_fixedPoints (m : ℕ) (s : Finset ℕ) :
    IsPairSymmetric m s ↔
      s ∈ MulAction.fixedPoints (Fin m → Multiplicative (ZMod 2)) (Finset ℕ) := by
  rw [MulAction.mem_fixedPoints, isPairSymmetric_iff]; refine ⟨fun hs g ↦ ?_, fun hfix t ↦ ?_⟩
  · ext x; rw [mem_smul_finset_iff]; by_cases hx : 1 ≤ x ∧ x ≤ 2 * m
    · let t : Fin m := ⟨(x - 1) / 2, by omega⟩; have ht : t.val = (x - 1) / 2 := rfl
      rcases (by omega : x = 2 * t.val + 1 ∨ x = 2 * t.val + 2) with h | h <;> rw [h]
      · rw [(pairSwitchPerm_pair m g t).1]; split_ifs; exacts [Iff.rfl, (hs t).symm]
      · rw [(pairSwitchPerm_pair m g t).2]; split_ifs; exacts [Iff.rfl, hs t]
    · rw [pairSwitchPerm_of_outside _ _ (by omega)]
  · have hmem : 2 * t.val + 1 ∈ pairGen m t • s ↔ 2 * t.val + 1 ∈ s := by rw [hfix (pairGen m t)]
    rwa [mem_smul_finset_iff, pairSwitchPerm_pairGen, Equiv.swap_apply_left, Iff.comm] at hmem
/-- Toggling the `t`-th pair `(2 * t.val + 1, 2 * t.val + 2)` in a subset `s`. -/
def togglePair {m : ℕ} (t : Fin m) (s : Finset ℕ) : Finset ℕ := pairGen m t • s
/-- `togglePair t s` equals `pairGen m t • s`. -/
theorem togglePair_def {m : ℕ} (t : Fin m) (s : Finset ℕ) :
    togglePair t s = pairGen m t • s := by rfl
/-- Toggling the same pair twice restores the subset. -/
@[simp] theorem togglePair_togglePair {m : ℕ} (t : Fin m) (s : Finset ℕ) :
    togglePair t (togglePair t s) = s := self_smul_smul_finset m (pairGen m t) s
private lemma sum_map_swap {a b : ℕ} {s : Finset ℕ} (ha : a ∈ s) (hb : b ∉ s) :
    (∑ x ∈ s.map (Equiv.swap a b).toEmbedding, x) + a = (∑ x ∈ s, x) + b := by
  rw [Finset.sum_map, ← Finset.add_sum_erase s _ ha, ← Finset.add_sum_erase s (fun x ↦ x) ha]
  have hc : ∑ x ∈ s.erase a, Equiv.swap a b x = ∑ x ∈ s.erase a, x := Finset.sum_congr rfl
    fun _ hx ↦ Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hx).1
      fun h ↦ hb (h ▸ (Finset.mem_erase.mp hx).2)
  simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_left]; rw [hc]; omega
/-- Toggling a mixed pair changes `∑ x ∈ s, x` by `+1` or `-1` and flips sum parity. -/
theorem even_sum_togglePair_iff_odd_sum {m : ℕ} {t : Fin m} {s : Finset ℕ}
    (ht : ¬ (2 * t.val + 1 ∈ s ↔ 2 * t.val + 2 ∈ s)) :
    (((∑ x ∈ togglePair t s, x : ℕ) : ℤ) = ((∑ x ∈ s, x : ℕ) : ℤ) + 1 ∨
      ((∑ x ∈ togglePair t s, x : ℕ) : ℤ) = ((∑ x ∈ s, x : ℕ) : ℤ) - 1) ∧
      (Even (∑ x ∈ togglePair t s, x) ↔ Odd (∑ x ∈ s, x)) := by
  have hmap :
      togglePair t s = s.map (Equiv.swap (2 * t.val + 1) (2 * t.val + 2)).toEmbedding := by
    rw [togglePair_def, smul_finset_def, pairSwitchPerm_pairGen]
  by_cases h1 : 2 * t.val + 1 ∈ s
  · have hs1 := sum_map_swap h1 (fun h2 : 2 * t.val + 2 ∈ s ↦ ht ⟨fun _ ↦ h2, fun _ ↦ h1⟩)
    rw [← hmap] at hs1; exact ⟨Or.inl (by omega), by
      rw [show ∑ x ∈ togglePair t s, x = (∑ x ∈ s, x) + 1 by omega, Nat.even_add_one,
        Nat.not_even_iff_odd]⟩
  · have h2 : 2 * t.val + 2 ∈ s := by by_contra h2; exact ht ⟨(h1 · |>.elim), (h2 · |>.elim)⟩
    have hs2 := sum_map_swap h2 h1; rw [Equiv.swap_comm, ← hmap] at hs2
    exact ⟨Or.inr (by omega), by
      rw [show ∑ x ∈ s, x = (∑ x ∈ togglePair t s, x) + 1 by omega, ← Nat.not_even_iff_odd,
        Nat.even_add_one, not_not]⟩
private lemma mixed_pair_smul_iff (m : ℕ) (g : Fin m → Multiplicative (ZMod 2)) (s : Finset ℕ)
    (t : Fin m) :
    (2 * t.val + 1 ∈ g • s ↔ 2 * t.val + 2 ∈ g • s) ↔
      (2 * t.val + 1 ∈ s ↔ 2 * t.val + 2 ∈ s) := by
  rw [mem_smul_finset_iff, mem_smul_finset_iff, (pairSwitchPerm_pair m g t).1,
    (pairSwitchPerm_pair m g t).2]; split_ifs; exacts [Iff.rfl, Iff.comm]
private lemma card_filter_eq_of_involutive {α : Type*} (S : Finset α) (f : α → α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hfS : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hpq : ∀ x ∈ S, p x → q (f x)) (hqp : ∀ x ∈ S, q x → p (f x)) :
    (S.filter p).card = (S.filter q).card :=
  Finset.card_bij' (fun x _ ↦ f x) (fun x _ ↦ f x)
    (fun _ hx ↦ Finset.mem_filter.mpr ⟨hfS _ (Finset.mem_filter.mp hx).1,
      hpq _ (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩)
    (fun _ hx ↦ Finset.mem_filter.mpr ⟨hfS _ (Finset.mem_filter.mp hx).1,
      hqp _ (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩)
    (fun _ hx ↦ hinv _ (Finset.mem_filter.mp hx).1)
    (fun _ hx ↦ hinv _ (Finset.mem_filter.mp hx).1)
/-- Finite orbit of `s` under the `Fin m → Multiplicative (ZMod 2)` pair-switching action. -/
def pairSwitchOrbit (m : ℕ) (s : Finset ℕ) : Finset (Finset ℕ) :=
  Finset.univ.image fun g : Fin m → Multiplicative (ZMod 2) ↦ g • s
/-- Coercion of `pairSwitchOrbit m s` is `MulAction.orbit (Fin m → Multiplicative (ZMod 2)) s`. -/
@[simp] theorem coe_pairSwitchOrbit (m : ℕ) (s : Finset ℕ) :
    (pairSwitchOrbit m s : Set (Finset ℕ)) =
      MulAction.orbit (Fin m → Multiplicative (ZMod 2)) s := by
  ext u; simp [pairSwitchOrbit, MulAction.mem_orbit_iff]
/-- Orbit parity balance: for any subset `s` with a mixed pair `t : Fin m`, its orbit under
`Fin m → Multiplicative (ZMod 2)` has equally many even-sum and odd-sum subsets. -/
theorem card_even_pairSwitchOrbit_eq_card_odd {m : ℕ} {s : Finset ℕ} {t : Fin m}
    (ht : ¬ (2 * t.val + 1 ∈ s ↔ 2 * t.val + 2 ∈ s)) :
    ((pairSwitchOrbit m s).filter fun u ↦ Even (∑ x ∈ u, x)).card =
      ((pairSwitchOrbit m s).filter fun u ↦ Odd (∑ x ∈ u, x)).card := by
  have hmem (u : Finset ℕ) :
      u ∈ pairSwitchOrbit m s ↔ u ∈ MulAction.orbit (Fin m → Multiplicative (ZMod 2)) s := by
    rw [← Finset.mem_coe, coe_pairSwitchOrbit]
  have hmix : ∀ u ∈ pairSwitchOrbit m s, ¬ (2 * t.val + 1 ∈ u ↔ 2 * t.val + 2 ∈ u) :=
    fun u hu ↦ by rcases (hmem u).mp hu with ⟨g, rfl⟩; rwa [mixed_pair_smul_iff]
  refine card_filter_eq_of_involutive (pairSwitchOrbit m s) (togglePair t) _ _
    (fun u hu ↦ (hmem _).mpr (by
      rw [togglePair_def]; exact MulAction.mem_orbit_of_mem_orbit _ ((hmem u).mp hu)))
    (fun u _ ↦ togglePair_togglePair t u) (fun u hu hev ↦ ?_)
    (fun u hu hod ↦ (even_sum_togglePair_iff_odd_sum (hmix u hu)).2.mpr hod)
  have hf := (even_sum_togglePair_iff_odd_sum (t := t) (s := togglePair t u)
    (by rw [togglePair_def, mixed_pair_smul_iff]; exact hmix u hu)).2
  rw [togglePair_togglePair] at hf; exact hf.mp hev
private def mixedPairs (m : ℕ) (s : Finset ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun t : Fin m ↦ ¬ (2 * t.val + 1 ∈ s ↔ 2 * t.val + 2 ∈ s)
private lemma nonempty_mixedPairs_iff (m : ℕ) (s : Finset ℕ) :
    (mixedPairs m s).Nonempty ↔ ¬ IsPairSymmetric m s := by
  simp [mixedPairs, Finset.Nonempty, isPairSymmetric_iff]
private lemma mixedPairs_smul (m : ℕ) (g : Fin m → Multiplicative (ZMod 2)) (s : Finset ℕ) :
    mixedPairs m (g • s) = mixedPairs m s := by
  ext t; simp only [mixedPairs, Finset.mem_filter, Finset.mem_univ, true_and, mixed_pair_smul_iff]
/-- Toggling the minimum mixed pair on non-pair-symmetric subsets (fixing pair-symmetric ones). -/
def toggleMinMixedPair (m : ℕ) (s : Finset ℕ) : Finset ℕ :=
  if hs : IsPairSymmetric m s then s
  else togglePair ((mixedPairs m s).min' ((nonempty_mixedPairs_iff m s).mpr hs)) s
private lemma toggleMinMixedPair_eq {m : ℕ} {s : Finset ℕ} (hs : ¬ IsPairSymmetric m s) :
    toggleMinMixedPair m s =
      togglePair ((mixedPairs m s).min' ((nonempty_mixedPairs_iff m s).mpr hs)) s :=
  dite_eq_right_of_eq_false (eq_false hs)
/-- On non-pair-symmetric subsets, `toggleMinMixedPair m` preserves non-pair-symmetry, reverses
sum parity, and has no fixed points. -/
theorem toggleMinMixedPair_nonPairSymmetric {m : ℕ} {s : Finset ℕ} (hs : ¬ IsPairSymmetric m s) :
    ¬ IsPairSymmetric m (toggleMinMixedPair m s) ∧ toggleMinMixedPair m s ≠ s ∧
      (Even (∑ x ∈ toggleMinMixedPair m s, x) ↔ Odd (∑ x ∈ s, x)) := by
  have hns : ¬ IsPairSymmetric m (toggleMinMixedPair m s) := by
    rw [toggleMinMixedPair_eq hs, togglePair_def, ← nonempty_mixedPairs_iff, mixedPairs_smul]
    exact (nonempty_mixedPairs_iff m s).mpr hs
  have hflip : Even (∑ x ∈ toggleMinMixedPair m s, x) ↔ Odd (∑ x ∈ s, x) := by
    rw [toggleMinMixedPair_eq hs]; exact (even_sum_togglePair_iff_odd_sum
      (Finset.mem_filter.mp (Finset.min'_mem _ ((nonempty_mixedPairs_iff m s).mpr hs))).2).2
  refine ⟨hns, fun hf ↦ ?_, hflip⟩
  rw [hf, ← Nat.not_even_iff_odd] at hflip; exact iff_not_self hflip
/-- `toggleMinMixedPair m` is an involution on `Finset ℕ`. -/
@[simp] theorem toggleMinMixedPair_involutive (m : ℕ) (s : Finset ℕ) :
    toggleMinMixedPair m (toggleMinMixedPair m s) = s := by
  by_cases hs : IsPairSymmetric m s
  · simp [toggleMinMixedPair, hs]
  · have hs' := (toggleMinMixedPair_nonPairSymmetric hs).1
    have hset : mixedPairs m (toggleMinMixedPair m s) = mixedPairs m s := by
      rw [toggleMinMixedPair_eq hs, togglePair_def, mixedPairs_smul]
    have hmin : (mixedPairs m (toggleMinMixedPair m s)).min'
        ((nonempty_mixedPairs_iff m _).mpr hs') =
        (mixedPairs m s).min' ((nonempty_mixedPairs_iff m s).mpr hs) := by congr 1
    rw [toggleMinMixedPair_eq hs', hmin, toggleMinMixedPair_eq hs, togglePair_togglePair]
/-- Toggling the minimum mixed pair bijects even-sum and odd-sum non-pair-symmetric `r`-subsets of
`{1, ..., 2n - 1}`. -/
theorem card_nonPairSymmetric_even_eq_odd (n r : ℕ) :
    (((Finset.Icc 1 (2 * n - 1)).powersetCard r).filter
        fun s ↦ ¬ IsPairSymmetric (n - 1) s ∧ Even (∑ x ∈ s, x)).card =
      (((Finset.Icc 1 (2 * n - 1)).powersetCard r).filter
        fun s ↦ ¬ IsPairSymmetric (n - 1) s ∧ Odd (∑ x ∈ s, x)).card := by
  rw [← Finset.filter_filter, ← Finset.filter_filter]
  refine card_filter_eq_of_involutive _ (toggleMinMixedPair (n - 1)) _ _ (fun s hs ↦ ?_)
    (fun s _ ↦ toggleMinMixedPair_involutive _ s) (fun s hs hev ↦ ?_)
    (fun s hs hod ↦ (toggleMinMixedPair_nonPairSymmetric (Finset.mem_filter.mp hs).2).2.2.mpr hod)
  · rcases Finset.mem_filter.mp hs with ⟨hmem, hns⟩
    refine Finset.mem_filter.mpr ⟨?_, (toggleMinMixedPair_nonPairSymmetric hns).1⟩
    rw [toggleMinMixedPair_eq hns, togglePair_def]
    exact smul_mem_powersetCard_Icc_two_mul_sub_one _ hmem
  · have hf := (toggleMinMixedPair_nonPairSymmetric
      (toggleMinMixedPair_nonPairSymmetric (Finset.mem_filter.mp hs).2).1).2.2
    rw [toggleMinMixedPair_involutive] at hf; exact hf.mp hev
/-- Non-pair-symmetric subsets cancel in
`evenSumSubsetCount (2 * n - 1) r - oddSumSubsetCount (2 * n - 1) r`. -/
theorem evenSumSubsetCount_sub_oddSumSubsetCount_eq_pairSymmetric (n r : ℕ) :
    (evenSumSubsetCount (2 * n - 1) r : ℤ) - oddSumSubsetCount (2 * n - 1) r =
      ((((Finset.Icc 1 (2 * n - 1)).powersetCard r).filter
          fun s ↦ IsPairSymmetric (n - 1) s ∧ Even (∑ x ∈ s, x)).card : ℤ) -
        ((((Finset.Icc 1 (2 * n - 1)).powersetCard r).filter
          fun s ↦ IsPairSymmetric (n - 1) s ∧ Odd (∑ x ∈ s, x)).card : ℤ) := by
  rw [evenSumSubsetCount_def, oddSumSubsetCount_def]
  have hsplit (p : Finset ℕ → Prop) [DecidablePred p] :
      (((Finset.Icc 1 (2 * n - 1)).powersetCard r).filter p).card =
        (((Finset.Icc 1 (2 * n - 1)).powersetCard r).filter
            fun s ↦ IsPairSymmetric (n - 1) s ∧ p s).card +
          (((Finset.Icc 1 (2 * n - 1)).powersetCard r).filter
            fun s ↦ ¬ IsPairSymmetric (n - 1) s ∧ p s).card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := ((Finset.Icc 1 (2 * n - 1)).powersetCard r).filter p) (IsPairSymmetric (n - 1))
    rw [Finset.filter_filter, Finset.filter_filter] at h1; simpa [and_comm] using h1.symm
  rw [hsplit (fun s ↦ Even (∑ x ∈ s, x)), hsplit (fun s ↦ Odd (∑ x ∈ s, x)),
    card_nonPairSymmetric_even_eq_odd]; omega

/-! ### Leftover pair-symmetric subsets and direct group-action deduction -/

private def expandPairs (J : Finset ℕ) : Finset ℕ :=
  J.biUnion fun j ↦ ({2 * j - 1, 2 * j} : Finset ℕ)
private def chosenPairs (m : ℕ) (s : Finset ℕ) : Finset ℕ := (Finset.Icc 1 m).filter (2 * · ∈ s)
private lemma expandPairs_props {m : ℕ} {J : Finset ℕ} (hJ : J ⊆ Finset.Icc 1 m) :
    expandPairs J ⊆ Finset.Icc 1 (2 * m) ∧ (expandPairs J).card = 2 * J.card ∧
      (∑ x ∈ expandPairs J, x) + J.card = 4 * ∑ j ∈ J, j ∧
      IsPairSymmetric m (expandPairs J) ∧ chosenPairs m (expandPairs J) = J := by
  have hdisj : (J : Set ℕ).PairwiseDisjoint (fun j ↦ ({2 * j - 1, 2 * j} : Finset ℕ)) :=
    fun j₁ hj₁ j₂ hj₂ _ ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have := (Finset.mem_Icc.mp (hJ hj₁)).1; have := (Finset.mem_Icc.mp (hJ hj₂)).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂; omega
  refine ⟨fun x hx ↦ ?_, ?_, ?_, fun t ↦ ?_, ?_⟩
  · rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩; have := Finset.mem_Icc.mp (hJ hj)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [expandPairs, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun j hj ↦
      Finset.card_pair (by have := (Finset.mem_Icc.mp (hJ hj)).1; omega)]; simp [mul_comm]
  · have hs : ∑ x ∈ expandPairs J, x = ∑ j ∈ J, (4 * j - 1) := by
      rw [expandPairs, Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := (Finset.mem_Icc.mp (hJ hj)).1; rw [Finset.sum_pair (by omega)]; omega
    rw [hs, show J.card = ∑ _j ∈ J, 1 by simp, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by have := (Finset.mem_Icc.mp (hJ hj)).1; omega
  · simp only [expandPairs, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, Or.inr (by have := (Finset.mem_Icc.mp (hJ hj)).1; omega)⟩,
      fun ⟨j, hj, h⟩ ↦ ⟨j, hj, Or.inl (by have := (Finset.mem_Icc.mp (hJ hj)).1; omega)⟩⟩
  · ext j; simp only [chosenPairs, Finset.mem_filter, expandPairs, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, j', hj', h⟩ ↦ (by have := (Finset.mem_Icc.mp (hJ hj')).1; omega : j = j') ▸
      hj', fun hj ↦ ⟨hJ hj, j, hj, Or.inr rfl⟩⟩
private lemma erase_top_eq_expandPairs_chosenPairs {n : ℕ} (hn : 1 ≤ n) {s : Finset ℕ}
    (hs_sub : s ⊆ Finset.Icc 1 (2 * n - 1)) (hs_sym : IsPairSymmetric (n - 1) s) :
    s.erase (2 * n - 1) = expandPairs (chosenPairs (n - 1) s) := by
  rw [isPairSymmetric_iff] at hs_sym
  ext x; simp only [Finset.mem_erase, expandPairs, chosenPairs, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hne, hxs⟩ ↦ ?_, fun ⟨j, ⟨⟨hj1, hjn⟩, hjmem⟩, hxj⟩ ↦ ?_⟩
  · have hxb := Finset.mem_Icc.mp (hs_sub hxs); let q := (x - 1) / 2
    have hpair := hs_sym ⟨q, by omega⟩; dsimp only at hpair
    exact ⟨q + 1, ⟨⟨by omega, by omega⟩, by
      rw [show 2 * (q + 1) = 2 * q + 2 by omega]
      rcases (by omega : x = 2 * q + 1 ∨ x = 2 * q + 2) with h | h <;>
        [exact hpair.mp (h ▸ hxs); exact h ▸ hxs]⟩, by omega⟩
  · have hpair := hs_sym ⟨j - 1, by omega⟩; dsimp only at hpair
    have h1 := hpair.mpr ((show 2 * (j - 1) + 2 = 2 * j by omega).symm ▸ hjmem)
    exact ⟨by omega, hxj.elim
      (fun h ↦ h ▸ (show 2 * j - 1 = 2 * (j - 1) + 1 by omega).symm ▸ h1) (· ▸ hjmem)⟩
private lemma card_erase_top_of_sym {n : ℕ} (hn : 1 ≤ n) {s : Finset ℕ}
    (hs_sub : s ⊆ Finset.Icc 1 (2 * n - 1)) (hs_sym : IsPairSymmetric (n - 1) s) :
    (s.erase (2 * n - 1)).card = 2 * (chosenPairs (n - 1) s).card := by
  rw [erase_top_eq_expandPairs_chosenPairs hn hs_sub hs_sym]
  exact (expandPairs_props (Finset.filter_subset _ _)).2.1
/-- Every pair-symmetric `2k`-subset of `{1, ..., 2n - 1}` (`1 ≤ n`) omits `2 * n - 1`. -/
theorem top_notMem_of_isPairSymmetric_even {n k : ℕ} (hn : 1 ≤ n) {s : Finset ℕ}
    (hs : s ∈ (Finset.Icc 1 (2 * n - 1)).powersetCard (2 * k))
    (hsym : IsPairSymmetric (n - 1) s) : 2 * n - 1 ∉ s := fun htop ↦ by
  rw [Finset.mem_powersetCard] at hs; have hc := card_erase_top_of_sym hn hs.1 hsym
  have : 1 ≤ s.card := Finset.card_pos.mpr ⟨_, htop⟩
  rw [Finset.card_erase_of_mem htop, hs.2] at hc; omega
/-- Every pair-symmetric `(2k + 1)`-subset of `{1, ..., 2n - 1}` (`1 ≤ n`)
contains `2 * n - 1`. -/
theorem top_mem_of_isPairSymmetric_odd {n k : ℕ} (hn : 1 ≤ n) {s : Finset ℕ}
    (hs : s ∈ (Finset.Icc 1 (2 * n - 1)).powersetCard (2 * k + 1))
    (hsym : IsPairSymmetric (n - 1) s) : 2 * n - 1 ∈ s := by
  by_contra htop; rw [Finset.mem_powersetCard] at hs
  have hc := card_erase_top_of_sym hn hs.1 hsym
  rw [Finset.erase_eq_of_notMem htop, hs.2] at hc; omega
private lemma chosenPairs_even_mem {n k : ℕ} (hn : 1 ≤ n) {s : Finset ℕ}
    (hs : s ∈ (Finset.Icc 1 (2 * n - 1)).powersetCard (2 * k))
    (hsym : IsPairSymmetric (n - 1) s) :
    s = expandPairs (chosenPairs (n - 1) s) ∧
      chosenPairs (n - 1) s ∈ (Finset.Icc 1 (n - 1)).powersetCard k := by
  have hnot := top_notMem_of_isPairSymmetric_even hn hs hsym; rw [Finset.mem_powersetCard] at hs ⊢
  have he := erase_top_eq_expandPairs_chosenPairs hn hs.1 hsym
  have hc := card_erase_top_of_sym hn hs.1 hsym; rw [Finset.erase_eq_of_notMem hnot] at he hc
  exact ⟨he, Finset.filter_subset _ _, by omega⟩
/-- Bijection between pair-symmetric `2k`-subsets of `{1, ..., 2n - 1}` (`1 ≤ n`) and `k`-subsets
of `{1, ..., n - 1}`. -/
def pairSymmetricEvenEquiv {n k : ℕ} (hn : 1 ≤ n) :
    {s // s ∈ ((Finset.Icc 1 (2 * n - 1)).powersetCard (2 * k)).filter
        (IsPairSymmetric (n - 1))} ≃ {J // J ∈ (Finset.Icc 1 (n - 1)).powersetCard k} where
  toFun s := ⟨chosenPairs (n - 1) s.1,
    (chosenPairs_even_mem hn (Finset.mem_filter.mp s.2).1 (Finset.mem_filter.mp s.2).2).2⟩
  invFun J := ⟨expandPairs J.1, by
    have hJ := Finset.mem_powersetCard.mp J.2
    rcases expandPairs_props hJ.1 with ⟨hsub, hcard, _, hsym, _⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨fun x hx ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub hx)).1,
      by have := (Finset.mem_Icc.mp (hsub hx)).2; omega⟩, by rw [hcard, hJ.2]⟩, hsym⟩⟩
  left_inv s := Subtype.ext
    (chosenPairs_even_mem hn (Finset.mem_filter.mp s.2).1 (Finset.mem_filter.mp s.2).2).1.symm
  right_inv J := Subtype.ext (expandPairs_props (Finset.mem_powersetCard.mp J.2).1).2.2.2.2
private lemma isPairSymmetric_top_iff {n : ℕ} {s : Finset ℕ} :
    IsPairSymmetric (n - 1) (insert (2 * n - 1) s) ↔ IsPairSymmetric (n - 1) s := by
  simp only [isPairSymmetric_iff, Finset.mem_insert]; exact forall_congr' fun t ↦ by
    simp [show 2 * t.val + 1 ≠ 2 * n - 1 by omega, show 2 * t.val + 2 ≠ 2 * n - 1 by omega]
private lemma erase_top_mem_even {n k : ℕ} (hn : 1 ≤ n) {s : Finset ℕ}
    (hs : s ∈ (Finset.Icc 1 (2 * n - 1)).powersetCard (2 * k + 1))
    (hsym : IsPairSymmetric (n - 1) s) :
    s.erase (2 * n - 1) ∈ ((Finset.Icc 1 (2 * n - 1)).powersetCard (2 * k)).filter
      (IsPairSymmetric (n - 1)) := by
  have hmem := top_mem_of_isPairSymmetric_odd hn hs hsym; rw [Finset.mem_powersetCard] at hs
  have hsym' : IsPairSymmetric (n - 1) (s.erase (2 * n - 1)) := by
    rw [← isPairSymmetric_top_iff, Finset.insert_erase hmem]; exact hsym
  rw [Finset.mem_filter, Finset.mem_powersetCard]; exact ⟨⟨(Finset.erase_subset _ _).trans hs.1,
    by have : 1 ≤ s.card := Finset.card_pos.mpr ⟨_, hmem⟩
       rw [Finset.card_erase_of_mem hmem, hs.2]; omega⟩, hsym'⟩
/-- Bijection between pair-symmetric `(2k + 1)`-subsets of `{1, ..., 2n - 1}` (`1 ≤ n`) and
`k`-subsets of `{1, ..., n - 1}`. -/
def pairSymmetricOddEquiv {n k : ℕ} (hn : 1 ≤ n) :
    {s // s ∈ ((Finset.Icc 1 (2 * n - 1)).powersetCard (2 * k + 1)).filter
        (IsPairSymmetric (n - 1))} ≃ {J // J ∈ (Finset.Icc 1 (n - 1)).powersetCard k} :=
  (Equiv.mk
    (fun s ↦ ⟨s.1.erase (2 * n - 1),
      erase_top_mem_even hn (Finset.mem_filter.mp s.2).1 (Finset.mem_filter.mp s.2).2⟩)
    (fun u ↦ ⟨insert (2 * n - 1) u.1, by
      rcases Finset.mem_filter.mp u.2 with ⟨hu1, hu2⟩
      have hnot := top_notMem_of_isPairSymmetric_even hn hu1 hu2
      rw [Finset.mem_powersetCard] at hu1; rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hu1.1,
        by rw [Finset.card_insert_of_notMem hnot, hu1.2]⟩, isPairSymmetric_top_iff.mpr hu2⟩⟩)
    (fun s ↦ Subtype.ext <| Finset.insert_erase (top_mem_of_isPairSymmetric_odd hn
      (Finset.mem_filter.mp s.2).1 (Finset.mem_filter.mp s.2).2))
    (fun u ↦ Subtype.ext <| Finset.erase_insert (top_notMem_of_isPairSymmetric_even hn
      (Finset.mem_filter.mp u.2).1 (Finset.mem_filter.mp u.2).2))).trans
    (pairSymmetricEvenEquiv hn)
/-- Every leftover pair-symmetric `2k`-subset (`1 ≤ n`) satisfies `Even (∑ x ∈ s, x) ↔ Even k`. -/
theorem even_sum_iff_even_of_isPairSymmetric_even {n k : ℕ} (hn : 1 ≤ n) {s : Finset ℕ}
    (hs : s ∈ (Finset.Icc 1 (2 * n - 1)).powersetCard (2 * k))
    (hsym : IsPairSymmetric (n - 1) s) : Even (∑ x ∈ s, x) ↔ Even k := by
  rcases chosenPairs_even_mem hn hs hsym with ⟨he, hJ⟩; rw [Finset.mem_powersetCard] at hJ
  have hsum := (expandPairs_props hJ.1).2.2.1; rw [← he, hJ.2] at hsum
  exact Nat.even_add.mp ⟨2 * ∑ j ∈ chosenPairs (n - 1) s, j, by omega⟩
/-- Every leftover pair-symmetric `(2k + 1)`-subset (`1 ≤ n`) satisfies
`Even (∑ x ∈ s, x) ↔ Odd k`. -/
theorem even_sum_iff_odd_of_isPairSymmetric_odd {n k : ℕ} (hn : 1 ≤ n) {s : Finset ℕ}
    (hs : s ∈ (Finset.Icc 1 (2 * n - 1)).powersetCard (2 * k + 1))
    (hsym : IsPairSymmetric (n - 1) s) : Even (∑ x ∈ s, x) ↔ Odd k := by
  have hev_er := Finset.mem_filter.mp (erase_top_mem_even hn hs hsym)
  have hpar := even_sum_iff_even_of_isPairSymmetric_even hn hev_er.1 hev_er.2
  have hins : (2 * n - 1) + ∑ x ∈ s.erase (2 * n - 1), x = ∑ x ∈ s, x :=
    Finset.add_sum_erase s id (top_mem_of_isPairSymmetric_odd hn hs hsym)
  have hno : ¬ Even (2 * n - 1) := Nat.not_even_iff_odd.mpr ⟨n - 1, by omega⟩
  rw [← hins, Nat.even_add, ← Nat.not_even_iff_odd, hpar]; tauto
private lemma signed_diff_by_equiv {n r k b : ℕ}
    (e : {s // s ∈ ((Finset.Icc 1 (2 * n - 1)).powersetCard r).filter (IsPairSymmetric (n - 1))} ≃
      {J // J ∈ (Finset.Icc 1 (n - 1)).powersetCard k})
    (hpar : ∀ s ∈ (Finset.Icc 1 (2 * n - 1)).powersetCard r,
      IsPairSymmetric (n - 1) s → (Even (∑ x ∈ s, x) ↔ Even b)) :
    (evenSumSubsetCount (2 * n - 1) r : ℤ) - oddSumSubsetCount (2 * n - 1) r =
      (-1 : ℤ) ^ b * ((n - 1).choose k : ℤ) := by
  rw [evenSumSubsetCount_sub_oddSumSubsetCount_eq_pairSymmetric]
  have hc : (((Finset.Icc 1 (2 * n - 1)).powersetCard r).filter (IsPairSymmetric (n - 1))).card =
      (n - 1).choose k := by
    simpa [Fintype.card_coe, Finset.card_powersetCard, Nat.card_Icc] using Fintype.card_congr e
  have hzero : ∀ (P : Finset ℕ → Prop) [DecidablePred P],
      (∀ s ∈ (Finset.Icc 1 (2 * n - 1)).powersetCard r, IsPairSymmetric (n - 1) s → ¬ P s) →
      (((Finset.Icc 1 (2 * n - 1)).powersetCard r).filter
        fun s ↦ IsPairSymmetric (n - 1) s ∧ P s).card = 0 := fun _ _ hP ↦
    Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun s hs ⟨hp, h⟩ ↦ hP s hs hp h
  have hfull : ∀ (P : Finset ℕ → Prop) [DecidablePred P],
      (∀ s ∈ (Finset.Icc 1 (2 * n - 1)).powersetCard r, IsPairSymmetric (n - 1) s → P s) →
      (((Finset.Icc 1 (2 * n - 1)).powersetCard r).filter
        fun s ↦ IsPairSymmetric (n - 1) s ∧ P s).card = (n - 1).choose k := fun _ _ hP ↦ by
    rw [Finset.filter_congr (fun s hs ↦ ⟨And.left, fun hp ↦ ⟨hp, hP s hs hp⟩⟩), hc]
  rcases Nat.even_or_odd b with heb | hob
  · rw [hfull _ (fun s hs hp ↦ (hpar s hs hp).mpr heb),
      hzero _ (fun s hs hp ho ↦ (Nat.not_even_iff_odd.mpr ho) ((hpar s hs hp).mpr heb)),
      heb.neg_one_pow]; simp
  · rw [hzero _ (fun s hs hp he ↦ (Nat.not_even_iff_odd.mpr hob) ((hpar s hs hp).mp he)),
      hfull _ (fun s hs hp ↦ Nat.not_even_iff_odd.mp fun he ↦
        (Nat.not_even_iff_odd.mpr hob) ((hpar s hs hp).mp he)), hob.neg_one_pow]; simp
/-- Direct group-action proof that $e^{2n-1}_{2k} - o^{2n-1}_{2k} = (-1)^k \binom{n-1}{k}$
for $k < n$. -/
theorem evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_even_by_action {n k : ℕ}
    (hk : k < n) :
    (evenSumSubsetCount (2 * n - 1) (2 * k) : ℤ) - oddSumSubsetCount (2 * n - 1) (2 * k) =
      (-1 : ℤ) ^ k * ((n - 1).choose k : ℤ) :=
  signed_diff_by_equiv (pairSymmetricEvenEquiv (by omega))
    (fun _ hs hsym ↦ even_sum_iff_even_of_isPairSymmetric_even (by omega) hs hsym)
/-- Direct group-action proof that $e^{2n-1}_{2k+1} - o^{2n-1}_{2k+1} = (-1)^{k+1} \binom{n-1}{k}$
for $k < n$. -/
theorem evenSumSubsetCount_sub_oddSumSubsetCount_two_mul_sub_one_odd_by_action {n k : ℕ}
    (hk : k < n) :
    (evenSumSubsetCount (2 * n - 1) (2 * k + 1) : ℤ) -
        oddSumSubsetCount (2 * n - 1) (2 * k + 1) =
      (-1 : ℤ) ^ (k + 1) * ((n - 1).choose k : ℤ) :=
  signed_diff_by_equiv (pairSymmetricOddEquiv (by omega)) fun _ hs hsym ↦ by
    rw [Nat.even_add_one, Nat.not_even_iff_odd]
    exact even_sum_iff_odd_of_isPairSymmetric_odd (by omega) hs hsym

/-! ### Subset-complementation parity identities -/

private lemma sdiff_mem_powersetCard {m k : ℕ} (hk : k ≤ m) {s : Finset ℕ}
    (hs : s ∈ (Finset.Icc 1 m).powersetCard k) :
    Finset.Icc 1 m \ s ∈ (Finset.Icc 1 m).powersetCard (m - k) := by
  rw [Finset.mem_powersetCard] at hs ⊢
  exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hs.1, Nat.card_Icc, hs.2]; omega⟩
/-- Complementation bijection between `k`-subsets and `(m - k)`-subsets of `Finset.Icc 1 m`. -/
def subsetComplEquiv {m k : ℕ} (hk : k ≤ m) :
    {s // s ∈ (Finset.Icc 1 m).powersetCard k} ≃
      {s // s ∈ (Finset.Icc 1 m).powersetCard (m - k)} where
  toFun s := ⟨Finset.Icc 1 m \ s.1, sdiff_mem_powersetCard hk s.2⟩
  invFun t := ⟨Finset.Icc 1 m \ t.1, by
    simpa [Nat.sub_sub_self hk] using sdiff_mem_powersetCard (Nat.sub_le m k) t.2⟩
  left_inv s := Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp s.2).1)
  right_inv t := Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp t.2).1)
/-- Coercion formula for `subsetComplEquiv`. -/
@[simp] theorem subsetComplEquiv_apply_coe {m k : ℕ} (hk : k ≤ m)
    (s : {s // s ∈ (Finset.Icc 1 m).powersetCard k}) :
    ((subsetComplEquiv hk s : {t // t ∈ (Finset.Icc 1 m).powersetCard (m - k)}) : Finset ℕ) =
      Finset.Icc 1 m \ s.1 := by rfl
/-- Sum of `Finset.Icc 1 m \ s` plus sum of `s ⊆ Finset.Icc 1 m` equals
$\sum_{x=1}^m x = m(m + 1) / 2$. -/
theorem sum_sdiff_Icc_add_sum {m : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.Icc 1 m) :
    (∑ x ∈ Finset.Icc 1 m \ s, x) + (∑ x ∈ s, x) = ∑ x ∈ Finset.Icc 1 m, x ∧
      ∑ x ∈ Finset.Icc 1 m, x = m * (m + 1) / 2 := by
  refine ⟨Finset.sum_sdiff hs, ?_⟩; clear hs
  have hdouble : 2 * ∑ x ∈ Finset.Icc 1 m, x = m * (m + 1) := by
    induction m with | zero => simp | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring
  rw [← hdouble, Nat.mul_div_right _ (by omega)]
private lemma card_powersetCard_compl_congr {m k : ℕ} (hk : k ≤ m) (p q : ℕ → Prop)
    [DecidablePred p] [DecidablePred q]
    (hpq : ∀ s ⊆ Finset.Icc 1 m, p (∑ x ∈ Finset.Icc 1 m \ s, x) ↔ q (∑ x ∈ s, x)) :
    (((Finset.Icc 1 m).powersetCard (m - k)).filter fun t ↦ p (∑ x ∈ t, x)).card =
      (((Finset.Icc 1 m).powersetCard k).filter fun s ↦ q (∑ x ∈ s, x)).card :=
  Finset.card_bij' (fun t _ ↦ Finset.Icc 1 m \ t) (fun s _ ↦ Finset.Icc 1 m \ s)
    (fun t ht ↦ by
      rcases Finset.mem_filter.mp ht with ⟨ht1, ht2⟩
      have h := hpq (Finset.Icc 1 m \ t) Finset.sdiff_subset
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp ht1).1] at h
      exact Finset.mem_filter.mpr ⟨((subsetComplEquiv hk).symm ⟨t, ht1⟩).2, h.mp ht2⟩)
    (fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hs1, hs2⟩; exact Finset.mem_filter.mpr
        ⟨(subsetComplEquiv hk ⟨s, hs1⟩).2, (hpq s (Finset.mem_powersetCard.mp hs1).1).mpr hs2⟩)
    (fun _ ht ↦
      Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1)
    (fun _ hs ↦
      Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1)
/-- When `∑ x ∈ Finset.Icc 1 m, x` is even and `k ≤ m`, $e^m_{m-k} = e^m_k$ and
$o^m_{m-k} = o^m_k$. -/
theorem evenSumSubsetCount_sub_eq_of_even_total {m k : ℕ} (hk : k ≤ m)
    (htot : Even (∑ x ∈ Finset.Icc 1 m, x)) :
    evenSumSubsetCount m (m - k) = evenSumSubsetCount m k ∧
      oddSumSubsetCount m (m - k) = oddSumSubsetCount m k := by
  rw [evenSumSubsetCount_def, evenSumSubsetCount_def,
    oddSumSubsetCount_def, oddSumSubsetCount_def]
  have hev : ∀ s ⊆ Finset.Icc 1 m, Even (∑ x ∈ Finset.Icc 1 m \ s, x) ↔ Even (∑ x ∈ s, x) :=
    fun s hs ↦ Nat.even_add.mp (by rw [Finset.sum_sdiff hs]; exact htot)
  refine ⟨card_powersetCard_compl_congr hk Even Even hev,
    card_powersetCard_compl_congr hk Odd Odd fun s hs ↦ ?_⟩
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, hev s hs]
/-- When `∑ x ∈ Finset.Icc 1 m, x` is odd and `k ≤ m`, $e^m_{m-k} = o^m_k$ and
$o^m_{m-k} = e^m_k$. -/
theorem evenSumSubsetCount_sub_eq_odd_of_odd_total {m k : ℕ} (hk : k ≤ m)
    (htot : Odd (∑ x ∈ Finset.Icc 1 m, x)) :
    evenSumSubsetCount m (m - k) = oddSumSubsetCount m k ∧
      oddSumSubsetCount m (m - k) = evenSumSubsetCount m k := by
  rw [evenSumSubsetCount_def, evenSumSubsetCount_def,
    oddSumSubsetCount_def, oddSumSubsetCount_def]
  have heo : ∀ s ⊆ Finset.Icc 1 m, Even (∑ x ∈ Finset.Icc 1 m \ s, x) ↔ Odd (∑ x ∈ s, x) := by
    intro s hs; have h : ¬ Even ((∑ x ∈ Finset.Icc 1 m \ s, x) + ∑ x ∈ s, x) := by
      rw [Finset.sum_sdiff hs]; exact Nat.not_even_iff_odd.mpr htot
    rw [Nat.even_add] at h; rw [← Nat.not_even_iff_odd]; tauto
  refine ⟨card_powersetCard_compl_congr hk Even Odd heo,
    card_powersetCard_compl_congr hk Odd Even fun s hs ↦ ?_⟩
  have h := heo (Finset.Icc 1 m \ s) Finset.sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hs] at h; exact h.symm
/-- For any `m` and `k ≤ m`, $e^m_k = o^m_k$ implies $e^m_{m-k} = o^m_{m-k}$ by
complementation. -/
theorem evenSumSubsetCount_sub_eq_oddSumSubsetCount_of_eq {m k : ℕ} (hk : k ≤ m)
    (heq : evenSumSubsetCount m k = oddSumSubsetCount m k) :
    evenSumSubsetCount m (m - k) = oddSumSubsetCount m (m - k) := by
  rcases Nat.even_or_odd (∑ x ∈ Finset.Icc 1 m, x) with htot | htot
  · rcases evenSumSubsetCount_sub_eq_of_even_total hk htot with ⟨h1, h2⟩; rw [h1, h2, heq]
  · rcases evenSumSubsetCount_sub_eq_odd_of_odd_total hk htot with ⟨h1, h2⟩; rw [h1, h2, heq]
/-- For odd $n \ge 3$, taking complements of singletons in $\{1, \dots, n - 1\}$ deduces
$e^{n-1}_{n-2} = o^{n-1}_{n-2}$ from $e^{n-1}_1 = o^{n-1}_1$. -/
theorem evenSumSubsetCount_pred_sub_two_eq_oddSumSubsetCount {n : ℕ} (hn_odd : Odd n)
    (hn3 : 3 ≤ n) : evenSumSubsetCount (n - 1) (n - 2) = oddSumSubsetCount (n - 1) (n - 2) := by
  have heven : Even (n - 1) := by rcases hn_odd with ⟨j, rfl⟩; exact ⟨j, by omega⟩
  have hcompl := evenSumSubsetCount_sub_eq_oddSumSubsetCount_of_eq (m := n - 1) (k := 1)
    (by omega) (evenSumSubsetCount_eq_oddSumSubsetCount_one_of_even heven)
  rwa [show n - 1 - 1 = n - 2 by omega] at hcompl

end Papers.arxiv_2404_04058

end
