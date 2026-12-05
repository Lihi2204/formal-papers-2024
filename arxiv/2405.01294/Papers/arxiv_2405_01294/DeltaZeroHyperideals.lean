module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "Merging N-hyperideals and
   J-hyperideals in one frame", arXiv:2405.01294, https://arxiv.org/abs/2405.01294v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NaryHyperstructure.Examples
public import PaperLib.Algebra.NaryHyperstructure.RadicalPrimary
public import Mathlib.Data.ZMod.Basic

import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# `n`-ary `δ(0)`-Hyperideals in Commutative Krasner `(m, n)`-Hyperrings

This module formalizes the theory of `n`-ary `δ(0)`-hyperideals in a commutative Krasner
`(m, n)`-hyperring `G` (`CommKrasnerMnHyperring G m n`), unifying `n`-ary `N`-hyperideals and
`n`-ary `J`-hyperideals under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Definition and characterizations**: `IsDeltaZeroHyperideal`, its binary `nmulBin`
   equivalence `isDeltaZeroHyperideal_iff_nmulBin`, specializations to `N`-hyperideals
   (`δ = rad`) and `J`-hyperideals (`δ = maxInter`), and the three-way equivalence
   `theorem_deltaZero_equiv`.
2. **Concrete examples**: the upper-ray non-unital sharpness `iciOrZero_not_unital_of_one_lt` and
   `bot_isDeltaZeroHyperideal_rad_iciOrZero_one` on `IciOrZero 1`, together with the colon
   expansion `zmod6Mod3ColonExpansion` on `DiscreteHyper (ZMod 6)` separating
   `δ(0)`-hyperideals from `N`-hyperideals.
3. **Algebraic stability and characterizations**: cancellation under `hyperidealProd`, expansion
   monotonicity, colon stability, arbitrary nonempty intersections, `J`-hyperideal comparison for
   maximal `δ ⊥`, inclusion `A ≤ δ ⊥`, primality of `δ ⊥`, hyperintegral-domain
   characterization, primary/prime/nilradical criteria, `δ`-primary correspondence, and Zorn's
   lemma for maximal `δ(0)`-hyperideals.
-/

public section

namespace Papers.arxiv_2405_01294

open NaryHyper
open NaryHyperideal HyperidealExpansion CommKrasnerMnHyperring

/-! ### Section 1: Definition, Binary Characterization, and Specializations -/

section DefinitionAndAPI
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

private lemma nmul_update_pairPad_zero (x y : G) :
    NaryMul.nmul (Function.update (NaryHyper.pairPad (n := n) 1 x y)
      ⟨0, Nat.lt_of_lt_of_le (by decide) (NaryMonoidWithZero.two_le_n (G := G) (n := n))⟩ 1) =
      y := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₀ : Fin n := ⟨0, by omega⟩
  have hpad : Function.update (NaryHyper.pairPad (n := n) 1 x y) i₀ 1 =
      NaryHyper.singlePad (n := n) 1 y ∘ Equiv.swap i₀ ⟨1, by omega⟩ := by
    ext k; have := k.isLt; simp only [Function.update_apply, NaryHyper.pairPad_apply,
      Function.comp_apply, NaryHyper.singlePad_apply, Equiv.swap_apply_def, Fin.ext_iff, i₀]
    split_ifs <;> simp_all
  rw [hpad, CommNarySemigroup.nmul_swap, NaryMonoidWithZero.nmul_one_pad]

/-- A proper hyperideal `A` is an `n`-ary `δ(0)`-hyperideal if whenever `nmul v ∈ A` and
the cofactor `nmul (Function.update v i 1) ∉ δ ⊥`, then `v i ∈ A`. -/
@[expose] def IsDeltaZeroHyperideal (δ : HyperidealExpansion G m n)
    (A : NaryHyperideal G m n) : Prop :=
  A ≠ ⊤ ∧
    ∀ v : Fin n → G, NaryMul.nmul v ∈ A →
      ∀ i : Fin n, NaryMul.nmul (Function.update v i 1) ∉ δ ⊥ → v i ∈ A

/-- Definitional unfolding of `IsDeltaZeroHyperideal`. -/
lemma isDeltaZeroHyperideal_def (δ : HyperidealExpansion G m n) (A : NaryHyperideal G m n) :
    IsDeltaZeroHyperideal δ A =
      (A ≠ ⊤ ∧ ∀ v : Fin n → G, NaryMul.nmul v ∈ A →
        ∀ i : Fin n, NaryMul.nmul (Function.update v i 1) ∉ δ ⊥ → v i ∈ A) := rfl

/-- Properness of an `n`-ary `δ(0)`-hyperideal. -/
theorem IsDeltaZeroHyperideal.ne_top {δ : HyperidealExpansion G m n} {A : NaryHyperideal G m n}
    (hA : IsDeltaZeroHyperideal δ A) : A ≠ ⊤ := hA.1

/-- Disjunctive `n`-ary characterization of `IsDeltaZeroHyperideal`. -/
theorem isDeltaZeroHyperideal_iff_or {δ : HyperidealExpansion G m n} {A : NaryHyperideal G m n} :
    IsDeltaZeroHyperideal δ A ↔
      A ≠ ⊤ ∧
        ∀ v : Fin n → G, NaryMul.nmul v ∈ A →
          ∀ i : Fin n, v i ∈ A ∨ NaryMul.nmul (Function.update v i 1) ∈ δ ⊥ := by
  rw [isDeltaZeroHyperideal_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ forall_congr' fun i ↦ ?_
  exact or_iff_not_imp_right.symm

/-- Binary characterization of `n`-ary `δ(0)`-hyperideals via `nmulBin`. -/
theorem isDeltaZeroHyperideal_iff_nmulBin {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} :
    IsDeltaZeroHyperideal δ A ↔
      A ≠ ⊤ ∧
        ∀ x y : G, nmulBin (n := n) x y ∈ A → x ∉ δ ⊥ → y ∈ A := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₀ : Fin n := ⟨0, by omega⟩
  rw [isDeltaZeroHyperideal_def]
  constructor
  · rintro ⟨hA, hdz⟩
    refine ⟨hA, fun x y hxy hx ↦ ?_⟩
    rw [nmulBin_comm, nmulBin_def] at hxy
    have hres := hdz _ hxy i₀
    have h0 : NaryHyper.pairPad (n := n) 1 y x i₀ = y := by simp [i₀]
    rw [h0, nmul_update_pairPad_zero] at hres
    exact hres hx
  · rintro ⟨hA, hbin⟩
    refine ⟨hA, fun v hv i hvi ↦ ?_⟩
    rw [nmul_eq_nmulBin_update v i, nmulBin_comm] at hv
    exact hbin _ (v i) hv hvi

/-- Binary elimination rule for `IsDeltaZeroHyperideal`. -/
theorem IsDeltaZeroHyperideal.mem_of_nmulBin_mem {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} (hA : IsDeltaZeroHyperideal δ A) {x y : G}
    (hxy : nmulBin (n := n) x y ∈ A) (hx : x ∉ δ ⊥) : y ∈ A :=
  (isDeltaZeroHyperideal_iff_nmulBin.mp hA).2 x y hxy hx

/-- `rad(0)`-hyperideals coincide with `n`-ary `N`-hyperideals. -/
theorem isDeltaZeroHyperideal_rad_iff_isNHyperideal {A : NaryHyperideal G m n} :
    IsDeltaZeroHyperideal (rad G m n) A ↔ A.IsNHyperideal := by
  rw [isDeltaZeroHyperideal_iff_nmulBin, isNHyperideal_iff_nmulBin]
  simp only [rad_apply]

/-- `maxInter(0)`-hyperideals coincide with `n`-ary `J`-hyperideals. -/
theorem isDeltaZeroHyperideal_maxInter_iff_isJHyperideal {A : NaryHyperideal G m n} :
    IsDeltaZeroHyperideal (maxInter G m n) A ↔ A.IsJHyperideal := by
  rw [isDeltaZeroHyperideal_iff_nmulBin, isJHyperideal_iff_nmulBin]
  simp only [maxInter_bot]

end DefinitionAndAPI

/-! ### Section 2: Concrete Examples -/

section Examples

/-- For `1 < α`, the upper-ray hyperstructure `IciOrZero α` admits no `n`-ary scalar
multiplicative identity. -/
theorem iciOrZero_not_unital_of_one_lt {α : ℝ} [Fact (1 ≤ α)] {n : ℕ} [n.AtLeastTwo]
    (hα : 1 < α) :
    ¬ ∃ e : IciOrZero α,
      ∀ x : IciOrZero α, NaryMul.nmul (NaryHyper.singlePad (n := n) e x) = x :=
  IciOrZero.not_exists_nary_one_of_one_lt hα

/-- On the unital upper-ray hyperring `IciOrZero 1`, the zero hyperideal `⊥` is an `n`-ary
`rad(0)`-hyperideal. -/
theorem bot_isDeltaZeroHyperideal_rad_iciOrZero_one (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    IsDeltaZeroHyperideal (rad (IciOrZero 1) m n) ⊥ := by
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨bot_ne_top_iff_nontrivial.mpr ⟨0, 1, IciOrZero.zero_ne_one⟩, fun x y hxy hx ↦ ?_⟩
  rw [mem_bot, IciOrZero.nmulBin_eq] at hxy
  rw [mem_bot]
  rcases mul_eq_zero.mp (congrArg IciOrZero.val hxy) with hx0 | hy0
  · exact absurd (le_radical _ (mem_bot.mpr (IciOrZero.val_eq_zero_iff.mp hx0))) hx
  · exact IciOrZero.val_eq_zero_iff.mp hy0

/-- Colon hyperideal expansion `δ(I) = (I : 3ℤ/6ℤ)` on `DiscreteHyper (ZMod 6)`. -/
@[expose] def zmod6Mod3ColonExpansion (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    HyperidealExpansion (DiscreteHyper (ZMod 6)) m n :=
  colon (DiscreteHyper.mk '' {(0 : ZMod 6), 3})

/-- Definitional unfolding of `zmod6Mod3ColonExpansion`. -/
lemma zmod6Mod3ColonExpansion_def (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    zmod6Mod3ColonExpansion m n = colon (DiscreteHyper.mk '' {(0 : ZMod 6), 3}) := rfl

/-- Evaluation of `zmod6Mod3ColonExpansion`. -/
@[simp] theorem zmod6Mod3ColonExpansion_apply (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo]
    (I : NaryHyperideal (DiscreteHyper (ZMod 6)) m n) :
    zmod6Mod3ColonExpansion m n I = I.colonSet (DiscreteHyper.mk '' {(0 : ZMod 6), 3}) := rfl

private lemma mem_spanSingleton_discrete {R : Type*} [CommRing R] {m n : ℕ}
    [m.AtLeastTwo] [n.AtLeastTwo] (a z : R) :
    (⟨z⟩ : DiscreteHyper R) ∈ spanSingleton (m := m) (n := n) ⟨a⟩ ↔ ∃ r : R, r * a = z := by
  rw [mem_spanSingleton]
  constructor
  · rintro ⟨⟨r⟩, hr⟩
    exact ⟨r, congrArg DiscreteHyper.val (by simpa using hr)⟩
  · rintro ⟨r, hr⟩
    exact ⟨⟨r⟩, DiscreteHyper.ext (by simpa using hr)⟩

private lemma zmod6_three_not_unit : ¬ ∃ r : ZMod 6, r * 3 = 1 := by decide
private lemma zmod6_two_not_unit : ¬ ∃ r : ZMod 6, r * 2 = 1 := by decide
private lemma zmod6_two_not_three_mul : ¬ ∃ r : ZMod 6, r * 3 = 2 := by decide
private lemma zmod6_three_not_two_mul : ¬ ∃ r : ZMod 6, r * 2 = 3 := by decide

private lemma zmod6_three_prime_aux :
    ∀ a b r : ZMod 6, r * 3 = a * b → (∃ s : ZMod 6, s * 3 = a) ∨ (∃ s : ZMod 6, s * 3 = b) := by
  decide

private lemma zmod6_two_deltaZero_aux :
    ∀ x y r : ZMod 6, r * 2 = x * y → x * 3 ≠ 0 → ∃ s : ZMod 6, s * 2 = y := by
  decide

private lemma zmod6_span_three_isPrime (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    (spanSingleton (m := m) (n := n) (⟨3⟩ : DiscreteHyper (ZMod 6))).IsPrime := by
  rw [isPrime_iff_nmulBin]
  refine ⟨ne_top_iff_one_notMem.mpr ?_, fun ⟨a⟩ ⟨b⟩ hab ↦ ?_⟩
  · rw [show (1 : DiscreteHyper (ZMod 6)) = ⟨(1 : ZMod 6)⟩ from rfl, mem_spanSingleton_discrete]
    exact zmod6_three_not_unit
  · rw [DiscreteHyper.nmulBin_eq, ← DiscreteHyper.mk_mul, mem_spanSingleton_discrete] at hab
    rw [mem_spanSingleton_discrete, mem_spanSingleton_discrete]
    rcases hab with ⟨r, hr⟩
    exact zmod6_three_prime_aux a b r hr

/-- On `DiscreteHyper (ZMod 6)`, `spanSingleton ⟨2⟩` is an `n`-ary `δ(0)`-hyperideal for
`δ = zmod6Mod3ColonExpansion m n`. -/
theorem zmod6_two_isDeltaZeroHyperideal (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    IsDeltaZeroHyperideal (zmod6Mod3ColonExpansion m n)
      (spanSingleton (m := m) (n := n) (⟨2⟩ : DiscreteHyper (ZMod 6))) := by
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨ne_top_iff_one_notMem.mpr ?_, fun ⟨x⟩ ⟨y⟩ hxy hx ↦ ?_⟩
  · rw [show (1 : DiscreteHyper (ZMod 6)) = ⟨(1 : ZMod 6)⟩ from rfl, mem_spanSingleton_discrete]
    exact zmod6_two_not_unit
  · rw [zmod6Mod3ColonExpansion_apply, mem_colonSet] at hx
    have hx3 : x * 3 ≠ 0 := fun h0 ↦ hx fun r hr ↦ by
      rcases hr with ⟨t, ht, rfl⟩
      rw [mem_bot, DiscreteHyper.nmulBin_eq]
      apply DiscreteHyper.ext
      rcases ht with rfl | rfl
      · exact mul_zero x
      · exact h0
    rw [DiscreteHyper.nmulBin_eq, ← DiscreteHyper.mk_mul, mem_spanSingleton_discrete] at hxy
    rw [mem_spanSingleton_discrete]
    rcases hxy with ⟨r, hr⟩
    exact zmod6_two_deltaZero_aux x y r hr hx3

/-- On `DiscreteHyper (ZMod 6)`, `spanSingleton ⟨2⟩` is not an `n`-ary `N`-hyperideal. -/
theorem zmod6_two_not_isNHyperideal (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ¬ (spanSingleton (m := m) (n := n) (⟨2⟩ : DiscreteHyper (ZMod 6))).IsNHyperideal := by
  rw [isNHyperideal_iff_nmulBin]
  rintro ⟨_, hbin⟩
  have h20 : nmulBin (n := n) (⟨2⟩ : DiscreteHyper (ZMod 6)) ⟨3⟩ ∈
      spanSingleton (m := m) (n := n) ⟨2⟩ := by
    rw [DiscreteHyper.nmulBin_eq, ← DiscreteHyper.mk_mul, mem_spanSingleton_discrete]
    exact ⟨3, by decide⟩
  have h2rad : (⟨2⟩ : DiscreteHyper (ZMod 6)) ∉
      (⊥ : NaryHyperideal (DiscreteHyper (ZMod 6)) m n).radical := by
    intro hrad
    have hmem := mem_radical_iff_prime.mp hrad
      (spanSingleton (m := m) (n := n) ⟨3⟩) bot_le (zmod6_span_three_isPrime m n)
    rw [mem_spanSingleton_discrete] at hmem
    exact zmod6_two_not_three_mul hmem
  have h3 := hbin ⟨2⟩ ⟨3⟩ h20 h2rad
  rw [mem_spanSingleton_discrete] at h3
  exact zmod6_three_not_two_mul h3

end Examples

/-! ### Section 3: Characterizations, Product Cancellation, and Stability -/

section CharacterizationsAndStability
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Equivalence between `IsDeltaZeroHyperideal δ A`, colon equality `A = A.colonSet {x}` for
`x ∉ δ ⊥`, and hyperideal-product absorption for a proper hyperideal `A`. -/
theorem theorem_deltaZero_equiv {δ : HyperidealExpansion G m n} {A : NaryHyperideal G m n}
    (hA : A ≠ ⊤) :
    List.TFAE
      [ IsDeltaZeroHyperideal δ A,
        ∀ x : G, x ∉ δ ⊥ → A = A.colonSet {x},
        ∀ B : Fin n → NaryHyperideal G m n,
          nmulSet (fun j ↦ (B j : Set G)) ⊆ A →
            ∀ i : Fin n,
              (nmulSet (Function.update (fun j ↦ (B j : Set G)) i {1}) ∩
                ((δ ⊥ : Set G)ᶜ)).Nonempty →
              B i ≤ A ] := by
  tfae_have 1 → 2 := by
    intro hdz x hx
    refine le_antisymm (A.le_colonSet {x}) fun y hy ↦ ?_
    rw [mem_colonSet_singleton] at hy
    exact hdz.mem_of_nmulBin_mem hy hx
  tfae_have 2 → 3 := by
    intro hcol B hBA i ⟨x, hxnmul, hxnot⟩
    rw [mem_nmulSet_iff] at hxnmul
    rcases hxnmul with ⟨v, hv, rfl⟩
    have hvi : v i = 1 := by
      have hv' := hv i
      rw [Function.update_self, Set.mem_singleton_iff] at hv'
      exact hv'
    intro b hb
    let w : Fin n → G := Function.update v i b
    have hwmem : ∀ j : Fin n, w j ∈ (B j : Set G) := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [w] using hb
      · have hne := hv j
        rw [Function.update_of_ne hj] at hne
        simpa [w, Function.update_of_ne hj] using hne
    have hnmul_w : NaryMul.nmul w ∈ A := hBA ⟨w, hwmem, rfl⟩
    have hwi : w i = b := Function.update_self i b v
    have hw_upd : Function.update w i 1 = v := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hvi]
      · simp [w, Function.update_of_ne hj]
    rw [nmul_eq_nmulBin_update w i, hwi, hw_upd, nmulBin_comm] at hnmul_w
    have hbcol : b ∈ A.colonSet {NaryMul.nmul v} := mem_colonSet_singleton.mpr hnmul_w
    rwa [← hcol (NaryMul.nmul v) hxnot] at hbcol
  tfae_have 3 → 1 := by
    intro hhyp
    refine ⟨hA, fun v hv i hvi ↦ ?_⟩
    let B : Fin n → NaryHyperideal G m n := fun j ↦ spanSingleton (v j)
    have hBA : nmulSet (fun j ↦ (B j : Set G)) ⊆ A := by
      rintro z ⟨w, hw, rfl⟩
      choose r hr using fun j ↦ mem_spanSingleton.mp (hw j)
      have hw_eq : w = fun j ↦ nmulBin (n := n) (r j) (v j) := funext fun j ↦ (hr j).symm
      have hprod : NaryMul.nmul w =
          nmulBin (n := n) (NaryMul.nmul r) (NaryMul.nmul v) := by
        rw [← nmulFinset_univ_eq_nmul, ← nmulFinset_univ_eq_nmul, ← nmulFinset_univ_eq_nmul,
          nmulFinset_nmulBin, hw_eq]
      rw [hprod]
      exact nmulBin_mem_right _ hv
    have hne : (nmulSet (Function.update (fun j ↦ (B j : Set G)) i {1}) ∩
        ((δ ⊥ : Set G)ᶜ)).Nonempty := by
      refine ⟨NaryMul.nmul (Function.update v i 1), ?_, hvi⟩
      refine ⟨Function.update v i 1, fun j ↦ ?_, rfl⟩
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact mem_spanSingleton_self (v j)
    exact hhyp B hBA i hne (mem_spanSingleton_self (v i))
  tfae_finish

/-- Colon characterization of `IsDeltaZeroHyperideal` for a proper hyperideal. -/
theorem isDeltaZeroHyperideal_iff_eq_colonSet {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} (hA : A ≠ ⊤) :
    IsDeltaZeroHyperideal δ A ↔ ∀ x : G, x ∉ δ ⊥ → A = A.colonSet {x} :=
  (theorem_deltaZero_equiv hA).out 1 2

/-- Hyperideal-level characterization of `IsDeltaZeroHyperideal` for a proper hyperideal. -/
theorem isDeltaZeroHyperideal_iff_hyperideal {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} (hA : A ≠ ⊤) :
    IsDeltaZeroHyperideal δ A ↔
      ∀ B : Fin n → NaryHyperideal G m n,
        nmulSet (fun j ↦ (B j : Set G)) ⊆ A →
          ∀ i : Fin n,
            (nmulSet (Function.update (fun j ↦ (B j : Set G)) i {1}) ∩
              ((δ ⊥ : Set G)ᶜ)).Nonempty →
            B i ≤ A :=
  (theorem_deltaZero_equiv hA).out 1 3

/-- The hyperideal generated by the `n`-ary product of `n - 1` hyperideals `R` and `A`. -/
@[expose] def hyperidealProd (R : Fin (n - 1) → NaryHyperideal G m n) (A : NaryHyperideal G m n) :
    NaryHyperideal G m n :=
  span (nmulSet (fun i : Fin n ↦
    if h : i.val < n - 1 then (R ⟨i.val, h⟩ : Set G) else (A : Set G)))

/-- Definitional unfolding of `hyperidealProd`. -/
lemma hyperidealProd_def (R : Fin (n - 1) → NaryHyperideal G m n) (A : NaryHyperideal G m n) :
    hyperidealProd R A = span (nmulSet (fun i : Fin n ↦
      if h : i.val < n - 1 then (R ⟨i.val, h⟩ : Set G) else (A : Set G))) := rfl

/-- `hyperidealProd R A` is always contained in `A`. -/
theorem hyperidealProd_le (R : Fin (n - 1) → NaryHyperideal G m n) (A : NaryHyperideal G m n) :
    hyperidealProd R A ≤ A := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i_last : Fin n := ⟨n - 1, by omega⟩
  rw [hyperidealProd_def, span_le]
  rintro z ⟨v, hv, rfl⟩
  have hmem : v i_last ∈ A := by
    have h := hv i_last
    have hnot : ¬ i_last.val < n - 1 := by dsimp [i_last]; omega
    simp only [hnot, ↓reduceDIte] at h
    exact h
  exact A.nmul_mem ⟨i_last, hmem⟩

private lemma hyperidealProd_set_eq (R : Fin (n - 1) → NaryHyperideal G m n)
    (A : NaryHyperideal G m n) :
    nmulSet (fun i : Fin n ↦
        if h : i.val < n - 1 then (R ⟨i.val, h⟩ : Set G) else (A : Set G)) =
      nmulSet (fun i : Fin n ↦
        ((if h : i.val < n - 1 then R ⟨i.val, h⟩ else A : NaryHyperideal G m n) : Set G)) := by
  congr 1; ext i; split_ifs <;> rfl

private lemma update_hyperidealProd_last (R : Fin (n - 1) → NaryHyperideal G m n)
    (A : NaryHyperideal G m n) :
    let hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
    let i_last : Fin n := ⟨n - 1, by omega⟩
    Function.update
        (fun i : Fin n ↦
          ((if h : i.val < n - 1 then R ⟨i.val, h⟩ else A : NaryHyperideal G m n) : Set G))
        i_last {1} =
      fun i : Fin n ↦ if h : i.val < n - 1 then (R ⟨i.val, h⟩ : Set G) else {1} := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i_last : Fin n := ⟨n - 1, by omega⟩
  ext i
  by_cases hi : i = i_last
  · subst hi
    have hnot : ¬ i_last.val < n - 1 := by dsimp [i_last]; omega
    simp [i_last]
  · have hlt : i.val < n - 1 := by
      have hi_lt := i.isLt
      have hne : i.val ≠ n - 1 := fun h ↦ hi (Fin.ext h)
      omega
    rw [Function.update_of_ne hi]
    simp only [hlt, ↓reduceDIte]

/-- Cancellation for `hyperidealProd` on `n`-ary `δ(0)`-hyperideals. -/
theorem eq_of_hyperidealProd_eq {δ : HyperidealExpansion G m n}
    {R : Fin (n - 1) → NaryHyperideal G m n} {A B : NaryHyperideal G m n}
    (hR : (nmulSet (fun i : Fin n ↦
      if h : i.val < n - 1 then (R ⟨i.val, h⟩ : Set G) else {1}) ∩ ((δ ⊥ : Set G)ᶜ)).Nonempty)
    (hA : IsDeltaZeroHyperideal δ A) (hB : IsDeltaZeroHyperideal δ B)
    (heq : hyperidealProd R A = hyperidealProd R B) : A = B := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i_last : Fin n := ⟨n - 1, by omega⟩
  have hle_of : ∀ {X Y : NaryHyperideal G m n}, IsDeltaZeroHyperideal δ X →
      hyperidealProd R Y ≤ X → Y ≤ X := by
    intro X Y hX hYX
    let T : Fin n → NaryHyperideal G m n := fun i ↦ if h : i.val < n - 1 then R ⟨i.val, h⟩ else Y
    have hsub : nmulSet (fun i ↦ (T i : Set G)) ⊆ X := by
      rw [← hyperidealProd_set_eq]
      exact subset_span.trans (by rwa [← hyperidealProd_def])
    have hne : (nmulSet (Function.update (fun i ↦ (T i : Set G)) i_last {1}) ∩
        ((δ ⊥ : Set G)ᶜ)).Nonempty := by
      rwa [update_hyperidealProd_last]
    have hTi := (isDeltaZeroHyperideal_iff_hyperideal hX.ne_top).mp hX T hsub i_last hne
    have hnot : ¬ i_last.val < n - 1 := by dsimp [i_last]; omega
    simpa [T, hnot] using hTi
  refine le_antisymm ?_ ?_
  · exact hle_of hB (heq.le.trans (hyperidealProd_le R B))
  · exact hle_of hA (heq.symm.le.trans (hyperidealProd_le R A))

/-- Absorption of `hyperidealProd` when `hyperidealProd R A` is an `n`-ary `δ(0)`-hyperideal. -/
theorem hyperidealProd_eq_self {δ : HyperidealExpansion G m n}
    {R : Fin (n - 1) → NaryHyperideal G m n} {A : NaryHyperideal G m n}
    (hR : (nmulSet (fun i : Fin n ↦
      if h : i.val < n - 1 then (R ⟨i.val, h⟩ : Set G) else {1}) ∩ ((δ ⊥ : Set G)ᶜ)).Nonempty)
    (hprod : IsDeltaZeroHyperideal δ (hyperidealProd R A)) :
    hyperidealProd R A = A := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i_last : Fin n := ⟨n - 1, by omega⟩
  let T : Fin n → NaryHyperideal G m n := fun i ↦ if h : i.val < n - 1 then R ⟨i.val, h⟩ else A
  have hsub : nmulSet (fun i ↦ (T i : Set G)) ⊆ (hyperidealProd R A : Set G) := by
    rw [← hyperidealProd_set_eq]
    exact subset_span
  have hne : (nmulSet (Function.update (fun i ↦ (T i : Set G)) i_last {1}) ∩
      ((δ ⊥ : Set G)ᶜ)).Nonempty := by
    rwa [update_hyperidealProd_last]
  have hTi := (isDeltaZeroHyperideal_iff_hyperideal hprod.ne_top).mp hprod T hsub i_last hne
  have hnot : ¬ i_last.val < n - 1 := by dsimp [i_last]; omega
  have hAle : A ≤ hyperidealProd R A := by simpa [T, hnot] using hTi
  exact le_antisymm (hyperidealProd_le R A) hAle

/-- Monotonicity in the expansion: if `γ ⊥ ≤ δ ⊥`, every `γ(0)`-hyperideal is a
`δ(0)`-hyperideal. -/
theorem IsDeltaZeroHyperideal.mono_expansion {γ δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} (hγδ : γ ⊥ ≤ δ ⊥) (hA : IsDeltaZeroHyperideal γ A) :
    IsDeltaZeroHyperideal δ A := by
  rw [isDeltaZeroHyperideal_iff_nmulBin] at hA ⊢
  exact ⟨hA.1, fun x y hxy hx ↦ hA.2 x y hxy fun h ↦ hx (hγδ h)⟩

/-- Colon stability: if `¬ R ⊆ A` and `A` is an `n`-ary `δ(0)`-hyperideal, then `A.colonSet R`
is also an `n`-ary `δ(0)`-hyperideal. -/
theorem isDeltaZeroHyperideal_colonSet {δ : HyperidealExpansion G m n} {A : NaryHyperideal G m n}
    {R : Set G} (hRA : ¬ R ⊆ A) (hA : IsDeltaZeroHyperideal δ A) :
    IsDeltaZeroHyperideal δ (A.colonSet R) := by
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨colonSet_ne_top_iff.mpr hRA, fun x y hxy hx ↦ ?_⟩
  rw [mem_colonSet] at hxy ⊢
  intro r hr
  have hassoc : nmulBin (n := n) x (nmulBin (n := n) y r) ∈ A := by
    rw [← nmulBin_assoc]
    exact hxy r hr
  exact hA.mem_of_nmulBin_mem hassoc hx

/-- Nonempty indexed intersections of `n`-ary `δ(0)`-hyperideals are `n`-ary
`δ(0)`-hyperideals. -/
theorem isDeltaZeroHyperideal_iInf {ι : Type*} [Nonempty ι] {δ : HyperidealExpansion G m n}
    {A : ι → NaryHyperideal G m n} (hA : ∀ j : ι, IsDeltaZeroHyperideal δ (A j)) :
    IsDeltaZeroHyperideal δ (⨅ j : ι, A j) := by
  let j₀ : ι := Classical.arbitrary ι
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨ne_top_iff_one_notMem.mpr fun h1 ↦
    ne_top_iff_one_notMem.mp (hA j₀).ne_top (mem_iInf.mp h1 j₀), fun x y hxy hx ↦ ?_⟩
  rw [mem_iInf] at hxy ⊢
  exact fun j ↦ (hA j).mem_of_nmulBin_mem (hxy j) hx

/-- Nonempty set-infima of `n`-ary `δ(0)`-hyperideals are `n`-ary `δ(0)`-hyperideals. -/
theorem isDeltaZeroHyperideal_sInf {δ : HyperidealExpansion G m n}
    {S : Set (NaryHyperideal G m n)} (hSne : S.Nonempty)
    (hS : ∀ A ∈ S, IsDeltaZeroHyperideal δ A) :
    IsDeltaZeroHyperideal δ (sInf S) := by
  obtain ⟨A₀, hA₀⟩ := hSne
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨ne_top_iff_one_notMem.mpr fun h1 ↦
    ne_top_iff_one_notMem.mp (hS A₀ hA₀).ne_top (mem_sInf.mp h1 A₀ hA₀), fun x y hxy hx ↦ ?_⟩
  rw [mem_sInf] at hxy ⊢
  exact fun A hAS ↦ (hS A hAS).mem_of_nmulBin_mem (hxy A hAS) hx

/-- If `δ ⊥` is maximal, every `n`-ary `J`-hyperideal is an `n`-ary `δ(0)`-hyperideal. -/
theorem isDeltaZeroHyperideal_of_isMaximal_of_isJHyperideal {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} (hmax : (δ ⊥).IsMaximal) (hA : A.IsJHyperideal) :
    IsDeltaZeroHyperideal δ A := by
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨hA.ne_top, fun x y hxy hx ↦ ?_⟩
  have hxJ : x ∉ jacobson G m n := fun h ↦ hx (jacobson_le_of_isMaximal hmax h)
  exact (isJHyperideal_iff_nmulBin.mp hA).2 x y hxy hxJ

/-- Every `n`-ary `δ(0)`-hyperideal is contained in `δ ⊥`. -/
theorem IsDeltaZeroHyperideal.le_delta_bot {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} (hA : IsDeltaZeroHyperideal δ A) : A ≤ δ ⊥ := by
  intro x hx
  by_contra hxnot
  have h1 : (1 : G) ∈ A := hA.mem_of_nmulBin_mem (by simpa using hx) hxnot
  exact hA.ne_top (eq_top_iff_one_mem.mpr h1)

end CharacterizationsAndStability

/-! ### Section 4: Primality, Domains, Nilradical, `δ`-Primarity, and Zorn Maximality -/

section PrimalityDomainsAndZorn
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- `δ ⊥` is `n`-ary prime if and only if `δ ⊥` is an `n`-ary `δ(0)`-hyperideal. -/
theorem isPrime_delta_bot_iff_isDeltaZeroHyperideal {δ : HyperidealExpansion G m n} :
    (δ ⊥).IsPrime ↔ IsDeltaZeroHyperideal δ (δ ⊥) := by
  rw [isPrime_iff_nmulBin, isDeltaZeroHyperideal_iff_nmulBin]
  refine and_congr_right fun _ ↦ forall₂_congr fun x y ↦ ?_
  exact imp_congr_right fun _ ↦ or_iff_not_imp_left

/-- If `A` is `n`-ary prime and fixed by `δ`, then `A` is a `δ(0)`-hyperideal iff `A = δ ⊥`. -/
theorem isDeltaZeroHyperideal_iff_eq_delta_bot_of_isPrime {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} (hP : A.IsPrime) (hfix : δ A = A) :
    IsDeltaZeroHyperideal δ A ↔ A = δ ⊥ := by
  constructor
  · intro hdz
    refine le_antisymm hdz.le_delta_bot ?_
    rw [← hfix]
    exact δ.mono bot_le
  · intro heq
    rw [heq] at hP ⊢
    exact isPrime_delta_bot_iff_isDeltaZeroHyperideal.mp hP

/-- If `A` is a maximal `n`-ary `δ(0)`-hyperideal satisfying `δ A = A`, then `A = δ ⊥` and
`A` is `n`-ary prime. -/
theorem eq_delta_bot_of_maximal_deltaZeroHyperideal {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} (hA : IsDeltaZeroHyperideal δ A) (hfix : δ A = A)
    (hmax : ∀ B : NaryHyperideal G m n, IsDeltaZeroHyperideal δ B → A ≤ B → B = A) :
    A = δ ⊥ ∧ A.IsPrime := by
  have hP : A.IsPrime := by
    rw [isPrime_iff_nmulBin]
    refine ⟨hA.ne_top, fun x y hxy ↦ ?_⟩
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · right
      have hcol : IsDeltaZeroHyperideal δ (A.colonSet {x}) :=
        isDeltaZeroHyperideal_colonSet (Set.not_subset.mpr ⟨x, rfl, hx⟩) hA
      have heq : A.colonSet {x} = A := hmax (A.colonSet {x}) hcol (A.le_colonSet {x})
      rw [← heq, mem_colonSet_singleton]
      exact hxy
  exact ⟨(isDeltaZeroHyperideal_iff_eq_delta_bot_of_isPrime hP hfix).mp hA, hP⟩

/-- In an `n`-ary hyperintegral domain, `⊥` is an `n`-ary `δ(0)`-hyperideal. -/
theorem isDeltaZeroHyperideal_bot_of_isNaryHyperdomain {δ : HyperidealExpansion G m n}
    (hdom : IsNaryHyperdomain G m n) : IsDeltaZeroHyperideal δ (⊥ : NaryHyperideal G m n) := by
  rw [isNaryHyperdomain_iff_nmulBin] at hdom
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨bot_ne_top_iff_nontrivial.mpr hdom.1, fun x y hxy hx ↦ ?_⟩
  rw [mem_bot] at hxy ⊢
  rcases hdom.2 x y hxy with rfl | rfl
  · exact absurd (δ ⊥).zero_mem hx
  · rfl

/-- If `G` is not an `n`-ary hyperintegral domain and `δ ⊥ = ⊥`, then `G` admits no `n`-ary
`δ(0)`-hyperideal. -/
theorem not_isDeltaZeroHyperideal_of_not_isNaryHyperdomain {δ : HyperidealExpansion G m n}
    (hnotdom : ¬ IsNaryHyperdomain G m n) (hδ0 : δ ⊥ = ⊥) (A : NaryHyperideal G m n) :
    ¬ IsDeltaZeroHyperideal δ A := by
  intro hA
  have hA0 : A = ⊥ := le_antisymm (hA.le_delta_bot.trans hδ0.le) bot_le
  have hbot : IsDeltaZeroHyperideal δ (δ ⊥) := by rwa [hδ0, ← hA0]
  have hP : (⊥ : NaryHyperideal G m n).IsPrime := by
    rw [← hδ0]
    exact isPrime_delta_bot_iff_isDeltaZeroHyperideal.mpr hbot
  exact hnotdom ((isNaryHyperdomain_iff_bot_isPrime G m n).mpr hP)

/-- When `δ ⊥ = ⊥`, `G` is an `n`-ary hyperintegral domain if and only if `⊥` is an `n`-ary
`δ(0)`-hyperideal. -/
theorem isNaryHyperdomain_iff_bot_isDeltaZeroHyperideal {δ : HyperidealExpansion G m n}
    (hδ0 : δ ⊥ = ⊥) :
    IsNaryHyperdomain G m n ↔ IsDeltaZeroHyperideal δ (⊥ : NaryHyperideal G m n) := by
  refine ⟨isDeltaZeroHyperideal_bot_of_isNaryHyperdomain, fun hbot ↦ ?_⟩
  by_contra hnotdom
  exact not_isDeltaZeroHyperideal_of_not_isNaryHyperdomain hnotdom hδ0 ⊥ hbot

/-- Every `n`-ary primary hyperideal with `A.radical ≤ δ ⊥` is an `n`-ary
`δ(0)`-hyperideal. -/
theorem isDeltaZeroHyperideal_of_isPrimary {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} (hA : A.IsPrimary) (hrad : A.radical ≤ δ ⊥) :
    IsDeltaZeroHyperideal δ A := by
  rw [isPrimary_iff_nmulBin] at hA
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨hA.1, fun x y hxy hx ↦ ?_⟩
  rw [nmulBin_comm] at hxy
  rcases hA.2 y x hxy with hy | hxrad
  · exact hy
  · exact absurd (hrad hxrad) hx

/-- Every `n`-ary prime hyperideal contained in `δ ⊥` is an `n`-ary `δ(0)`-hyperideal. -/
theorem isDeltaZeroHyperideal_of_isPrime {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} (hA : A.IsPrime) (hAle : A ≤ δ ⊥) :
    IsDeltaZeroHyperideal δ A :=
  isDeltaZeroHyperideal_of_isPrimary hA.isPrimary (by rwa [hA.radical_eq])

private lemma nmulPow_nmulBin (x y : G) (r : ℕ) :
    nmulPow (n := n) (nmulBin (n := n) x y) r =
      nmulBin (n := n) (nmulPow (n := n) x r) (nmulPow (n := n) y r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [nmulPow_succ, ih, nmulBin_assoc]
    congr 1
    rw [← nmulBin_assoc (nmulPow (n := n) y r) x y,
      nmulBin_comm (nmulPow (n := n) y r) x, nmulBin_assoc]

/-- If `⊥` is an `n`-ary `δ(0)`-hyperideal and `(δ ⊥).radical = δ ⊥`, then `(⊥).radical` is also
an `n`-ary `δ(0)`-hyperideal. -/
theorem isDeltaZeroHyperideal_radical_bot {δ : HyperidealExpansion G m n}
    (hbot : IsDeltaZeroHyperideal δ (⊥ : NaryHyperideal G m n))
    (hrad : (δ ⊥).radical = δ ⊥) :
    IsDeltaZeroHyperideal δ (⊥ : NaryHyperideal G m n).radical := by
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨mt radical_eq_top.mp hbot.ne_top, fun x y hxy hx ↦ ?_⟩
  rw [mem_radical_iff_exists_nmulPow] at hxy ⊢
  rcases hxy with ⟨r, hr⟩
  rw [nmulPow_nmulBin] at hr
  have hxpow : nmulPow (n := n) x r ∉ δ ⊥ := fun hmem ↦ by
    have hxrad : x ∈ (δ ⊥).radical := mem_radical_iff_exists_nmulPow.mpr ⟨r, hmem⟩
    rw [hrad] at hxrad
    exact hx hxrad
  exact ⟨r, hbot.mem_of_nmulBin_mem hr hxpow⟩

/-- Every `n`-ary `δ(0)`-hyperideal is `n`-ary `δ`-primary. -/
theorem IsDeltaZeroHyperideal.isDeltaPrimary {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} (hA : IsDeltaZeroHyperideal δ A) : A.IsDeltaPrimary δ := by
  rw [isDeltaPrimary_iff_nmulBin]
  refine ⟨hA.ne_top, fun x y hxy ↦ ?_⟩
  by_cases hy : y ∈ δ ⊥
  · exact Or.inr (δ.mono bot_le hy)
  · exact Or.inl (hA.mem_of_nmulBin_mem (by rwa [nmulBin_comm]) hy)

/-- When `δ (δ ⊥) ≤ δ ⊥`, a hyperideal is an `n`-ary `δ(0)`-hyperideal if and only if it is
`n`-ary `δ`-primary and contained in `δ ⊥`. -/
theorem isDeltaZeroHyperideal_iff_isDeltaPrimary_and_le {δ : HyperidealExpansion G m n}
    (hδ2 : δ (δ ⊥) ≤ δ ⊥) {A : NaryHyperideal G m n} :
    IsDeltaZeroHyperideal δ A ↔ A.IsDeltaPrimary δ ∧ A ≤ δ ⊥ := by
  refine ⟨fun hA ↦ ⟨hA.isDeltaPrimary, hA.le_delta_bot⟩, ?_⟩
  rintro ⟨hdp, hAle⟩
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨hdp.ne_top, fun x y hxy hx ↦ ?_⟩
  rw [nmulBin_comm] at hxy
  rcases (isDeltaPrimary_iff_nmulBin.mp hdp).2 y x hxy with hy | hxA
  · exact hy
  · exact absurd (hδ2 (δ.mono hAle hxA)) hx

/-- Zorn's lemma for `δ(0)`-hyperideals: if `G` admits an `n`-ary `δ(0)`-hyperideal, then there
exists a maximal `n`-ary `δ(0)`-hyperideal. -/
theorem exists_maximal_deltaZeroHyperideal {δ : HyperidealExpansion G m n}
    (hex : ∃ A : NaryHyperideal G m n, IsDeltaZeroHyperideal δ A) :
    ∃ M : NaryHyperideal G m n,
      IsDeltaZeroHyperideal δ M ∧
        ∀ B : NaryHyperideal G m n, IsDeltaZeroHyperideal δ B → M ≤ B → B = M := by
  obtain ⟨A₀, hA₀⟩ := hex
  let S : Set (NaryHyperideal G m n) := {B | IsDeltaZeroHyperideal δ B}
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ S, ∀ B ∈ C, B ≤ ub := by
    intro C hCS hC y hy
    have hne : C.Nonempty := ⟨y, hy⟩
    refine ⟨sSup C, ?_, fun B hBC ↦ le_sSup hBC⟩
    change IsDeltaZeroHyperideal δ (sSup C)
    rw [isDeltaZeroHyperideal_iff_nmulBin]
    refine ⟨ne_top_iff_one_notMem.mpr fun h1 ↦ ?_, fun x z hxz hx ↦ ?_⟩
    · rw [mem_sSup_of_directedOn hne hC.directedOn] at h1
      rcases h1 with ⟨B, hBC, h1B⟩
      exact (hCS hBC).ne_top (eq_top_iff_one_mem.mpr h1B)
    · rw [mem_sSup_of_directedOn hne hC.directedOn] at hxz ⊢
      rcases hxz with ⟨B, hBC, hxzB⟩
      exact ⟨B, hBC, (hCS hBC).mem_of_nmulBin_mem hxzB hx⟩
  obtain ⟨M, _, hM, hmax⟩ := zorn_le_nonempty₀ S hchain A₀ hA₀
  exact ⟨M, hM, fun B hB hMB ↦ le_antisymm (hmax hB hMB) hMB⟩

/-- If `G` admits an `n`-ary `δ(0)`-hyperideal and every maximal `n`-ary `δ(0)`-hyperideal `M`
satisfies `δ M = M`, then `δ ⊥` is `n`-ary prime. -/
theorem isPrime_delta_bot_of_maximal_fix {δ : HyperidealExpansion G m n}
    (hex : ∃ A : NaryHyperideal G m n, IsDeltaZeroHyperideal δ A)
    (hfix : ∀ M : NaryHyperideal G m n,
      IsDeltaZeroHyperideal δ M →
      (∀ B : NaryHyperideal G m n, IsDeltaZeroHyperideal δ B → M ≤ B → B = M) →
      δ M = M) :
    (δ ⊥).IsPrime := by
  obtain ⟨M, hM, hmax⟩ := exists_maximal_deltaZeroHyperideal hex
  obtain ⟨rfl, hP⟩ := eq_delta_bot_of_maximal_deltaZeroHyperideal hM (hfix M hM hmax) hmax
  exact hP

end PrimalityDomainsAndZorn

end Papers.arxiv_2405_01294

end
