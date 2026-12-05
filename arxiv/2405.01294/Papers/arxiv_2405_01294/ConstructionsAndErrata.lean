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

public import PaperLib.Algebra.NaryHyperstructure.Quotient
public import PaperLib.Algebra.NaryHyperstructure.Localization
public import Papers.arxiv_2405_01294.DeltaZeroHyperideals

import PaperLib.Algebra.NaryHyperstructure.Examples
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Constructions, Errata Counterexamples, and Repairs for `n`-ary `δ(0)`-Hyperideals

This module formalizes the localization, local-hyperring, homomorphism, quotient, and Cartesian
product theory for `n`-ary `δ(0)`-hyperideals in commutative Krasner `(m, n)`-hyperrings under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with three errata
counterexamples and sharp repairs:

1. **`δ(0)`-multiplicative subsets and localization**: `IsDeltaZeroMultiplicative` (with its
   binary `nmulBin` equivalence `isDeltaZeroMultiplicative_iff_nmulBin`), an explicit
   counterexample (`localization_expansion_counterexample`,
   `not_exists_localization_expansion_formula`) showing no well-defined localized expansion `δ_S`
   satisfies `δ_S (S⁻¹ A) = S⁻¹ (δ A)` in general, preservation of `δ(0)`-hyperideals under
   localization (`isDeltaZeroHyperideal_loc`, `isDeltaZeroHyperideal_loc_of_le`), complement
   equivalence (`isDeltaZeroHyperideal_iff_compl_isDeltaZeroMultiplicative`), and Zorn's theorem
   avoiding a `δ(0)`-multiplicative subset (`exists_isDeltaZeroHyperideal_le_disjoint`).
2. **Local hyperrings**: unconditional `(i) → (ii)` and `(ii) → (iii)`, the repaired three-way
   equivalence `local_hyperring_equiv_of_delta_bot_ne_top` under `δ ⊥ ≠ ⊤`, and a counterexample
   on `DiscreteHyper ℚ` with `δ = HyperidealExpansion.top` showing `(iii) → (i)` fails without
   `δ ⊥ ≠ ⊤` (`local_hyperring_counterexample_rat`).
3. **Homomorphism push-pull**: pullback along compatible monomorphisms
   (`isDeltaZeroHyperideal_comap`) and pushforward along compatible epimorphisms whose kernel lies
   in the hyperideal (`isDeltaZeroHyperideal_map`).
4. **Quotients**: forward preservation (`isDeltaZeroHyperideal_quotient_map`), a single
   counterexample on `DiscreteHyper (ℤ × ZMod 2)` refuting both parts of the unguarded quotient
   lifting claim (`quotient_lift_counterexample`), and the sharp repair under `δ A ≤ δ ⊥`
   (`isDeltaZeroHyperideal_of_quotient_map`, `isDeltaZeroHyperideal_of_quotient_map_of_idem`).
5. **Cartesian products**: `prodHyperideal`, `prodTopHyperideal`, and recovery of a `δ₁(0)`-
   hyperideal factor from a `δ(0)`-hyperideal of `G₁ × G₂` when `δ ⊥` decomposes as a product
   (`isDeltaZeroHyperideal_fst_of_prodTop`).
-/

public section

namespace Papers.arxiv_2405_01294

open NaryHyper
open NaryHyperideal HyperidealExpansion CommKrasnerMnHyperring

/-! ### Section 1: `n`-ary `δ(0)`-Multiplicative Subsets and Localization -/

section MultiplicativeAndLocalization
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

private lemma nmul_update_pairPad_one (x y : G) :
    NaryMul.nmul (Function.update (NaryHyper.pairPad (n := n) 1 x y)
      ⟨1, Nat.lt_of_lt_of_le (by decide) (NaryMonoidWithZero.two_le_n (G := G) (n := n))⟩ 1) =
      x := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₁ : Fin n := ⟨1, by omega⟩
  have hpad : Function.update (NaryHyper.pairPad (n := n) 1 x y) i₁ 1 =
      NaryHyper.singlePad (n := n) 1 x := by
    ext k
    have hk := k.isLt
    simp only [Function.update_apply, NaryHyper.pairPad_apply, NaryHyper.singlePad_apply,
      Fin.ext_iff, i₁]
    split_ifs <;> simp_all
  rw [hpad, NaryMonoidWithZero.nmul_one_pad]

/-- A nonempty subset `S ⊆ G` is an `n`-ary `δ(0)`-multiplicative subset if `(δ ⊥)ᶜ ⊆ S` and
whenever `v i ∈ S` and the cofactor `nmul (Function.update v i 1) ∉ δ ⊥`, we have `nmul v ∈ S`. -/
@[expose] def IsDeltaZeroMultiplicative (δ : HyperidealExpansion G m n) (S : Set G) : Prop :=
  S.Nonempty ∧ ((δ ⊥ : Set G)ᶜ ⊆ S) ∧
    ∀ (v : Fin n → G) (i : Fin n),
      NaryMul.nmul (Function.update v i 1) ∉ δ ⊥ → v i ∈ S → NaryMul.nmul v ∈ S

/-- Definitional unfolding of `IsDeltaZeroMultiplicative`. -/
lemma isDeltaZeroMultiplicative_def (δ : HyperidealExpansion G m n) (S : Set G) :
    IsDeltaZeroMultiplicative δ S =
      (S.Nonempty ∧ ((δ ⊥ : Set G)ᶜ ⊆ S) ∧
        ∀ (v : Fin n → G) (i : Fin n),
          NaryMul.nmul (Function.update v i 1) ∉ δ ⊥ → v i ∈ S → NaryMul.nmul v ∈ S) :=
  rfl

/-- An `n`-ary `δ(0)`-multiplicative subset is nonempty. -/
theorem IsDeltaZeroMultiplicative.nonempty {δ : HyperidealExpansion G m n} {S : Set G}
    (hS : IsDeltaZeroMultiplicative δ S) : S.Nonempty :=
  hS.1

/-- An `n`-ary `δ(0)`-multiplicative subset contains the complement `(δ ⊥)ᶜ`. -/
theorem IsDeltaZeroMultiplicative.compl_delta_bot_subset {δ : HyperidealExpansion G m n}
    {S : Set G} (hS : IsDeltaZeroMultiplicative δ S) : (δ ⊥ : Set G)ᶜ ⊆ S :=
  hS.2.1

/-- `n`-ary closure property of an `n`-ary `δ(0)`-multiplicative subset. -/
theorem IsDeltaZeroMultiplicative.nmul_mem {δ : HyperidealExpansion G m n} {S : Set G}
    (hS : IsDeltaZeroMultiplicative δ S) {v : Fin n → G} {i : Fin n}
    (hcof : NaryMul.nmul (Function.update v i 1) ∉ δ ⊥) (hvi : v i ∈ S) :
    NaryMul.nmul v ∈ S :=
  hS.2.2 v i hcof hvi

/-- Binary characterization of `n`-ary `δ(0)`-multiplicative subsets via `nmulBin`. -/
theorem isDeltaZeroMultiplicative_iff_nmulBin {δ : HyperidealExpansion G m n} {S : Set G} :
    IsDeltaZeroMultiplicative δ S ↔
      S.Nonempty ∧ ((δ ⊥ : Set G)ᶜ ⊆ S) ∧
        ∀ y x : G, y ∉ δ ⊥ → x ∈ S → nmulBin (n := n) y x ∈ S := by
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let i₁ : Fin n := ⟨1, by omega⟩
  rw [isDeltaZeroMultiplicative_def]
  constructor
  · rintro ⟨hSne, hsub, hmul⟩
    refine ⟨hSne, hsub, fun y x hy hx ↦ ?_⟩
    rw [nmulBin_def]
    refine hmul (NaryHyper.pairPad (n := n) 1 y x) i₁ ?_ ?_
    · rwa [nmul_update_pairPad_one]
    · simpa [i₁] using hx
  · rintro ⟨hSne, hsub, hbin⟩
    refine ⟨hSne, hsub, fun v i hvi_not hvi ↦ ?_⟩
    rw [nmul_eq_nmulBin_update v i, nmulBin_comm]
    exact hbin _ (v i) hvi_not hvi

/-- Derived binary closure property of an `n`-ary `δ(0)`-multiplicative subset. -/
theorem IsDeltaZeroMultiplicative.nmulBin_mem {δ : HyperidealExpansion G m n} {S : Set G}
    (hS : IsDeltaZeroMultiplicative δ S) {y x : G} (hy : y ∉ δ ⊥) (hx : x ∈ S) :
    nmulBin (n := n) y x ∈ S :=
  (isDeltaZeroMultiplicative_iff_nmulBin.mp hS).2.2 y x hy hx

/-- General localization theorem for `n`-ary `δ(0)`-hyperideals: if `A` is a `δ(0)`-hyperideal
disjoint from `S` and `(δ ⊥).loc hS ≤ γ ⊥`, then `A.loc hS` is an `n`-ary `γ(0)`-hyperideal of
`NaryLocalization G m n S hS`. -/
theorem isDeltaZeroHyperideal_loc_of_le {δ : HyperidealExpansion G m n} {A : NaryHyperideal G m n}
    {S : Set G} {hS : IsNaryMultiplicative G n S}
    {γ : HyperidealExpansion (NaryLocalization G m n S hS) m n}
    (hbot : (δ ⊥).loc hS ≤ γ ⊥) (hA : IsDeltaZeroHyperideal δ A)
    (hdisj : Disjoint (A : Set G) S) :
    IsDeltaZeroHyperideal γ (A.loc hS) := by
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨(NaryHyperideal.loc_ne_top_iff hS).mpr hdisj, fun q₁ q₂ hq hq₁ ↦ ?_⟩
  induction q₁ using NaryLocalization.ind with | _ x s₁ =>
  induction q₂ using NaryLocalization.ind with | _ y s₂ =>
  rw [NaryLocalization.nmulBin_mk, NaryHyperideal.mem_loc_mk_iff] at hq
  rcases hq with ⟨t, ht, htxy⟩
  have hx_not : x ∉ δ ⊥ := fun hx ↦
    hq₁ (hbot ⟨x, hx, s₁, rfl⟩)
  have hxy' : nmulBin (n := n) x (nmulBin (n := n) t y) ∈ A := by
    rw [← nmulBin_assoc, nmulBin_comm x t, nmulBin_assoc]
    exact htxy
  have hty : nmulBin (n := n) t y ∈ A := hA.mem_of_nmulBin_mem hxy' hx_not
  exact (NaryHyperideal.mem_loc_mk_iff hS).mpr ⟨t, ht, hty⟩

/-- Localization preserves `n`-ary `δ(0)`-hyperideals with respect to the canonical localized
expansion `δ.loc S hS`. -/
theorem isDeltaZeroHyperideal_loc {δ : HyperidealExpansion G m n} {A : NaryHyperideal G m n}
    {S : Set G} (hS : IsNaryMultiplicative G n S) (hA : IsDeltaZeroHyperideal δ A)
    (hdisj : Disjoint (A : Set G) S) :
    IsDeltaZeroHyperideal (δ.loc S hS) (A.loc hS) :=
  isDeltaZeroHyperideal_loc_of_le (HyperidealExpansion.loc_bot_le δ S hS) hA hdisj

/-- A hyperideal `A` is an `n`-ary `δ(0)`-hyperideal if and only if its complement `(A : Set G)ᶜ`
is an `n`-ary `δ(0)`-multiplicative subset. -/
theorem isDeltaZeroHyperideal_iff_compl_isDeltaZeroMultiplicative
    {δ : HyperidealExpansion G m n} {A : NaryHyperideal G m n} :
    IsDeltaZeroHyperideal δ A ↔ IsDeltaZeroMultiplicative δ ((A : Set G)ᶜ) := by
  rw [isDeltaZeroHyperideal_def, isDeltaZeroMultiplicative_def]
  constructor
  · rintro ⟨hA, hdz⟩
    have h1 : (1 : G) ∈ (A : Set G)ᶜ := ne_top_iff_one_notMem.mp hA
    have hsub : (δ ⊥ : Set G)ᶜ ⊆ (A : Set G)ᶜ :=
      Set.compl_subset_compl.mpr (IsDeltaZeroHyperideal.le_delta_bot ⟨hA, hdz⟩)
    refine ⟨⟨1, h1⟩, hsub, fun v i hnot hvi hmem ↦ ?_⟩
    exact hvi (hdz v hmem i hnot)
  · rintro ⟨⟨x, hx⟩, _, hmul⟩
    have hA : A ≠ ⊤ := fun htop ↦ hx (htop ▸ mem_top x)
    refine ⟨hA, fun v hv i hnot ↦ ?_⟩
    by_contra hvi
    exact hmul v i hnot hvi hv

/-- Every hyperideal `A` disjoint from an `n`-ary `δ(0)`-multiplicative subset `S` extends to an
`n`-ary `δ(0)`-hyperideal `B` disjoint from `S`. -/
theorem exists_isDeltaZeroHyperideal_le_disjoint {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} {S : Set G} (hS : IsDeltaZeroMultiplicative δ S)
    (hAS : Disjoint (A : Set G) S) :
    ∃ B : NaryHyperideal G m n, IsDeltaZeroHyperideal δ B ∧ A ≤ B ∧ Disjoint (B : Set G) S := by
  let Φ : Set (NaryHyperideal G m n) := {I | A ≤ I ∧ Disjoint (I : Set G) S}
  have hchain : ∀ C ⊆ Φ, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ Φ, ∀ I ∈ C, I ≤ ub := by
    intro C hCΦ hC y hy
    have hne : C.Nonempty := ⟨y, hy⟩
    refine ⟨sSup C, ⟨(hCΦ hy).1.trans (le_sSup hy), ?_⟩, fun I hIC ↦ le_sSup hIC⟩
    rw [Set.disjoint_left]
    intro x hx hxS
    rw [SetLike.mem_coe, mem_sSup_of_directedOn hne hC.directedOn] at hx
    rcases hx with ⟨I, hIC, hxI⟩
    exact Set.disjoint_left.mp (hCΦ hIC).2 hxI hxS
  obtain ⟨B, hAB, ⟨_, hBS⟩, hmax⟩ := zorn_le_nonempty₀ Φ hchain A ⟨le_rfl, hAS⟩
  refine ⟨B, ?_, hAB, hBS⟩
  have hBtop : B ≠ ⊤ := fun htop ↦ by
    obtain ⟨s, hs⟩ := hS.nonempty
    exact Set.disjoint_left.mp hBS (htop ▸ mem_top s) hs
  refine ⟨hBtop, fun v hv i hnot ↦ ?_⟩
  by_contra hvi
  let c : G := NaryMul.nmul (Function.update v i 1)
  let E : NaryHyperideal G m n := B.colonSet {c}
  have hBE : B ≤ E := B.le_colonSet {c}
  have hviE : v i ∈ E := mem_colonSet_singleton.mpr (by
    rw [nmulBin_comm, ← nmul_eq_nmulBin_update v i]
    exact hv)
  have hE_not : E ∉ Φ := fun hEΦ ↦ hvi (hmax hEΦ hBE hviE)
  have hnot_disj : ¬ Disjoint (E : Set G) S := fun hdisj ↦
    hE_not ⟨hAB.trans hBE, hdisj⟩
  rw [Set.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨t, htE, htS⟩
  have hctB : nmulBin (n := n) c t ∈ B := mem_colonSet_singleton.mp htE
  have hctS : nmulBin (n := n) c t ∈ S := hS.nmulBin_mem hnot htS
  exact Set.disjoint_left.mp hBS hctB hctS

end MultiplicativeAndLocalization

section LocalizationCounterexample

private lemma two_pow_mod_three_ne_zero : ∀ k : ℕ, ((2 : ℤ) ^ k) % 3 ≠ 0
  | 0 => by omega
  | k + 1 => by have ih := two_pow_mod_three_ne_zero k; rw [pow_succ]; omega

/-- Counterexample showing that localization saturation invariance `δ_S (S⁻¹ A) = S⁻¹ (δ A)` fails
in general: on `DiscreteHyper ℤ` with `S = {2^k | k : ℕ}`, `A₁ = 6ℤ`, `A₂ = 3ℤ`, and
`δ I = I` for `I ≤ 6ℤ` (`⊤` otherwise), `A₁.loc hS = A₂.loc hS` yet
`(δ A₁).loc hS ≠ (δ A₂).loc hS`. -/
theorem localization_expansion_counterexample (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (δ : HyperidealExpansion G m n)
      (S : Set G) (hS : IsNaryMultiplicative G n S) (A₁ A₂ : NaryHyperideal G m n),
      A₁.loc hS = A₂.loc hS ∧ (δ A₁).loc hS ≠ (δ A₂).loc hS := by
  let S : Set (DiscreteHyper ℤ) := {x | ∃ k : ℕ, x.val = (2 : ℤ) ^ k}
  have hS : IsNaryMultiplicative (DiscreteHyper ℤ) n S := by
    rw [isNaryMultiplicative_iff_nmulBin]
    refine ⟨⟨0, rfl⟩, fun x ⟨a, ha⟩ y ⟨b, hb⟩ ↦ ⟨a + b, ?_⟩⟩
    rw [DiscreteHyper.nmulBin_eq, DiscreteHyper.val_mul, ha, hb, pow_add]
  let A₁ : NaryHyperideal (DiscreteHyper ℤ) m n :=
    (DiscreteHyper.idealOrderIso ℤ m n).symm (Ideal.span {(6 : ℤ)})
  let A₂ : NaryHyperideal (DiscreteHyper ℤ) m n :=
    (DiscreteHyper.idealOrderIso ℤ m n).symm (Ideal.span {(3 : ℤ)})
  classical
  let δ : HyperidealExpansion (DiscreteHyper ℤ) m n :=
    { toFun := fun I ↦ if I ≤ A₁ then I else ⊤
      le_apply' := fun I ↦ by
        by_cases h : I ≤ A₁ <;> simp only [h, ↓reduceIte, le_rfl, NaryHyperideal.le_top]
      mono' := fun {I J} hIJ ↦ by
        by_cases hI : I ≤ A₁ <;> by_cases hJ : J ≤ A₁ <;>
          simp only [hI, hJ, ↓reduceIte, le_rfl, NaryHyperideal.le_top]
        · exact hIJ
        · exact absurd (hIJ.trans hJ) hI }
  have hA₁₂ : A₁ ≤ A₂ := by
    intro ⟨z⟩ hz
    rw [DiscreteHyper.mem_idealOrderIso_symm, Ideal.mem_span_singleton] at hz ⊢
    rcases hz with ⟨k, rfl⟩
    exact ⟨2 * k, by ring⟩
  have hloc_eq : A₁.loc hS = A₂.loc hS := by
    refine le_antisymm (NaryHyperideal.loc_mono hS hA₁₂) ?_
    rintro q ⟨⟨a⟩, ha, s, rfl⟩
    rw [NaryHyperideal.mem_loc_mk_iff]
    refine ⟨⟨2⟩, ⟨1, by norm_num⟩, ?_⟩
    rw [DiscreteHyper.nmulBin_eq, DiscreteHyper.mem_idealOrderIso_symm, DiscreteHyper.val_mul,
      Ideal.mem_span_singleton]
    rw [DiscreteHyper.mem_idealOrderIso_symm, Ideal.mem_span_singleton] at ha
    rcases ha with ⟨k, hk⟩
    exact ⟨k, by dsimp at hk ⊢; linarith⟩
  have hA₂_not_top : A₂.loc hS ≠ ⊤ := by
    rw [NaryHyperideal.loc_ne_top_iff, Set.disjoint_left]
    rintro ⟨z⟩ hzA ⟨k, hk⟩
    rw [SetLike.mem_coe, DiscreteHyper.mem_idealOrderIso_symm, Ideal.mem_span_singleton] at hzA
    rcases hzA with ⟨r, hr⟩
    have hmod : ((2 : ℤ) ^ k) % 3 = 0 := by
      have : (2 : ℤ) ^ k = 3 * r := hk.symm.trans hr
      omega
    exact two_pow_mod_three_ne_zero k hmod
  have hnot_le : ¬ A₂ ≤ A₁ := fun hle ↦ by
    have h3 : (⟨3⟩ : DiscreteHyper ℤ) ∈ A₁ := hle (by
      rw [DiscreteHyper.mem_idealOrderIso_symm]
      exact Ideal.subset_span (Set.mem_singleton (3 : ℤ)))
    rw [DiscreteHyper.mem_idealOrderIso_symm, Ideal.mem_span_singleton] at h3
    rcases h3 with ⟨k, hk⟩
    dsimp at hk
    omega
  have hδA₁ : δ A₁ = A₁ := by
    change (if A₁ ≤ A₁ then A₁ else ⊤) = A₁
    simp only [le_refl, ↓reduceIte]
  have hδA₂ : δ A₂ = ⊤ := by
    change (if A₂ ≤ A₁ then A₂ else ⊤) = ⊤
    simp only [hnot_le, ↓reduceIte]
  have htop_loc : (⊤ : NaryHyperideal (DiscreteHyper ℤ) m n).loc hS = ⊤ := by
    rw [eq_top_iff_one_mem, ← NaryLocalization.mk_one (hS := hS)]
    exact ⟨1, mem_top 1, ⟨1, hS.one_mem⟩, rfl⟩
  refine ⟨DiscreteHyper ℤ, inferInstance, δ, S, hS, A₁, A₂, hloc_eq, fun hbad ↦ ?_⟩
  rw [hδA₁, hδA₂, htop_loc, hloc_eq] at hbad
  exact hA₂_not_top hbad

/-- Consequence of `localization_expansion_counterexample`: no `HyperidealExpansion` on
`NaryLocalization G m n S hS` satisfies `δS (A.loc hS) = (δ A).loc hS` for all `A`. -/
theorem not_exists_localization_expansion_formula (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (δ : HyperidealExpansion G m n)
      (S : Set G) (hS : IsNaryMultiplicative G n S),
      ¬ ∃ δS : HyperidealExpansion (NaryLocalization G m n S hS) m n,
        ∀ A : NaryHyperideal G m n, δS (A.loc hS) = (δ A).loc hS := by
  obtain ⟨G, inst, δ, S, hS, A₁, A₂, heq, hne⟩ := localization_expansion_counterexample m n
  refine ⟨G, inst, δ, S, hS, fun ⟨δS, hformula⟩ ↦ hne ?_⟩
  rw [← hformula A₁, ← hformula A₂, heq]

end LocalizationCounterexample

/-! ### Section 2: Local Hyperring Characterization, Counterexample, and Repair -/

section LocalHyperrings
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- Unconditional implication `(i) → (ii)`: in a local hyperring whose unique maximal hyperideal
is `δ ⊥`, every proper principal hyperideal is an `n`-ary `δ(0)`-hyperideal. -/
theorem isDeltaZeroHyperideal_spanSingleton_of_isLocal {δ : HyperidealExpansion G m n}
    (hloc : NaryHyperideal.IsLocal G m n) (hmax : (δ ⊥).IsMaximal) (x : G)
    (hx : spanSingleton (m := m) (n := n) x ≠ ⊤) :
    IsDeltaZeroHyperideal δ (spanSingleton x) := by
  refine ⟨hx, fun v hv i hcof ↦ ?_⟩
  obtain ⟨y, hy⟩ := (hloc.notMem_maximal_iff_isInvertible hmax).mp hcof
  have hmul : v i = nmulBin (n := n) (nmulBin (n := n) (v i)
      (NaryMul.nmul (Function.update v i 1))) y := by
    rw [nmulBin_assoc, hy, nmulBin_one]
  rw [← nmul_eq_nmulBin_update v i] at hmul
  rw [hmul]
  exact nmulBin_mem_left hv y

/-- Unconditional implication `(ii) → (iii)`: if every proper principal hyperideal is an `n`-ary
`δ(0)`-hyperideal, then every proper hyperideal is an `n`-ary `δ(0)`-hyperideal. -/
theorem isDeltaZeroHyperideal_of_forall_spanSingleton {δ : HyperidealExpansion G m n}
    (hsp : ∀ x : G, spanSingleton (m := m) (n := n) x ≠ ⊤ →
      IsDeltaZeroHyperideal δ (spanSingleton x))
    (A : NaryHyperideal G m n) (hA : A ≠ ⊤) :
    IsDeltaZeroHyperideal δ A := by
  refine ⟨hA, fun v hv i hcof ↦ ?_⟩
  have hle : spanSingleton (m := m) (n := n) (NaryMul.nmul v) ≤ A :=
    spanSingleton_le_iff.mpr hv
  have hne : spanSingleton (m := m) (n := n) (NaryMul.nmul v) ≠ ⊤ := fun htop ↦
    hA (top_unique (htop ▸ hle))
  exact hle ((hsp (NaryMul.nmul v) hne).2 v (mem_spanSingleton_self _) i hcof)

/-- Repaired implication `(iii) → (i)` under `δ ⊥ ≠ ⊤`: if `δ ⊥ ≠ ⊤` and every proper hyperideal
is an `n`-ary `δ(0)`-hyperideal, then `G` is local with unique maximal hyperideal `δ ⊥`. -/
theorem isLocal_and_isMaximal_delta_bot_of_forall_proper {δ : HyperidealExpansion G m n}
    (hδ : δ ⊥ ≠ ⊤) (hproper : ∀ A : NaryHyperideal G m n, A ≠ ⊤ → IsDeltaZeroHyperideal δ A) :
    NaryHyperideal.IsLocal G m n ∧ (δ ⊥).IsMaximal := by
  have hle_bot : ∀ A : NaryHyperideal G m n, A ≠ ⊤ → A ≤ δ ⊥ := fun A hA ↦
    (hproper A hA).le_delta_bot
  have hmax : (δ ⊥).IsMaximal := by
    refine ⟨hδ, fun B hB ↦ ?_⟩
    by_cases hBtop : B = ⊤
    · exact Or.inr hBtop
    · exact Or.inl (le_antisymm (hle_bot B hBtop) hB)
  have hloc : NaryHyperideal.IsLocal G m n :=
    ⟨δ ⊥, hmax, fun M hM ↦ (hM.eq_of_le (hle_bot M hM.ne_top) hδ).symm⟩
  exact ⟨hloc, hmax⟩

/-- Corrected three-way equivalence characterizing local Krasner `(m, n)`-hyperrings with maximal
hyperideal `δ ⊥` under the necessary hypothesis `δ ⊥ ≠ ⊤`. -/
theorem local_hyperring_equiv_of_delta_bot_ne_top {δ : HyperidealExpansion G m n}
    (hδ : δ ⊥ ≠ ⊤) :
    List.TFAE
      [ NaryHyperideal.IsLocal G m n ∧ (δ ⊥).IsMaximal,
        ∀ x : G, spanSingleton (m := m) (n := n) x ≠ ⊤ →
          IsDeltaZeroHyperideal δ (spanSingleton x),
        ∀ A : NaryHyperideal G m n, A ≠ ⊤ → IsDeltaZeroHyperideal δ A ] := by
  tfae_have 1 → 2 := fun ⟨hloc, hmax⟩ x hx ↦
    isDeltaZeroHyperideal_spanSingleton_of_isLocal hloc hmax x hx
  tfae_have 2 → 3 := fun hsp A hA ↦
    isDeltaZeroHyperideal_of_forall_spanSingleton hsp A hA
  tfae_have 3 → 1 := fun hproper ↦
    isLocal_and_isMaximal_delta_bot_of_forall_proper hδ hproper
  tfae_finish

private lemma discreteHyper_rat_proper_eq_bot (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo]
    {A : NaryHyperideal (DiscreteHyper ℚ) m n} (hA : A ≠ ⊤) : A = ⊥ := by
  by_contra hbot
  have hex : ∃ x : DiscreteHyper ℚ, x ∈ A ∧ x ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hbot (le_antisymm (fun x hx ↦ mem_bot.mpr (hno x hx)) bot_le)
  rcases hex with ⟨⟨q⟩, hq, hq0⟩
  have hq0' : q ≠ 0 := fun h ↦ hq0 (DiscreteHyper.ext h)
  have h1 : (1 : DiscreteHyper ℚ) ∈ A := by
    have hmul : (1 : DiscreteHyper ℚ) = nmulBin (n := n) ⟨q⁻¹⟩ ⟨q⟩ := by
      rw [DiscreteHyper.nmulBin_eq, ← DiscreteHyper.mk_mul, inv_mul_cancel₀ hq0',
        DiscreteHyper.mk_one]
    rw [hmul]
    exact nmulBin_mem_right ⟨q⁻¹⟩ hq
  exact hA (eq_top_iff_one_mem.mpr h1)

/-- `DiscreteHyper ℚ` is a local Krasner `(m, n)`-hyperring with unique maximal hyperideal `⊥`. -/
theorem discreteHyper_rat_isLocal (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    NaryHyperideal.IsLocal (DiscreteHyper ℚ) m n := by
  have hbot_ne : (⊥ : NaryHyperideal (DiscreteHyper ℚ) m n) ≠ ⊤ :=
    bot_ne_top_iff_nontrivial.mpr inferInstance
  have hbot_max : (⊥ : NaryHyperideal (DiscreteHyper ℚ) m n).IsMaximal := by
    refine ⟨hbot_ne, fun B _ ↦ ?_⟩
    by_cases hB : B = ⊤
    · exact Or.inr hB
    · exact Or.inl (discreteHyper_rat_proper_eq_bot m n hB)
  exact ⟨⊥, hbot_max, fun M hM ↦ discreteHyper_rat_proper_eq_bot m n hM.ne_top⟩

/-- Counterexample showing `(iii) → (i)` fails without the hypothesis `δ ⊥ ≠ ⊤`: on the local
hyperring `DiscreteHyper ℚ` with `δ = HyperidealExpansion.top`, every proper hyperideal is an
`n`-ary `δ(0)`-hyperideal, yet `δ ⊥ = ⊤` is not maximal. -/
theorem local_hyperring_counterexample_rat (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    (∀ A : NaryHyperideal (DiscreteHyper ℚ) m n, A ≠ ⊤ →
      IsDeltaZeroHyperideal (HyperidealExpansion.top (DiscreteHyper ℚ) m n) A) ∧
      ¬ (NaryHyperideal.IsLocal (DiscreteHyper ℚ) m n ∧
        ((HyperidealExpansion.top (DiscreteHyper ℚ) m n) ⊥).IsMaximal) := by
  refine ⟨fun A hA ↦ ?_, fun ⟨_, hmax⟩ ↦
    hmax.ne_top (top_apply (⊥ : NaryHyperideal (DiscreteHyper ℚ) m n))⟩
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  exact ⟨hA, fun x _ _ hx ↦ False.elim (hx (top_apply (⊥ : NaryHyperideal (DiscreteHyper ℚ) m n) ▸
    mem_top x))⟩

end LocalHyperrings

/-! ### Section 3: Homomorphism Push-Pull -/

section HomomorphismPushPull
variable {G₁ G₂ : Type*} {m n : ℕ}
  [CommKrasnerMnHyperring G₁ m n] [CommKrasnerMnHyperring G₂ m n]

/-- Pullback of an `n`-ary `γ(0)`-hyperideal along an injective `δγ`-homomorphism is an `n`-ary
`δ(0)`-hyperideal. -/
theorem isDeltaZeroHyperideal_comap {δ : HyperidealExpansion G₁ m n}
    {γ : HyperidealExpansion G₂ m n} {ψ : KrasnerMnHom G₁ G₂ m n}
    (hcompat : IsCompatHom δ γ ψ) (hinj : Function.Injective ψ)
    {A₂ : NaryHyperideal G₂ m n} (hA₂ : IsDeltaZeroHyperideal γ A₂) :
    IsDeltaZeroHyperideal δ (A₂.comap ψ) := by
  have hbot : δ ⊥ = (γ ⊥).comap ψ := by
    have hker : (⊥ : NaryHyperideal G₂ m n).comap ψ = ⊥ :=
      (KrasnerMnHom.ker_eq_bot_iff_injective ψ).mpr hinj
    have hc := hcompat ⊥
    rwa [hker] at hc
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨comap_ne_top_of_ne_top ψ hA₂.ne_top, fun x y hxy hx ↦ ?_⟩
  rw [mem_comap, ψ.map_nmulBin] at hxy
  have hψx : ψ x ∉ γ ⊥ := fun hmem ↦ hx (hbot ▸ hmem)
  exact mem_comap.mpr (hA₂.mem_of_nmulBin_mem hxy hψx)

/-- Pushforward of an `n`-ary `δ(0)`-hyperideal containing `ψ.ker` along a surjective
`δγ`-homomorphism is an `n`-ary `γ(0)`-hyperideal. -/
theorem isDeltaZeroHyperideal_map {δ : HyperidealExpansion G₁ m n}
    {γ : HyperidealExpansion G₂ m n} {ψ : KrasnerMnHom G₁ G₂ m n}
    (hcompat : IsCompatHom δ γ ψ) (hψ : Function.Surjective ψ)
    {A₁ : NaryHyperideal G₁ m n} (hker : ψ.ker ≤ A₁) (hA₁ : IsDeltaZeroHyperideal δ A₁) :
    IsDeltaZeroHyperideal γ (A₁.map ψ hψ) := by
  have hbot : δ ⊥ ≤ (γ ⊥).comap ψ := by
    rw [← hcompat ⊥]
    exact δ.mono (NaryHyperideal.bot_le _)
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨map_ne_top_of_ker_le hψ hker hA₁.ne_top, fun y₁ y₂ hy hy₁ ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := hψ y₁
  obtain ⟨x₂, rfl⟩ := hψ y₂
  rw [← ψ.map_nmulBin] at hy
  have hx₁₂ : nmulBin (n := n) x₁ x₂ ∈ A₁ := mem_of_mem_map_of_ker_le hψ hker hy
  have hx₁ : x₁ ∉ δ ⊥ := fun hmem ↦ hy₁ (mem_comap.mp (hbot hmem))
  exact mem_map_of_mem hψ (hA₁.mem_of_nmulBin_mem hx₁₂ hx₁)

end HomomorphismPushPull

/-! ### Section 4: Quotient Corollaries, Counterexample, and Sharp Repair -/

section Quotients
variable {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]

/-- If `A ≤ B` and `B` is an `n`-ary `δ(0)`-hyperideal, then `B / A` is an `n`-ary
`δ_q(0)`-hyperideal of `HyperQuotient A`. -/
theorem isDeltaZeroHyperideal_quotient_map {δ : HyperidealExpansion G m n}
    {A B : NaryHyperideal G m n} (hAB : A ≤ B) (hB : IsDeltaZeroHyperideal δ B) :
    IsDeltaZeroHyperideal (δ.quotient A)
      (B.map (HyperQuotient.mkHom A) (HyperQuotient.mkHom_surjective A)) :=
  isDeltaZeroHyperideal_map (isCompatHom_quotient δ A) (HyperQuotient.mkHom_surjective A)
    (by rw [HyperQuotient.ker_mkHom]; exact hAB) hB

/-- Sharp repair of quotient lifting for `δ(0)`-hyperideals: if `A ≤ B`, `δ A ≤ δ ⊥`, and `B / A`
is an `n`-ary `δ_q(0)`-hyperideal of `HyperQuotient A`, then `B` is an `n`-ary `δ(0)`-hyperideal
of `G`. -/
theorem isDeltaZeroHyperideal_of_quotient_map {δ : HyperidealExpansion G m n}
    {A B : NaryHyperideal G m n} (hAB : A ≤ B) (hδA : δ A ≤ δ ⊥)
    (hB : IsDeltaZeroHyperideal (δ.quotient A)
      (B.map (HyperQuotient.mkHom A) (HyperQuotient.mkHom_surjective A))) :
    IsDeltaZeroHyperideal δ B := by
  let π := HyperQuotient.mkHom A
  have hπ : Function.Surjective π := HyperQuotient.mkHom_surjective A
  have hkerB : π.ker ≤ B := by rw [HyperQuotient.ker_mkHom]; exact hAB
  have hkerδA : π.ker ≤ δ A := by rw [HyperQuotient.ker_mkHom]; exact δ.le_apply A
  rw [isDeltaZeroHyperideal_iff_nmulBin]
  refine ⟨(map_mkHom_ne_top_iff hAB).mp hB.ne_top, fun x y hxy hx ↦ ?_⟩
  have hxy_map : nmulBin (n := n) (π x) (π y) ∈ B.map π hπ := by
    rw [← π.map_nmulBin]
    exact mem_map_of_mem hπ hxy
  have hπx_not : π x ∉ (δ.quotient A) ⊥ := fun hmem ↦ by
    rw [quotient_bot] at hmem
    exact hx (hδA (mem_of_mem_map_of_ker_le hπ hkerδA hmem))
  exact mem_of_mem_map_of_ker_le hπ hkerB (hB.mem_of_nmulBin_mem hxy_map hπx_not)

/-- Specialization of `isDeltaZeroHyperideal_of_quotient_map` under `A ≤ δ ⊥` and
`δ (δ ⊥) ≤ δ ⊥`. -/
theorem isDeltaZeroHyperideal_of_quotient_map_of_idem {δ : HyperidealExpansion G m n}
    {A B : NaryHyperideal G m n} (hAB : A ≤ B) (hA : A ≤ δ ⊥) (hδ2 : δ (δ ⊥) ≤ δ ⊥)
    (hB : IsDeltaZeroHyperideal (δ.quotient A)
      (B.map (HyperQuotient.mkHom A) (HyperQuotient.mkHom_surjective A))) :
    IsDeltaZeroHyperideal δ B :=
  isDeltaZeroHyperideal_of_quotient_map hAB ((δ.mono hA).trans hδ2) hB

end Quotients

section QuotientCounterexample

private lemma list_sum_fst_eq_zero :
    ∀ l : List (ℤ × ZMod 2), (∀ p ∈ l, p.1 = 0) → l.sum.1 = 0
  | [], _ => rfl
  | p :: ps, hp => by
    rw [List.sum_cons, Prod.fst_add, hp p (by simp), zero_add]
    exact list_sum_fst_eq_zero ps fun q hq ↦ hp q (by simp [hq])

private lemma discrete_zmod2_hadd_fst_eq_zero {m : ℕ}
    {x y z : DiscreteHyper (ℤ × ZMod 2)} (hx : x.val.1 = 0) (hy : y.val.1 = 0)
    (hz : z ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 x y)) : z.val.1 = 0 := by
  rw [DiscreteHyper.haddN_eq, Set.mem_singleton_iff] at hz
  have hval : z.val.1 = (List.ofFn fun i ↦ (NaryHyper.pairPad (n := m) 0 x y i).val).sum.1 :=
    congrArg (fun p : DiscreteHyper (ℤ × ZMod 2) ↦ p.val.1) hz
  rw [hval]
  refine list_sum_fst_eq_zero _ fun p hp ↦ ?_
  rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
  simp only [NaryHyper.pairPad_apply]
  split_ifs
  · exact hx
  · exact hy
  · rfl

private lemma list_sum_fst_even :
    ∀ l : List (ℤ × ZMod 2), (∀ p ∈ l, ∃ k : ℤ, p.1 = 2 * k) →
      ∃ k : ℤ, l.sum.1 = 2 * k
  | [], _ => ⟨0, rfl⟩
  | p :: ps, hp => by
    rcases hp p (by simp) with ⟨a, ha⟩
    rcases list_sum_fst_even ps (fun q hq ↦ hp q (by simp [hq])) with ⟨b, hb⟩
    exact ⟨a + b, by rw [List.sum_cons, Prod.fst_add, ha, hb]; ring⟩

private lemma discrete_zmod2_hadd_even {m : ℕ}
    {x y z : DiscreteHyper (ℤ × ZMod 2)} (hx : ∃ k : ℤ, x.val.1 = 2 * k)
    (hy : ∃ k : ℤ, y.val.1 = 2 * k)
    (hz : z ∈ NaryHyperAdd.haddN (NaryHyper.pairPad (n := m) 0 x y)) :
    ∃ k : ℤ, z.val.1 = 2 * k := by
  rw [DiscreteHyper.haddN_eq, Set.mem_singleton_iff] at hz
  have hval : z.val.1 = (List.ofFn fun i ↦ (NaryHyper.pairPad (n := m) 0 x y i).val).sum.1 :=
    congrArg (fun p : DiscreteHyper (ℤ × ZMod 2) ↦ p.val.1) hz
  rw [hval]
  refine list_sum_fst_even _ fun p hp ↦ ?_
  rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
  simp only [NaryHyper.pairPad_apply]
  split_ifs
  · exact hx
  · exact hy
  · exact ⟨0, rfl⟩

/-- Counterexample refuting both parts (i) and (ii) of the unguarded quotient lifting claim: on
`DiscreteHyper (ℤ × ZMod 2)` with `A = {0} × ZMod 2`, `B = 2ℤ × ZMod 2`, and
`δ I = if I < A then A else if I ≤ B then B else ⊤`, we have `A ≤ B`, `A ≤ δ ⊥`,
`IsDeltaZeroHyperideal δ A`, and `IsDeltaZeroHyperideal (δ.quotient A) (B / A)`, yet
`¬ IsDeltaZeroHyperideal δ B`. -/
theorem quotient_lift_counterexample (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m n) (δ : HyperidealExpansion G m n)
      (A B : NaryHyperideal G m n),
      A ≤ B ∧ A ≤ δ ⊥ ∧ IsDeltaZeroHyperideal δ A ∧
        IsDeltaZeroHyperideal (δ.quotient A)
          (B.map (HyperQuotient.mkHom A) (HyperQuotient.mkHom_surjective A)) ∧
        ¬ IsDeltaZeroHyperideal δ B := by
  let A : NaryHyperideal (DiscreteHyper (ℤ × ZMod 2)) m n :=
    ofBinary {x : DiscreteHyper (ℤ × ZMod 2) | x.val.1 = 0} rfl
      (fun {x} hx ↦ by change -x.val.1 = 0; exact neg_eq_zero.mpr hx)
      (fun {x y} hx hy z hz ↦ discrete_zmod2_hadd_fst_eq_zero hx hy hz)
      (fun r {x} hx ↦ by
        change (nmulBin (n := n) r x).val.1 = 0
        rw [DiscreteHyper.nmulBin_eq, DiscreteHyper.val_mul]
        change r.val.1 * x.val.1 = 0
        exact mul_eq_zero_of_right r.val.1 hx)
  let B : NaryHyperideal (DiscreteHyper (ℤ × ZMod 2)) m n :=
    ofBinary {x : DiscreteHyper (ℤ × ZMod 2) | ∃ k : ℤ, x.val.1 = 2 * k} ⟨0, rfl⟩
      (fun {x} ⟨k, hk⟩ ↦ ⟨-k, by change -x.val.1 = 2 * (-k); rw [hk]; ring⟩)
      (fun {x y} hx hy z hz ↦ discrete_zmod2_hadd_even hx hy hz)
      (fun r {x} ⟨k, hk⟩ ↦ ⟨r.val.1 * k, by
        change (nmulBin (n := n) r x).val.1 = 2 * (r.val.1 * k)
        rw [DiscreteHyper.nmulBin_eq, DiscreteHyper.val_mul]
        change r.val.1 * x.val.1 = 2 * (r.val.1 * k)
        rw [hk]; ring⟩)
  have hAB : A ≤ B := fun x hx ↦ ⟨0, hx⟩
  classical
  let δ : HyperidealExpansion (DiscreteHyper (ℤ × ZMod 2)) m n :=
    { toFun := fun I ↦ if I < A then A else if I ≤ B then B else ⊤
      le_apply' := fun I ↦ by
        by_cases h1 : I < A
        · simp only [h1, ↓reduceIte, h1.le]
        · by_cases h2 : I ≤ B <;> simp only [h1, h2, ↓reduceIte, NaryHyperideal.le_top]
      mono' := fun {I J} hIJ ↦ by
        by_cases hI1 : I < A <;> by_cases hJ1 : J < A
        · simp only [hI1, hJ1, ↓reduceIte, le_rfl]
        · by_cases hJ2 : J ≤ B <;>
            simp only [hI1, hJ1, hJ2, ↓reduceIte, hAB, NaryHyperideal.le_top]
        · exact absurd (lt_of_le_of_lt hIJ hJ1) hI1
        · by_cases hI2 : I ≤ B <;> by_cases hJ2 : J ≤ B <;>
            simp only [hI1, hJ1, hI2, hJ2, ↓reduceIte, le_rfl, NaryHyperideal.le_top]
          exact absurd (hIJ.trans hJ2) hI2 }
  have hbot_lt_A : (⊥ : NaryHyperideal (DiscreteHyper (ℤ × ZMod 2)) m n) < A := by
    refine lt_of_le_of_ne (NaryHyperideal.bot_le A) fun heq ↦ ?_
    have hmem : (⟨(0, 1)⟩ : DiscreteHyper (ℤ × ZMod 2)) ∈ A := rfl
    rw [← heq, NaryHyperideal.mem_bot] at hmem
    have h01 : ((0, 1) : ℤ × ZMod 2) = 0 := congrArg DiscreteHyper.val hmem
    have hmod : (1 : ZMod 2) = 0 := congrArg Prod.snd h01
    cases hmod
  have hδ_bot : δ ⊥ = A := by
    change (if (⊥ : NaryHyperideal (DiscreteHyper (ℤ × ZMod 2)) m n) < A then A else _) = A
    simp only [hbot_lt_A, ↓reduceIte]
  have hδ_A : δ A = B := by
    change (if A < A then A else if A ≤ B then B else ⊤) = B
    simp only [lt_irrefl A, ↓reduceIte, hAB]
  have hA_ne_top : A ≠ ⊤ := ne_top_iff_one_notMem.mpr fun h1 ↦ by
    change ((1 : ℤ × ZMod 2).1) = 0 at h1
    norm_num at h1
  have hB_ne_top : B ≠ ⊤ := ne_top_iff_one_notMem.mpr fun ⟨k, hk⟩ ↦ by
    change (1 : ℤ) = 2 * k at hk
    omega
  have hA_dz : IsDeltaZeroHyperideal δ A := by
    rw [isDeltaZeroHyperideal_iff_nmulBin]
    refine ⟨hA_ne_top, fun x y hxy hx ↦ ?_⟩
    rw [hδ_bot] at hx
    change x.val.1 ≠ 0 at hx
    change (nmulBin (n := n) x y).val.1 = 0 at hxy
    rw [DiscreteHyper.nmulBin_eq, DiscreteHyper.val_mul] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left hx
  let π := HyperQuotient.mkHom A
  have hπ : Function.Surjective π := HyperQuotient.mkHom_surjective A
  have hBbar_dz : IsDeltaZeroHyperideal (δ.quotient A) (B.map π hπ) := by
    rw [isDeltaZeroHyperideal_iff_nmulBin]
    refine ⟨(map_mkHom_ne_top_iff hAB).mpr hB_ne_top, fun q₁ q₂ hq hq₁ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hπ q₁
    obtain ⟨y, rfl⟩ := hπ q₂
    have hkerB : π.ker ≤ B := by rw [HyperQuotient.ker_mkHom]; exact hAB
    rw [← π.map_nmulBin] at hq
    have hxyB : nmulBin (n := n) x y ∈ B := mem_of_mem_map_of_ker_le hπ hkerB hq
    rw [quotient_bot, hδ_A] at hq₁
    have hxB : x ∉ B := fun hx ↦ hq₁ (mem_map_of_mem hπ hx)
    have hxy_even : ∃ k : ℤ, x.val.1 * y.val.1 = 2 * k := by
      change ∃ k : ℤ, (nmulBin (n := n) x y).val.1 = 2 * k at hxyB
      rw [DiscreteHyper.nmulBin_eq, DiscreteHyper.val_mul] at hxyB
      exact hxyB
    have hx_odd : ¬ ∃ k : ℤ, x.val.1 = 2 * k := fun h ↦ hxB h
    have hyB : y ∈ B := by
      rcases hxy_even with ⟨k, hk⟩
      have hx2 : x.val.1 % 2 ≠ 0 := fun hm ↦ hx_odd ⟨x.val.1 / 2, by omega⟩
      have hmul2 : (x.val.1 * y.val.1) % 2 = 0 := by omega
      rw [Int.mul_emod] at hmul2
      have hy2 : y.val.1 % 2 = 0 := by
        have hcases : x.val.1 % 2 = 1 := by omega
        rw [hcases, one_mul, Int.emod_emod] at hmul2
        exact hmul2
      exact ⟨y.val.1 / 2, by omega⟩
    exact mem_map_of_mem hπ hyB
  have hB_not_dz : ¬ IsDeltaZeroHyperideal δ B := fun hBdz ↦ by
    have hle : B ≤ δ ⊥ := hBdz.le_delta_bot
    rw [hδ_bot] at hle
    have h2 : (⟨(2, 0)⟩ : DiscreteHyper (ℤ × ZMod 2)) ∈ B := ⟨1, by norm_num⟩
    have h2A : (⟨(2, 0)⟩ : DiscreteHyper (ℤ × ZMod 2)) ∈ A := hle h2
    change (2 : ℤ) = 0 at h2A
    omega
  exact ⟨DiscreteHyper (ℤ × ZMod 2), inferInstance, δ, A, B, hAB, hδ_bot ▸ le_rfl,
    hA_dz, hBbar_dz, hB_not_dz⟩

end QuotientCounterexample

/-! ### Section 5: Cartesian Products -/

section CartesianProduct
variable {G₁ G₂ : Type*} {m n : ℕ}
  [CommKrasnerMnHyperring G₁ m n] [CommKrasnerMnHyperring G₂ m n]

/-- Product hyperideal `A₁ × A₂` in `G₁ × G₂`. -/
@[expose] def prodHyperideal (A₁ : NaryHyperideal G₁ m n) (A₂ : NaryHyperideal G₂ m n) :
    NaryHyperideal (G₁ × G₂) m n where
  carrier := (A₁ : Set G₁) ×ˢ (A₂ : Set G₂)
  zero_mem' := ⟨A₁.zero_mem, A₂.zero_mem⟩
  neg_mem' := fun {p} hp ↦ ⟨A₁.neg_mem hp.1, A₂.neg_mem hp.2⟩
  haddN_mem' := fun {v} hv z hz ↦ by
    rw [Prod.mem_haddN_iff] at hz
    exact ⟨A₁.haddN_mem (fun i ↦ (hv i).1) hz.1, A₂.haddN_mem (fun i ↦ (hv i).2) hz.2⟩
  nmul_mem' := fun {v} ⟨i, hi⟩ ↦ by
    rw [Prod.nmul_eq]
    exact ⟨A₁.nmul_mem ⟨i, hi.1⟩, A₂.nmul_mem ⟨i, hi.2⟩⟩

/-- Underlying set of `prodHyperideal A₁ A₂`. -/
@[simp] theorem coe_prodHyperideal (A₁ : NaryHyperideal G₁ m n) (A₂ : NaryHyperideal G₂ m n) :
    ((prodHyperideal A₁ A₂ : NaryHyperideal (G₁ × G₂) m n) : Set (G₁ × G₂)) =
      (A₁ : Set G₁) ×ˢ (A₂ : Set G₂) := rfl

/-- Membership characterization for `prodHyperideal A₁ A₂`. -/
@[simp] theorem mem_prodHyperideal {A₁ : NaryHyperideal G₁ m n} {A₂ : NaryHyperideal G₂ m n}
    {p : G₁ × G₂} : p ∈ prodHyperideal A₁ A₂ ↔ p.1 ∈ A₁ ∧ p.2 ∈ A₂ := Iff.rfl

/-- Product hyperideal `A₁ × G₂` in `G₁ × G₂`. -/
@[expose] def prodTopHyperideal (A₁ : NaryHyperideal G₁ m n) : NaryHyperideal (G₁ × G₂) m n where
  carrier := (A₁ : Set G₁) ×ˢ (Set.univ : Set G₂)
  zero_mem' := ⟨A₁.zero_mem, Set.mem_univ _⟩
  neg_mem' := fun {p} hp ↦ ⟨A₁.neg_mem hp.1, Set.mem_univ _⟩
  haddN_mem' := fun {v} hv z hz ↦ by
    rw [Prod.mem_haddN_iff] at hz
    exact ⟨A₁.haddN_mem (fun i ↦ (hv i).1) hz.1, Set.mem_univ _⟩
  nmul_mem' := fun {v} ⟨i, hi⟩ ↦ by
    rw [Prod.nmul_eq]
    exact ⟨A₁.nmul_mem ⟨i, hi.1⟩, Set.mem_univ _⟩

/-- Underlying set of `prodTopHyperideal A₁`. -/
@[simp] theorem coe_prodTopHyperideal (A₁ : NaryHyperideal G₁ m n) :
    ((prodTopHyperideal (G₂ := G₂) A₁ : NaryHyperideal (G₁ × G₂) m n) : Set (G₁ × G₂)) =
      (A₁ : Set G₁) ×ˢ (Set.univ : Set G₂) := rfl

/-- Membership characterization for `prodTopHyperideal A₁`. -/
@[simp] theorem mem_prodTopHyperideal {A₁ : NaryHyperideal G₁ m n} {p : G₁ × G₂} :
    p ∈ prodTopHyperideal A₁ ↔ p.1 ∈ A₁ := by
  change p.1 ∈ A₁ ∧ p.2 ∈ (Set.univ : Set G₂) ↔ p.1 ∈ A₁
  simp only [Set.mem_univ, and_true]

/-- `prodTopHyperideal A₁` coincides with `prodHyperideal A₁ ⊤`. -/
theorem prodTopHyperideal_eq_prodHyperideal (A₁ : NaryHyperideal G₁ m n) :
    prodTopHyperideal (G₂ := G₂) A₁ = prodHyperideal A₁ ⊤ := by
  ext p
  simp only [mem_prodTopHyperideal, mem_prodHyperideal, mem_top, and_true]

/-- Cartesian product theorem: if `δ ⊥` has carrier `(δ₁ ⊥) ×ˢ (δ₂ ⊥)` and `A₁ × G₂` is an
`n`-ary `δ(0)`-hyperideal of `G₁ × G₂` for a proper hyperideal `A₁` of `G₁`, then `A₁` is an
`n`-ary `δ₁(0)`-hyperideal of `G₁`. -/
theorem isDeltaZeroHyperideal_fst_of_prodTop {δ : HyperidealExpansion (G₁ × G₂) m n}
    {δ₁ : HyperidealExpansion G₁ m n} {δ₂ : HyperidealExpansion G₂ m n}
    (hbot : ((δ ⊥ : NaryHyperideal (G₁ × G₂) m n) : Set (G₁ × G₂)) =
      (δ₁ ⊥ : Set G₁) ×ˢ (δ₂ ⊥ : Set G₂))
    {A₁ : NaryHyperideal G₁ m n} (hA₁ : A₁ ≠ ⊤)
    (hprod : IsDeltaZeroHyperideal δ (prodTopHyperideal (G₂ := G₂) A₁)) :
    IsDeltaZeroHyperideal δ₁ A₁ := by
  refine ⟨hA₁, fun v hv i hcof ↦ ?_⟩
  let w : Fin n → G₁ × G₂ := fun j ↦ (v j, 1)
  have hwm : NaryMul.nmul w ∈ prodTopHyperideal (G₂ := G₂) A₁ := by
    rw [mem_prodTopHyperideal, Prod.nmul_eq]
    exact hv
  have hcof' : NaryMul.nmul (Function.update w i 1) ∉ δ ⊥ := fun hmem ↦ by
    have hmem' : NaryMul.nmul (Function.update w i 1) ∈ (δ₁ ⊥ : Set G₁) ×ˢ (δ₂ ⊥ : Set G₂) := by
      rwa [← hbot]
    have hfst : (NaryMul.nmul (Function.update w i 1)).1 ∈ δ₁ ⊥ := hmem'.1
    have hupd : (fun j : Fin n ↦ (Function.update w i 1 j).1) = Function.update v i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [w, Function.update_of_ne hj]
    rw [Prod.nmul_eq, hupd] at hfst
    exact hcof hfst
  have hres := hprod.2 w hwm i hcof'
  rw [mem_prodTopHyperideal] at hres
  exact hres

/-- Variant of `isDeltaZeroHyperideal_fst_of_prodTop` with `δ ⊥ = prodHyperideal (δ₁ ⊥) (δ₂ ⊥)`.
-/
theorem isDeltaZeroHyperideal_fst_of_prodTop' {δ : HyperidealExpansion (G₁ × G₂) m n}
    {δ₁ : HyperidealExpansion G₁ m n} {δ₂ : HyperidealExpansion G₂ m n}
    (hbot : δ ⊥ = prodHyperideal (δ₁ ⊥) (δ₂ ⊥))
    {A₁ : NaryHyperideal G₁ m n} (hA₁ : A₁ ≠ ⊤)
    (hprod : IsDeltaZeroHyperideal δ (prodTopHyperideal (G₂ := G₂) A₁)) :
    IsDeltaZeroHyperideal δ₁ A₁ :=
  isDeltaZeroHyperideal_fst_of_prodTop (congrArg SetLike.coe hbot) hA₁ hprod

end CartesianProduct

/-! ### Section 6: Existential Primary and `δ`-Primary Counterexample (`6ℤ` at `n = 3`) -/

section ExistentialPrimaryCounterexample

private lemma int_two_dvd_of_two_dvd_pow {z : ℤ} : ∀ r : ℕ, (2 : ℤ) ∣ z ^ r → (2 : ℤ) ∣ z
  | 0, h => by
    rw [pow_zero] at h
    exact absurd (Int.le_of_dvd (by decide) h) (by decide)
  | r + 1, h => by
    rw [pow_succ] at h
    have hmod : (z ^ r * z) % 2 = 0 := Int.emod_eq_zero_of_dvd h
    rw [Int.mul_emod] at hmod
    by_cases hz : z % 2 = 0
    · exact Int.dvd_of_emod_eq_zero hz
    · have hz1 : z % 2 = 1 := by omega
      have hzr : (z ^ r) % 2 = 0 := by rw [hz1, mul_one, Int.emod_emod] at hmod; exact hmod
      exact int_two_dvd_of_two_dvd_pow r (Int.dvd_of_emod_eq_zero hzr)

private lemma int_three_dvd_of_three_dvd_pow {z : ℤ} : ∀ r : ℕ, (3 : ℤ) ∣ z ^ r → (3 : ℤ) ∣ z
  | 0, h => by
    rw [pow_zero] at h
    exact absurd (Int.le_of_dvd (by decide) h) (by decide)
  | r + 1, h => by
    rw [pow_succ] at h
    have hmod : (z ^ r * z) % 3 = 0 := Int.emod_eq_zero_of_dvd h
    rw [Int.mul_emod] at hmod
    by_cases hz : z % 3 = 0
    · exact Int.dvd_of_emod_eq_zero hz
    · have hz12 : z % 3 = 1 ∨ z % 3 = 2 := by omega
      have hzr : (z ^ r) % 3 = 0 := by
        have hrem : (z ^ r) % 3 = 0 ∨ (z ^ r) % 3 = 1 ∨ (z ^ r) % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · exact h0
        · rcases hz12 with hz1 | hz2
          · rw [h1, hz1] at hmod; norm_num at hmod
          · rw [h1, hz2] at hmod; norm_num at hmod
        · rcases hz12 with hz1 | hz2
          · rw [h2, hz1] at hmod; norm_num at hmod
          · rw [h2, hz2] at hmod; norm_num at hmod
      exact int_three_dvd_of_three_dvd_pow r (Int.dvd_of_emod_eq_zero hzr)

private lemma int_two_dvd_mul {a b : ℤ} (h : (2 : ℤ) ∣ a * b) : (2 : ℤ) ∣ a ∨ (2 : ℤ) ∣ b := by
  have hmod : (a * b) % 2 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod] at hmod
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha)
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha)
  · exact Or.inr (Int.dvd_of_emod_eq_zero hb)
  · rw [ha, hb] at hmod; norm_num at hmod

private lemma int_three_dvd_mul {a b : ℤ} (h : (3 : ℤ) ∣ a * b) : (3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b := by
  have hmod : (a * b) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod] at hmod
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha)
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha)
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha)
  · exact Or.inr (Int.dvd_of_emod_eq_zero hb)
  · rw [ha, hb] at hmod; norm_num at hmod
  · rw [ha, hb] at hmod; norm_num at hmod
  · exact Or.inr (Int.dvd_of_emod_eq_zero hb)
  · rw [ha, hb] at hmod; norm_num at hmod
  · rw [ha, hb] at hmod; norm_num at hmod

private lemma int_six_dvd_of_two_of_three {z : ℤ} (h2 : (2 : ℤ) ∣ z) (h3 : (3 : ℤ) ∣ z) :
    (6 : ℤ) ∣ z := by
  rcases h2 with ⟨a, rfl⟩
  rcases h3 with ⟨b, hb⟩
  exact ⟨a - b, by omega⟩

/-- Counterexample refuting the literal existential (`for some i`) primary and `δ`-primary
definitions: on `DiscreteHyper ℤ` at `n = 3`, `A = spanSingleton ⟨6⟩` and `δ I = I ⊔ A` satisfy
`A ≠ ⊤`, `A.radical ≤ δ ⊥`, `A ≤ δ ⊥`, `δ (δ ⊥) ≤ δ ⊥`, and both existential (`∃ i : Fin 3`)
primary and `δ`-primary conditions, yet `¬ IsDeltaZeroHyperideal δ A` and `¬ A.IsPrimary`. -/
theorem existential_primary_counterexample (m : ℕ) [m.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m 3) (δ : HyperidealExpansion G m 3)
      (A : NaryHyperideal G m 3),
      A ≠ ⊤ ∧ A.radical ≤ δ ⊥ ∧ A ≤ δ ⊥ ∧ δ (δ ⊥) ≤ δ ⊥ ∧
        (∀ v : Fin 3 → G, NaryMul.nmul v ∈ A →
          ∃ i : Fin 3, v i ∈ A ∨ NaryMul.nmul (Function.update v i 1) ∈ A.radical) ∧
        (∀ v : Fin 3 → G, NaryMul.nmul v ∈ A →
          ∃ i : Fin 3, v i ∈ A ∨ NaryMul.nmul (Function.update v i 1) ∈ δ A) ∧
        ¬ IsDeltaZeroHyperideal δ A ∧ ¬ A.IsPrimary := by
  let A : NaryHyperideal (DiscreteHyper ℤ) m 3 :=
    (DiscreteHyper.idealOrderIso ℤ m 3).symm (Ideal.span {(6 : ℤ)})
  let δ : HyperidealExpansion (DiscreteHyper ℤ) m 3 :=
    { toFun := fun I ↦ I ⊔ A
      le_apply' := fun _ ↦ le_sup_left
      mono' := fun h ↦ sup_le_sup_right h _ }
  have hmemA : ∀ z : ℤ, (⟨z⟩ : DiscreteHyper ℤ) ∈ A ↔ (6 : ℤ) ∣ z := fun z ↦ by
    change z ∈ Ideal.span {(6 : ℤ)} ↔ _
    exact Ideal.mem_span_singleton
  have hAne : A ≠ ⊤ := ne_top_iff_one_notMem.mpr fun h1 ↦ by
    have h6 : (6 : ℤ) ∣ 1 := (hmemA 1).mp h1
    omega
  have hrad : A.radical = A := by
    refine le_antisymm (fun ⟨z⟩ hz ↦ ?_) (le_radical A)
    rw [mem_radical_iff_exists_nmulPow] at hz
    rcases hz with ⟨r, hr⟩
    have hpow : (⟨z ^ r⟩ : DiscreteHyper ℤ) ∈ A := by
      have h1 : ∀ k : ℕ, (DiscreteHyper.mk z) ^ k = ⟨z ^ k⟩ := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ, ih, ← DiscreteHyper.mk_mul, pow_succ]
      rw [DiscreteHyper.nmulPow_eq, h1 r] at hr
      exact hr
    have h6pow : (6 : ℤ) ∣ z ^ r := (hmemA (z ^ r)).mp hpow
    have h2 : (2 : ℤ) ∣ z :=
      int_two_dvd_of_two_dvd_pow r (dvd_trans ⟨3, rfl⟩ h6pow)
    have h3 : (3 : ℤ) ∣ z :=
      int_three_dvd_of_three_dvd_pow r (dvd_trans ⟨2, rfl⟩ h6pow)
    exact (hmemA z).mpr (int_six_dvd_of_two_of_three h2 h3)
  have hδbot : δ ⊥ = A := bot_sup_eq A
  have hδA : δ A = A := sup_idem A
  have hex_A : ∀ v : Fin 3 → DiscreteHyper ℤ, NaryMul.nmul v ∈ A →
      ∃ i : Fin 3, v i ∈ A ∨ NaryMul.nmul (Function.update v i 1) ∈ A := by
    intro v hv
    have hnm : (NaryMul.nmul v).val = (v 0).val * (v 1).val * (v 2).val := by
      rw [DiscreteHyper.nmul_eq]
      simp [List.ofFn_succ, mul_assoc]
    have h6 : (6 : ℤ) ∣ (v 0).val * (v 1).val * (v 2).val := by
      rw [← hnm]
      exact (hmemA _).mp hv
    have h2 : (2 : ℤ) ∣ (v 0).val ∨ (2 : ℤ) ∣ (v 1).val ∨ (2 : ℤ) ∣ (v 2).val := by
      rcases int_two_dvd_mul (dvd_trans ⟨3, rfl⟩ h6) with h01 | h2
      · exact (int_two_dvd_mul h01).imp id Or.inl
      · exact Or.inr (Or.inr h2)
    have h3 : (3 : ℤ) ∣ (v 0).val ∨ (3 : ℤ) ∣ (v 1).val ∨ (3 : ℤ) ∣ (v 2).val := by
      rcases int_three_dvd_mul (dvd_trans ⟨2, rfl⟩ h6) with h01 | h2
      · exact (int_three_dvd_mul h01).imp id Or.inl
      · exact Or.inr (Or.inr h2)
    have hcof : ∀ i : Fin 3, (NaryMul.nmul (Function.update v i 1)).val =
        if i = 0 then (v 1).val * (v 2).val
        else if i = 1 then (v 0).val * (v 2).val
        else (v 0).val * (v 1).val := fun i ↦ by
      rw [DiscreteHyper.nmul_eq]
      fin_cases i <;> simp [List.ofFn_succ]
    have hcof_mem : ∀ i : Fin 3,
        (6 : ℤ) ∣ (NaryMul.nmul (Function.update v i 1)).val →
        NaryMul.nmul (Function.update v i 1) ∈ A := fun i hi ↦ by
      change (⟨(NaryMul.nmul (Function.update v i 1)).val⟩ : DiscreteHyper ℤ) ∈ A
      exact (hmemA _).mpr hi
    rcases h2 with h20 | h21 | h22 <;> rcases h3 with h30 | h31 | h32
    · exact ⟨0, Or.inl ((hmemA _).mpr (int_six_dvd_of_two_of_three h20 h30))⟩
    · exact ⟨2, Or.inr (hcof_mem 2 (hcof 2 ▸ int_six_dvd_of_two_of_three
        (dvd_mul_of_dvd_left h20 _) (dvd_mul_of_dvd_right h31 _)))⟩
    · exact ⟨1, Or.inr (hcof_mem 1 (hcof 1 ▸ int_six_dvd_of_two_of_three
        (dvd_mul_of_dvd_left h20 _) (dvd_mul_of_dvd_right h32 _)))⟩
    · exact ⟨2, Or.inr (hcof_mem 2 (hcof 2 ▸ int_six_dvd_of_two_of_three
        (dvd_mul_of_dvd_right h21 _) (dvd_mul_of_dvd_left h30 _)))⟩
    · exact ⟨1, Or.inl ((hmemA _).mpr (int_six_dvd_of_two_of_three h21 h31))⟩
    · exact ⟨0, Or.inr (hcof_mem 0 (hcof 0 ▸ int_six_dvd_of_two_of_three
        (dvd_mul_of_dvd_left h21 _) (dvd_mul_of_dvd_right h32 _)))⟩
    · exact ⟨1, Or.inr (hcof_mem 1 (hcof 1 ▸ int_six_dvd_of_two_of_three
        (dvd_mul_of_dvd_right h22 _) (dvd_mul_of_dvd_left h30 _)))⟩
    · exact ⟨0, Or.inr (hcof_mem 0 (hcof 0 ▸ int_six_dvd_of_two_of_three
        (dvd_mul_of_dvd_right h22 _) (dvd_mul_of_dvd_left h31 _)))⟩
    · exact ⟨2, Or.inl ((hmemA _).mpr (int_six_dvd_of_two_of_three h22 h32))⟩
  let w : Fin 3 → DiscreteHyper ℤ := ![⟨2⟩, ⟨3⟩, ⟨1⟩]
  have hw_mem : NaryMul.nmul w ∈ A := by
    change (⟨(NaryMul.nmul w).val⟩ : DiscreteHyper ℤ) ∈ A
    rw [hmemA, DiscreteHyper.nmul_eq]
    simp [w, List.ofFn_succ]
  have hw0_not : w 0 ∉ A := fun h ↦ by
    have h6 : (6 : ℤ) ∣ 2 := (hmemA 2).mp h
    omega
  have hwcof_not : NaryMul.nmul (Function.update w 0 1) ∉ A := fun h ↦ by
    change (⟨(NaryMul.nmul (Function.update w 0 1)).val⟩ : DiscreteHyper ℤ) ∈ A at h
    rw [hmemA, DiscreteHyper.nmul_eq] at h
    have h6 : (6 : ℤ) ∣ 3 := by simp [w, List.ofFn_succ] at h
    omega
  refine ⟨DiscreteHyper ℤ, inferInstance, δ, A, hAne, by rw [hrad, hδbot],
    by rw [hδbot], by rw [hδbot, hδA], fun v hv ↦ ?_, fun v hv ↦ ?_, fun hdz ↦ ?_, fun hp ↦ ?_⟩
  · rcases hex_A v hv with ⟨i, hi | hi⟩
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr (le_radical A hi)⟩
  · rcases hex_A v hv with ⟨i, hi | hi⟩
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr (by rw [hδA]; exact hi)⟩
  · exact hw0_not (hdz.2 w hw_mem 0 (fun h ↦ hwcof_not (hδbot ▸ h)))
  · rcases hp.2 w hw_mem 0 with h0 | h0
    · exact hw0_not h0
    · exact hwcof_not (hrad ▸ h0)

end ExistentialPrimaryCounterexample

end Papers.arxiv_2405_01294

end
