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

public import Papers.arxiv_2405_01294.DeltaZeroHyperideals

import PaperLib.Algebra.NaryHyperstructure.Examples
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `(s, n)`-Absorbing `δ(0)`-Hyperideals in Commutative Krasner `(m, n)`-Hyperrings

This module formalizes the theory of `(s, n)`-absorbing `δ(0)`-hyperideals in a commutative
Krasner `(m, n)`-hyperring `G` (`CommKrasnerMnHyperring G m n`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Definitions and core implications**: `prefixFinset`, `IsSAbsorbingDeltaZero`, and
   `IsSAbsorbingDeltaPrimary`; every `(s, n)`-absorbing `δ(0)`-hyperideal is `(s, n)`-absorbing
   `δ`-primary (`IsSAbsorbingDeltaZero.isSAbsorbingDeltaPrimary`), and every `n`-ary
   `δ(0)`-hyperideal is `(s, n)`-absorbing `δ(0)`-hyperideal for all `1 ≤ s`
   (`IsDeltaZeroHyperideal.isSAbsorbingDeltaZero`).
2. **Unit-interval models and `[0, 1/2]` separation**: non-unitality of `IccUnit a` for
   `0 < a < 1` (`iccUnit_not_unital_of_lt_one`), `(s, n)`-absorbing `rad(0)`-hyperideal property
   of `⊥` on `IccUnit 1`, construction of `A_half : NaryHyperideal (IccUnit 1) m n` (`[0, 1/2]`),
   proof that `A_half` is `(2, n)`-absorbing `rad`-primary (`A_half_isSAbsorbingDeltaPrimary`),
   and proof that `A_half` is not a `(2, 2)`-absorbing `rad(0)`-hyperideal
   (`A_half_not_isSAbsorbingDeltaZero`).
3. **Arity-parameter monotonicity, counterexample, and sharp repair**: direct `(2, n)`-absorption
   from `n`-ary `δ(0)`-hyperideals (`IsDeltaZeroHyperideal.to_twoAbsorbing`), the `s → s + 1` step
   lemma (`IsSAbsorbingDeltaZero.succ`), the sharp `s ≤ k` repair (`IsSAbsorbingDeltaZero.of_le`),
   and a concrete counterexample (`discreteInt_span16_isFourAbsorbingDeltaZero`,
   `discreteInt_span16_not_threeAbsorbingDeltaZero`) showing that `(s, n)`-absorbing `δ(0)` need
   not imply `(k, n)`-absorbing `δ(0)` for `s > k > n`.
-/

public section

namespace Papers.arxiv_2405_01294

open NaryHyper
open NaryHyperideal HyperidealExpansion CommKrasnerMnHyperring

/-! ### Section 1: Definitions and Fundamental Implications -/

section Definitions
variable {G : Type*} {m n : ℕ}

/-- Initial prefix `{i : Fin (s * (n - 1) + 1) | i.val < (s - 1) * (n - 1) + 1}` indexing the
first `(s - 1) * (n - 1) + 1` coordinates of an `s`-fold iterated `n`-ary tuple. -/
@[expose] def prefixFinset (s n : ℕ) : Finset (Fin (s * (n - 1) + 1)) :=
  Finset.univ.filter (fun i ↦ i.val < (s - 1) * (n - 1) + 1)

/-- Definitional unfolding of `prefixFinset`. -/
lemma prefixFinset_def (s n : ℕ) :
    prefixFinset s n = Finset.univ.filter (fun i ↦ i.val < (s - 1) * (n - 1) + 1) := rfl

/-- Membership characterization for `prefixFinset`. -/
@[simp, grind =] theorem mem_prefixFinset {s n : ℕ} {i : Fin (s * (n - 1) + 1)} :
    i ∈ prefixFinset s n ↔ i.val < (s - 1) * (n - 1) + 1 := by
  simp [prefixFinset_def]

/-- Cardinality of `prefixFinset s n`. -/
theorem card_prefixFinset (s n : ℕ) :
    (prefixFinset s n).card = (s - 1) * (n - 1) + 1 := by
  have hmul : (s - 1) * (n - 1) ≤ s * (n - 1) :=
    Nat.mul_le_mul_right (n - 1) (Nat.sub_le s 1)
  let e : Fin ((s - 1) * (n - 1) + 1) ↪ Fin (s * (n - 1) + 1) :=
    Fin.castLEEmb (Nat.add_le_add_right hmul 1)
  have hmap : Finset.univ.map e = prefixFinset s n := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_prefixFinset, e, Fin.castLEEmb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

variable [CommKrasnerMnHyperring G m n]

/-- A proper hyperideal `A` is an `(s, n)`-absorbing `δ(0)`-hyperideal (`1 ≤ s`) if whenever an
iterated `n`-ary product `iterNmul s x` lies in `A`, either the initial subproduct over
`prefixFinset s n` lies in `A` or some other `((s - 1) * (n - 1) + 1)`-fold subproduct lies in
`δ ⊥`. -/
@[expose] def IsSAbsorbingDeltaZero (δ : HyperidealExpansion G m n) (s : ℕ) (_hs : 1 ≤ s)
    (A : NaryHyperideal G m n) : Prop :=
  A ≠ ⊤ ∧ ∀ x : Fin (s * (n - 1) + 1) → G,
    iterNmul (n := n) s x ∈ A →
      nmulFinset (n := n) (prefixFinset s n) x ∈ A ∨
        ∃ I : Finset (Fin (s * (n - 1) + 1)),
          I.card = (s - 1) * (n - 1) + 1 ∧ I ≠ prefixFinset s n ∧
            nmulFinset (n := n) I x ∈ δ ⊥

/-- Definitional unfolding of `IsSAbsorbingDeltaZero`. -/
lemma isSAbsorbingDeltaZero_def (δ : HyperidealExpansion G m n) (s : ℕ) (hs : 1 ≤ s)
    (A : NaryHyperideal G m n) :
    IsSAbsorbingDeltaZero δ s hs A =
      (A ≠ ⊤ ∧ ∀ x : Fin (s * (n - 1) + 1) → G,
        iterNmul (n := n) s x ∈ A →
          nmulFinset (n := n) (prefixFinset s n) x ∈ A ∨
            ∃ I : Finset (Fin (s * (n - 1) + 1)),
              I.card = (s - 1) * (n - 1) + 1 ∧ I ≠ prefixFinset s n ∧
                nmulFinset (n := n) I x ∈ δ ⊥) := rfl

/-- Properness of an `(s, n)`-absorbing `δ(0)`-hyperideal. -/
theorem IsSAbsorbingDeltaZero.ne_top {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s}
    {A : NaryHyperideal G m n} (hA : IsSAbsorbingDeltaZero δ s hs A) : A ≠ ⊤ := hA.1

/-- Elimination rule for `IsSAbsorbingDeltaZero`. -/
theorem IsSAbsorbingDeltaZero.elim {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s}
    {A : NaryHyperideal G m n} (hA : IsSAbsorbingDeltaZero δ s hs A)
    {x : Fin (s * (n - 1) + 1) → G} (hx : iterNmul (n := n) s x ∈ A) :
    nmulFinset (n := n) (prefixFinset s n) x ∈ A ∨
      ∃ I : Finset (Fin (s * (n - 1) + 1)),
        I.card = (s - 1) * (n - 1) + 1 ∧ I ≠ prefixFinset s n ∧
          nmulFinset (n := n) I x ∈ δ ⊥ :=
  hA.2 x hx

/-- A proper hyperideal `A` is `(s, n)`-absorbing `δ`-primary (`1 ≤ s`) if whenever an iterated
`n`-ary product `iterNmul s x` lies in `A`, either the initial subproduct over
`prefixFinset s n` lies in `A` or some other `((s - 1) * (n - 1) + 1)`-fold subproduct lies in
`δ A`. -/
@[expose] def IsSAbsorbingDeltaPrimary (δ : HyperidealExpansion G m n) (s : ℕ) (_hs : 1 ≤ s)
    (A : NaryHyperideal G m n) : Prop :=
  A ≠ ⊤ ∧ ∀ x : Fin (s * (n - 1) + 1) → G,
    iterNmul (n := n) s x ∈ A →
      nmulFinset (n := n) (prefixFinset s n) x ∈ A ∨
        ∃ I : Finset (Fin (s * (n - 1) + 1)),
          I.card = (s - 1) * (n - 1) + 1 ∧ I ≠ prefixFinset s n ∧
            nmulFinset (n := n) I x ∈ δ A

/-- Definitional unfolding of `IsSAbsorbingDeltaPrimary`. -/
lemma isSAbsorbingDeltaPrimary_def (δ : HyperidealExpansion G m n) (s : ℕ) (hs : 1 ≤ s)
    (A : NaryHyperideal G m n) :
    IsSAbsorbingDeltaPrimary δ s hs A =
      (A ≠ ⊤ ∧ ∀ x : Fin (s * (n - 1) + 1) → G,
        iterNmul (n := n) s x ∈ A →
          nmulFinset (n := n) (prefixFinset s n) x ∈ A ∨
            ∃ I : Finset (Fin (s * (n - 1) + 1)),
              I.card = (s - 1) * (n - 1) + 1 ∧ I ≠ prefixFinset s n ∧
                nmulFinset (n := n) I x ∈ δ A) := rfl

/-- Properness of an `(s, n)`-absorbing `δ`-primary hyperideal. -/
theorem IsSAbsorbingDeltaPrimary.ne_top {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s}
    {A : NaryHyperideal G m n} (hA : IsSAbsorbingDeltaPrimary δ s hs A) : A ≠ ⊤ := hA.1

/-- Elimination rule for `IsSAbsorbingDeltaPrimary`. -/
theorem IsSAbsorbingDeltaPrimary.elim {δ : HyperidealExpansion G m n} {s : ℕ} {hs : 1 ≤ s}
    {A : NaryHyperideal G m n} (hA : IsSAbsorbingDeltaPrimary δ s hs A)
    {x : Fin (s * (n - 1) + 1) → G} (hx : iterNmul (n := n) s x ∈ A) :
    nmulFinset (n := n) (prefixFinset s n) x ∈ A ∨
      ∃ I : Finset (Fin (s * (n - 1) + 1)),
        I.card = (s - 1) * (n - 1) + 1 ∧ I ≠ prefixFinset s n ∧
          nmulFinset (n := n) I x ∈ δ A :=
  hA.2 x hx

/-- Every `(s, n)`-absorbing `δ(0)`-hyperideal is `(s, n)`-absorbing `δ`-primary. -/
theorem IsSAbsorbingDeltaZero.isSAbsorbingDeltaPrimary {δ : HyperidealExpansion G m n} {s : ℕ}
    {hs : 1 ≤ s} {A : NaryHyperideal G m n} (hA : IsSAbsorbingDeltaZero δ s hs A) :
    IsSAbsorbingDeltaPrimary δ s hs A := by
  rw [isSAbsorbingDeltaPrimary_def]
  refine ⟨hA.ne_top, fun x hx ↦ ?_⟩
  rcases hA.elim hx with hpre | ⟨I, hcard, hne, hmem⟩
  · exact Or.inl hpre
  · exact Or.inr ⟨I, hcard, hne, δ.mono bot_le hmem⟩

/-- Every `n`-ary `δ(0)`-hyperideal is an `(s, n)`-absorbing `δ(0)`-hyperideal for all `1 ≤ s`. -/
theorem IsDeltaZeroHyperideal.isSAbsorbingDeltaZero {δ : HyperidealExpansion G m n}
    {A : NaryHyperideal G m n} (hA : IsDeltaZeroHyperideal δ A) (s : ℕ) (hs : 1 ≤ s) :
    IsSAbsorbingDeltaZero δ s hs A := by
  classical
  rw [isSAbsorbingDeltaZero_def]
  refine ⟨hA.ne_top, fun x hx ↦ or_iff_not_imp_right.mpr fun hnot ↦ ?_⟩
  let P := prefixFinset s n
  have hPcard : P.card = (s - 1) * (n - 1) + 1 := card_prefixFinset s n
  have hp₀ : (⟨0, Nat.succ_pos _⟩ : Fin (s * (n - 1) + 1)) ∈ P := by
    simp [P]
  have hnot_elem : ∀ a, a ∉ P → x a ∉ δ ⊥ := fun a haP hmem ↦ by
    let p₀ : Fin (s * (n - 1) + 1) := ⟨0, Nat.succ_pos _⟩
    let I : Finset (Fin (s * (n - 1) + 1)) := insert a (P.erase p₀)
    have ha_erase : a ∉ P.erase p₀ := fun h ↦ haP (Finset.mem_of_mem_erase h)
    have hIcard : I.card = (s - 1) * (n - 1) + 1 := by
      rw [Finset.card_insert_of_notMem ha_erase, Finset.card_erase_of_mem hp₀, hPcard]
      omega
    have hIne : I ≠ P := fun h ↦ haP (h ▸ Finset.mem_insert_self a _)
    exact hnot ⟨I, hIcard, hIne, nmulFinset_mem_of_mem (Finset.mem_insert_self a _) hmem⟩
  have hpeel : ∀ T : Finset (Fin (s * (n - 1) + 1)),
      Disjoint P T → nmulFinset (n := n) (P ∪ T) x ∈ A →
        nmulFinset (n := n) P x ∈ A := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _ hPA
      simpa using hPA
    | insert a T haT ih =>
      intro hdisj hmem
      have haP : a ∉ P := (Finset.disjoint_insert_right.mp hdisj).1
      have hdisjT : Disjoint P T := (Finset.disjoint_insert_right.mp hdisj).2
      have haPT : a ∉ P ∪ T := by simp [haP, haT]
      rw [Finset.union_insert, nmulFinset_insert haPT] at hmem
      exact ih hdisjT (hA.mem_of_nmulBin_mem hmem (hnot_elem a haP))
  have huniv : P ∪ (Finset.univ \ P) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ P)
  apply hpeel (Finset.univ \ P) disjoint_sdiff_self_right
  rwa [huniv, nmulFinset_univ_eq_iterNmul]

end Definitions

/-! ### Section 2: Unit-Interval Model `IccUnit` and `[0, 1/2]` Example -/

section UnitIntervalExample

private lemma val_nmulFinset_iccUnit {ι : Type*} {n : ℕ} [n.AtLeastTwo]
    (I : Finset ι) (x : ι → IccUnit 1) :
    (nmulFinset (n := n) I x).val = ∏ i ∈ I, (x i).val := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    rw [nmulFinset_insert ha, IccUnit.nmulBin_eq, IccUnit.val_mul_one, ih, Finset.prod_insert ha]

private lemma val_iterNmul_iccUnit {n : ℕ} [n.AtLeastTwo] (l : ℕ)
    (x : Fin (l * (n - 1) + 1) → IccUnit 1) :
    (iterNmul (n := n) l x).val = ∏ i : Fin (l * (n - 1) + 1), (x i).val := by
  rw [← nmulFinset_univ_eq_iterNmul, val_nmulFinset_iccUnit]

private lemma val_nmulPow_iccUnit {n : ℕ} [n.AtLeastTwo] (p : IccUnit 1) (r : ℕ) :
    (nmulPow (n := n) p r).val = p.val ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [nmulPow_succ, IccUnit.nmulBin_eq, IccUnit.val_mul_one, ih, pow_succ]

/-- For `0 < a < 1`, the unit-interval hyperstructure `IccUnit a` admits no `n`-ary scalar
multiplicative identity. -/
theorem iccUnit_not_unital_of_lt_one {a : ℝ} [Fact (0 < a)] [Fact (a ≤ 1)] {n : ℕ} [n.AtLeastTwo]
    (ha : a < 1) :
    ¬ ∃ e : IccUnit a,
      ∀ p : IccUnit a, NaryMul.nmul (NaryHyper.singlePad (n := n) e p) = p :=
  IccUnit.not_exists_nary_one_of_lt_one ha

/-- On `IccUnit 1`, the zero hyperideal `⊥` is an `(s, n)`-absorbing `δ(0)`-hyperideal for every
hyperideal expansion `δ` and every `1 ≤ s`. -/
theorem bot_isSAbsorbingDeltaZero_iccUnit_one {m n : ℕ} [m.AtLeastTwo] [n.AtLeastTwo]
    (δ : HyperidealExpansion (IccUnit 1) m n) (s : ℕ) (hs : 1 ≤ s) :
    IsSAbsorbingDeltaZero δ s hs (⊥ : NaryHyperideal (IccUnit 1) m n) := by
  have hdom : IsNaryHyperdomain (IccUnit 1) m n :=
    ⟨⟨0, 1, IccUnit.zero_ne_one⟩, fun v hv ↦ (IccUnit.nmul_one_eq_zero_iff v).mp hv⟩
  exact (isDeltaZeroHyperideal_bot_of_isNaryHyperdomain hdom).isSAbsorbingDeltaZero s hs

/-- On `IccUnit 1`, the zero hyperideal `⊥` is an `(s, n)`-absorbing `rad(0)`-hyperideal for all
`1 ≤ s`. -/
theorem bot_isSAbsorbingDeltaZero_rad_iccUnit_one (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo]
    (s : ℕ) (hs : 1 ≤ s) :
    IsSAbsorbingDeltaZero (rad (IccUnit 1) m n) s hs ⊥ :=
  bot_isSAbsorbingDeltaZero_iccUnit_one (rad (IccUnit 1) m n) s hs

/-- On `IccUnit 1`, the zero hyperideal `⊥` is an `(s, n)`-absorbing `id(0)`-hyperideal for all
`1 ≤ s`. -/
theorem bot_isSAbsorbingDeltaZero_id_iccUnit_one (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo]
    (s : ℕ) (hs : 1 ≤ s) :
    IsSAbsorbingDeltaZero (HyperidealExpansion.id (IccUnit 1) m n) s hs ⊥ :=
  bot_isSAbsorbingDeltaZero_iccUnit_one (HyperidealExpansion.id (IccUnit 1) m n) s hs

/-- The hyperideal `[0, 1/2]` in `IccUnit 1`. -/
@[expose] noncomputable def A_half (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    NaryHyperideal (IccUnit 1) m n :=
  NaryHyperideal.ofBinary {p : IccUnit 1 | p.val ≤ 1 / 2}
    (by change (0 : IccUnit 1).val ≤ 1 / 2; simp)
    (fun {p} hp ↦ hp)
    (fun {p q} hp hq z hz ↦ by
      change z ∈ @NaryHyperAdd.haddN (IccUnit 1) m IccUnit.instNaryHyperAdd _ at hz
      rw [IccUnit.haddN_eq] at hz
      suffices hlist : ∀ l : List (IccUnit 1), (∀ u ∈ l, u.val ≤ 1 / 2) →
          ∀ w ∈ @haddList (IccUnit 1) IccUnit.instHyperAdd IccUnit.instZero l, w.val ≤ 1 / 2 from
        hlist _ (fun u hu ↦ by
          rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
          simp only [NaryHyper.pairPad_apply]; split_ifs
          · exact hp
          · exact hq
          · change (0 : IccUnit 1).val ≤ 1 / 2; simp) z hz
      intro l hl
      induction l with
      | nil =>
        intro w hw
        rw [@haddList_nil (IccUnit 1) IccUnit.instHyperAdd IccUnit.instZero,
          Set.mem_singleton_iff] at hw
        rw [hw]; simp
      | cons u us ih =>
        intro w hw
        rw [Polygroup.haddList_cons, mem_haddLeft_iff] at hw
        rcases hw with ⟨b, hb, hwb⟩
        have hu : u.val ≤ 1 / 2 := hl u (by simp)
        have hbus : b.val ≤ 1 / 2 := ih (fun v hv ↦ hl v (by simp [hv])) b hb
        rw [IccUnit.mem_hadd_iff] at hwb
        rcases hwb with ⟨_, hle⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
        · exact hle.trans hu
        · exact hbus
        · exact hu)
    (fun r {p} hp ↦ by
      change (nmulBin (n := n) r p).val ≤ 1 / 2
      rw [IccUnit.nmulBin_eq, IccUnit.val_mul_one]
      exact (mul_le_of_le_one_left p.nonneg r.le_bound).trans hp)

/-- Membership characterization for `A_half`. -/
@[simp, grind =] theorem mem_A_half {m n : ℕ} [m.AtLeastTwo] [n.AtLeastTwo] {p : IccUnit 1} :
    p ∈ A_half m n ↔ p.val ≤ 1 / 2 :=
  NaryHyperideal.mem_ofBinary

/-- Carrier set characterization of `A_half`. -/
lemma A_half_def (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    ((A_half m n : NaryHyperideal (IccUnit 1) m n) : Set (IccUnit 1)) =
      {p : IccUnit 1 | p.val ≤ 1 / 2} :=
  Set.ext fun _ ↦ mem_A_half

/-- `A_half` is a proper hyperideal of `IccUnit 1`. -/
theorem A_half_ne_top (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] : A_half m n ≠ ⊤ := by
  refine ne_top_iff_one_notMem.mpr ?_
  rw [mem_A_half, IccUnit.val_one]
  norm_num

/-- `A_half` is nonzero in `IccUnit 1`. -/
theorem A_half_ne_bot (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] : A_half m n ≠ ⊥ := by
  intro hbot
  have hmem : IccUnit.ofReal 1 (1 / 2) (by norm_num) (by norm_num) ∈ A_half m n := by
    rw [mem_A_half, IccUnit.val_ofReal]
  rw [hbot, mem_bot] at hmem
  have : (1 / 2 : ℝ) = 0 := congrArg IccUnit.val hmem
  norm_num at this

/-- The radical of `A_half` in `IccUnit 1` consists of all elements strictly less than `1`. -/
@[simp, grind =] theorem mem_radical_A_half {m n : ℕ} [m.AtLeastTwo] [n.AtLeastTwo]
    {p : IccUnit 1} :
    p ∈ (A_half m n).radical ↔ p.val < 1 := by
  rw [mem_radical_iff_exists_nmulPow]
  constructor
  · rintro ⟨r, hr⟩
    rw [mem_A_half, val_nmulPow_iccUnit] at hr
    refine lt_of_le_of_ne p.le_bound fun hp1 ↦ ?_
    rw [hp1, one_pow] at hr
    norm_num at hr
  · intro hp1
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hp1
    exact ⟨r, by rw [mem_A_half, val_nmulPow_iccUnit]; exact hr.le⟩

/-- In `IccUnit 1`, `rad ⊥ = ⊥`. -/
theorem radical_bot_iccUnit_one (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    (⊥ : NaryHyperideal (IccUnit 1) m n).radical = ⊥ := by
  refine le_antisymm (fun p hp ↦ ?_) bot_le
  rw [mem_radical_iff_exists_nmulPow] at hp
  rcases hp with ⟨r, hr⟩
  rw [mem_bot] at hr ⊢
  have hpow : p.val ^ r = 0 := by
    rw [← val_nmulPow_iccUnit (n := n) p r, hr, IccUnit.val_zero_one]
  exact IccUnit.val_eq_zero_iff_one.mp (eq_zero_of_pow_eq_zero hpow)

/-- On `IccUnit 1`, `A_half = [0, 1/2]` is a `(2, n)`-absorbing `rad`-primary hyperideal for all
`m, n ≥ 2` (in particular `(2, 2)`-absorbing `rad`-primary). -/
theorem A_half_isSAbsorbingDeltaPrimary (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    IsSAbsorbingDeltaPrimary (rad (IccUnit 1) m n) 2 (by decide) (A_half m n) := by
  rw [isSAbsorbingDeltaPrimary_def]
  refine ⟨A_half_ne_top m n, fun x hx ↦ ?_⟩
  rw [mem_A_half, val_iterNmul_iccUnit] at hx
  have hex_lt : ∃ j : Fin (2 * (n - 1) + 1), (x j).val < 1 := by
    by_contra hnot
    push Not at hnot
    have hprod : ∏ i : Fin (2 * (n - 1) + 1), (x i).val = 1 :=
      Finset.prod_eq_one fun i _ ↦ le_antisymm (x i).le_bound (hnot i)
    linarith
  obtain ⟨j, hj⟩ := hex_lt
  have hjrad : x j ∈ rad (IccUnit 1) m n (A_half m n) := by
    rw [rad_apply, mem_radical_A_half]
    exact hj
  have hn : 2 ≤ n := Nat.AtLeastTwo.prop
  let P := prefixFinset 2 n
  have hPcard : P.card = (2 - 1) * (n - 1) + 1 := card_prefixFinset 2 n
  have hPcard_n : P.card = n := by rw [hPcard]; omega
  let k : Fin (2 * (n - 1) + 1) := ⟨n, by omega⟩
  have hkP : k ∉ P := by
    simp [P, k]
    omega
  by_cases hjP : j ∈ P
  · have hpos : 0 < (P.erase j).card := by
      rw [Finset.card_erase_of_mem hjP, hPcard_n]
      omega
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hpos
    have hp₀P : p₀ ∈ P := Finset.mem_of_mem_erase hp₀
    have hp₀ne : p₀ ≠ j := (Finset.mem_erase.mp hp₀).1
    let I : Finset (Fin (2 * (n - 1) + 1)) := insert k (P.erase p₀)
    have hk_er : k ∉ P.erase p₀ := fun h ↦ hkP (Finset.mem_of_mem_erase h)
    have hIcard : I.card = (2 - 1) * (n - 1) + 1 := by
      rw [Finset.card_insert_of_notMem hk_er, Finset.card_erase_of_mem hp₀P, hPcard]
      omega
    have hIne : I ≠ P := fun h ↦ hkP (h ▸ Finset.mem_insert_self k _)
    have hjI : j ∈ I :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp₀ne.symm, hjP⟩)
    exact Or.inr ⟨I, hIcard, hIne, nmulFinset_mem_of_mem hjI hjrad⟩
  · let p₀ : Fin (2 * (n - 1) + 1) := ⟨0, by omega⟩
    have hp₀P : p₀ ∈ P := by simp [P, p₀]
    let I : Finset (Fin (2 * (n - 1) + 1)) := insert j (P.erase p₀)
    have hj_er : j ∉ P.erase p₀ := fun h ↦ hjP (Finset.mem_of_mem_erase h)
    have hIcard : I.card = (2 - 1) * (n - 1) + 1 := by
      rw [Finset.card_insert_of_notMem hj_er, Finset.card_erase_of_mem hp₀P, hPcard]
      omega
    have hIne : I ≠ P := fun h ↦ hjP (h ▸ Finset.mem_insert_self j _)
    exact Or.inr ⟨I, hIcard, hIne, nmulFinset_mem_of_mem (Finset.mem_insert_self j _) hjrad⟩

/-- On `IccUnit 1`, `A_half = [0, 1/2]` is not a `(2, 2)`-absorbing `rad(0)`-hyperideal,
witnessed by `(0.6, 0.9, 0.9)`. -/
theorem A_half_not_isSAbsorbingDeltaZero (m : ℕ) [m.AtLeastTwo] :
    ¬ IsSAbsorbingDeltaZero (rad (IccUnit 1) m 2) 2 (by decide) (A_half m 2) := by
  intro hA
  let p6 : IccUnit 1 := IccUnit.ofReal 1 (3 / 5) (by norm_num) (by norm_num)
  let p9 : IccUnit 1 := IccUnit.ofReal 1 (9 / 10) (by norm_num) (by norm_num)
  let x : Fin (2 * (2 - 1) + 1) → IccUnit 1 := fun i ↦ if i.val = 0 then p6 else p9
  have hxmem : iterNmul (n := 2) 2 x ∈ A_half m 2 := by
    rw [mem_A_half, val_iterNmul_iccUnit, Fin.prod_univ_three]
    simp [x, p6, p9]
    norm_num
  rcases hA.elim hxmem with hpre | ⟨I, _, _, hI⟩
  · have hP : prefixFinset 2 2 = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      ext i; fin_cases i <;> decide
    rw [mem_A_half, val_nmulFinset_iccUnit, hP] at hpre
    have hne01 : (⟨0, by decide⟩ : Fin (2 * (2 - 1) + 1)) ≠ ⟨1, by decide⟩ := by decide
    rw [Finset.prod_pair hne01] at hpre
    simp [x, p6, p9] at hpre
    norm_num at hpre
  · rw [rad_apply, radical_bot_iccUnit_one, mem_bot] at hI
    have hpos : 0 < (nmulFinset (n := 2) I x).val := by
      rw [val_nmulFinset_iccUnit]
      refine Finset.prod_pos fun i _ ↦ ?_
      dsimp only [x]
      split_ifs <;> simp [p6, p9]
    rw [hI, IccUnit.val_zero_one] at hpos
    exact lt_irrefl _ hpos

end UnitIntervalExample

/-! ### Section 3: Arity Monotonicity, Case-1 Counterexample, and Sharp Repair -/

section MonotonicityAndCounterexample

/-- Direct proof that every `n`-ary `δ(0)`-hyperideal is a `(2, n)`-absorbing `δ(0)`-hyperideal.
-/
theorem IsDeltaZeroHyperideal.to_twoAbsorbing {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]
    {δ : HyperidealExpansion G m n} {A : NaryHyperideal G m n} (hA : IsDeltaZeroHyperideal δ A) :
    IsSAbsorbingDeltaZero δ 2 (by decide) A := by
  classical
  rw [isSAbsorbingDeltaZero_def]
  refine ⟨hA.ne_top, fun x hx ↦ ?_⟩
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let P := prefixFinset 2 n
  let Q := Finset.univ \ P
  have huniv : Q ∪ P = Finset.univ := by
    rw [Finset.union_comm]
    exact Finset.union_sdiff_of_subset (Finset.subset_univ P)
  have hprod : nmulBin (n := n) (nmulFinset (n := n) Q x) (nmulFinset (n := n) P x) ∈ A := by
    rw [← nmulFinset_disjUnion disjoint_sdiff_self_left,
      Finset.disjUnion_eq_union, huniv, nmulFinset_univ_eq_iterNmul]
    exact hx
  by_cases hQ : nmulFinset (n := n) Q x ∈ δ ⊥
  · right
    let i₀ : Fin (2 * (n - 1) + 1) := ⟨0, by omega⟩
    let j₀ : Fin (2 * (n - 1) + 1) := ⟨n, by omega⟩
    have hi₀P : i₀ ∈ P := by simp [P, i₀]
    have hi₀Q : i₀ ∉ Q := fun h ↦ (Finset.mem_sdiff.mp h).2 hi₀P
    have hPcard : P.card = n := by rw [card_prefixFinset 2 n]; omega
    have hQcard : Q.card = n - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin,
        hPcard]
      omega
    have hj₀Q : j₀ ∈ Q := by simp [Q, P, j₀]; omega
    refine ⟨insert i₀ Q, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi₀Q, hQcard]; omega
    · intro heq
      have hj₀P : j₀ ∈ P := by
        change j₀ ∈ prefixFinset 2 n
        rw [← heq]
        exact Finset.mem_insert_of_mem hj₀Q
      exact (Finset.mem_sdiff.mp hj₀Q).2 hj₀P
    · rw [nmulFinset_insert hi₀Q]
      exact NaryHyperideal.nmulBin_mem_right _ hQ
  · exact Or.inl (hA.mem_of_nmulBin_mem hprod hQ)

/-- Inductive step (`s → s + 1`): every `(s, n)`-absorbing `δ(0)`-hyperideal is an
`(s + 1, n)`-absorbing `δ(0)`-hyperideal. -/
theorem IsSAbsorbingDeltaZero.succ {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]
    {δ : HyperidealExpansion G m n} {s : ℕ} (hs : 1 ≤ s) {A : NaryHyperideal G m n}
    (hA : IsSAbsorbingDeltaZero δ s hs A) :
    IsSAbsorbingDeltaZero δ (s + 1) (by omega) A := by
  classical
  have hn : 2 ≤ n := NaryMonoidWithZero.two_le_n (G := G) (n := n)
  let M : ℕ := s * (n - 1) + 1
  let L : ℕ := (s + 1) * (n - 1) + 1
  let K : ℕ := (s - 1) * (n - 1) + 1
  have h1 : (s - 1) * (n - 1) + (n - 1) = s * (n - 1) := by
    conv_rhs => rw [show s = (s - 1) + 1 from (Nat.sub_add_cancel hs).symm, Nat.add_mul, one_mul]
  have hML : M ≤ L := Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) (Nat.le_succ s)) 1
  have hKM : K ≤ M - 1 := by dsimp [K, M]; omega
  have hL_eq : L = M + (n - 1) := by dsimp [L, M]; rw [Nat.succ_mul]; omega
  let e : Fin M ↪ Fin L := Fin.castLEEmb hML
  let lastIdx : Fin M := ⟨M - 1, by dsimp [M]; omega⟩
  let initM : Finset (Fin M) := Finset.univ.erase lastIdx
  let tail : Finset (Fin L) := Finset.univ.filter (fun j ↦ M - 1 ≤ j.val)
  let tail' : Finset (Fin L) := Finset.univ.filter (fun j ↦ M ≤ j.val)
  let mIdx : Fin L := ⟨M, by omega⟩
  have hdisj_tail : Disjoint (initM.map e) tail := by
    rw [Finset.disjoint_left]
    intro j hj hjt
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    have hi_ne : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
    have hlt : i.val < M - 1 := by
      have : i.val ≠ M - 1 := fun h ↦ hi_ne (Fin.ext h)
      have := i.isLt
      omega
    have hge : M - 1 ≤ i.val := (Finset.mem_filter.mp hjt).2
    omega
  have hunion_tail : initM.map e ∪ tail = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hlt : j.val < M - 1
    · left
      rw [Finset.mem_map]
      refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩,
        Fin.ext rfl⟩
      have := congrArg Fin.val h
      dsimp [lastIdx] at this
      omega
    · right
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have htail_card : tail.card = n := by
    let f : Fin n ↪ Fin L :=
      ⟨fun k ↦ ⟨(M - 1) + k.val, by have := k.isLt; omega⟩, fun a b hab ↦ by
        have hval : (M - 1) + a.val = (M - 1) + b.val := congrArg Fin.val hab
        exact Fin.ext (by omega)⟩
    have hmap : Finset.univ.map f = tail := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, tail, f]
      constructor
      · rintro ⟨k, rfl⟩
        exact Nat.le_add_right _ _
      · intro hge
        have hj := j.isLt
        exact ⟨⟨j.val - (M - 1), by omega⟩,
          Fin.ext (show (M - 1) + (j.val - (M - 1)) = j.val by omega)⟩
    rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have htail'_card : tail'.card = n - 1 := by
    let f : Fin (n - 1) ↪ Fin L :=
      ⟨fun k ↦ ⟨M + k.val, by have := k.isLt; omega⟩, fun a b hab ↦ by
        have hval : M + a.val = M + b.val := congrArg Fin.val hab
        exact Fin.ext (by omega)⟩
    have hmap : Finset.univ.map f = tail' := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, tail', f]
      constructor
      · rintro ⟨k, rfl⟩
        exact Nat.le_add_right _ _
      · intro hge
        have hj := j.isLt
        exact ⟨⟨j.val - M, by omega⟩, Fin.ext (show M + (j.val - M) = j.val by omega)⟩
    rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hmIdx_tail : mIdx ∈ tail := by simp [tail, mIdx]
  have hmIdx_tail' : mIdx ∈ tail' := by simp [tail', mIdx]
  have hmIdx_not_pre : mIdx ∉ prefixFinset (s + 1) n := by simp [mIdx, M]
  rw [isSAbsorbingDeltaZero_def]
  refine ⟨hA.ne_top, fun x hx ↦ ?_⟩
  let z : Fin M → G := fun i ↦ if i = lastIdx then nmulFinset (n := n) tail x else x (e i)
  have hz_iter : iterNmul (n := n) s z ∈ A := by
    rw [← nmulFinset_univ_eq_iterNmul, nmulFinset_erase (Finset.mem_univ lastIdx)]
    have hz_last : z lastIdx = nmulFinset (n := n) tail x := by simp [z]
    have hz_init : nmulFinset (n := n) initM z = nmulFinset (n := n) (initM.map e) x := by
      rw [nmulFinset_map]
      exact nmulFinset_congr rfl fun i hi ↦ by
        simp [z, (Finset.mem_erase.mp hi).1]
    rw [hz_last, hz_init, nmulBin_comm, ← nmulFinset_disjUnion hdisj_tail,
      Finset.disjUnion_eq_union, hunion_tail, nmulFinset_univ_eq_iterNmul]
    exact hx
  rcases hA.elim hz_iter with hpre | ⟨J, hJcard, _, hJmem⟩
  · left
    have hpre_map : nmulFinset (n := n) ((prefixFinset s n).map e) x ∈ A := by
      rw [nmulFinset_map]
      have hcongr : nmulFinset (n := n) (prefixFinset s n) (x ∘ e) =
          nmulFinset (n := n) (prefixFinset s n) z :=
        nmulFinset_congr rfl fun i hi ↦ by
          have hi_lt : i.val < K := mem_prefixFinset.mp hi
          have hi_ne : i ≠ lastIdx := fun h ↦ by
            have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
          simp [z, hi_ne]
      rwa [hcongr]
    have hsub : (prefixFinset s n).map e ⊆ prefixFinset (s + 1) n := by
      intro j hj
      rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      rw [mem_prefixFinset] at hi ⊢
      change i.val < M
      have : K ≤ M := Nat.le_trans hKM (Nat.sub_le M 1)
      exact Nat.lt_of_lt_of_le hi this
    rw [← Finset.union_sdiff_of_subset hsub,
      ← Finset.disjUnion_eq_union _ _ disjoint_sdiff_self_right,
      nmulFinset_disjUnion disjoint_sdiff_self_right]
    exact NaryHyperideal.nmulBin_mem_left hpre_map _
  · right
    by_cases hlast : lastIdx ∈ J
    · let J' := J.erase lastIdx
      have hdisj_J' : Disjoint (J'.map e) tail :=
        Finset.disjoint_left.mpr fun j hj ↦
          Finset.disjoint_left.mp hdisj_tail (by
            rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
            exact Finset.mem_map.mpr ⟨i, Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩, rfl⟩)
      let I := J'.map e ∪ tail
      refine ⟨I, ?_, ?_, ?_⟩
      · dsimp only [I]
        rw [Finset.card_union_of_disjoint hdisj_J', Finset.card_map,
          Finset.card_erase_of_mem hlast, hJcard, htail_card, Nat.add_sub_cancel s 1]
        omega
      · intro heq
        exact hmIdx_not_pre (heq ▸ Finset.mem_union_right _ hmIdx_tail)
      · have hJ'_eq : nmulFinset (n := n) (J'.map e) x = nmulFinset (n := n) J' z := by
          rw [nmulFinset_map]
          exact nmulFinset_congr rfl fun i hi ↦ by
            simp [z, (Finset.mem_erase.mp hi).1]
        have hz_last : nmulFinset (n := n) tail x = z lastIdx := by simp [z]
        dsimp only [I]
        rw [← Finset.disjUnion_eq_union _ _ hdisj_J', nmulFinset_disjUnion hdisj_J', hJ'_eq,
          hz_last, nmulBin_comm, ← nmulFinset_erase hlast]
        exact hJmem
    · have hdisj_J : Disjoint (J.map e) tail' := by
        rw [Finset.disjoint_left]
        intro j hj hjt
        rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
        have hlt : i.val < M := i.isLt
        have hge : M ≤ i.val := (Finset.mem_filter.mp hjt).2
        omega
      let I := J.map e ∪ tail'
      refine ⟨I, ?_, ?_, ?_⟩
      · dsimp only [I]
        rw [Finset.card_union_of_disjoint hdisj_J, Finset.card_map, hJcard, htail'_card,
          Nat.add_sub_cancel s 1]
        omega
      · intro heq
        exact hmIdx_not_pre (heq ▸ Finset.mem_union_right _ hmIdx_tail')
      · have hJ_eq : nmulFinset (n := n) (J.map e) x = nmulFinset (n := n) J z := by
          rw [nmulFinset_map]
          exact nmulFinset_congr rfl fun i hi ↦ by
            have hne : i ≠ lastIdx := fun h ↦ hlast (h ▸ hi)
            simp [z, hne]
        dsimp only [I]
        rw [← Finset.disjUnion_eq_union _ _ hdisj_J, nmulFinset_disjUnion hdisj_J, hJ_eq]
        exact NaryHyperideal.nmulBin_mem_left hJmem _

/-- Sharp monotone-arity repair: every `(s, n)`-absorbing `δ(0)`-hyperideal is a
`(k, n)`-absorbing `δ(0)`-hyperideal for all `s ≤ k`. -/
theorem IsSAbsorbingDeltaZero.of_le {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]
    {δ : HyperidealExpansion G m n} {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k)
    {A : NaryHyperideal G m n} (hA : IsSAbsorbingDeltaZero δ s hs A) :
    IsSAbsorbingDeltaZero δ k (le_trans hs hsk) A := by
  rcases Nat.exists_eq_add_of_le hsk with ⟨d, rfl⟩
  induction d with
  | zero => exact hA
  | succ d ih => exact (ih (Nat.le_add_right s d)).succ

/-- Strict-inequality variant of the sharp monotone-arity repair (`s < k`). -/
theorem IsSAbsorbingDeltaZero.of_lt {G : Type*} {m n : ℕ} [CommKrasnerMnHyperring G m n]
    {δ : HyperidealExpansion G m n} {s k : ℕ} (hs : 1 ≤ s) (hsk : s < k)
    {A : NaryHyperideal G m n} (hA : IsSAbsorbingDeltaZero δ s hs A) :
    IsSAbsorbingDeltaZero δ k (le_trans hs hsk.le) A :=
  hA.of_le hs hsk.le

private lemma mem_spanSingleton_discreteInt {m n : ℕ} [m.AtLeastTwo] [n.AtLeastTwo]
    (a z : ℤ) :
    (⟨z⟩ : DiscreteHyper ℤ) ∈ spanSingleton (m := m) (n := n) ⟨a⟩ ↔ a ∣ z := by
  rw [mem_spanSingleton]
  constructor
  · rintro ⟨⟨r⟩, hr⟩
    rw [DiscreteHyper.nmulBin_eq, ← DiscreteHyper.mk_mul] at hr
    exact ⟨r, (congrArg DiscreteHyper.val hr).symm.trans (mul_comm r a)⟩
  · rintro ⟨r, rfl⟩
    refine ⟨⟨r⟩, ?_⟩
    rw [DiscreteHyper.nmulBin_eq, ← DiscreteHyper.mk_mul]
    exact DiscreteHyper.ext (mul_comm r a)

private lemma val_nmulFinset_discreteInt {ι : Type*} {n : ℕ} [n.AtLeastTwo]
    (I : Finset ι) (x : ι → DiscreteHyper ℤ) :
    (nmulFinset (n := n) I x).val = ∏ i ∈ I, (x i).val := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    rw [nmulFinset_insert ha, DiscreteHyper.nmulBin_eq, DiscreteHyper.val_mul, ih,
      Finset.prod_insert ha]

private lemma prod_dvd_of_two_dvd {ι : Type*} (I : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ I, (2 : ℤ) ∣ f i) :
    (2 : ℤ) ^ I.card ∣ ∏ i ∈ I, f i := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
    exact mul_dvd_mul (hf a (Finset.mem_insert_self a I))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The hyperideal expansion `δ(I) = I ⊔ spanSingleton ⟨16⟩` on `DiscreteHyper ℤ`. -/
@[expose] noncomputable def int16Expansion (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    HyperidealExpansion (DiscreteHyper ℤ) m n where
  toFun I := I ⊔ spanSingleton ⟨16⟩
  le_apply' _ := le_sup_left
  mono' h := sup_le_sup_right h _

/-- Definitional unfolding of `int16Expansion`. -/
lemma int16Expansion_def (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    int16Expansion m n =
      ⟨fun I ↦ I ⊔ spanSingleton ⟨16⟩, fun _ ↦ le_sup_left, fun h ↦ sup_le_sup_right h _⟩ :=
  rfl

/-- Evaluation of `int16Expansion`. -/
@[simp, grind =] theorem int16Expansion_apply (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo]
    (I : NaryHyperideal (DiscreteHyper ℤ) m n) :
    int16Expansion m n I = I ⊔ spanSingleton ⟨16⟩ := rfl

/-- On `DiscreteHyper ℤ` with `n = 2` and `δ(I) = I ⊔ spanSingleton ⟨16⟩`, the hyperideal
`spanSingleton ⟨16⟩` is a `(4, 2)`-absorbing `δ(0)`-hyperideal. -/
theorem discreteInt_span16_isFourAbsorbingDeltaZero (m : ℕ) [m.AtLeastTwo] :
    IsSAbsorbingDeltaZero (int16Expansion m 2) 4 (by decide)
      (spanSingleton (m := m) (n := 2) (⟨16⟩ : DiscreteHyper ℤ)) := by
  rw [isSAbsorbingDeltaZero_def]
  refine ⟨ne_top_iff_one_notMem.mpr ?_, fun x hx ↦ ?_⟩
  · rw [show (1 : DiscreteHyper ℤ) = ⟨(1 : ℤ)⟩ from rfl, mem_spanSingleton_discreteInt]
    omega
  · have hx16 : (16 : ℤ) ∣ ∏ i : Fin (4 * (2 - 1) + 1), (x i).val := by
      rw [DiscreteHyper.iterNmul_eq, Fin.prod_ofFn] at hx
      exact (mem_spanSingleton_discreteInt 16 _).mp hx
    by_cases hall : ∀ i : Fin (4 * (2 - 1) + 1), (2 : ℤ) ∣ (x i).val
    · left
      rw [show nmulFinset (n := 2) (prefixFinset 4 2) x =
          ⟨(nmulFinset (n := 2) (prefixFinset 4 2) x).val⟩ from rfl,
        mem_spanSingleton_discreteInt, val_nmulFinset_discreteInt]
      have hpow := prod_dvd_of_two_dvd (prefixFinset 4 2) (fun i ↦ (x i).val) fun i _ ↦ hall i
      rw [card_prefixFinset 4 2] at hpow
      simpa [show (2 : ℤ) ^ ((4 - 1) * (2 - 1) + 1) = 16 by norm_num] using hpow
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      let a : ℤ := (x i).val
      have hcop2 : IsCoprime a (2 : ℤ) := ⟨1, -(a / 2), by omega⟩
      have hcop16 : IsCoprime a (16 : ℤ) := by
        simpa [show (2 : ℤ) ^ 4 = 16 by norm_num] using hcop2.pow_right (n := 4)
      have herase : (16 : ℤ) ∣ ∏ j ∈ Finset.univ.erase i, (x j).val := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (x j).val) (Finset.mem_univ i)] at hx16
        exact hcop16.symm.dvd_of_dvd_mul_left hx16
      have herase_mem : nmulFinset (n := 2) (Finset.univ.erase i) x ∈
          spanSingleton (m := m) (n := 2) (⟨16⟩ : DiscreteHyper ℤ) := by
        rw [show nmulFinset (n := 2) (Finset.univ.erase i) x =
            ⟨(nmulFinset (n := 2) (Finset.univ.erase i) x).val⟩ from rfl,
          mem_spanSingleton_discreteInt, val_nmulFinset_discreteInt]
        exact herase
      by_cases hi4 : i = ⟨4, by decide⟩
      · left
        have heq : Finset.univ.erase i = prefixFinset 4 2 := by
          subst hi4; ext j; fin_cases j <;> decide
        rwa [← heq]
      · right
        refine ⟨Finset.univ.erase i, ?_, ?_, ?_⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        · intro heq
          have h4_in : (⟨4, by decide⟩ : Fin (4 * (2 - 1) + 1)) ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hi4, Finset.mem_univ _⟩
          have h4_pre : (⟨4, by decide⟩ : Fin (4 * (2 - 1) + 1)) ∈ prefixFinset 4 2 :=
            heq ▸ h4_in
          simp at h4_pre
        · rw [int16Expansion_apply, bot_sup_eq]
          exact herase_mem

/-- On `DiscreteHyper ℤ` with `n = 2` and `δ(I) = I ⊔ spanSingleton ⟨16⟩`, `spanSingleton ⟨16⟩`
is not a `(3, 2)`-absorbing `δ(0)`-hyperideal, witnessed by `x = fun _ ↦ ⟨2⟩`. -/
theorem discreteInt_span16_not_threeAbsorbingDeltaZero (m : ℕ) [m.AtLeastTwo] :
    ¬ IsSAbsorbingDeltaZero (int16Expansion m 2) 3 (by decide)
      (spanSingleton (m := m) (n := 2) (⟨16⟩ : DiscreteHyper ℤ)) := by
  intro hA
  let x : Fin (3 * (2 - 1) + 1) → DiscreteHyper ℤ := fun _ ↦ ⟨2⟩
  have hxmem : iterNmul (n := 2) 3 x ∈
      spanSingleton (m := m) (n := 2) (⟨16⟩ : DiscreteHyper ℤ) := by
    rw [DiscreteHyper.iterNmul_eq, Fin.prod_ofFn]
    have hprod : (∏ _ : Fin (3 * (2 - 1) + 1), (2 : ℤ)) = 16 := by norm_num
    rw [show (⟨∏ i : Fin (3 * (2 - 1) + 1), (x i).val⟩ : DiscreteHyper ℤ) = ⟨16⟩ from
      DiscreteHyper.ext hprod]
    exact mem_spanSingleton_self _
  have hnot_card3 : ∀ I : Finset (Fin (3 * (2 - 1) + 1)),
      I.card = (3 - 1) * (2 - 1) + 1 →
      nmulFinset (n := 2) I x ∉ spanSingleton (m := m) (n := 2) (⟨16⟩ : DiscreteHyper ℤ) := by
    intro I hI hmem
    rw [show nmulFinset (n := 2) I x = ⟨(nmulFinset (n := 2) I x).val⟩ from rfl,
      mem_spanSingleton_discreteInt, val_nmulFinset_discreteInt] at hmem
    have hprod : (∏ i ∈ I, (x i).val) = 8 := by
      simp [x, hI]
    rw [hprod] at hmem
    omega
  rcases hA.elim hxmem with hpre | ⟨I, hI, _, hmem⟩
  · exact hnot_card3 (prefixFinset 3 2) (card_prefixFinset 3 2) hpre
  · rw [int16Expansion_apply, bot_sup_eq] at hmem
    exact hnot_card3 I hI hmem

/-- On `DiscreteHyper ℤ` with `n = 2` and `δ(I) = I ⊔ spanSingleton ⟨16⟩`, `spanSingleton ⟨16⟩`
is not a `2`-ary `δ(0)`-hyperideal, separating `(4, 2)`-absorbing `δ(0)`-hyperideals from
`n`-ary `δ(0)`-hyperideals. -/
theorem discreteInt_span16_not_isDeltaZeroHyperideal (m : ℕ) [m.AtLeastTwo] :
    ¬ IsDeltaZeroHyperideal (int16Expansion m 2)
      (spanSingleton (m := m) (n := 2) (⟨16⟩ : DiscreteHyper ℤ)) :=
  fun h ↦ discreteInt_span16_not_threeAbsorbingDeltaZero m (h.isSAbsorbingDeltaZero 3 (by decide))

/-- Counterexample showing that `(s, n)`-absorbing `δ(0)`-hyperideals need not be
`(k, n)`-absorbing `δ(0)`-hyperideals under the literal condition `k > n` when `n < k < s`
(`n = 2`, `k = 3`, `s = 4`). -/
theorem counterexample_absorbingDeltaZero_gt_arity (m : ℕ) [m.AtLeastTwo] :
    ∃ (G : Type) (_ : CommKrasnerMnHyperring G m 2)
      (δ : HyperidealExpansion G m 2) (A : NaryHyperideal G m 2),
      IsSAbsorbingDeltaZero δ 4 (by decide) A ∧
        ¬ IsSAbsorbingDeltaZero δ 3 (by decide) A :=
  ⟨DiscreteHyper ℤ, inferInstance, int16Expansion m 2, spanSingleton ⟨16⟩,
    discreteInt_span16_isFourAbsorbingDeltaZero m,
    discreteInt_span16_not_threeAbsorbingDeltaZero m⟩

end MonotonicityAndCounterexample

end Papers.arxiv_2405_01294

end
