module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MinEntropy
public import Papers.arxiv_2411_03296.Defs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subcube-Like Rectangles, Variable-Arity Trees, and Cleanup (`lem:wlog`, `lem:wlog-like`)

This module formalizes subcubes, `γ`-density, `γ`-subcube-like rectangles, variable-arity
Kraft-valid communication trees, and the cleanup truncation lemma (`arXiv:2411.03296`,
Sections 5.1–5.2):

## Main definitions

* `Papers.arxiv_2411_03296.IsSubcube`: subcubes of `{0, 1}^ι` fixed on a coordinate set `I`.
* `Papers.arxiv_2411_03296.IsGammaDense`: `γ`-dense subsets of `{0, 1}^ι` on a coordinate set `F`.
* `Papers.arxiv_2411_03296.IsGammaSubcubeLike`: `γ`-subcube-like rectangles `X × Y`
  w.r.t. `(I, J)`.
* `Papers.arxiv_2411_03296.VarProtocol`: variable-arity communication protocol trees
  (`main.tex:676, 875`).
* `Papers.arxiv_2411_03296.SubcubeLikeTree`: a `γ`-subcube-like communication tree with monotone
  fixed coordinate sets and optional `abort` (`⊥`).

## Main results

* `Papers.arxiv_2411_03296.isGammaDense_iff_minEntropy`: equivalence with
  `Cslib.Probability.PMF.minEntropy`.
* `Papers.arxiv_2411_03296.isGammaDense_of_subcube`: subcubes are `1`-dense on unfixed bits.
* `Papers.arxiv_2411_03296.SubcubeLikeTree.sum_leafCodim_sub_bitCost_le`: Gibbs–Kraft expected
  codimension inequality (`main.tex:693-696`).
* `Papers.arxiv_2411_03296.SubcubeLikeTree.subcubeLike_cleanup`: cleanup lemma (`lem:wlog` and
  `lem:wlog-like`).
* `Papers.arxiv_2411_03296.merged_bot_leaf_not_subcube`: compiling Formalization Note witness for
  `main.tex:698`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability
open scoped BigOperators ENNReal

/-! ### 1. Subcubes, `γ`-density, and `γ`-subcube-like rectangles -/

section SubcubeAndDensity

variable {ι ιA ιB : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB]

/-- A subset `X ⊆ {0, 1}^ι` is a **subcube** fixed on `I ⊆ ι` if `X = {x | ∀ i ∈ I, x i = a i}`
for some partial assignment `a`. -/
@[expose] def IsSubcube (X : Finset (ι → Bool)) (I : Finset ι) : Prop :=
  ∃ a : ι → Bool, X = Finset.univ.filter fun x => ∀ i ∈ I, x i = a i

/-- A subset `X ⊆ {0, 1}^ι` is **fixed** on `I ⊆ ι` if all `x ∈ X` agree on every `i ∈ I`. -/
@[expose] def IsFixedOn (X : Finset (ι → Bool)) (I : Finset ι) : Prop :=
  ∃ a : ι → Bool, ∀ x ∈ X, ∀ i ∈ I, x i = a i

/-- A nonempty subset `X ⊆ {0, 1}^ι` is **`γ`-dense** on `F ⊆ ι` if for every subset `J ⊆ F` and
every assignment `a : ι → Bool`, at most a `2 ^ (-γ * |J|)` fraction of `X` agrees with `a` on `J`.
Equivalently, `H_∞(X_J) ≥ γ * |J|` for every `J ⊆ F` (`main.tex:761-764`). -/
@[expose] def IsGammaDense (γ : ℝ) (X : Finset (ι → Bool)) (F : Finset ι) : Prop :=
  X.Nonempty ∧
    ∀ J ⊆ F, ∀ a : ι → Bool,
      ((X.filter fun x => ∀ i ∈ J, x i = a i).card : ℝ) ≤
        (X.card : ℝ) * (2 : ℝ) ^ (-(γ * (J.card : ℝ)))

theorem isGammaDense_iff {γ : ℝ} {X : Finset (ι → Bool)} {F : Finset ι} :
    IsGammaDense γ X F ↔
      X.Nonempty ∧
        ∀ J ⊆ F, ∀ a : ι → Bool,
          ((X.filter fun x => ∀ i ∈ J, x i = a i).card : ℝ) ≤
            (X.card : ℝ) * (2 : ℝ) ^ (-(γ * (J.card : ℝ))) := Iff.rfl

/-- Equivalence between `IsGammaDense` and `Cslib.Probability.PMF.minEntropy ≥ γ * |J|` on every
subset `J ⊆ F`. -/
theorem isGammaDense_iff_minEntropy {γ : ℝ} {X : Finset (ι → Bool)} (hX : X.Nonempty)
    {F : Finset ι} :
    IsGammaDense γ X F ↔
      ∀ (J : Finset ι), J ⊆ F →
        γ * (J.card : ℝ) ≤
          Cslib.Probability.PMF.minEntropy
            ((Cslib.Probability.PMF.uniformOfFinset X hX).map fun x (i : J) => x i) := by
  classical
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hmass_gen : ∀ (J : Finset ι) (b : J → Bool) (a₀ : ι → Bool),
      (∀ i (hi : i ∈ J), a₀ i = b ⟨i, hi⟩) →
      (((Cslib.Probability.PMF.uniformOfFinset X hX).map fun x (i : J) => x i) b).toReal =
        ((X.filter fun x => ∀ i ∈ J, x i = a₀ i).card : ℝ) / (X.card : ℝ) := by
    intro J b a₀ ha₀
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
    have h1 :
        ∑ x : ι → Bool,
          (if b = fun i : J => x i then
            Cslib.Probability.PMF.uniformOfFinset X hX x else 0).toReal =
        ∑ x ∈ X.filter (fun x => ∀ i ∈ J, x i = a₀ i), (X.card : ℝ)⁻¹ := by
      rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ X)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hiff : (b = fun i : J => x i) ↔ ∀ i ∈ J, x i = a₀ i := by
          constructor
          · intro hb i hi
            have := congrFun hb ⟨i, hi⟩
            rw [ha₀ i hi, this]
          · intro hall
            funext ⟨i, hi⟩
            rw [← ha₀ i hi, hall i hi]
        by_cases hcond : ∀ i ∈ J, x i = a₀ i
        · simp only [hiff.mpr hcond, ↓reduceIte]
          rw [Cslib.Probability.PMF.uniformOfFinset_apply]
          simp only [hx, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          split_ifs
          rfl
        · simp [mt hiff.mp hcond, hcond]
      · intro x _ hx
        split_ifs
        · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hx]
        · exact ENNReal.toReal_zero
    convert h1.trans (by rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv])
  constructor
  · rintro ⟨_, hd⟩ J hJF
    rw [Cslib.Probability.PMF.le_minEntropy_iff]
    intro b
    let a₀ : ι → Bool := fun i => if hi : i ∈ J then b ⟨i, hi⟩ else false
    rw [hmass_gen J b a₀ (fun i hi => by simp [a₀, hi]), div_le_iff₀ hXpos, mul_comm]
    exact hd J hJF a₀
  · intro h
    refine ⟨hX, fun J hJF a₀ => ?_⟩
    have hmin := (Cslib.Probability.PMF.le_minEntropy_iff _).mp (h J hJF) (fun i : J => a₀ i)
    rw [hmass_gen J (fun i : J => a₀ i) a₀ (fun _ _ => rfl), div_le_iff₀ hXpos, mul_comm] at hmin
    exact hmin

/-- Cardinality of a subcube fixed on `I ⊆ ι` is `2 ^ (|ι| - |I|)`. -/
theorem card_subcube_eq {X : Finset (ι → Bool)} {I : Finset ι} (hX : IsSubcube X I) :
    X.card = 2 ^ (Fintype.card ι - I.card) := by
  obtain ⟨a, rfl⟩ := hX
  let e : {x : ι → Bool // ∀ i ∈ I, x i = a i} ≃ ({i : ι // i ∉ I} → Bool) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun y =>
        ⟨fun i => if hi : i ∈ I then a i else y ⟨i, hi⟩, fun i hi => by simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ => by
        ext i
        dsimp
        split_ifs with hi
        · exact (hx i hi).symm
        · rfl
      right_inv := fun y => by
        funext ⟨i, hi⟩
        simp [hi] }
  have h1 : (Finset.univ.filter fun x : ι → Bool => ∀ i ∈ I, x i = a i).card =
      Fintype.card {x : ι → Bool // ∀ i ∈ I, x i = a i} := by
    rw [← Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Finset.card_eq_sum_ones]
  have hcard : Fintype.card {i : ι // i ∈ I} = I.card := Fintype.card_coe I
  rw [show ∑ _ ∈ I, 1 = I.card from (Finset.card_eq_sum_ones I).symm, hcard]

/-- Every subcube fixed on `I` is `γ`-dense on `Iᶜ` for any `γ ≤ 1`. -/
theorem isGammaDense_of_subcube {X : Finset (ι → Bool)} {I : Finset ι} (hX : IsSubcube X I)
    {γ : ℝ} (hγ : γ ≤ 1) :
    IsGammaDense γ X Iᶜ := by
  have hcardX := card_subcube_eq hX
  have hne : X.Nonempty := Finset.card_pos.mp (by rw [hcardX]; positivity)
  obtain ⟨a, rfl⟩ := hX
  refine ⟨hne, fun J hJ b => ?_⟩
  have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun i hiI hiJ =>
    (Finset.mem_compl.mp (hJ hiJ)) hiI
  let c : ι → Bool := fun i => if i ∈ I then a i else b i
  have hfilt :
      (Finset.univ.filter fun x : ι → Bool => ∀ i ∈ I, x i = a i).filter
        (fun x => ∀ i ∈ J, x i = b i) =
      Finset.univ.filter fun x : ι → Bool => ∀ i ∈ I ∪ J, x i = c i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hI, hJ'⟩ i (hi | hi)
      · simp [c, hi, hI i hi]
      · have hiI : i ∉ I := fun h => Finset.disjoint_left.mp hdisj h hi
        simp [c, hiI, hJ' i hi]
    · intro hIJ
      refine ⟨fun i hi => by simpa [c, hi] using hIJ i (Or.inl hi), fun i hi => ?_⟩
      have hiI : i ∉ I := fun h => Finset.disjoint_left.mp hdisj h hi
      simpa [c, hiI] using hIJ i (Or.inr hi)
  rw [hfilt, card_subcube_eq ⟨c, rfl⟩, hcardX, Finset.card_union_of_disjoint hdisj]
  have hIJ_le : I.card + J.card ≤ Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hsub_eq : Fintype.card ι - I.card = (Fintype.card ι - (I.card + J.card)) + J.card := by omega
  have hpow : (2 : ℝ) ^ (Fintype.card ι - (I.card + J.card)) =
      (2 : ℝ) ^ (Fintype.card ι - I.card) * (2 : ℝ) ^ (-(J.card : ℝ)) := by
    rw [hsub_eq, pow_add, mul_assoc, ← Real.rpow_natCast (2 : ℝ) J.card,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, mul_one]
  push_cast
  rw [hpow]
  gcongr
  · norm_num
  · have : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
    nlinarith

omit [DecidableEq ι] in
/-- Any set `X` fixed on `I` has size at most `2 ^ (|ι| - |I|)`. -/
theorem card_le_of_isFixedOn {X : Finset (ι → Bool)} {I : Finset ι} (hX : IsFixedOn X I) :
    X.card ≤ 2 ^ (Fintype.card ι - I.card) := by
  classical
  obtain ⟨a, ha⟩ := hX
  have hsub : X ⊆ Finset.univ.filter fun x : ι → Bool => ∀ i ∈ I, x i = a i :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha x hx⟩
  exact (Finset.card_le_card hsub).trans (card_subcube_eq ⟨a, rfl⟩).le

/-- A rectangle `X × Y` is **`γ`-subcube-like** w.r.t. `(I, J)` (`defn:struc rec`,
`main.tex:767-774`) if `X` is fixed on `I` and `γ`-dense on `Iᶜ`, and `Y` is fixed on `J` and
`γ`-dense on `Jᶜ`. -/
structure IsGammaSubcubeLike (γ : ℝ) (X : Finset (ιA → Bool)) (Y : Finset (ιB → Bool))
    (I : Finset ιA) (J : Finset ιB) : Prop where
  fixedX : IsFixedOn X I
  denseX : IsGammaDense γ X Iᶜ
  fixedY : IsFixedOn Y J
  denseY : IsGammaDense γ Y Jᶜ

/-- Every nonempty subcube rectangle is `γ`-subcube-like for any `γ ≤ 1`. -/
theorem isGammaSubcubeLike_of_subcube {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (hX : IsSubcube X I) (hY : IsSubcube Y J)
    {γ : ℝ} (hγ : γ ≤ 1) :
    IsGammaSubcubeLike γ X Y I J :=
  { fixedX := by obtain ⟨a, rfl⟩ := hX; exact ⟨a, fun x hx => (Finset.mem_filter.mp hx).2⟩
    denseX := isGammaDense_of_subcube hX hγ
    fixedY := by obtain ⟨b, rfl⟩ := hY; exact ⟨b, fun y hy => (Finset.mem_filter.mp hy).2⟩
    denseY := isGammaDense_of_subcube hY hγ }

/-- The uniform probability of a `γ`-subcube-like rectangle is at most `2 ^ (-codim)`. -/
theorem rect_card_le_pow_codim {γ : ℝ} {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (h : IsGammaSubcubeLike γ X Y I J) :
    ((X.card * Y.card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (Fintype.card ιA + Fintype.card ιB) *
        (2 : ℝ) ^ (-((I.card + J.card : ℕ) : ℝ)) := by
  have hX := card_le_of_isFixedOn h.fixedX
  have hY := card_le_of_isFixedOn h.fixedY
  have hI : I.card ≤ Fintype.card ιA := Finset.card_le_univ I
  have hJ : J.card ≤ Fintype.card ιB := Finset.card_le_univ J
  have hnat : X.card * Y.card ≤ 2 ^ (Fintype.card ιA - I.card) * 2 ^ (Fintype.card ιB - J.card) :=
    Nat.mul_le_mul hX hY
  have hreal : ((X.card * Y.card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (Fintype.card ιA - I.card) * (2 : ℝ) ^ (Fintype.card ιB - J.card) := by
    exact_mod_cast hnat
  refine hreal.trans (le_of_eq ?_)
  rw [← pow_add, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (2 : ℝ),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub hI, Nat.cast_sub hJ]
  ring

end SubcubeAndDensity

/-! ### 2. Variable-arity communication trees and cleanup (`lem:wlog`, `lem:wlog-like`) -/

section VarProtocols

/-- Variable-arity two-party deterministic communication protocol tree (`main.tex:671-676, 875`),
where each internal node sends a message in `Fin k` of bit length `len m`. -/
inductive VarProtocol (X Y O : Type*) where
  | output (z : O)
  | alice {k : ℕ} (msg : X → Fin k) (len : Fin k → ℕ) (next : Fin k → VarProtocol X Y O)
  | bob {k : ℕ} (msg : Y → Fin k) (len : Fin k → ℕ) (next : Fin k → VarProtocol X Y O)

namespace VarProtocol

variable {X Y O : Type*}

/-- Output produced by running a `VarProtocol` on input `(x, y)`. -/
@[expose] def run : VarProtocol X Y O → X → Y → O
  | .output z, _, _ => z
  | .alice msg _ next, x, y => (next (msg x)).run x y
  | .bob msg _ next, x, y => (next (msg y)).run x y

/-- Total bits sent along the execution on `(x, y)`. -/
@[expose] def bitCost : VarProtocol X Y O → X → Y → ℕ
  | .output _, _, _ => 0
  | .alice msg len next, x, y => len (msg x) + (next (msg x)).bitCost x y
  | .bob msg len next, x, y => len (msg y) + (next (msg y)).bitCost x y

@[simp]
theorem bitCost_output (z : O) (x : X) (y : Y) :
    (VarProtocol.output (X := X) (Y := Y) z).bitCost x y = 0 := rfl

@[simp]
theorem bitCost_alice {k : ℕ} (msg : X → Fin k) (len : Fin k → ℕ)
    (next : Fin k → VarProtocol X Y O) (x : X) (y : Y) :
    (VarProtocol.alice msg len next).bitCost x y = len (msg x) + (next (msg x)).bitCost x y := rfl

@[simp]
theorem bitCost_bob {k : ℕ} (msg : Y → Fin k) (len : Fin k → ℕ)
    (next : Fin k → VarProtocol X Y O) (x : X) (y : Y) :
    (VarProtocol.bob msg len next).bitCost x y = len (msg y) + (next (msg y)).bitCost x y := rfl

/-- Worst-case communication cost `|Π|` (maximum total bit length of any root-to-leaf path). -/
@[expose] def maxCost : VarProtocol X Y O → ℕ
  | .output _ => 0
  | .alice (k := k) _ len next =>
      Finset.univ.sup fun m : Fin k => len m + (next m).maxCost
  | .bob (k := k) _ len next =>
      Finset.univ.sup fun m : Fin k => len m + (next m).maxCost

@[simp]
theorem maxCost_output (z : O) :
    (VarProtocol.output (X := X) (Y := Y) z).maxCost = 0 := rfl

@[simp]
theorem maxCost_alice {k : ℕ} (msg : X → Fin k) (len : Fin k → ℕ)
    (next : Fin k → VarProtocol X Y O) :
    (VarProtocol.alice msg len next).maxCost =
      Finset.univ.sup fun m : Fin k => len m + (next m).maxCost := rfl

@[simp]
theorem maxCost_bob {k : ℕ} (msg : Y → Fin k) (len : Fin k → ℕ)
    (next : Fin k → VarProtocol X Y O) :
    (VarProtocol.bob msg len next).maxCost =
      Finset.univ.sup fun m : Fin k => len m + (next m).maxCost := rfl

theorem bitCost_le_maxCost : ∀ (p : VarProtocol X Y O) (x : X) (y : Y), p.bitCost x y ≤ p.maxCost
  | .output _, _, _ => le_rfl
  | .alice msg len next, x, y => by
    simp only [bitCost, maxCost]
    exact (Nat.add_le_add_left (bitCost_le_maxCost (next (msg x)) x y) _).trans
      (Finset.le_sup (f := fun m => len m + (next m).maxCost) (Finset.mem_univ (msg x)))
  | .bob msg len next, x, y => by
    simp only [bitCost, maxCost]
    exact (Nat.add_le_add_left (bitCost_le_maxCost (next (msg y)) x y) _).trans
      (Finset.le_sup (f := fun m => len m + (next m).maxCost) (Finset.mem_univ (msg y)))

/-- Every node's message lengths satisfy Kraft's inequality `∑ m, 2^{-len m} ≤ 1` (e.g., prefix-free
or Huffman encodings). -/
@[expose] def IsKraft : VarProtocol X Y O → Prop
  | .output _ => True
  | .alice (k := k) _ len next =>
      (∑ m : Fin k, (2 : ℝ) ^ (-(len m : ℝ))) ≤ 1 ∧ ∀ m, (next m).IsKraft
  | .bob (k := k) _ len next =>
      (∑ m : Fin k, (2 : ℝ) ^ (-(len m : ℝ))) ≤ 1 ∧ ∀ m, (next m).IsKraft

@[simp]
theorem isKraft_output (z : O) :
    (VarProtocol.output (X := X) (Y := Y) z).IsKraft := trivial

theorem isKraft_alice_iff {k : ℕ} (msg : X → Fin k) (len : Fin k → ℕ)
    (next : Fin k → VarProtocol X Y O) :
    (VarProtocol.alice msg len next).IsKraft ↔
      (∑ m : Fin k, (2 : ℝ) ^ (-(len m : ℝ))) ≤ 1 ∧ ∀ m, (next m).IsKraft := Iff.rfl

theorem isKraft_bob_iff {k : ℕ} (msg : Y → Fin k) (len : Fin k → ℕ)
    (next : Fin k → VarProtocol X Y O) :
    (VarProtocol.bob msg len next).IsKraft ↔
      (∑ m : Fin k, (2 : ℝ) ^ (-(len m : ℝ))) ≤ 1 ∧ ∀ m, (next m).IsKraft := Iff.rfl

/-- Embed any binary `Cslib.Communication.Protocol` into `VarProtocol` with `1`-bit messages. -/
def ofProtocol : Protocol X Y O → VarProtocol X Y O
  | .output z => .output z
  | .alice s p₀ p₁ =>
      .alice (k := 2) (fun x => if s x then 1 else 0) (fun _ => 1)
        (fun m => if m = 0 then ofProtocol p₀ else ofProtocol p₁)
  | .bob s p₀ p₁ =>
      .bob (k := 2) (fun y => if s y then 1 else 0) (fun _ => 1)
        (fun m => if m = 0 then ofProtocol p₀ else ofProtocol p₁)

theorem run_ofProtocol (p : Protocol X Y O) (x : X) (y : Y) :
    (ofProtocol p).run x y = p.run x y := by
  induction p with
  | output z => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    cases h : s x <;> simp [ofProtocol, run, Protocol.run, h, ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    cases h : s y <;> simp [ofProtocol, run, Protocol.run, h, ih₀, ih₁]

theorem maxCost_ofProtocol (p : Protocol X Y O) : (ofProtocol p).maxCost = p.depth := by
  have hsup2 : ∀ f : Fin 2 → ℕ, Finset.univ.sup f = max (f 0) (f 1) := by
    intro f
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup (Finset.mem_univ (0 : Fin 2)))
        (Finset.le_sup (Finset.mem_univ (1 : Fin 2)))
  induction p with
  | output z => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    simp only [ofProtocol, maxCost, Protocol.depth, hsup2]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ih₀, ih₁]
    omega
  | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [ofProtocol, maxCost, Protocol.depth, hsup2]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ih₀, ih₁]
    omega

theorem isKraft_ofProtocol (p : Protocol X Y O) : (ofProtocol p).IsKraft := by
  induction p with
  | output _ => trivial
  | alice _ _ _ ih₀ ih₁ =>
    refine ⟨?_, fun m => by fin_cases m <;> simpa using ‹_›⟩
    rw [Fin.sum_univ_two]
    norm_num
  | bob _ _ _ ih₀ ih₁ =>
    refine ⟨?_, fun m => by fin_cases m <;> simpa using ‹_›⟩
    rw [Fin.sum_univ_two]
    norm_num

end VarProtocol

/-- A `γ`-subcube-like communication tree (`main.tex:767-776`) over `{0, 1}^{ιA} × {0, 1}^{ιB}`
with optional abort (`Option O`, where `none` denotes `⊥`): every non-`none` node carries a
`γ`-subcube-like rectangle `(X, Y, I, J)` whose fixed coordinate sets grow monotonically along
every root-to-leaf path, and whenever Alice moves only `I` grows (and when Bob moves only `J`
grows). -/
inductive SubcubeLikeTree {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (γ : ℝ) (O : Type*) :
    Finset (ιA → Bool) → Finset (ιB → Bool) → Finset ιA → Finset ιB → Type _ where
  | abort {X Y I J} : SubcubeLikeTree γ O X Y I J
  | output {X Y I J} (z : O) (h : IsGammaSubcubeLike γ X Y I J) :
      SubcubeLikeTree γ O X Y I J
  | alice {X Y I J} {k : ℕ} (msg : (ιA → Bool) → Fin k) (len : Fin k → ℕ)
      (hnode : IsGammaSubcubeLike γ X Y I J)
      (I' : Fin k → Finset ιA)
      (hmono : ∀ m, I ⊆ I' m)
      (next : ∀ m : Fin k,
        SubcubeLikeTree γ O (X.filter fun x => msg x = m) Y (I' m) J) :
      SubcubeLikeTree γ O X Y I J
  | bob {X Y I J} {k : ℕ} (msg : (ιB → Bool) → Fin k) (len : Fin k → ℕ)
      (hnode : IsGammaSubcubeLike γ X Y I J)
      (J' : Fin k → Finset ιB)
      (hmono : ∀ m, J ⊆ J' m)
      (next : ∀ m : Fin k,
        SubcubeLikeTree γ O X (Y.filter fun y => msg y = m) I (J' m)) :
      SubcubeLikeTree γ O X Y I J

namespace SubcubeLikeTree

variable {ιA ιB O : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {γ : ℝ}

/-- Underlying output `Option O` (`none` = `⊥`). -/
@[expose] def run {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} :
    SubcubeLikeTree γ O X Y I J → (ιA → Bool) → (ιB → Bool) → Option O
  | .abort, _, _ => none
  | .output z _, _, _ => some z
  | .alice msg _ _ _ _ next, x, y => (next (msg x)).run x y
  | .bob msg _ _ _ _ next, x, y => (next (msg y)).run x y

@[simp]
theorem run_abort {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} (x : ιA → Bool) (y : ιB → Bool) :
    (SubcubeLikeTree.abort (γ := γ) (O := O) (X := X) (Y := Y) (I := I) (J := J)).run x y =
      none := rfl

@[simp]
theorem run_output {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} (z : O) (h : IsGammaSubcubeLike γ X Y I J) (x : ιA → Bool) (y : ιB → Bool) :
    (SubcubeLikeTree.output z h).run x y = some z := rfl

@[simp]
theorem run_alice {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} {k : ℕ} (msg : (ιA → Bool) → Fin k) (len : Fin k → ℕ)
    (hnode : IsGammaSubcubeLike γ X Y I J) (I' : Fin k → Finset ιA) (hmono : ∀ m, I ⊆ I' m)
    (next : ∀ m : Fin k, SubcubeLikeTree γ O (X.filter fun x => msg x = m) Y (I' m) J)
    (x : ιA → Bool) (y : ιB → Bool) :
    (SubcubeLikeTree.alice msg len hnode I' hmono next).run x y = (next (msg x)).run x y := rfl

@[simp]
theorem run_bob {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} {k : ℕ} (msg : (ιB → Bool) → Fin k) (len : Fin k → ℕ)
    (hnode : IsGammaSubcubeLike γ X Y I J) (J' : Fin k → Finset ιB) (hmono : ∀ m, J ⊆ J' m)
    (next : ∀ m : Fin k, SubcubeLikeTree γ O X (Y.filter fun y => msg y = m) I (J' m))
    (x : ιA → Bool) (y : ιB → Bool) :
    (SubcubeLikeTree.bob msg len hnode J' hmono next).run x y = (next (msg y)).run x y := rfl

/-- Underlying `VarProtocol`. -/
@[expose] def toVarProtocol {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} :
    SubcubeLikeTree γ O X Y I J → VarProtocol (ιA → Bool) (ιB → Bool) (Option O)
  | .abort => .output none
  | .output z _ => .output (some z)
  | .alice msg len _ _ _ next => .alice msg len fun m => (next m).toVarProtocol
  | .bob msg len _ _ _ next => .bob msg len fun m => (next m).toVarProtocol

@[simp]
theorem toVarProtocol_abort {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} :
    (SubcubeLikeTree.abort (γ := γ) (O := O) (X := X) (Y := Y) (I := I) (J := J)).toVarProtocol =
      .output none := rfl

@[simp]
theorem toVarProtocol_output {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} (z : O) (h : IsGammaSubcubeLike γ X Y I J) :
    (SubcubeLikeTree.output z h).toVarProtocol = .output (some z) := rfl

@[simp]
theorem toVarProtocol_alice {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} {k : ℕ} (msg : (ιA → Bool) → Fin k) (len : Fin k → ℕ)
    (hnode : IsGammaSubcubeLike γ X Y I J) (I' : Fin k → Finset ιA) (hmono : ∀ m, I ⊆ I' m)
    (next : ∀ m : Fin k, SubcubeLikeTree γ O (X.filter fun x => msg x = m) Y (I' m) J) :
    (SubcubeLikeTree.alice msg len hnode I' hmono next).toVarProtocol =
      .alice msg len fun m => (next m).toVarProtocol := rfl

@[simp]
theorem toVarProtocol_bob {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} {k : ℕ} (msg : (ιB → Bool) → Fin k) (len : Fin k → ℕ)
    (hnode : IsGammaSubcubeLike γ X Y I J) (J' : Fin k → Finset ιB) (hmono : ∀ m, J ⊆ J' m)
    (next : ∀ m : Fin k, SubcubeLikeTree γ O X (Y.filter fun y => msg y = m) I (J' m)) :
    (SubcubeLikeTree.bob msg len hnode J' hmono next).toVarProtocol =
      .bob msg len fun m => (next m).toVarProtocol := rfl

theorem run_toVarProtocol {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} (T : SubcubeLikeTree γ O X Y I J) (x : ιA → Bool)
    (y : ιB → Bool) : T.toVarProtocol.run x y = T.run x y := by
  induction T with
  | abort => rfl
  | output _ _ => rfl
  | alice _ _ _ _ _ _ ih => exact ih _
  | bob _ _ _ _ _ _ ih => exact ih _

/-- Leaf codimension `|I| + |J|` reached on input `(x, y)`. -/
@[expose] def leafCodim {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} :
    SubcubeLikeTree γ O X Y I J → (ιA → Bool) → (ιB → Bool) → ℕ
  | .abort, _, _ => I.card + J.card
  | .output _ _, _, _ => I.card + J.card
  | .alice msg _ _ _ _ next, x, y => (next (msg x)).leafCodim x y
  | .bob msg _ _ _ _ next, x, y => (next (msg y)).leafCodim x y

/-- Truncate a `SubcubeLikeTree` to `abort` (`⊥`) whenever a node has codimension exceeding `K`
(`lem:wlog` / `lem:wlog-like` cleanup, `main.tex:698`). -/
def truncateCodim (K : ℕ) {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA}
    {J : Finset ιB} :
    SubcubeLikeTree γ O X Y I J → SubcubeLikeTree γ O X Y I J
  | .abort => .abort
  | .output z h => if I.card + J.card ≤ K then .output z h else .abort
  | .alice msg len hnode I' hmono next =>
      if I.card + J.card ≤ K then
        .alice msg len hnode I' hmono fun m => (next m).truncateCodim K
      else .abort
  | .bob msg len hnode J' hmono next =>
      if I.card + J.card ≤ K then
        .bob msg len hnode J' hmono fun m => (next m).truncateCodim K
      else .abort

/-- Every non-`abort` node of `T` has codimension at most `K`. -/
@[expose] def AllNodesCodimLe (K : ℕ) {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} : SubcubeLikeTree γ O X Y I J → Prop
  | .abort => True
  | .output _ _ => I.card + J.card ≤ K
  | .alice _ _ _ _ _ next => I.card + J.card ≤ K ∧ ∀ m, (next m).AllNodesCodimLe K
  | .bob _ _ _ _ _ next => I.card + J.card ≤ K ∧ ∀ m, (next m).AllNodesCodimLe K

theorem allNodesCodimLe_truncateCodim (K : ℕ) {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (T : SubcubeLikeTree γ O X Y I J) :
    (T.truncateCodim K).AllNodesCodimLe K := by
  induction T with
  | abort => trivial
  | output z h =>
    unfold truncateCodim
    split_ifs with hK
    · exact hK
    · trivial
  | alice _ _ _ _ _ _ ih =>
    unfold truncateCodim
    split_ifs with hK
    · exact ⟨hK, fun m => ih m⟩
    · trivial
  | bob _ _ _ _ _ _ ih =>
    unfold truncateCodim
    split_ifs with hK
    · exact ⟨hK, fun m => ih m⟩
    · trivial

theorem run_truncateCodim_eq_of_le {K : ℕ} {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (T : SubcubeLikeTree γ O X Y I J)
    {x : ιA → Bool} {y : ιB → Bool} (hcod : T.leafCodim x y ≤ K) :
    (T.truncateCodim K).run x y = T.run x y := by
  induction T with
  | abort => rfl
  | output z h =>
    simp only [leafCodim] at hcod
    simp [truncateCodim, hcod, run]
  | @alice X Y I J _ msg len hnode I' hmono next ih =>
    simp only [leafCodim] at hcod
    have hcur : I.card + J.card ≤ (next (msg x)).leafCodim x y := by
      have hmono_leaf : ∀ {X' : Finset (ιA → Bool)} {Y' : Finset (ιB → Bool)}
          {I₁ : Finset ιA} {J₁ : Finset ιB} (S : SubcubeLikeTree γ O X' Y' I₁ J₁),
          I₁.card + J₁.card ≤ S.leafCodim x y := by
        intro X' Y' I₁ J₁ S
        induction S with
        | abort => exact le_rfl
        | output _ _ => exact le_rfl
        | alice msg₁ _ _ I₂ hmono₁ next₁ ih₁ =>
          have h1 := Finset.card_le_card (hmono₁ (msg₁ x))
          have h2 := ih₁ (msg₁ x)
          simp only [leafCodim]
          omega
        | bob msg₁ _ _ J₂ hmono₁ next₁ ih₁ =>
          have h1 := Finset.card_le_card (hmono₁ (msg₁ y))
          have h2 := ih₁ (msg₁ y)
          simp only [leafCodim]
          omega
      have h1 := Finset.card_le_card (hmono (msg x))
      have h2 := hmono_leaf (next (msg x))
      omega
    have hK : I.card + J.card ≤ K := hcur.trans hcod
    simp only [truncateCodim, hK, ↓reduceIte, run]
    exact ih (msg x) hcod
  | @bob X Y I J _ msg len hnode J' hmono next ih =>
    simp only [leafCodim] at hcod
    have hcur : I.card + J.card ≤ (next (msg y)).leafCodim x y := by
      have hmono_leaf : ∀ {X' : Finset (ιA → Bool)} {Y' : Finset (ιB → Bool)}
          {I₁ : Finset ιA} {J₁ : Finset ιB} (S : SubcubeLikeTree γ O X' Y' I₁ J₁),
          I₁.card + J₁.card ≤ S.leafCodim x y := by
        intro X' Y' I₁ J₁ S
        induction S with
        | abort => exact le_rfl
        | output _ _ => exact le_rfl
        | alice msg₁ _ _ I₂ hmono₁ next₁ ih₁ =>
          have h1 := Finset.card_le_card (hmono₁ (msg₁ x))
          have h2 := ih₁ (msg₁ x)
          simp only [leafCodim]
          omega
        | bob msg₁ _ _ J₂ hmono₁ next₁ ih₁ =>
          have h1 := Finset.card_le_card (hmono₁ (msg₁ y))
          have h2 := ih₁ (msg₁ y)
          simp only [leafCodim]
          omega
      have h1 := Finset.card_le_card (hmono (msg y))
      have h2 := hmono_leaf (next (msg y))
      omega
    have hK : I.card + J.card ≤ K := hcur.trans hcod
    simp only [truncateCodim, hK, ↓reduceIte, run]
    exact ih (msg y) hcod

theorem maxCost_truncateCodim_le (K : ℕ) {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (T : SubcubeLikeTree γ O X Y I J) :
    (T.truncateCodim K).toVarProtocol.maxCost ≤ T.toVarProtocol.maxCost := by
  induction T with
  | abort => exact le_rfl
  | output _ _ =>
    unfold truncateCodim
    split_ifs <;> simp [toVarProtocol]
  | alice _ len _ _ _ _ ih =>
    unfold truncateCodim
    split_ifs
    · simp only [toVarProtocol, VarProtocol.maxCost]
      exact Finset.sup_mono_fun fun m _ => Nat.add_le_add_left (ih m) _
    · simp [toVarProtocol]
  | bob _ len _ _ _ _ ih =>
    unfold truncateCodim
    split_ifs
    · simp only [toVarProtocol, VarProtocol.maxCost]
      exact Finset.sup_mono_fun fun m _ => Nat.add_le_add_left (ih m) _
    · simp [toVarProtocol]

theorem isKraft_truncateCodim (K : ℕ) {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (T : SubcubeLikeTree γ O X Y I J)
    (hK : T.toVarProtocol.IsKraft) :
    (T.truncateCodim K).toVarProtocol.IsKraft := by
  induction T with
  | abort => trivial
  | output _ _ =>
    unfold truncateCodim
    split_ifs <;> trivial
  | alice _ _ _ _ _ _ ih =>
    unfold truncateCodim
    split_ifs
    · exact ⟨hK.1, fun m => ih m (hK.2 m)⟩
    · trivial
  | bob _ _ _ _ _ _ ih =>
    unfold truncateCodim
    split_ifs
    · exact ⟨hK.1, fun m => ih m (hK.2 m)⟩
    · trivial

/-- **Gibbs–Kraft expected codimension inequality** (`main.tex:693-696`): for every Kraft-valid
`SubcubeLikeTree` and prefix bit offset `b`, summing `(leafCodim - (b + bitCost))` over all
non-`abort` inputs in `X × Y` is bounded by `(2^{-b} - Pr[non-abort]) / ln 2`. -/
theorem sum_leafCodim_sub_bitCost_le {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (T : SubcubeLikeTree γ O X Y I J)
    (hK : T.toVarProtocol.IsKraft) (b : ℝ) :
    (∑ x ∈ X, ∑ y ∈ Y,
        if (T.run x y).isSome then
          ((T.leafCodim x y : ℝ) - (b + (T.toVarProtocol.bitCost x y : ℝ)))
        else 0) /
      (2 : ℝ) ^ (Fintype.card ιA + Fintype.card ιB) ≤
    ((2 : ℝ) ^ (-b) -
      (∑ x ∈ X, ∑ y ∈ Y, if (T.run x y).isSome then (1 : ℝ) else 0) /
        (2 : ℝ) ^ (Fintype.card ιA + Fintype.card ιB)) / Real.log 2 := by
  set N := Fintype.card ιA + Fintype.card ιB
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  induction T generalizing b with
  | abort =>
    simp only [run, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,
      zero_div, sub_zero]
    positivity
  | @output X Y I J z h =>
    simp only [run, Option.isSome_some, ↓reduceIte, leafCodim, toVarProtocol, VarProtocol.bitCost,
      Nat.cast_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    set w : ℝ := ((X.card : ℝ) * (Y.card : ℝ)) / (2 : ℝ) ^ N
    set q : ℝ := (2 : ℝ) ^ (-b)
    have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr (Finset.card_pos.mpr h.denseX.1)
    have hYpos : (0 : ℝ) < Y.card := Nat.cast_pos.mpr (Finset.card_pos.mpr h.denseY.1)
    have hw_pos : 0 < w := by positivity
    have hq_pos : 0 < q := by positivity
    have hw_le : w ≤ (2 : ℝ) ^ (-((I.card + J.card : ℕ) : ℝ)) := by
      rw [show w = ((X.card * Y.card : ℕ) : ℝ) / (2 : ℝ) ^ N by push_cast; rfl,
        div_le_iff₀ h2N, mul_comm ((2 : ℝ) ^ (-((I.card + J.card : ℕ) : ℝ)))]
      exact rect_card_le_pow_codim h
    have hpow_le : (2 : ℝ) ^ (((I.card + J.card : ℕ) : ℝ) - b) ≤ q / w := by
      have heq : (2 : ℝ) ^ (((I.card + J.card : ℕ) : ℝ) - b) =
          q / (2 : ℝ) ^ (-((I.card + J.card : ℕ) : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [heq]
      exact div_le_div_of_nonneg_left hq_pos.le hw_pos hw_le
    have hlog_le : (((I.card + J.card : ℕ) : ℝ) - b) * Real.log 2 ≤ q / w - 1 := by
      calc (((I.card + J.card : ℕ) : ℝ) - b) * Real.log 2
          = Real.log ((2 : ℝ) ^ (((I.card + J.card : ℕ) : ℝ) - b)) := by
            rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        _ ≤ Real.log (q / w) := Real.log_le_log (by positivity) hpow_le
        _ ≤ q / w - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hmul : w * (((I.card + J.card : ℕ) : ℝ) - b) ≤ (q - w) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      calc w * (((I.card + J.card : ℕ) : ℝ) - b) * Real.log 2
          = w * ((((I.card + J.card : ℕ) : ℝ) - b) * Real.log 2) := by ring
        _ ≤ w * (q / w - 1) := mul_le_mul_of_nonneg_left hlog_le hw_pos.le
        _ = q - w := by field_simp
    have hL :
        (X.card : ℝ) * ((Y.card : ℝ) * (((I.card + J.card : ℕ) : ℝ) - b)) / (2 : ℝ) ^ N =
          w * (((I.card + J.card : ℕ) : ℝ) - b) := by
      simp only [w]; ring
    rw [hL]
    exact hmul
  | @alice X Y I J k msg len hnode I' hmono next ih =>
    have hpart_lhs :
        ∑ x ∈ X, ∑ y ∈ Y,
            (if ((next (msg x)).run x y).isSome then
              (((next (msg x)).leafCodim x y : ℝ) -
                (b + ((len (msg x) + (next (msg x)).toVarProtocol.bitCost x y : ℕ) : ℝ)))
            else 0) =
          ∑ m : Fin k, ∑ x ∈ X.filter (fun x => msg x = m), ∑ y ∈ Y,
            (if ((next m).run x y).isSome then
              (((next m).leafCodim x y : ℝ) -
                ((b + (len m : ℝ)) + ((next m).toVarProtocol.bitCost x y : ℝ)))
            else 0) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := msg) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x hx => ?_
      have hmx : msg x = m := (Finset.mem_filter.mp hx).2
      subst hmx
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · push_cast; ring
      · rfl
    have hpart_cnt :
        ∑ x ∈ X, ∑ y ∈ Y, (if ((next (msg x)).run x y).isSome then (1 : ℝ) else 0) =
          ∑ m : Fin k, ∑ x ∈ X.filter (fun x => msg x = m), ∑ y ∈ Y,
            (if ((next m).run x y).isSome then (1 : ℝ) else 0) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := msg) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x hx => ?_
      have hmx : msg x = m := (Finset.mem_filter.mp hx).2
      subst hmx
      rfl
    simp only [run, leafCodim, toVarProtocol, VarProtocol.bitCost]
    rw [hpart_lhs, Finset.sum_div]
    calc ∑ m : Fin k,
          (∑ x ∈ X.filter (fun x => msg x = m), ∑ y ∈ Y,
            if ((next m).run x y).isSome then
              (((next m).leafCodim x y : ℝ) -
                ((b + (len m : ℝ)) + ((next m).toVarProtocol.bitCost x y : ℝ)))
            else 0) / (2 : ℝ) ^ N
        ≤ ∑ m : Fin k,
          ((2 : ℝ) ^ (-(b + (len m : ℝ))) -
            (∑ x ∈ X.filter (fun x => msg x = m), ∑ y ∈ Y,
              if ((next m).run x y).isSome then (1 : ℝ) else 0) / (2 : ℝ) ^ N) / Real.log 2 :=
          Finset.sum_le_sum fun m _ => ih m (hK.2 m) (b + (len m : ℝ))
      _ = ((∑ m : Fin k, (2 : ℝ) ^ (-(b + (len m : ℝ)))) -
            (∑ m : Fin k, ∑ x ∈ X.filter (fun x => msg x = m), ∑ y ∈ Y,
              if ((next m).run x y).isSome then (1 : ℝ) else 0) / (2 : ℝ) ^ N) / Real.log 2 := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_div]
      _ ≤ ((2 : ℝ) ^ (-b) -
            (∑ m : Fin k, ∑ x ∈ X.filter (fun x => msg x = m), ∑ y ∈ Y,
              if ((next m).run x y).isSome then (1 : ℝ) else 0) / (2 : ℝ) ^ N) / Real.log 2 := by
          refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hlog2.le
          have hpow : ∑ m : Fin k, (2 : ℝ) ^ (-(b + (len m : ℝ))) =
              (2 : ℝ) ^ (-b) * ∑ m : Fin k, (2 : ℝ) ^ (-(len m : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          rw [hpow]
          calc (2 : ℝ) ^ (-b) * ∑ m : Fin k, (2 : ℝ) ^ (-(len m : ℝ))
              ≤ (2 : ℝ) ^ (-b) * 1 := mul_le_mul_of_nonneg_left hK.1 (by positivity)
            _ = (2 : ℝ) ^ (-b) := mul_one _
      _ = ((2 : ℝ) ^ (-b) -
            (∑ x ∈ X, ∑ y ∈ Y, if ((next (msg x)).run x y).isSome then (1 : ℝ) else 0) /
              (2 : ℝ) ^ N) / Real.log 2 := by
          congr 3
          convert hpart_cnt.symm
  | @bob X Y I J k msg len hnode J' hmono next ih =>
    have hpart_lhs :
        ∑ x ∈ X, ∑ y ∈ Y,
            (if ((next (msg y)).run x y).isSome then
              (((next (msg y)).leafCodim x y : ℝ) -
                (b + ((len (msg y) + (next (msg y)).toVarProtocol.bitCost x y : ℕ) : ℝ)))
            else 0) =
          ∑ m : Fin k, ∑ x ∈ X, ∑ y ∈ Y.filter (fun y => msg y = m),
            (if ((next m).run x y).isSome then
              (((next m).leafCodim x y : ℝ) -
                ((b + (len m : ℝ)) + ((next m).toVarProtocol.bitCost x y : ℝ)))
            else 0) := by
      trans ∑ x ∈ X, ∑ m : Fin k, ∑ y ∈ Y.filter (fun y => msg y = m),
          (if ((next m).run x y).isSome then
            (((next m).leafCodim x y : ℝ) -
              ((b + (len m : ℝ)) + ((next m).toVarProtocol.bitCost x y : ℝ)))
          else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_fiberwise_of_maps_to (g := msg) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y hy => ?_
        have hmy : msg y = m := (Finset.mem_filter.mp hy).2
        subst hmy
        split_ifs
        · push_cast; ring
        · rfl
      · exact Finset.sum_comm
    have hpart_cnt :
        ∑ x ∈ X, ∑ y ∈ Y, (if ((next (msg y)).run x y).isSome then (1 : ℝ) else 0) =
          ∑ m : Fin k, ∑ x ∈ X, ∑ y ∈ Y.filter (fun y => msg y = m),
            (if ((next m).run x y).isSome then (1 : ℝ) else 0) := by
      trans ∑ x ∈ X, ∑ m : Fin k, ∑ y ∈ Y.filter (fun y => msg y = m),
          (if ((next m).run x y).isSome then (1 : ℝ) else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_fiberwise_of_maps_to (g := msg) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y hy => ?_
        have hmy : msg y = m := (Finset.mem_filter.mp hy).2
        subst hmy
        rfl
      · exact Finset.sum_comm
    simp only [run, leafCodim, toVarProtocol, VarProtocol.bitCost]
    rw [hpart_lhs, Finset.sum_div]
    calc ∑ m : Fin k,
          (∑ x ∈ X, ∑ y ∈ Y.filter (fun y => msg y = m),
            if ((next m).run x y).isSome then
              (((next m).leafCodim x y : ℝ) -
                ((b + (len m : ℝ)) + ((next m).toVarProtocol.bitCost x y : ℝ)))
            else 0) / (2 : ℝ) ^ N
        ≤ ∑ m : Fin k,
          ((2 : ℝ) ^ (-(b + (len m : ℝ))) -
            (∑ x ∈ X, ∑ y ∈ Y.filter (fun y => msg y = m),
              if ((next m).run x y).isSome then (1 : ℝ) else 0) / (2 : ℝ) ^ N) / Real.log 2 :=
          Finset.sum_le_sum fun m _ => ih m (hK.2 m) (b + (len m : ℝ))
      _ = ((∑ m : Fin k, (2 : ℝ) ^ (-(b + (len m : ℝ)))) -
            (∑ m : Fin k, ∑ x ∈ X, ∑ y ∈ Y.filter (fun y => msg y = m),
              if ((next m).run x y).isSome then (1 : ℝ) else 0) / (2 : ℝ) ^ N) / Real.log 2 := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_div]
      _ ≤ ((2 : ℝ) ^ (-b) -
            (∑ m : Fin k, ∑ x ∈ X, ∑ y ∈ Y.filter (fun y => msg y = m),
              if ((next m).run x y).isSome then (1 : ℝ) else 0) / (2 : ℝ) ^ N) / Real.log 2 := by
          refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hlog2.le
          have hpow : ∑ m : Fin k, (2 : ℝ) ^ (-(b + (len m : ℝ))) =
              (2 : ℝ) ^ (-b) * ∑ m : Fin k, (2 : ℝ) ^ (-(len m : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          rw [hpow]
          calc (2 : ℝ) ^ (-b) * ∑ m : Fin k, (2 : ℝ) ^ (-(len m : ℝ))
              ≤ (2 : ℝ) ^ (-b) * 1 := mul_le_mul_of_nonneg_left hK.1 (by positivity)
            _ = (2 : ℝ) ^ (-b) := mul_one _
      _ = ((2 : ℝ) ^ (-b) -
            (∑ x ∈ X, ∑ y ∈ Y, if ((next (msg y)).run x y).isSome then (1 : ℝ) else 0) /
              (2 : ℝ) ^ N) / Real.log 2 := by
          congr 3
          convert hpart_cnt.symm

/-- **Cleanup lemma** (`lem:wlog` and `lem:wlog-like`, `main.tex:681-701, 778-780`): truncating a
Kraft-valid `SubcubeLikeTree` at codimension `K = ⌈(maxCost + 1 / ln 2) / ε⌉₊` yields a
`SubcubeLikeTree` of at most the same communication cost, with every non-`abort` node having
codimension `≤ K`, while increasing the abort probability by at most `ε`. -/
theorem subcubeLike_cleanup [DecidableEq O] (T : SubcubeLikeTree γ O Finset.univ Finset.univ ∅ ∅)
    (hK : T.toVarProtocol.IsKraft) {ε : ℝ} (hε : 0 < ε) :
    let K : ℕ := ⌈((T.toVarProtocol.maxCost : ℝ) + 1 / Real.log 2) / ε⌉₊
    let T' := T.truncateCodim K
    T'.toVarProtocol.maxCost ≤ T.toVarProtocol.maxCost ∧
    T'.AllNodesCodimLe K ∧
    T'.toVarProtocol.IsKraft ∧
    ((Finset.univ.filter fun p : (ιA → Bool) × (ιB → Bool) =>
        (T.run p.1 p.2).isSome ∧ (T'.run p.1 p.2) ≠ (T.run p.1 p.2)).card : ℝ) /
      (2 : ℝ) ^ (Fintype.card ιA + Fintype.card ιB) ≤ ε := by
  intro K T'
  refine ⟨maxCost_truncateCodim_le K T, allNodesCodimLe_truncateCodim K T,
    isKraft_truncateCodim K T hK, ?_⟩
  set N := Fintype.card ιA + Fintype.card ιB
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have hnum : (0 : ℝ) < ((T.toVarProtocol.maxCost : ℝ) + 1 / Real.log 2) / ε := by positivity
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr hnum)
  have hK_ge : ((T.toVarProtocol.maxCost : ℝ) + 1 / Real.log 2) / ε ≤ (K : ℝ) :=
    Nat.le_ceil _
  -- Bound the expected non-abort codimension via `sum_leafCodim_sub_bitCost_le` at `b = 0`.
  have hgibbs := sum_leafCodim_sub_bitCost_le T hK 0
  simp only [neg_zero, Real.rpow_zero, zero_add] at hgibbs
  have hexp_cod :
      (∑ x : ιA → Bool, ∑ y : ιB → Bool,
          if (T.run x y).isSome then (T.leafCodim x y : ℝ) else 0) / (2 : ℝ) ^ N ≤
        (T.toVarProtocol.maxCost : ℝ) + 1 / Real.log 2 := by
    have hbit :
        (∑ x : ιA → Bool, ∑ y : ιB → Bool,
            if (T.run x y).isSome then (T.toVarProtocol.bitCost x y : ℝ) else 0) / (2 : ℝ) ^ N ≤
          (T.toVarProtocol.maxCost : ℝ) := by
      rw [div_le_iff₀ h2N]
      calc ∑ x : ιA → Bool, ∑ y : ιB → Bool,
            (if (T.run x y).isSome then (T.toVarProtocol.bitCost x y : ℝ) else 0)
          ≤ ∑ _x : ιA → Bool, ∑ _y : ιB → Bool, (T.toVarProtocol.maxCost : ℝ) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            split_ifs
            · exact Nat.cast_le.mpr (VarProtocol.bitCost_le_maxCost _ _ _)
            · positivity
        _ = (T.toVarProtocol.maxCost : ℝ) * (2 : ℝ) ^ N := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              nsmul_eq_mul, N, pow_add]
            push_cast; ring
    have hsub_eq :
        (∑ x : ιA → Bool, ∑ y : ιB → Bool,
            if (T.run x y).isSome then
              ((T.leafCodim x y : ℝ) - (T.toVarProtocol.bitCost x y : ℝ))
            else 0) / (2 : ℝ) ^ N =
          (∑ x : ιA → Bool, ∑ y : ιB → Bool,
              if (T.run x y).isSome then (T.leafCodim x y : ℝ) else 0) / (2 : ℝ) ^ N -
          (∑ x : ιA → Bool, ∑ y : ιB → Bool,
              if (T.run x y).isSome then (T.toVarProtocol.bitCost x y : ℝ) else 0) /
            (2 : ℝ) ^ N := by
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have hnonneg : (0 : ℝ) ≤ (∑ x : ιA → Bool, ∑ y : ιB → Bool,
        if (T.run x y).isSome then (1 : ℝ) else 0) / (2 : ℝ) ^ N :=
      div_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        h2N.le
    have h1_le : (1 - (∑ x : ιA → Bool, ∑ y : ιB → Bool,
        if (T.run x y).isSome then (1 : ℝ) else 0) / (2 : ℝ) ^ N) / Real.log 2 ≤ 1 / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) hlog2.le
    rw [hsub_eq] at hgibbs
    linarith
  -- Markov's inequality on inputs where `T.run ≠ T'.run`.
  have hmarkov :
      (K : ℝ) *
        ((Finset.univ.filter fun p : (ιA → Bool) × (ιB → Bool) =>
            (T.run p.1 p.2).isSome ∧ (T'.run p.1 p.2) ≠ (T.run p.1 p.2)).card : ℝ) ≤
      ∑ x : ιA → Bool, ∑ y : ιB → Bool,
        if (T.run x y).isSome then (T.leafCodim x y : ℝ) else 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs with h1 h2
    · have hgt : K < T.leafCodim x y := by
        by_contra hle
        push Not at hle
        exact h1.2 (run_truncateCodim_eq_of_le T hle)
      have : (K : ℝ) ≤ (T.leafCodim x y : ℝ) := Nat.cast_le.mpr hgt.le
      simpa using this
    · exact absurd h1.1 h2
    · positivity
    · simp
  calc ((Finset.univ.filter fun p : (ιA → Bool) × (ιB → Bool) =>
          (T.run p.1 p.2).isSome ∧ (T'.run p.1 p.2) ≠ (T.run p.1 p.2)).card : ℝ) / (2 : ℝ) ^ N
      ≤ ((∑ x : ιA → Bool, ∑ y : ιB → Bool,
            if (T.run x y).isSome then (T.leafCodim x y : ℝ) else 0) / (2 : ℝ) ^ N) / (K : ℝ) := by
        rw [le_div_iff₀ hKpos, div_mul_eq_mul_div, mul_comm _ (K : ℝ)]
        exact div_le_div_of_nonneg_right hmarkov h2N.le
    _ ≤ ((T.toVarProtocol.maxCost : ℝ) + 1 / Real.log 2) / (K : ℝ) :=
        div_le_div_of_nonneg_right hexp_cod hKpos.le
    _ ≤ ε := by
        rw [div_le_iff₀ hKpos]
        exact (div_le_iff₀ hε).mp hK_ge |>.trans_eq (mul_comm _ _)

end SubcubeLikeTree

end VarProtocols

/-! ### 3. Formalization Note witness (`main.tex:698`) -/

section MergedBotWitness

/-- **Formalization Note witness (`main.tex:698`)**: merging two disjoint subcubes (e.g., two
high-codimension leaves `{000}` and `{111}` in `{0, 1}³`) into a single `⊥` leaf does not produce a
subcube (indeed its cardinality `2` requires fixing `2` coordinates, whereas `000` and `111` agree
on `0` coordinates). -/
theorem merged_bot_leaf_not_subcube :
    let X : Finset (Fin 3 → Bool) := {fun _ => false, fun _ => true}
    ¬∃ I : Finset (Fin 3), IsSubcube X I := by
  intro X ⟨I, hsub⟩
  obtain ⟨a, ha⟩ := hsub
  have hcard : X.card = 2 := by
    rw [Finset.card_pair]
    intro h
    have := congrFun h 0
    simp at this
  have hsubcard : X.card = 2 ^ (3 - I.card) := by
    simpa using card_subcube_eq (X := X) (I := I) ⟨a, ha⟩
  have hIcard : I.card = 2 := by
    rw [hcard] at hsubcard
    have hle : I.card ≤ 3 := Finset.card_le_univ I
    have : 3 - I.card = 1 := by
      have : 2 ^ 1 = 2 ^ (3 - I.card) := by simpa using hsubcard
      exact Nat.pow_right_injective (by norm_num) this |>.symm
    omega
  have hne : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hne
  have h0 : (fun _ : Fin 3 => false) ∈ X := by simp [X]
  have h1 : (fun _ : Fin 3 => true) ∈ X := by simp [X]
  rw [ha] at h0 h1
  simp only [Finset.mem_filter] at h0 h1
  have h0' := h0.2 i hi
  have h1' := h1.2 i hi
  have : false = true := h0'.trans h1'.symm
  exact Bool.false_ne_true this


end MergedBotWitness

end Papers.arxiv_2411_03296
