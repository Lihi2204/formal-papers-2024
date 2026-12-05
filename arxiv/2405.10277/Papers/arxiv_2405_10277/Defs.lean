module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.PiLex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Core Definitions for "Hilbert Functions and Low-Degree Randomness Extractors"

Formalizes the foundational definitions of Golovnev, Guo, Hatami, Nagargoje, and Yan,
*Hilbert Functions and Low-Degree Randomness Extractors* (`arXiv:2405.10277`), Sections 1–2:

* Finite grids `GridFin r`, generalized Hamming weight `gridWeight`, coordinatewise partial order,
  down-closed and up-closed sets, upward closure `upClosure` (`∇`), lexicographic initial segments
  `lexInit` (`M_F(k)`), lexicographic final segments `lexFinalWeightLe` (`L_{≤ d}(r)`), the
  combinatorial minimum `minDownClosedWeightLe` (`ℋ_F(d, k)`), and monomial count `monomialCount`
  (`N(n, d, δ)`).
* Affine Hilbert function `hilbertFunc` (`h_S(d, F)`), evaluation restriction subspace
  `evalRestrict` (`Γ_S(d)`), vanishing ideal `vanishingIdeal` (`I(S)`), zero locus `zeroLocus`
  (`V(I)`), degree-`d` closure `degClosure` (`cl_d(T)`), degree-compatible monomial orders,
  graded reverse lexicographic order (`TauCeti.MonomialOrder.degRevLex`), and standard monomials
  `stdMonomials` (`SM(S)`).
* Bounded-degree polynomial spaces `FqPoly` (`𝒫_q(n, d)`), structured randomness sources
  (`IsLocalSource`, `IsDecisionForestSource`, `IsDegreeSource`, `IsACPlusCircuitSource`),
  convex combinations `IsConvexComb`, dispersers `IsDisperser`, and deterministic extractors
  `IsBitExtractor` / `IsDetExtractor`.
-/

public section

namespace Papers.arxiv_2405_10277

open Finset MvPolynomial
open scoped Cslib.Probability.PMF MonomialOrder

/-! ### Finite Grids, Generalized Hamming Weight, and Lexicographic Segments -/

/-- The finite grid `∏ i : Fin n, {0, ..., r i - 1}` represented as dependent tuples of `Fin`. -/
abbrev GridFin {n : ℕ} (r : Fin n → ℕ) : Type :=
  ∀ i : Fin n, Fin (r i)

/-- The generalized Hamming weight `|x| = ∑ i, x_i` of a grid point `x ∈ ∏ i, {0, ..., r i - 1}`. -/
def gridWeight {n : ℕ} {r : Fin n → ℕ} (x : GridFin r) : ℕ :=
  ∑ i : Fin n, (x i).val

/-- The subset of `T` consisting of elements of generalized Hamming weight at most `d`. -/
def weightLe {n : ℕ} {r : Fin n → ℕ} (T : Finset (GridFin r)) (d : ℕ) : Finset (GridFin r) :=
  T.filter fun x => gridWeight x ≤ d

/-- The subset of `T` of elements with generalized Hamming weight strictly less than `d`. -/
def weightLt {n : ℕ} {r : Fin n → ℕ} (T : Finset (GridFin r)) (d : ℕ) : Finset (GridFin r) :=
  T.filter fun x => gridWeight x < d

/-- All elements of the grid `GridFin r` of generalized Hamming weight at most `d`. -/
def gridWeightLe {n : ℕ} (r : Fin n → ℕ) (d : ℕ) : Finset (GridFin r) :=
  weightLe Finset.univ d

/-- A subset `T` of a finite grid is down-closed if `a ≤ b` coordinatewise and `b ∈ T` imply
`a ∈ T`. -/
def IsDownClosed {n : ℕ} {r : Fin n → ℕ} (T : Finset (GridFin r)) : Prop :=
  ∀ ⦃a b : GridFin r⦄, a ≤ b → b ∈ T → a ∈ T

/-- A subset `T` of a finite grid is up-closed if `a ≤ b` coordinatewise and `a ∈ T` imply
`b ∈ T`. -/
def IsUpClosed {n : ℕ} {r : Fin n → ℕ} (T : Finset (GridFin r)) : Prop :=
  ∀ ⦃a b : GridFin r⦄, a ≤ b → a ∈ T → b ∈ T

/-- The upward closure `∇(S) = {a ∈ F | ∃ b ∈ S, b ≤ a}` in a finite grid. -/
def upClosure {n : ℕ} {r : Fin n → ℕ} (S : Finset (GridFin r)) : Finset (GridFin r) :=
  Finset.univ.filter fun a => ∃ b ∈ S, b ≤ a

/-- The complement `Δ(S) = F \ ∇(S)` of the upward closure of `S` in a finite grid. -/
def downCompl {n : ℕ} {r : Fin n → ℕ} (S : Finset (GridFin r)) : Finset (GridFin r) :=
  Finset.univ \ upClosure S

/-- Canonical order isomorphism from `Lex (GridFin r)` to `Fin (Fintype.card (GridFin r))`. -/
noncomputable def gridLexOrderIso {n : ℕ} (r : Fin n → ℕ) :
    Lex (GridFin r) ≃o Fin (Fintype.card (GridFin r)) :=
  (Fintype.orderIsoFinOfCardEq (Lex (GridFin r))
    (Fintype.card_of_bijective toLex.bijective).symm).symm

/-- The 0-based lexicographic rank of a point in `GridFin r`. -/
noncomputable def gridLexRank {n : ℕ} (r : Fin n → ℕ) (x : GridFin r) : ℕ :=
  (gridLexOrderIso r (toLex x)).val

/-- The set `M_F(k)` of the `k` lexicographically smallest elements of `GridFin r`. -/
noncomputable def lexInit {n : ℕ} (r : Fin n → ℕ) (k : ℕ) : Finset (GridFin r) :=
  Finset.univ.filter fun x => gridLexRank r x < k

/-- The set `M_q^n(k)` of the `k` lexicographically smallest elements of `{0, ..., q - 1}^n`. -/
noncomputable abbrev cubeLexInit (n q k : ℕ) : Finset (GridFin (fun _ : Fin n => q)) :=
  lexInit (fun _ : Fin n => q) k

/-- The set `𝒟_q^n(t)` of points in `{0, ..., q - 1}^n` whose first `n - t` coordinates vanish. -/
def cubePrefix (n q t : ℕ) : Finset (GridFin (fun _ : Fin n => q)) :=
  Finset.univ.filter fun x => ∀ i : Fin n, i.val < n - t → (x i).val = 0

/-- Canonical order isomorphism on the lexicographically ordered subtype `F_{≤ d}`. -/
noncomputable def gridWeightLeOrderIso {n : ℕ} (r : Fin n → ℕ) (d : ℕ) :
    {x : Lex (GridFin r) // ofLex x ∈ gridWeightLe r d} ≃o Fin (gridWeightLe r d).card := by
  classical
  refine (Fintype.orderIsoFinOfCardEq
    {x : Lex (GridFin r) // ofLex x ∈ gridWeightLe r d} ?_).symm
  have hbij : Function.Bijective (fun x : {y : Lex (GridFin r) // ofLex y ∈ gridWeightLe r d} =>
      (⟨ofLex x.1, x.2⟩ : {y : GridFin r // y ∈ gridWeightLe r d})) :=
    ⟨fun a b h => Subtype.ext (ofLex.injective (congrArg Subtype.val h)),
      fun b => ⟨⟨toLex b.1, b.2⟩, Subtype.ext rfl⟩⟩
  exact (Fintype.card_of_bijective hbij).trans (Fintype.card_coe _)

/-- The set `L_{≤ d}(m)` of the `m` lexicographically largest elements of `F_{≤ d}`. -/
noncomputable def lexFinalWeightLe {n : ℕ} (r : Fin n → ℕ) (d m : ℕ) : Finset (GridFin r) :=
  ((gridWeightLe r d).attach.filter fun x =>
    (gridWeightLe r d).card - m ≤ (gridWeightLeOrderIso r d ⟨toLex x.1, x.2⟩).val).map
    (Function.Embedding.subtype _)

/-- The combinatorial quantity `ℋ_F(d, k) = min_{T ⊆ F down-closed, |T| = k} |T_{≤ d}|`
(Definition 2.1, `def:h`). -/
noncomputable def minDownClosedWeightLe {n : ℕ} (r : Fin n → ℕ) (d k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ T : Finset (GridFin r), IsDownClosed T ∧ T.card = k ∧ (weightLe T d).card = m}

/-- The specialization `ℋ_q^n(d, k)` of `ℋ_F(d, k)` to the uniform cube `{0, ..., q - 1}^n`. -/
noncomputable abbrev minCubeWeightLe (n q d k : ℕ) : ℕ :=
  minDownClosedWeightLe (fun _ : Fin n => q) d k

/-- The binomial ball sum `∑_{j=0}^d \binom{n}{j}`, written `\binom{n}{\le d}` in the paper. -/
def chooseLe (n d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (d + 1), Nat.choose n j

/-- The number `N(n, d, δ)` of exponent vectors `e ∈ {0, ..., δ}^n` with `∑ e_i ≤ d`. -/
def monomialCount (n d δ : ℕ) : ℕ :=
  (gridWeightLe (fun _ : Fin n => δ + 1) d).card

/-- A subset `S ⊆ {0, 1}^n` is a contiguous `k`-set if `|S| = k` and `S` is a lexicographic
interval `[a, b]` (Section 4.1). -/
def IsContiguous {n : ℕ} (S : Finset (GridFin (fun _ : Fin n => 2))) (k : ℕ) : Prop :=
  S.card = k ∧ ∀ ⦃a b x : GridFin (fun _ : Fin n => 2)⦄,
    a ∈ S → b ∈ S → toLex a ≤ toLex x → toLex x ≤ toLex b → x ∈ S

/-! ### Basic Grid API Lemmas -/

theorem gridWeight_eq_sum {n : ℕ} {r : Fin n → ℕ} (x : GridFin r) :
    gridWeight x = ∑ i : Fin n, (x i).val := by
  rfl

theorem isDownClosed_iff {n : ℕ} {r : Fin n → ℕ} {T : Finset (GridFin r)} :
    IsDownClosed T ↔ ∀ ⦃a b : GridFin r⦄, a ≤ b → b ∈ T → a ∈ T := by
  rfl

theorem isUpClosed_iff {n : ℕ} {r : Fin n → ℕ} {T : Finset (GridFin r)} :
    IsUpClosed T ↔ ∀ ⦃a b : GridFin r⦄, a ≤ b → a ∈ T → b ∈ T := by
  rfl

theorem isContiguous_iff {n : ℕ} {S : Finset (GridFin (fun _ : Fin n => 2))} {k : ℕ} :
    IsContiguous S k ↔
      S.card = k ∧ ∀ ⦃a b x : GridFin (fun _ : Fin n => 2)⦄,
        a ∈ S → b ∈ S → toLex a ≤ toLex x → toLex x ≤ toLex b → x ∈ S := by
  rfl

theorem mem_cubePrefix {n q t : ℕ} {x : GridFin (fun _ : Fin n => q)} :
    x ∈ cubePrefix n q t ↔ ∀ i : Fin n, i.val < n - t → (x i).val = 0 := by
  simp [cubePrefix]

theorem gridLexRank_orderIso_symm {n : ℕ} (r : Fin n → ℕ)
    (j : Fin (Fintype.card (GridFin r))) :
    gridLexRank r (ofLex ((gridLexOrderIso r).symm j)) = j.val := by
  simp [gridLexRank]

theorem mem_lexFinalWeightLe {n : ℕ} {r : Fin n → ℕ} {d m : ℕ} {x : GridFin r} :
    x ∈ lexFinalWeightLe r d m ↔
      ∃ hx : x ∈ gridWeightLe r d,
        (gridWeightLe r d).card - m ≤ (gridWeightLeOrderIso r d ⟨toLex x, hx⟩).val := by
  simp only [lexFinalWeightLe, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨y, hy, hrank, rfl⟩
    exact ⟨hy, hrank⟩
  · rintro ⟨hx, hrank⟩
    exact ⟨x, hx, hrank, rfl⟩

theorem minDownClosedWeightLe_eq_sInf {n : ℕ} (r : Fin n → ℕ) (d k : ℕ) :
    minDownClosedWeightLe r d k =
      sInf {m : ℕ | ∃ T : Finset (GridFin r),
        IsDownClosed T ∧ T.card = k ∧ (weightLe T d).card = m} := by
  rfl

theorem monomialCount_eq (n d δ : ℕ) :
    monomialCount n d δ = (gridWeightLe (fun _ : Fin n => δ + 1) d).card := by
  rfl

theorem chooseLe_eq_sum (n d : ℕ) :
    chooseLe n d = ∑ j ∈ Finset.range (d + 1), Nat.choose n j := by
  rfl

@[simp]
theorem mem_weightLe {n : ℕ} {r : Fin n → ℕ} {T : Finset (GridFin r)} {d : ℕ} {x : GridFin r} :
    x ∈ weightLe T d ↔ x ∈ T ∧ gridWeight x ≤ d := by
  simp [weightLe]

@[simp]
theorem mem_weightLt {n : ℕ} {r : Fin n → ℕ} {T : Finset (GridFin r)} {d : ℕ} {x : GridFin r} :
    x ∈ weightLt T d ↔ x ∈ T ∧ gridWeight x < d := by
  simp [weightLt]

@[simp]
theorem mem_gridWeightLe {n : ℕ} {r : Fin n → ℕ} {d : ℕ} {x : GridFin r} :
    x ∈ gridWeightLe r d ↔ gridWeight x ≤ d := by
  simp [gridWeightLe]

@[simp]
theorem mem_upClosure {n : ℕ} {r : Fin n → ℕ} {S : Finset (GridFin r)} {a : GridFin r} :
    a ∈ upClosure S ↔ ∃ b ∈ S, b ≤ a := by
  simp [upClosure]

@[simp]
theorem mem_downCompl {n : ℕ} {r : Fin n → ℕ} {S : Finset (GridFin r)} {a : GridFin r} :
    a ∈ downCompl S ↔ a ∉ upClosure S := by
  simp [downCompl]

theorem gridLexRank_lt_iff {n : ℕ} {r : Fin n → ℕ} {x y : GridFin r} :
    gridLexRank r x < gridLexRank r y ↔ toLex x < toLex y :=
  (gridLexOrderIso r).lt_iff_lt

theorem gridLexRank_le_iff {n : ℕ} {r : Fin n → ℕ} {x y : GridFin r} :
    gridLexRank r x ≤ gridLexRank r y ↔ toLex x ≤ toLex y :=
  (gridLexOrderIso r).le_iff_le

theorem gridLexRank_injective {n : ℕ} (r : Fin n → ℕ) :
    Function.Injective (gridLexRank r) := by
  intro x y h
  have hfin : gridLexOrderIso r (toLex x) = gridLexOrderIso r (toLex y) := Fin.ext h
  exact toLex.injective ((gridLexOrderIso r).injective hfin)

theorem gridLexRank_lt_card {n : ℕ} (r : Fin n → ℕ) (x : GridFin r) :
    gridLexRank r x < Fintype.card (GridFin r) :=
  (gridLexOrderIso r (toLex x)).isLt

@[simp]
theorem mem_lexInit {n : ℕ} {r : Fin n → ℕ} {k : ℕ} {x : GridFin r} :
    x ∈ lexInit r k ↔ gridLexRank r x < k := by
  simp [lexInit]

theorem mem_cubeLexInit {n q k : ℕ} {x : GridFin (fun _ : Fin n => q)} :
    x ∈ cubeLexInit n q k ↔ gridLexRank (fun _ : Fin n => q) x < k :=
  mem_lexInit

theorem card_lexInit {n : ℕ} (r : Fin n → ℕ) {k : ℕ} (hk : k ≤ Fintype.card (GridFin r)) :
    (lexInit r k).card = k := by
  let e : GridFin r ≃ Fin (Fintype.card (GridFin r)) :=
    toLex.trans (gridLexOrderIso r).toEquiv
  have hcard : (lexInit r k).card = (Finset.univ.filter fun j : Fin (Fintype.card (GridFin r)) =>
      j.val < k).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simpa [e, gridLexRank] using mem_lexInit.mp hx
    · intro x _ y _ hxy
      exact e.injective hxy
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      rw [mem_lexInit]
      simpa [e, gridLexRank] using (Finset.mem_filter.mp hj).2
  rw [hcard]
  refine (Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_).trans (Finset.card_range k)
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro m hm
    have hm' : m < k := Finset.mem_range.mp hm
    exact ⟨⟨m, lt_of_lt_of_le hm' hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩

theorem card_cubeLexInit (n q : ℕ) {k : ℕ}
    (hk : k ≤ Fintype.card (GridFin (fun _ : Fin n => q))) :
    (cubeLexInit n q k).card = k :=
  card_lexInit (fun _ : Fin n => q) hk

theorem toLex_le_of_le {n : ℕ} {r : Fin n → ℕ} {a b : GridFin r} (h : a ≤ b) :
    toLex a ≤ toLex b := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨i, _, hi⟩ := hlt
  exact (not_le_of_gt hi) (h i)

theorem isDownClosed_lexInit {n : ℕ} (r : Fin n → ℕ) (k : ℕ) :
    IsDownClosed (lexInit r k) := by
  intro a b hab hb
  rw [mem_lexInit] at hb ⊢
  exact lt_of_le_of_lt (gridLexRank_le_iff.mpr (toLex_le_of_le hab)) hb

theorem lexInit_mono {n : ℕ} (r : Fin n → ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    lexInit r k₁ ⊆ lexInit r k₂ := by
  intro x hx
  exact mem_lexInit.mpr (lt_of_lt_of_le (mem_lexInit.mp hx) h)

theorem card_lexFinalWeightLe {n : ℕ} (r : Fin n → ℕ) (d : ℕ) {m : ℕ}
    (hm : m ≤ (gridWeightLe r d).card) :
    (lexFinalWeightLe r d m).card = m := by
  classical
  rw [lexFinalWeightLe, Finset.card_map]
  set N := (gridWeightLe r d).card
  let e : {x : GridFin r // x ∈ gridWeightLe r d} ≃ Fin N :=
    { toFun := fun x => gridWeightLeOrderIso r d ⟨toLex x.1, x.2⟩
      invFun := fun j => ⟨ofLex ((gridWeightLeOrderIso r d).symm j).1,
        ((gridWeightLeOrderIso r d).symm j).2⟩
      left_inv := fun x => by
        have h := (gridWeightLeOrderIso r d).symm_apply_apply ⟨toLex x.1, x.2⟩
        exact Subtype.ext (congrArg (fun y => ofLex y.1) h)
      right_inv := fun j =>
        (gridWeightLeOrderIso r d).apply_symm_apply j }
  have hcard :
      ((gridWeightLe r d).attach.filter fun x =>
          N - m ≤ (gridWeightLeOrderIso r d ⟨toLex x.1, x.2⟩).val).card =
        (Finset.univ.filter fun j : Fin N => N - m ≤ j.val).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ hxy
      exact e.injective hxy
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
      have hval : (gridWeightLeOrderIso r d ⟨toLex (e.symm j).1, (e.symm j).2⟩).val = j.val :=
        congrArg Fin.val (e.apply_symm_apply j)
      rw [hval]
      exact (Finset.mem_filter.mp hj).2
  rw [hcard]
  refine (Finset.card_bij (fun j _ => j.val - (N - m)) ?_ ?_ ?_).trans (Finset.card_range m)
  · intro j hj
    have hj' : N - m ≤ j.val := (Finset.mem_filter.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ h
    have h₁ : N - m ≤ j₁.val := (Finset.mem_filter.mp hj₁).2
    have h₂ : N - m ≤ j₂.val := (Finset.mem_filter.mp hj₂).2
    exact Fin.ext (by omega)
  · intro t ht
    have ht' : t < m := Finset.mem_range.mp ht
    refine ⟨⟨N - m + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      by dsimp; omega⟩

theorem lexFinalWeightLe_subset {n : ℕ} (r : Fin n → ℕ) (d m : ℕ) :
    lexFinalWeightLe r d m ⊆ gridWeightLe r d := by
  intro x hx
  simp only [lexFinalWeightLe, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coe_subtype] at hx
  obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
  exact hy

theorem card_weightLe_lexInit_mono {n : ℕ} (r : Fin n → ℕ) (d : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (weightLe (lexInit r k₁) d).card ≤ (weightLe (lexInit r k₂) d).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (lexInit_mono r h))

theorem card_weightLe_lexInit_succ_le {n : ℕ} (r : Fin n → ℕ) (d k : ℕ) :
    (weightLe (lexInit r (k + 1)) d).card ≤ (weightLe (lexInit r k) d).card + 1 := by
  classical
  have hsub : weightLe (lexInit r (k + 1)) d \ weightLe (lexInit r k) d ⊆
      Finset.univ.filter fun x : GridFin r => gridLexRank r x = k := by
    intro x hx
    rw [Finset.mem_sdiff, mem_weightLe, mem_weightLe, mem_lexInit, mem_lexInit] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hcard1 : (Finset.univ.filter fun x : GridFin r => gridLexRank r x = k).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    exact gridLexRank_injective r
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hsub_wt : weightLe (lexInit r k) d ⊆ weightLe (lexInit r (k + 1)) d :=
    Finset.filter_subset_filter _ (lexInit_mono r (Nat.le_succ k))
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub_wt
  have hle := (Finset.card_le_card hsub).trans hcard1
  omega

/-! ### Hilbert Functions, Degree-d Closures, and Standard Monomials -/

section Hilbert

variable {F : Type*} [Field F] {n : ℕ}

/-- The vanishing ideal `I(S) = {f ∈ F[X_1, ..., X_n] | ∀ a ∈ S, f(a) = 0}` of a set `S ⊆ F^n`. -/
noncomputable def vanishingIdeal (S : Set (Fin n → F)) : Ideal (MvPolynomial (Fin n) F) :=
  RingHom.ker (RingHom.pi fun a : S => MvPolynomial.eval (a : Fin n → F))

/-- The zero locus `V(I) = {a ∈ F^n | ∀ f ∈ I, f(a) = 0}` of an ideal `I ⊆ F[X_1, ..., X_n]`. -/
def zeroLocus (I : Ideal (MvPolynomial (Fin n) F)) : Set (Fin n → F) :=
  {a | ∀ f ∈ I, MvPolynomial.eval a f = 0}

/-- The linear evaluation map restricting polynomials in `F[X_1, ..., X_n]` to functions on `S`. -/
noncomputable def restrictEvalLinearMap (S : Set (Fin n → F)) :
    MvPolynomial (Fin n) F →ₗ[F] (S → F) where
  toFun f a := MvPolynomial.eval (a : Fin n → F) f
  map_add' f g := by ext a; simp
  map_smul' c f := by ext a; simp

/-- The subspace `Γ_S(d) ⊆ F^S` of restrictions of degree-`≤ d` polynomials to `S`. -/
noncomputable def evalRestrict (S : Set (Fin n → F)) (d : ℕ) : Submodule F (S → F) :=
  (MvPolynomial.restrictTotalDegree (Fin n) F d).map (restrictEvalLinearMap S)

/-- The affine Hilbert function `h_S(d, F) = dim_F Γ_S(d)` (Section 2.3). -/
noncomputable def hilbertFunc (S : Set (Fin n → F)) (d : ℕ) : ℕ :=
  Module.finrank F (evalRestrict S d)

/-- The degree-`d` closure `cl_d(T)` of `T ⊆ F^n` (Definition 1.1, `def:Span`). -/
def degClosure (d : ℕ) (T : Set (Fin n → F)) : Set (Fin n → F) :=
  {a | ∀ f : MvPolynomial (Fin n) F, f.totalDegree ≤ d →
    (∀ x ∈ T, MvPolynomial.eval x f = 0) → MvPolynomial.eval a f = 0}

/-- A monomial order `m` is degree-compatible if smaller total degree implies smaller order
(Section 2.3). -/
def IsDegreeCompatible {σ : Type*} (m : MonomialOrder σ) : Prop :=
  ∀ a b : σ →₀ ℕ, a.degree < b.degree → a ≺[m] b

/-- The standard monomials `SM(S) = SM(I(S))` of a set `S ⊆ F^n` under monomial order `m`. -/
noncomputable def stdMonomials (m : MonomialOrder (Fin n)) (S : Set (Fin n → F)) :
    Set (Fin n →₀ ℕ) :=
  m.standardMonomials (vanishingIdeal S)

/-- The degree-`≤ d` standard monomials `SM_{≤ d}(S)` of a set `S ⊆ F^n`. -/
noncomputable def stdMonomialsLe (m : MonomialOrder (Fin n)) (S : Set (Fin n → F)) (d : ℕ) :
    Set (Fin n →₀ ℕ) :=
  {e ∈ stdMonomials m S | e.degree ≤ d}

/-- A set of monomial exponents is down-closed under divisibility if `e' ≤ e` and `e ∈ T` imply
`e' ∈ T`. -/
def IsMonomialDownClosed {σ : Type*} (T : Set (σ →₀ ℕ)) : Prop :=
  ∀ ⦃e' e : σ →₀ ℕ⦄, e' ≤ e → e ∈ T → e' ∈ T

theorem restrictEvalLinearMap_apply (S : Set (Fin n → F)) (f : MvPolynomial (Fin n) F) (a : S) :
    restrictEvalLinearMap S f a = MvPolynomial.eval (a : Fin n → F) f := by
  rfl

theorem mem_evalRestrict {S : Set (Fin n → F)} {d : ℕ} {g : S → F} :
    g ∈ evalRestrict S d ↔
      ∃ f : MvPolynomial (Fin n) F, f.totalDegree ≤ d ∧ restrictEvalLinearMap S f = g := by
  simp [evalRestrict, Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]

theorem hilbertFunc_eq_finrank (S : Set (Fin n → F)) (d : ℕ) :
    hilbertFunc S d = Module.finrank F (evalRestrict S d) := by
  rfl

theorem isDegreeCompatible_iff {σ : Type*} {m : MonomialOrder σ} :
    IsDegreeCompatible m ↔ ∀ a b : σ →₀ ℕ, a.degree < b.degree → a ≺[m] b := by
  rfl

theorem stdMonomials_eq (m : MonomialOrder (Fin n)) (S : Set (Fin n → F)) :
    stdMonomials m S = m.standardMonomials (vanishingIdeal S) := by
  rfl

theorem mem_stdMonomialsLe {m : MonomialOrder (Fin n)} {S : Set (Fin n → F)} {d : ℕ}
    {e : Fin n →₀ ℕ} :
    e ∈ stdMonomialsLe m S d ↔ e ∈ stdMonomials m S ∧ e.degree ≤ d := by
  rfl

theorem isMonomialDownClosed_iff {σ : Type*} {T : Set (σ →₀ ℕ)} :
    IsMonomialDownClosed T ↔ ∀ ⦃e' e : σ →₀ ℕ⦄, e' ≤ e → e ∈ T → e' ∈ T := by
  rfl

@[simp]
theorem mem_vanishingIdeal {S : Set (Fin n → F)} {f : MvPolynomial (Fin n) F} :
    f ∈ vanishingIdeal S ↔ ∀ a ∈ S, MvPolynomial.eval a f = 0 := by
  simp only [vanishingIdeal, RingHom.mem_ker, funext_iff, RingHom.pi_apply, Pi.zero_apply,
    Subtype.forall]

@[simp]
theorem mem_zeroLocus {I : Ideal (MvPolynomial (Fin n) F)} {a : Fin n → F} :
    a ∈ zeroLocus I ↔ ∀ f ∈ I, MvPolynomial.eval a f = 0 :=
  Iff.rfl

@[simp]
theorem mem_degClosure {d : ℕ} {T : Set (Fin n → F)} {a : Fin n → F} :
    a ∈ degClosure d T ↔ ∀ f : MvPolynomial (Fin n) F, f.totalDegree ≤ d →
      (∀ x ∈ T, MvPolynomial.eval x f = 0) → MvPolynomial.eval a f = 0 :=
  Iff.rfl

theorem subset_degClosure (d : ℕ) (T : Set (Fin n → F)) : T ⊆ degClosure d T :=
  fun _ hx _ _ hT => hT _ hx

theorem isDegreeCompatible_degLex {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] :
    IsDegreeCompatible (MonomialOrder.degLex (σ := σ)) := by
  intro a b h
  exact (Finsupp.DegLex.lt_iff).mpr (Or.inl h)

theorem isDegreeCompatible_degRevLex {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] :
    IsDegreeCompatible (TauCeti.MonomialOrder.degRevLex (σ := σ)) := by
  intro a b h
  rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff]
  exact Or.inl h

end Hilbert

/-- The set of exponent vectors in `Fin n →₀ ℕ` bounded coordinatewise by `Fintype.card F - 1`
and of total degree at most `d`. -/
def boundedExponents (q n d : ℕ) : Set (Fin n →₀ ℕ) :=
  {e : Fin n →₀ ℕ | (∀ i, e i < q) ∧ e.degree ≤ d}

/-- The finite-field polynomial space `𝒫_q(n, d)`: polynomials of total degree at most `d` and
individual degrees at most `|F| - 1` (Section 2). -/
@[expose] noncomputable def FqPoly (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    Submodule F (MvPolynomial (Fin n) F) :=
  MvPolynomial.restrictSupport F (boundedExponents (Fintype.card F) n d)

/-- The binary polynomial space `𝒫_2(n, d)` of multilinear `𝔽_2`-polynomials of degree `≤ d`. -/
noncomputable abbrev F2Poly (n d : ℕ) : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) :=
  FqPoly (ZMod 2) n d

theorem mem_boundedExponents {q n d : ℕ} {e : Fin n →₀ ℕ} :
    e ∈ boundedExponents q n d ↔ (∀ i, e i < q) ∧ e.degree ≤ d := by
  rfl

theorem mem_fqPoly {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    {p : MvPolynomial (Fin n) F} :
    p ∈ FqPoly F n d ↔ ∀ e ∈ p.support, e ∈ boundedExponents (Fintype.card F) n d :=
  MvPolynomial.mem_restrictSupport_iff F

theorem mem_f2Poly {n d : ℕ} {p : MvPolynomial (Fin n) (ZMod 2)} :
    p ∈ F2Poly n d ↔ ∀ e ∈ p.support, e ∈ boundedExponents (Fintype.card (ZMod 2)) n d :=
  mem_fqPoly

/-- Total degree of a finitely supported exponent vector on `Fin n` as a `Finset.univ` sum. -/
theorem finsupp_degree_eq_sum {m : ℕ} (e : Fin m →₀ ℕ) :
    e.degree = ∑ i : Fin m, e i := by
  change ∑ i ∈ e.support, e i = ∑ i : Fin m, e i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi

/-- Canonical equivalence between `boundedExponents q n d` and `gridWeightLe (fun _ => q) d`. -/
noncomputable def boundedExponentsEquiv (q n d : ℕ) :
    boundedExponents q n d ≃ {x : GridFin (fun _ : Fin n => q) // x ∈ gridWeightLe (fun _ => q) d}
  where
  toFun e := ⟨fun i => ⟨e.1 i, e.2.1 i⟩, by
    rw [mem_gridWeightLe, gridWeight]
    exact (finsupp_degree_eq_sum e.1) ▸ e.2.2⟩
  invFun x := ⟨Finsupp.equivFunOnFinite.symm (fun i => (x.1 i).val),
    ⟨fun i => (x.1 i).isLt, by
      rw [finsupp_degree_eq_sum]
      simpa [gridWeight] using mem_gridWeightLe.mp x.2⟩⟩
  left_inv e := by
    ext i
    simp
  right_inv x := by
    ext i
    simp

noncomputable instance instFintypeBoundedExponents (q n d : ℕ) :
    Fintype (boundedExponents q n d) :=
  Fintype.ofEquiv _ (boundedExponentsEquiv q n d).symm

noncomputable instance instFintypeFqPoly (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    Fintype (FqPoly F n d) :=
  Fintype.ofEquiv (boundedExponents (Fintype.card F) n d → F)
    ((MvPolynomial.basisRestrictSupport F
      (boundedExponents (Fintype.card F) n d)).equivFun.symm.toEquiv)

theorem eval_fqPoly_totalDegree_le {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    (p : FqPoly F n d) : (p : MvPolynomial (Fin n) F).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun e he => ?_
  have hmem := (MvPolynomial.mem_restrictSupport_iff F).mp p.2 he
  have hdeg : e.degree = e.sum fun _ k => k := rfl
  exact hdeg ▸ hmem.2

/-! ### Boolean-to-`𝔽_2` Bridge, Structured Sources, Dispersers, and Extractors -/

/-- Canonical bijection between `Bool` and `ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> rfl

/-- Canonical bijection between `Cslib.BitString n` (`Fin n → Bool`) and `Fin n → ZMod 2`. -/
def bitStringEquivF2 (n : ℕ) : Cslib.BitString n ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) boolEquivZMod2

/-- A distribution `Y` is a finite convex combination of distributions from a family `𝒳`
(Section 2.2). -/
def IsConvexComb {α : Type*} (𝒳 : Set (PMF α)) (Y : PMF α) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : PMF ι) (X : ι → PMF α),
    (∀ i ∈ w.support, X i ∈ 𝒳) ∧ Y = w.bind X

/-- A distribution `Y` is `ε`-close to a convex combination of distributions from `𝒳`. -/
def IsCloseToConvexComb {α : Type*} [Fintype α] (𝒳 : Set (PMF α)) (ε : ℝ) (Y : PMF α) : Prop :=
  ∃ Z : PMF α, IsConvexComb 𝒳 Z ∧ dist Y Z ≤ ε

/-- A function `f : (Fin m → ZMod 2) → (Fin n → ZMod 2)` is `d`-local if each output coordinate
depends on at most `d` input coordinates (Definition 2.5, `def:sources`). -/
def IsLocalMap {m n : ℕ} (d : ℕ) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ j : Fin n, ∃ S : Finset (Fin m), S.card ≤ d ∧
    ∀ x y : Fin m → ZMod 2, (∀ i ∈ S, x i = y i) → f x j = f y j

/-- A distribution `X` over `𝔽_2^n` is a `d`-local source if `X = f(U_m)` for some `d`-local map
`f : 𝔽_2^m → 𝔽_2^n` (Definition 2.5, `def:sources`). -/
def IsLocalSource (n d : ℕ) (X : PMF (Fin n → ZMod 2)) : Prop :=
  ∃ (m : ℕ) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)),
    IsLocalMap d f ∧ X = (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f

/-- A function `f : (Fin m → ZMod 2) → (Fin n → ZMod 2)` is computed by a depth-`d` decision forest
if each output coordinate is computed by a `Cslib.DecisionTree` of depth at most `d`. -/
def IsDecisionForestMap {m n : ℕ} (d : ℕ) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ j : Fin n, ∃ t : Cslib.DecisionTree (Fin m) Bool, t.depth ≤ d ∧
    ∀ x : Fin m → ZMod 2, boolEquivZMod2 (t.eval ((bitStringEquivF2 m).symm x)) = f x j

/-- A distribution `X` over `𝔽_2^n` is a depth-`d` decision forest source if `X = f(U_m)` for some
depth-`d` decision forest map `f` (Definition 2.5, `def:sources`). -/
def IsDecisionForestSource (n d : ℕ) (X : PMF (Fin n → ZMod 2)) : Prop :=
  ∃ (m : ℕ) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)),
    IsDecisionForestMap d f ∧ X = (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f

/-- A map `f : 𝔽_2^m → 𝔽_2^n` has degree at most `d` if each output coordinate is the evaluation of
a degree-`≤ d` polynomial over `𝔽_2`. -/
def IsDegreeMap {m n : ℕ} (d : ℕ) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ j : Fin n, ∃ p : F2Poly m d, ∀ x : Fin m → ZMod 2, MvPolynomial.eval x p.1 = f x j

/-- A distribution `X` over `𝔽_2^n` is a degree-`d` polynomial source if `X = f(U_m)` for some
degree-`d` map `f : 𝔽_2^m → 𝔽_2^n` (Definition 2.5, `def:sources`). -/
def IsDegreeSource (n d : ℕ) (X : PMF (Fin n → ZMod 2)) : Prop :=
  ∃ (m : ℕ) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)),
    IsDegreeMap d f ∧ X = (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f

/-- The canonical `AC[⊕]` circuit interpretation: unbounded-depth circuits with unbounded fan-in
`AND`, `OR`, `NOT`, and `XOR` (`modGate 2`) gates (Definition 2.4). -/
abbrev ACPlusSignature : Cslib.Circuits.Signature :=
  Cslib.Circuits.Boolean.Unbounded.extSignature

/-- Boolean semantics of `AC[⊕]` circuits via `Unbounded.extInterpretation (modGate 2)`. -/
abbrev acPlusInterpretation : Cslib.Circuits.Interpretation ACPlusSignature Bool :=
  Cslib.Circuits.Boolean.Unbounded.extInterpretation (Cslib.Circuits.Boolean.modGate 2)

theorem acPlusInterpretation_ac (op : Cslib.Circuits.Boolean.Unbounded.Op) :
    acPlusInterpretation (.ac op) = Cslib.Circuits.Boolean.Unbounded.interpretation op := by
  rfl

theorem acPlusInterpretation_gate (a : ℕ) :
    acPlusInterpretation (.gate a) = Cslib.Circuits.Boolean.modGate 2 a := by
  rfl

theorem circuit_eval_apply {σ : Cslib.Circuits.Signature} {α : Type*} {m n : ℕ}
    (C : Cslib.Circuits.Circuit σ m n) (I : Cslib.Circuits.Interpretation σ α)
    (x : Fin m → α) (j : Fin n) :
    C.eval I x j = Cslib.Circuits.Wire.elim x (C.program.eval I x) (C.outputs j) := by
  rfl

/-- A map `f : 𝔽_2^m → 𝔽_2^n` is computed by an `AC[⊕]` circuit of size at most `s`. -/
def IsACPlusCircuitMap {m n : ℕ} (s : ℕ) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∃ C : Cslib.Circuits.Circuit ACPlusSignature m n, C.size ≤ s ∧
    ∀ x : Fin m → ZMod 2,
      bitStringEquivF2 n (C.eval acPlusInterpretation ((bitStringEquivF2 m).symm x)) = f x

/-- A distribution `X` over `𝔽_2^n` is a size-`s` `AC[⊕]` circuit source if `X = f(U_m)` for a map
computed by an `AC[⊕]` circuit of size at most `s` (Definition 2.5, `def:sources`). -/
def IsACPlusCircuitSource (n s : ℕ) (X : PMF (Fin n → ZMod 2)) : Prop :=
  ∃ (m : ℕ) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)),
    IsACPlusCircuitMap s f ∧ X = (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f

/-- A function `disp : 𝔽_2^n → 𝔽_2` disperses a single source `X` if `disp(X)` has full support
`{0, 1}`. -/
def IsDisperserFor {n : ℕ} (disp : (Fin n → ZMod 2) → ZMod 2)
    (X : PMF (Fin n → ZMod 2)) : Prop :=
  (X.map disp).support = Set.univ

/-- A function `disp : 𝔽_2^n → 𝔽_2` is a disperser for a family `𝒳` of sources of min-entropy at
least `k` (Definition 2.8). -/
def IsDisperser {n : ℕ} (disp : (Fin n → ZMod 2) → ZMod 2)
    (𝒳 : Set (PMF (Fin n → ZMod 2))) (k : ℝ) : Prop :=
  ∀ X ∈ 𝒳, k ≤ Cslib.Probability.PMF.minEntropy X → IsDisperserFor disp X

/-- A function `ext : 𝔽_2^n → 𝔽_2` is a 1-bit `ε`-extractor for a single source `X` if
`Δ(ext(X), U_1) ≤ ε`. -/
def IsBitExtractorFor {n : ℕ} (ext : (Fin n → ZMod 2) → ZMod 2)
    (X : PMF (Fin n → ZMod 2)) (ε : ℝ) : Prop :=
  dist (X.map ext) (Cslib.Probability.PMF.uniformOfFintype (ZMod 2)) ≤ ε

/-- A function `ext : 𝔽_2^n → 𝔽_2` is a 1-bit `ε`-extractor for a family `𝒳` of sources of
min-entropy at least `k` (Definition 2.9, single-bit output). -/
def IsBitExtractor {n : ℕ} (ext : (Fin n → ZMod 2) → ZMod 2)
    (𝒳 : Set (PMF (Fin n → ZMod 2))) (k ε : ℝ) : Prop :=
  ∀ X ∈ 𝒳, k ≤ Cslib.Probability.PMF.minEntropy X → IsBitExtractorFor ext X ε

/-- A function `ext : 𝔽_2^n → 𝔽_2^m` is an `m`-bit `ε`-extractor for a single source `X` if
`Δ(ext(X), U_m) ≤ ε`. -/
def IsDetExtractorFor {n m : ℕ} (ext : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (X : PMF (Fin n → ZMod 2)) (ε : ℝ) : Prop :=
  dist (X.map ext) (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)) ≤ ε

/-- A function `ext : 𝔽_2^n → 𝔽_2^m` is an `m`-bit `ε`-extractor for a family `𝒳` of sources of
min-entropy at least `k` (Definition 2.9). -/
def IsDetExtractor {n m : ℕ} (ext : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (𝒳 : Set (PMF (Fin n → ZMod 2))) (k ε : ℝ) : Prop :=
  ∀ X ∈ 𝒳, k ≤ Cslib.Probability.PMF.minEntropy X → IsDetExtractorFor ext X ε

/-- Statistical distance of a `ZMod 2`-valued PMF from uniform equals `|Pr[X = 1] - 1/2|`. -/
theorem dist_uniformOfFintype_zmod2 (p : PMF (ZMod 2)) :
    dist p (Cslib.Probability.PMF.uniformOfFintype (ZMod 2)) = |(p 1).toReal - 1 / 2| := by
  rw [Cslib.Probability.PMF.dist_eq]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hsum : (p 0).toReal + (p 1).toReal = 1 := by
    have h1 : ∑ x : ZMod 2, (p x).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← p.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun x _ => p.apply_ne_top x]
    rwa [huniv, Finset.sum_pair h01] at h1
  have hu : ∀ x : ZMod 2,
      (Cslib.Probability.PMF.uniformOfFintype (ZMod 2) x).toReal = 1 / 2 := by
    intro x
    rw [Cslib.Probability.PMF.uniformOfFintype_apply]
    simp [ZMod.card]
  have h0 : (p 0).toReal - 1 / 2 = -((p 1).toReal - 1 / 2) := by linarith
  rw [huniv, Finset.sum_pair h01, hu 0, hu 1, h0, abs_neg]
  ring

theorem isBitExtractorFor_iff {n : ℕ} (ext : (Fin n → ZMod 2) → ZMod 2)
    (X : PMF (Fin n → ZMod 2)) (ε : ℝ) :
    IsBitExtractorFor ext X ε ↔ |((X.map ext) 1).toReal - 1 / 2| ≤ ε := by
  rw [IsBitExtractorFor, dist_uniformOfFintype_zmod2]

theorem isConvexComb_iff {α : Type*} {𝒳 : Set (PMF α)} {Y : PMF α} :
    IsConvexComb 𝒳 Y ↔
      ∃ (ι : Type) (_ : Fintype ι) (w : PMF ι) (X : ι → PMF α),
        (∀ i ∈ w.support, X i ∈ 𝒳) ∧ Y = w.bind X := by
  rfl

theorem isCloseToConvexComb_iff {α : Type*} [Fintype α] {𝒳 : Set (PMF α)} {ε : ℝ} {Y : PMF α} :
    IsCloseToConvexComb 𝒳 ε Y ↔ ∃ Z : PMF α, IsConvexComb 𝒳 Z ∧ dist Y Z ≤ ε := by
  rfl

theorem isLocalMap_iff {m n d : ℕ} {f : (Fin m → ZMod 2) → (Fin n → ZMod 2)} :
    IsLocalMap d f ↔
      ∀ j : Fin n, ∃ S : Finset (Fin m), S.card ≤ d ∧
        ∀ x y : Fin m → ZMod 2, (∀ i ∈ S, x i = y i) → f x j = f y j := by
  rfl

theorem isLocalSource_iff {n d : ℕ} {X : PMF (Fin n → ZMod 2)} :
    IsLocalSource n d X ↔
      ∃ (m : ℕ) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)),
        IsLocalMap d f ∧ X = (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f := by
  rfl

theorem isDecisionForestMap_iff {m n d : ℕ} {f : (Fin m → ZMod 2) → (Fin n → ZMod 2)} :
    IsDecisionForestMap d f ↔
      ∀ j : Fin n, ∃ t : Cslib.DecisionTree (Fin m) Bool, t.depth ≤ d ∧
        ∀ x : Fin m → ZMod 2, boolEquivZMod2 (t.eval ((bitStringEquivF2 m).symm x)) = f x j := by
  rfl

theorem isDecisionForestSource_iff {n d : ℕ} {X : PMF (Fin n → ZMod 2)} :
    IsDecisionForestSource n d X ↔
      ∃ (m : ℕ) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)),
        IsDecisionForestMap d f ∧
        X = (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f := by
  rfl

theorem isDegreeMap_iff {m n d : ℕ} {f : (Fin m → ZMod 2) → (Fin n → ZMod 2)} :
    IsDegreeMap d f ↔
      ∀ j : Fin n, ∃ p : F2Poly m d, ∀ x : Fin m → ZMod 2, MvPolynomial.eval x p.1 = f x j := by
  rfl

theorem isDegreeSource_iff {n d : ℕ} {X : PMF (Fin n → ZMod 2)} :
    IsDegreeSource n d X ↔
      ∃ (m : ℕ) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)),
        IsDegreeMap d f ∧ X = (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f := by
  rfl

theorem isACPlusCircuitMap_iff {m n s : ℕ} {f : (Fin m → ZMod 2) → (Fin n → ZMod 2)} :
    IsACPlusCircuitMap s f ↔
      ∃ C : Cslib.Circuits.Circuit ACPlusSignature m n, C.size ≤ s ∧
        ∀ x : Fin m → ZMod 2,
          bitStringEquivF2 n (C.eval acPlusInterpretation ((bitStringEquivF2 m).symm x)) = f x := by
  rfl

theorem isACPlusCircuitSource_iff {n s : ℕ} {X : PMF (Fin n → ZMod 2)} :
    IsACPlusCircuitSource n s X ↔
      ∃ (m : ℕ) (f : (Fin m → ZMod 2) → (Fin n → ZMod 2)),
        IsACPlusCircuitMap s f ∧
        X = (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)).map f := by
  rfl

theorem isDisperserFor_iff {n : ℕ} {disp : (Fin n → ZMod 2) → ZMod 2}
    {X : PMF (Fin n → ZMod 2)} :
    IsDisperserFor disp X ↔ (X.map disp).support = Set.univ := by
  rfl

theorem isDisperser_iff {n : ℕ} {disp : (Fin n → ZMod 2) → ZMod 2}
    {𝒳 : Set (PMF (Fin n → ZMod 2))} {k : ℝ} :
    IsDisperser disp 𝒳 k ↔
      ∀ X ∈ 𝒳, k ≤ Cslib.Probability.PMF.minEntropy X → IsDisperserFor disp X := by
  rfl

theorem isBitExtractor_iff {n : ℕ} {ext : (Fin n → ZMod 2) → ZMod 2}
    {𝒳 : Set (PMF (Fin n → ZMod 2))} {k ε : ℝ} :
    IsBitExtractor ext 𝒳 k ε ↔
      ∀ X ∈ 𝒳, k ≤ Cslib.Probability.PMF.minEntropy X → IsBitExtractorFor ext X ε := by
  rfl

theorem isDetExtractorFor_iff {n m : ℕ} {ext : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {X : PMF (Fin n → ZMod 2)} {ε : ℝ} :
    IsDetExtractorFor ext X ε ↔
      dist (X.map ext) (Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod 2)) ≤ ε := by
  rfl

theorem isDetExtractor_iff {n m : ℕ} {ext : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {𝒳 : Set (PMF (Fin n → ZMod 2))} {k ε : ℝ} :
    IsDetExtractor ext 𝒳 k ε ↔
      ∀ X ∈ 𝒳, k ≤ Cslib.Probability.PMF.minEntropy X → IsDetExtractorFor ext X ε := by
  rfl

theorem boolEquivZMod2_true : boolEquivZMod2 true = 1 := by rfl

theorem boolEquivZMod2_false : boolEquivZMod2 false = 0 := by rfl

theorem boolEquivZMod2_symm_one : boolEquivZMod2.symm 1 = true := by rfl

theorem boolEquivZMod2_symm_zero : boolEquivZMod2.symm 0 = false := by rfl

theorem bitStringEquivF2_apply {n : ℕ} (x : Cslib.BitString n) (i : Fin n) :
    bitStringEquivF2 n x i = boolEquivZMod2 (x i) := by
  rfl

theorem bitStringEquivF2_symm_apply {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    (bitStringEquivF2 n).symm x i = boolEquivZMod2.symm (x i) := by
  rfl

end Papers.arxiv_2405_10277
