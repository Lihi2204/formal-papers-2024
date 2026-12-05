module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Linckelmann, "The operad of Latin
   hypercubes", arXiv:2402.19077 (v2), https://arxiv.org/abs/2402.19077v2, DOI:
   https://doi.org/10.1017/S0017089525000047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2402_19077.GraphsAndSections
public import Papers.arxiv_2402_19077.SetOperad

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Transversals, Hypercube Graphs, and the Category of Fixed-Dimension Latin Hypercubes

Formalizes the concluding remarks of Section 5 of Linckelmann's *The operad of Latin
hypercubes* (`arXiv:2402.19077v2`, `main.tex`, `lines 863–921`)
under standard Lean axioms: categorical and set-theoretic transversals with Wanless's
`\Delta`-Lemma and the `ZMod n` involution sum; hypercube graphs with a `d = 3`
two-common-coordinate counterexample and sharp `d`-coordinate and `d = 2` uniqueness; and the
category of fixed-dimension Latin hypercubes with its graph-section automorphism group and two-way
isomorphism separation.

## Main declarations

- Transversals and `\Delta`-Lemma (`lines 863–888`): `IsTransversal`, `IsTransversal.mono`,
  `TransversalContainedIn`, `mono_of_comp_eq_transversal`, `IsTransversalSubset`,
  `isTransversalSubset_iff_exists_isTransversal`, `altSum`, `involutionSum`,
  `sum_univ_eq_involutionSum`, `sum_altSum_transversal_eq`, `involutionSum_zmod`,
  `zmodThree_diagonal_transversal_witness`, `zmodFour_transversal_and_no_sub_transversal`.
- Hypercube graphs and uniqueness (`lines 890–903`): `hypercubeGraph`,
  `IsHypercubeIso.hypercubeGraphIso`, `subsetHypercubeGraph`, `hypercubeGraphSubsetIso`,
  `erratum_hypercubeGraph_two_common_coords_d3`, `not_forall_eq_of_two_common_coords`,
  `IsLatinHypercube.eq_of_eq_on_succAbove`, `IsLatinHypercubeSubset.eq_of_eq_on_ne`,
  `IsLatinHypercubeSubset.eq_of_two_common_coords_d2`.
- Category of fixed-dimension Latin hypercubes (`lines 905–921`): `FixedDimHypercube`,
  `instCategoryFixedDimHypercube`, `piMap_comp_prodGraph_eq_iff`, `prodGraphAutSubgroup`,
  `prodGraphAutMulEquiv`, `nonempty_iso_finThreeShift_not_areIsomorphicHypercubes`,
  `areIsomorphicHypercubes_finTwoDiag_isEmpty_iso`.

## Formalization notes

- Statement discrepancy at `main.tex:900–902`: sharing two coordinates in a `d`-dimensional Latin
  hypercube `L ⊆ X^(d+1)` forces equality for `d ≤ 2`
  (`IsLatinHypercubeSubset.eq_of_two_common_coords_d2`), whereas in general dimension `d`
  uniqueness requires agreement at `d` coordinates (`IsLatinHypercube.eq_of_eq_on_succAbove`,
  `IsLatinHypercubeSubset.eq_of_eq_on_ne`). Counterexample at `d = 3` on `X = Fin 2` in
  `erratum_hypercubeGraph_two_common_coords_d3`.
-/

public section

namespace Papers.arxiv_2402_19077

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

/-! ### Transversals and Wanless's `\Delta`-Lemma -/

section Transversals

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]

/-- A categorical transversal of positive dimension `d` in `∏ᶜ fun _ : Fin (d + 1) ↦ X` is a
morphism `σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X` with `0 < d` whose coordinate projections are
isomorphisms. -/
structure IsTransversal {X : C} {d : ℕ} (σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) : Prop where
  /-- The dimension `d` of a transversal is positive. -/
  pos : 0 < d
  /-- Every coordinate projection restricts along `σ` to an automorphism of `X`. -/
  isIso_comp_π : ∀ i : Fin (d + 1), IsIso (σ ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i)

/-- Equivalence characterization of `IsTransversal`. -/
@[grind =]
theorem isTransversal_iff {X : C} {d : ℕ} (σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) :
    IsTransversal σ ↔
      0 < d ∧ ∀ i : Fin (d + 1), IsIso (σ ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i) :=
  ⟨fun h ↦ ⟨h.pos, h.isIso_comp_π⟩, fun ⟨hpos, hiso⟩ ↦ ⟨hpos, hiso⟩⟩

/-- Every categorical transversal `σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X` is a monomorphism. -/
theorem IsTransversal.mono {X : C} {d : ℕ} {σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (hσ : IsTransversal σ) : Mono σ := by
  have : IsIso (σ ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) 0) := hσ.isIso_comp_π 0
  exact mono_of_mono_fac (h := σ ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) 0) rfl

/-- Containment of `σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X` in `lam` via a factorization `ι : X ⟶ L`. -/
def TransversalContainedIn {X L : C} {d : ℕ}
    (σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) : Prop :=
  ∃ ι : X ⟶ L, ι ≫ lam = σ

/-- Unfolding definition of `TransversalContainedIn`. -/
lemma transversalContainedIn_def {X L : C} {d : ℕ}
    (σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) :
    TransversalContainedIn σ lam = (∃ ι : X ⟶ L, ι ≫ lam = σ) := by rfl

/-- Equivalence characterization of `TransversalContainedIn`. -/
@[grind =]
theorem transversalContainedIn_iff {X L : C} {d : ℕ}
    (σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) :
    TransversalContainedIn σ lam ↔ ∃ ι : X ⟶ L, ι ≫ lam = σ := by rfl

/-- Any morphism `ι : X ⟶ L` factoring a transversal `σ` through `lam` is a monomorphism. -/
theorem mono_of_comp_eq_transversal {X L : C} {d : ℕ}
    {σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    {ι : X ⟶ L} (hσ : IsTransversal σ) (hι : ι ≫ lam = σ) : Mono ι := by
  have : Mono σ := hσ.mono
  exact mono_of_mono_fac hι

/-- If `lam` is a Latin hypercube, any morphism `ι : X ⟶ L` witnessing `ι ≫ lam = σ` is unique. -/
theorem eq_of_comp_eq_of_isLatinHypercube {X L : C} {d : ℕ}
    {σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (hlam : IsLatinHypercube lam) {ι₁ ι₂ : X ⟶ L}
    (h₁ : ι₁ ≫ lam = σ) (h₂ : ι₂ ≫ lam = σ) : ι₁ = ι₂ := by
  have : Mono lam := hlam.mono
  exact (cancel_mono lam).mp (h₁.trans h₂.symm)

end Transversals

section SetTransversals

/-- A subset `T ⊆ (Fin (d + 1) → X)` is a set-theoretic transversal of dimension `d` if `0 < d`
and `T` is the range of `σ : X → Fin (d + 1) → X` with bijective coordinate maps. -/
def IsTransversalSubset {X : Type v} {d : ℕ} (T : Set (Fin (d + 1) → X)) : Prop :=
  0 < d ∧ ∃ σ : X → Fin (d + 1) → X,
    (∀ i : Fin (d + 1), Function.Bijective fun x ↦ σ x i) ∧ T = Set.range σ

/-- Unfolding definition of `IsTransversalSubset`. -/
lemma isTransversalSubset_def {X : Type v} {d : ℕ} (T : Set (Fin (d + 1) → X)) :
    IsTransversalSubset T = (0 < d ∧ ∃ σ : X → Fin (d + 1) → X,
      (∀ i : Fin (d + 1), Function.Bijective fun x ↦ σ x i) ∧ T = Set.range σ) := by rfl

/-- Equivalence characterization of `IsTransversalSubset`. -/
@[grind =]
theorem isTransversalSubset_iff {X : Type v} {d : ℕ} (T : Set (Fin (d + 1) → X)) :
    IsTransversalSubset T ↔ 0 < d ∧ ∃ σ : X → Fin (d + 1) → X,
      (∀ i : Fin (d + 1), Function.Bijective fun x ↦ σ x i) ∧ T = Set.range σ := by rfl

/-- In `Type v`, `IsTransversal σ` holds iff `0 < d` and every coordinate map is bijective. -/
theorem isTransversal_type_iff {X : Type v} {d : ℕ} (σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) :
    IsTransversal σ ↔
      0 < d ∧ ∀ i : Fin (d + 1),
        Function.Bijective fun x ↦ Pi.π (fun _ : Fin (d + 1) ↦ X) i (σ x) := by
  rw [isTransversal_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ isIso_iff_bijective _

/-- Equivalence between `IsTransversalSubset T` and existence of a categorical transversal
`σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X` in `Type v` with coordinate range `T`. -/
theorem isTransversalSubset_iff_exists_isTransversal {X : Type v} {d : ℕ}
    (T : Set (Fin (d + 1) → X)) :
    IsTransversalSubset T ↔
      ∃ σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X,
        IsTransversal σ ∧
          T = Set.range (fun x i ↦ Pi.π (fun _ : Fin (d + 1) ↦ X) i (σ x)) ∧
          AreIsomorphicHypercubes σ (subsetHypercubeHom T) := by
  rw [isTransversalSubset_iff]
  refine ⟨?_, fun ⟨σ, hσ, hT, _⟩ ↦ ?_⟩
  · rintro ⟨hd, f, hbij, rfl⟩
    let σ : X ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X := Pi.lift fun i ↦ ↾fun x ↦ f x i
    have hcoord (x : X) (i : Fin (d + 1)) : Pi.π (fun _ : Fin (d + 1) ↦ X) i (σ x) = f x i := by
      change (Pi.lift (fun j ↦ ↾fun y ↦ f y j) ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i) x = f x i
      rw [Pi.lift_comp_π]; rfl
    have hσ : IsTransversal σ :=
      (isTransversal_type_iff σ).mpr ⟨hd, fun i ↦ by simpa only [hcoord] using hbij i⟩
    let e : X ≃ ↥(Set.range f) :=
      Equiv.ofInjective f (fun _ _ h ↦ (hbij 0).injective (congrFun h 0))
    refine ⟨σ, hσ, by ext t; simp [hcoord], ⟨⟨e.toIso, Pi.hom_ext _ _ fun i ↦ ?_⟩⟩⟩
    ext x
    change Pi.π (fun _ : Fin (d + 1) ↦ X) i (subsetHypercubeHom (Set.range f) (e x)) =
      Pi.π (fun _ : Fin (d + 1) ↦ X) i (σ x)
    rw [pi_subsetHypercubeHom_apply, hcoord]; rfl
  · rw [isTransversal_type_iff] at hσ
    exact ⟨hσ.1, fun x i ↦ Pi.π (fun _ : Fin (d + 1) ↦ X) i (σ x), hσ.2, hT⟩

/-- Alternating sum `∑ i : Fin (d + 1), (-1 : ℤ) ^ (i : ℕ) • x i` in an additive abelian group. -/
def altSum {X : Type*} [AddCommGroup X] {d : ℕ} (x : Fin (d + 1) → X) : X :=
  ∑ i : Fin (d + 1), (-1 : ℤ) ^ (i : ℕ) • x i

/-- Pointwise formula for `altSum`. -/
@[grind =]
theorem altSum_apply {X : Type*} [AddCommGroup X] {d : ℕ} (x : Fin (d + 1) → X) :
    altSum x = ∑ i : Fin (d + 1), (-1 : ℤ) ^ (i : ℕ) • x i := by rfl

/-- Unapplied unfolding of `altSum`. -/
lemma altSum_def {X : Type*} [AddCommGroup X] {d : ℕ} :
    altSum (X := X) (d := d) = fun x ↦ ∑ i : Fin (d + 1), (-1 : ℤ) ^ (i : ℕ) • x i := by rfl

/-- Sum of all involutions (elements of additive order `2`) in a finite abelian group `X`. -/
noncomputable def involutionSum (X : Type*) [Fintype X] [AddCommGroup X] : X :=
  ∑ x ∈ Finset.univ.filter (fun x : X ↦ addOrderOf x = 2), x

/-- Unfolding formula for `involutionSum`. -/
theorem involutionSum_def (X : Type*) [Fintype X] [AddCommGroup X] :
    involutionSum X = ∑ x ∈ Finset.univ.filter (fun x : X ↦ addOrderOf x = 2), x := by rfl

private lemma addOrderOf_eq_two_iff {X : Type*} [AddCommGroup X] (x : X) :
    addOrderOf x = 2 ↔ x ≠ 0 ∧ 2 • x = 0 := by
  refine ⟨fun h ↦ ⟨fun hx ↦ ?_, by rw [← h]; exact addOrderOf_nsmul_eq_zero x⟩,
    fun ⟨hx, h2⟩ ↦ ?_⟩
  · rw [hx, addOrderOf_zero] at h; omega
  · have hdvd : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
    have hpos : 0 < addOrderOf x := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hle : addOrderOf x ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : addOrderOf x ≠ 1 := fun h1 ↦ hx (by
      rw [← one_nsmul x, ← h1, addOrderOf_nsmul_eq_zero])
    omega

/-- In any finite abelian group `X`, the sum of all elements equals `involutionSum X`. -/
theorem sum_univ_eq_involutionSum (X : Type*) [Fintype X] [AddCommGroup X] :
    (∑ x : X, x) = involutionSum X := by
  rw [involutionSum_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ addOrderOf x = 2) (fun x ↦ x)]
  have hzero : (∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ addOrderOf x = 2), x) = 0 := by
    refine Finset.sum_involution (fun x _ ↦ -x) (fun x _ ↦ add_neg_cancel x)
      (fun x hx hne hneg ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ neg_neg x)
    · rw [Finset.mem_filter] at hx
      exact hx.2 ((addOrderOf_eq_two_iff x).mpr
        ⟨hne, by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp hneg.symm⟩)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [addOrderOf_neg]; exact hx.2⟩
  rw [hzero, add_zero]

private lemma sum_neg_one_pow_zsmul {X : Type*} [AddCommGroup X] (d : ℕ) (t : X) :
    (∑ i : Fin (d + 1), (-1 : ℤ) ^ (i : ℕ) • t) = if Odd d then 0 else t := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih]
    by_cases hd : Odd d
    · have hnot : ¬ Odd (d + 1) := by simpa [Nat.odd_add_one] using hd
      simp [hd, hnot, (hd.add_odd odd_one).neg_one_pow]
    · have hodd1 : Odd (d + 1) := (Nat.not_odd_iff_even.mp hd).add_odd odd_one
      simp [hd, hodd1, hodd1.neg_one_pow]

/-- Wanless's `\Delta`-Lemma for finite abelian groups: summing `altSum` over a `d`-dimensional
transversal `T` in `X^(d + 1)` yields `0` when `d` is odd and `involutionSum X` when `d` is
even. -/
theorem sum_altSum_transversal_eq {X : Type*} [Fintype X] [AddCommGroup X] {d : ℕ}
    (T : Finset (Fin (d + 1) → X)) (hT : IsTransversalSubset (T : Set (Fin (d + 1) → X))) :
    ∑ x ∈ T, altSum x = if Odd d then 0 else involutionSum X := by
  obtain ⟨_, σ, hbij, hrange⟩ := hT
  have hinj : Function.Injective σ := fun _ _ h ↦ (hbij 0).injective (congrFun h 0)
  have hTmap : T = Finset.univ.map ⟨σ, hinj⟩ := by
    ext y; rw [← Finset.mem_coe, hrange, Finset.mem_map]; simp
  rw [hTmap, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, altSum_apply]
  rw [Finset.sum_comm]
  have hcoord (i : Fin (d + 1)) :
      (∑ x : X, (-1 : ℤ) ^ (i : ℕ) • σ x i) = (-1 : ℤ) ^ (i : ℕ) • involutionSum X := by
    rw [← Finset.smul_sum]
    congr 1
    exact (Equiv.sum_comp (Equiv.ofBijective (fun x ↦ σ x i) (hbij i)) (fun x ↦ x)).trans
      (sum_univ_eq_involutionSum X)
  simp_rw [hcoord]
  exact sum_neg_one_pow_zsmul d (involutionSum X)

/-- For any positive integer `n`, the sum of involutions in `ZMod n` is `0` if `n` is odd and
`((n / 2 : ℕ) : ZMod n)` if `n` is even. -/
theorem involutionSum_zmod (n : ℕ) [NeZero n] :
    involutionSum (ZMod n) = if Odd n then 0 else ((n / 2 : ℕ) : ZMod n) := by
  have hn : 0 < n := NeZero.pos n
  rw [involutionSum_def]
  have hmem (x : ZMod n) : addOrderOf x = 2 ↔ 2 * x.val = n := by
    rw [addOrderOf_eq_two_iff]
    have hxlt : x.val < n := x.val_lt
    have hx0 : x ≠ 0 ↔ x.val ≠ 0 := not_iff_not.mpr (ZMod.val_eq_zero x).symm
    have hcast : (2 • x : ZMod n) = ((2 * x.val : ℕ) : ZMod n) := by
      rw [two_nsmul, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, two_mul]
    rw [hx0, hcast, ZMod.natCast_eq_zero_iff]
    refine ⟨fun ⟨hv0, k, hk⟩ ↦ ?_, fun h2v ↦ ⟨by omega, 1, by omega⟩⟩
    rcases k with _ | _ | k
    · rw [Nat.mul_zero] at hk; omega
    · rw [Nat.mul_one] at hk; exact hk
    · rw [Nat.mul_succ, Nat.mul_succ] at hk; omega
  split_ifs with hodd
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_filter, hmem] at hx; obtain ⟨m, rfl⟩ := hodd; omega
  · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hodd
    have hdiv : n / 2 = m := by omega
    let half : ZMod n := ((n / 2 : ℕ) : ZMod n)
    have hhalf_val : half.val = m := by
      dsimp only [half]; rw [hdiv]; exact ZMod.val_natCast_of_lt (by omega)
    have hfilt : Finset.univ.filter (fun x : ZMod n ↦ addOrderOf x = 2) = {half} := by
      ext x; rw [Finset.mem_filter, Finset.mem_singleton, hmem]
      simp only [Finset.mem_univ, true_and]
      exact ⟨fun h2x ↦ ZMod.val_injective n (by rw [hhalf_val]; omega),
        fun h ↦ by rw [h, hhalf_val]; omega⟩
    rw [hfilt, Finset.sum_singleton]

end SetTransversals

/-! ### Graph of a Latin hypercube, Remark 5.5 counterexample, and sharp uniqueness -/

section HypercubeGraph

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C]

/-- The simple graph of `lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X` in a Cartesian monoidal category
`C`, with vertices `𝟙_ C ⟶ L` and edges between distinct points sharing a coordinate. -/
def hypercubeGraph {X L : C} {d : ℕ}
    (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) : SimpleGraph (𝟙_ C ⟶ L) where
  Adj η θ :=
    η ≠ θ ∧ ∃ i : Fin (d + 1),
      η ≫ lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i = θ ≫ lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i
  symm := ⟨fun _ _ ⟨hne, i, hi⟩ ↦ ⟨hne.symm, i, hi.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization in `hypercubeGraph lam`. -/
@[grind =]
theorem hypercubeGraph_adj {X L : C} {d : ℕ}
    (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) (η θ : 𝟙_ C ⟶ L) :
    (hypercubeGraph lam).Adj η θ ↔
      η ≠ θ ∧ ∃ i : Fin (d + 1),
        η ≫ lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i =
          θ ≫ lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i := by rfl

/-- An isomorphism `IsHypercubeIso lam lam'` induces `hypercubeGraph lam ≃g hypercubeGraph lam'`. -/
def IsHypercubeIso.hypercubeGraphIso {X L L' : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (α : IsHypercubeIso lam lam') : hypercubeGraph lam ≃g hypercubeGraph lam' where
  toFun η := η ≫ α.iso.hom
  invFun θ := θ ≫ α.iso.inv
  left_inv η := by simp
  right_inv θ := by simp
  map_rel_iff' {η θ} := by
    simp only [Equiv.coe_fn_mk, hypercubeGraph_adj, Category.assoc, α.comp_eq_assoc]
    refine and_congr_left' ⟨fun h heq ↦ h (congrArg (· ≫ α.iso.hom) heq), fun h heq ↦ h ?_⟩
    simpa using congrArg (· ≫ α.iso.inv) heq

end HypercubeGraph

section SubsetHypercubeGraph

/-- Set-theoretic common-coordinate graph on `L ⊆ (Fin (d + 1) → X)`. -/
def subsetHypercubeGraph {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X)) : SimpleGraph ↥L where
  Adj x y := x ≠ y ∧ ∃ i : Fin (d + 1), x.1 i = y.1 i
  symm := ⟨fun _ _ ⟨hne, i, hi⟩ ↦ ⟨hne.symm, i, hi.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization in `subsetHypercubeGraph L`. -/
@[grind =]
theorem subsetHypercubeGraph_adj {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X)) (x y : ↥L) :
    (subsetHypercubeGraph L).Adj x y ↔ x ≠ y ∧ ∃ i : Fin (d + 1), x.1 i = y.1 i := by rfl

/-- Graph isomorphism identifying `hypercubeGraph (subsetHypercubeHom L)` in `Type v` with
`subsetHypercubeGraph L`. -/
noncomputable def hypercubeGraphSubsetIso {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X)) :
    hypercubeGraph (subsetHypercubeHom L) ≃g subsetHypercubeGraph L where
  toFun η := η PUnit.unit
  invFun x := ↾fun _ ↦ x
  left_inv η := ConcreteCategory.hom_ext _ _ fun u ↦ by cases u; rfl
  right_inv _ := rfl
  map_rel_iff' {η θ} := by
    simp only [Equiv.coe_fn_mk, subsetHypercubeGraph_adj, hypercubeGraph_adj,
      subsetHypercubeHom_comp_π]
    refine and_congr
      ⟨fun h heq ↦ h (congrArg (fun f ↦ f PUnit.unit) heq),
        fun h heq ↦ h (ConcreteCategory.hom_ext _ _ fun u ↦ by cases u; exact heq)⟩
      (exists_congr fun i ↦
        ⟨fun hi ↦ ConcreteCategory.hom_ext _ _ fun u ↦ by cases u; exact hi,
          fun hi ↦ congrArg (fun f : 𝟙_ (Type v) ⟶ X ↦ f PUnit.unit) hi⟩)

private def finTwoAddThreeMap (x : Fin 3 → Fin 2) : Fin 2 := x 0 + x 1 + x 2

private lemma isLatinMap_finTwoAddThreeMap : IsLatinMap finTwoAddThreeMap := by
  rw [isLatinMap_fin_iff]
  intro s y c
  refine ⟨c - y 0 - y 1, ?_, fun a ha ↦ ?_⟩
  · fin_cases s
    · change (c - y 0 - y 1) + y 0 + y 1 = c; rw [sub_sub, add_assoc, sub_add_cancel]
    · change y 0 + (c - y 0 - y 1) + y 1 = c
      rw [add_comm (y 0), sub_sub, add_assoc, sub_add_cancel]
    · change y 0 + y 1 + (c - y 0 - y 1) = c; rw [sub_sub, add_comm, sub_add_cancel]
  · fin_cases s
    · change a + y 0 + y 1 = c at ha; rw [← ha, sub_sub, add_assoc, add_sub_cancel_right]
    · change y 0 + a + y 1 = c at ha
      rw [← ha, add_comm (y 0) a, sub_sub, add_assoc, add_sub_cancel_right]
    · change y 0 + y 1 + a = c at ha
      rw [← ha, sub_sub, add_comm (y 0 + y 1) a, add_sub_cancel_right]

/-- Counterexample in dimension `d = 3` on `X = Fin 2`: the Latin hypercube
`L = graphSubset (fun x : Fin 3 → Fin 2 ↦ x 0 + x 1 + x 2)` contains two distinct tuples
`![0, 0, 0, 0]` and `![0, 0, 1, 1]` that agree at the two distinct coordinates `0` and `1`. -/
theorem erratum_hypercubeGraph_two_common_coords_d3 :
    let L : Set (Fin 4 → Fin 2) := graphSubset (fun x : Fin 3 → Fin 2 ↦ x 0 + x 1 + x 2)
    let x : Fin 4 → Fin 2 := ![0, 0, 0, 0]
    let y : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    IsLatinHypercubeSubset L ∧ IsLatinHypercube (subsetHypercubeHom L) ∧
      x ∈ L ∧ y ∈ L ∧ x ≠ y ∧ (0 : Fin 4) ≠ 1 ∧ x 0 = y 0 ∧ x 1 = y 1 := by
  dsimp only
  have hsub : IsLatinHypercubeSubset (graphSubset (fun x : Fin 3 → Fin 2 ↦ x 0 + x 1 + x 2)) :=
    (isLatinMap_iff_isLatinHypercubeSubset_graphSubset (by decide : 0 < 3)
      finTwoAddThreeMap).mp isLatinMap_finTwoAddThreeMap
  refine ⟨hsub, (isLatinHypercube_subsetHypercubeHom_iff _).mpr hsub,
    by rw [mem_graphSubset_iff]; decide, by rw [mem_graphSubset_iff]; decide,
    fun hxy ↦ (by decide : (0 : Fin 2) ≠ 1) (congrFun hxy 2), by decide, rfl, rfl⟩

/-- Counterexample showing that over nonempty sets in general dimension `d`, two elements of a
Latin hypercube subset sharing two distinct coordinates need not be equal. -/
theorem not_forall_eq_of_two_common_coords :
    ¬ (∀ {X : Type} [Nonempty X] {d : ℕ} {L : Set (Fin (d + 1) → X)},
      IsLatinHypercubeSubset L → ∀ {x y : Fin (d + 1) → X}, x ∈ L → y ∈ L →
      ∀ {i j : Fin (d + 1)}, i ≠ j → x i = y i → x j = y j → x = y) := by
  intro h
  obtain ⟨hsub, _, hx, hy, hne, hij, h0, h1⟩ := erratum_hypercubeGraph_two_common_coords_d3
  exact hne (h hsub hx hy hij h0 h1)

/-- Sharp categorical uniqueness: if `lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X` is a Latin hypercube
and `u, v : Z ⟶ L` agree at all `d` coordinates `s.succAbove k` (`k : Fin d`), then `u = v`. -/
theorem IsLatinHypercube.eq_of_eq_on_succAbove
    {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]
    {X L Z : C} {d : ℕ} {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (hlam : IsLatinHypercube lam) (s : Fin (d + 1)) {u v : Z ⟶ L}
    (heq : ∀ k : Fin d,
      u ≫ lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) (s.succAbove k) =
        v ≫ lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) (s.succAbove k)) : u = v := by
  have : IsIso (lam ≫ dropProj X d s) := hlam.isIso_dropProj s
  refine (cancel_mono (lam ≫ dropProj X d s)).mp (Pi.hom_ext _ _ fun k ↦ ?_)
  simp only [Category.assoc, dropProj_comp_π]
  exact heq k

/-- Sharp set-theoretic uniqueness: two tuples in a `d`-dimensional Latin hypercube subset
`L ⊆ (Fin (d + 1) → X)` that agree at every coordinate `i ≠ s` are equal. -/
theorem IsLatinHypercubeSubset.eq_of_eq_on_ne {X : Type v} {d : ℕ}
    {L : Set (Fin (d + 1) → X)} (hL : IsLatinHypercubeSubset L) (s : Fin (d + 1))
    {x y : Fin (d + 1) → X} (hx : x ∈ L) (hy : y ∈ L)
    (heq : ∀ i : Fin (d + 1), i ≠ s → x i = y i) : x = y := by
  obtain ⟨_, huniq_all⟩ := (isLatinHypercubeSubset_iff L).mp hL
  obtain ⟨z, _, hz⟩ := huniq_all s (fun k ↦ y (s.succAbove k))
  exact (hz x ⟨hx, fun k ↦ heq (s.succAbove k) (Fin.succAbove_ne s k)⟩).trans
    (hz y ⟨hy, fun _ ↦ rfl⟩).symm

/-- Dimension-`2` uniqueness: if `L ⊆ (Fin 3 → X)` is a `2`-dimensional Latin hypercube subset
(a Latin square) and two tuples `x, y ∈ L` share two distinct coordinates `i ≠ j`, then `x = y`. -/
theorem IsLatinHypercubeSubset.eq_of_two_common_coords_d2 {X : Type v}
    {L : Set (Fin 3 → X)} (hL : IsLatinHypercubeSubset L)
    {x y : Fin 3 → X} (hx : x ∈ L) (hy : y ∈ L)
    {i j : Fin 3} (hij : i ≠ j) (hi : x i = y i) (hj : x j = y j) : x = y := by
  have step (s : Fin 3) (h0 : (0 : Fin 3) ≠ s → x 0 = y 0)
      (h1 : (1 : Fin 3) ≠ s → x 1 = y 1) (h2 : (2 : Fin 3) ≠ s → x 2 = y 2) : x = y :=
    hL.eq_of_eq_on_ne s hx hy fun k hk ↦ by fin_cases k; exacts [h0 hk, h1 hk, h2 hk]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact step 2 (fun _ ↦ hi) (fun _ ↦ hj) (fun h ↦ (h rfl).elim)
  · exact step 1 (fun _ ↦ hi) (fun h ↦ (h rfl).elim) (fun _ ↦ hj)
  · exact step 2 (fun _ ↦ hj) (fun _ ↦ hi) (fun h ↦ (h rfl).elim)
  · exact (hij rfl).elim
  · exact step 0 (fun h ↦ (h rfl).elim) (fun _ ↦ hi) (fun _ ↦ hj)
  · exact step 1 (fun _ ↦ hj) (fun h ↦ (h rfl).elim) (fun _ ↦ hi)
  · exact step 0 (fun h ↦ (h rfl).elim) (fun _ ↦ hj) (fun _ ↦ hi)
  · exact (hij rfl).elim

end SubsetHypercubeGraph

/-! ### Category of fixed-dimension Latin hypercubes -/

section FixedDimCategory

/-- Object of the category of `d`-dimensional Latin hypercubes `X^d ⟶ X^(d + 1)` over varying
objects `X : C` in a category with finite products. -/
structure FixedDimHypercube (C : Type u) [Category.{v, u} C] [HasFiniteProducts C]
    (d : ℕ) : Type (max u v) where
  /-- The underlying base object `X : C`. -/
  carrier : C
  /-- The Latin hypercube morphism `X^d ⟶ X^(d + 1)`. -/
  hom : (∏ᶜ fun _ : Fin d ↦ carrier) ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ carrier
  /-- Witness that `hom` is a `d`-dimensional Latin hypercube over `carrier`. -/
  isLatinHypercube : IsLatinHypercube hom

/-- A morphism `A ⟶ B` in `FixedDimHypercube C d` is a morphism `ι : A.carrier ⟶ B.carrier`
intertwining `A.hom` and `B.hom` via `d`-fold and `(d + 1)`-fold product maps. -/
@[ext]
structure FixedDimHypercube.Hom {C : Type u} [Category.{v, u} C] [HasFiniteProducts C] {d : ℕ}
    (A B : FixedDimHypercube C d) : Type v where
  /-- The underlying morphism on base objects. -/
  hom : A.carrier ⟶ B.carrier
  /-- Intertwining relation `ι^(× d) ≫ B.hom = A.hom ≫ ι^(× (d + 1))`. -/
  comm :
    Limits.Pi.map (fun _ : Fin d ↦ hom) ≫ B.hom =
      A.hom ≫ Limits.Pi.map (fun _ : Fin (d + 1) ↦ hom)

attribute [reassoc] FixedDimHypercube.Hom.comm

/-- Category instance on `FixedDimHypercube C d`. -/
noncomputable instance instCategoryFixedDimHypercube (C : Type u) [Category.{v, u} C]
    [HasFiniteProducts C] (d : ℕ) : Category.{v, max u v} (FixedDimHypercube C d) where
  Hom := FixedDimHypercube.Hom
  id A := { hom := 𝟙 A.carrier, comm := by simp [Limits.Pi.map_id] }
  comp φ ψ :=
    { hom := φ.hom ≫ ψ.hom
      comm := by
        rw [← Limits.Pi.map_comp_map, ← Limits.Pi.map_comp_map, Category.assoc, ψ.comm,
          φ.comm_assoc] }

namespace FixedDimHypercube

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C] {d : ℕ}

/-- Extensionality for morphisms in `FixedDimHypercube C d`. -/
@[ext]
theorem hom_ext {A B : FixedDimHypercube C d} {φ ψ : A ⟶ B} (h : φ.hom = ψ.hom) : φ = ψ :=
  Hom.ext h

/-- The underlying morphism of `𝟙 A` in `FixedDimHypercube C d` is `𝟙 A.carrier`. -/
@[simp]
lemma id_hom (A : FixedDimHypercube C d) : (𝟙 A : A ⟶ A).hom = 𝟙 A.carrier := by rfl

/-- The underlying morphism of `φ ≫ ψ` in `FixedDimHypercube C d` is `φ.hom ≫ ψ.hom`. -/
@[simp, reassoc]
lemma comp_hom {A B D : FixedDimHypercube C d} (φ : A ⟶ B) (ψ : B ⟶ D) :
    (φ ≫ ψ).hom = φ.hom ≫ ψ.hom := by rfl

/-- Construct an isomorphism in `FixedDimHypercube C d` from an intertwining isomorphism
`e : A.carrier ≅ B.carrier`. -/
@[expose, simps]
noncomputable def mkIso {A B : FixedDimHypercube C d} (e : A.carrier ≅ B.carrier)
    (hcomm : Limits.Pi.map (fun _ : Fin d ↦ e.hom) ≫ B.hom =
      A.hom ≫ Limits.Pi.map (fun _ : Fin (d + 1) ↦ e.hom)) : A ≅ B where
  hom := ⟨e.hom, hcomm⟩
  inv :=
    { hom := e.inv
      comm := by
        have hd_inv : Limits.Pi.map (fun _ : Fin d ↦ e.inv) ≫
            Limits.Pi.map (fun _ : Fin d ↦ e.hom) = 𝟙 _ := by
          rw [Limits.Pi.map_comp_map]; simp [Limits.Pi.map_id]
        have hd1_inv : Limits.Pi.map (fun _ : Fin (d + 1) ↦ e.hom) ≫
            Limits.Pi.map (fun _ : Fin (d + 1) ↦ e.inv) = 𝟙 _ := by
          rw [Limits.Pi.map_comp_map]; simp [Limits.Pi.map_id]
        calc
          Limits.Pi.map (fun _ : Fin d ↦ e.inv) ≫ A.hom
            = Limits.Pi.map (fun _ : Fin d ↦ e.inv) ≫ A.hom ≫
                (Limits.Pi.map (fun _ : Fin (d + 1) ↦ e.hom) ≫
                  Limits.Pi.map (fun _ : Fin (d + 1) ↦ e.inv)) := by rw [hd1_inv, Category.comp_id]
          _ = Limits.Pi.map (fun _ : Fin d ↦ e.inv) ≫
                (Limits.Pi.map (fun _ : Fin d ↦ e.hom) ≫ B.hom) ≫
                Limits.Pi.map (fun _ : Fin (d + 1) ↦ e.inv) := by
              rw [← Category.assoc A.hom, ← hcomm]
          _ = B.hom ≫ Limits.Pi.map (fun _ : Fin (d + 1) ↦ e.inv) := by
              rw [← Category.assoc (Limits.Pi.map (fun _ : Fin d ↦ e.inv)),
                ← Category.assoc (Limits.Pi.map (fun _ : Fin d ↦ e.inv)),
                hd_inv, Category.id_comp] }
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

/-- A morphism `φ : A ⟶ B` in `FixedDimHypercube C d` is an isomorphism iff `φ.hom` is. -/
theorem isIso_iff_isIso_hom {A B : FixedDimHypercube C d} (φ : A ⟶ B) :
    IsIso φ ↔ IsIso φ.hom := by
  refine ⟨fun h ↦ ⟨⟨(inv φ).hom, ?_, ?_⟩⟩, fun h ↦ ?_⟩
  · rw [← comp_hom, IsIso.hom_inv_id, id_hom]
  · rw [← comp_hom, IsIso.inv_hom_id, id_hom]
  · exact ⟨⟨(mkIso (asIso φ.hom) φ.comm).inv, (mkIso (asIso φ.hom) φ.comm).hom_inv_id,
      (mkIso (asIso φ.hom) φ.comm).inv_hom_id⟩⟩

/-- Bundled fixed-dimension Latin hypercube `⟨X, prodGraph X f, hf⟩` for `f ∈ latinHomSet X d`. -/
noncomputable abbrev ofLatinHom {X : C} {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (hf : f ∈ latinHomSet X d) : FixedDimHypercube C d where
  carrier := X
  hom := prodGraph X f
  isLatinHypercube := (mem_latinHomSet_iff X d f).mp hf

end FixedDimHypercube

section Automorphisms

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]

/-- For graph sections `prodGraph X f` and `prodGraph Y g`, `ι : X ⟶ Y` intertwines them iff
`f ≫ ι = Limits.Pi.map (fun _ : Fin d ↦ ι) ≫ g`. -/
theorem piMap_comp_prodGraph_eq_iff {X Y : C} {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (g : (∏ᶜ fun _ : Fin d ↦ Y) ⟶ Y) (ι : X ⟶ Y) :
    Limits.Pi.map (fun _ : Fin d ↦ ι) ≫ prodGraph Y g =
      prodGraph X f ≫ Limits.Pi.map (fun _ : Fin (d + 1) ↦ ι) ↔
      f ≫ ι = Limits.Pi.map (fun _ : Fin d ↦ ι) ≫ g := by
  refine ⟨fun h ↦ ?_, fun h ↦ Pi.hom_ext _ _ fun i ↦ ?_⟩
  · have hlast := congrArg (· ≫ Pi.π (fun _ : Fin (d + 1) ↦ Y) (Fin.last d)) h
    simpa only [Category.assoc, prodGraph_comp_π_last, prodGraph_comp_π_last_assoc,
      Limits.Pi.map_π] using hlast.symm
  · cases i using Fin.lastCases with
    | last => simp [h.symm]
    | cast k => simp

/-- The subgroup of `Aut X` consisting of automorphisms `ι` satisfying
`f ≫ ι.asIso.hom = Limits.Pi.map (fun _ : Fin d ↦ ι.asIso.hom) ≫ f`. -/
noncomputable def prodGraphAutSubgroup {X : C} {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) : Subgroup (Aut X) where
  carrier := {ι : Aut X | f ≫ ι.asIso.hom = Limits.Pi.map (fun _ : Fin d ↦ ι.asIso.hom) ≫ f}
  one_mem' := by simp [Limits.Pi.map_id]
  mul_mem' {α β} hα hβ := by
    change f ≫ (β.asIso.hom ≫ α.asIso.hom) =
      Limits.Pi.map (fun _ : Fin d ↦ β.asIso.hom ≫ α.asIso.hom) ≫ f
    rw [← Limits.Pi.map_comp_map, ← Category.assoc, hβ, Category.assoc, hα, Category.assoc]
  inv_mem' {α} hα := by
    change f ≫ α.asIso.inv = Limits.Pi.map (fun _ : Fin d ↦ α.asIso.inv) ≫ f
    have hinv : Limits.Pi.map (fun _ : Fin d ↦ α.asIso.inv) ≫
        Limits.Pi.map (fun _ : Fin d ↦ α.asIso.hom) = 𝟙 _ := by
      rw [Limits.Pi.map_comp_map]; simp [Limits.Pi.map_id]
    calc
      f ≫ α.asIso.inv
        = (Limits.Pi.map (fun _ : Fin d ↦ α.asIso.inv) ≫
            Limits.Pi.map (fun _ : Fin d ↦ α.asIso.hom)) ≫ f ≫ α.asIso.inv := by
          rw [hinv, Category.id_comp]
      _ = Limits.Pi.map (fun _ : Fin d ↦ α.asIso.inv) ≫
            (Limits.Pi.map (fun _ : Fin d ↦ α.asIso.hom) ≫ f) ≫ α.asIso.inv := by
          simp only [Category.assoc]
      _ = Limits.Pi.map (fun _ : Fin d ↦ α.asIso.inv) ≫ f := by
          rw [← hα, Category.assoc f, Iso.hom_inv_id, Category.comp_id]

/-- Membership characterization for `prodGraphAutSubgroup f`. -/
@[simp, grind =]
theorem mem_prodGraphAutSubgroup_iff {X : C} {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (ι : Aut X) :
    ι ∈ prodGraphAutSubgroup f ↔
      f ≫ ι.asIso.hom = Limits.Pi.map (fun _ : Fin d ↦ ι.asIso.hom) ≫ f := by rfl

/-- Group isomorphism identifying `Aut (FixedDimHypercube.ofLatinHom f hf)` in
`FixedDimHypercube C d` with `prodGraphAutSubgroup f`. -/
noncomputable def prodGraphAutMulEquiv {X : C} {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (hf : f ∈ latinHomSet X d) :
    Aut (FixedDimHypercube.ofLatinHom f hf) ≃* prodGraphAutSubgroup f where
  toFun α :=
    ⟨Aut.of
      { hom := α.asIso.hom.hom
        inv := α.asIso.inv.hom
        hom_inv_id := by rw [← FixedDimHypercube.comp_hom, α.asIso.hom_inv_id]; rfl
        inv_hom_id := by rw [← FixedDimHypercube.comp_hom, α.asIso.inv_hom_id]; rfl },
      (piMap_comp_prodGraph_eq_iff f f α.asIso.hom.hom).mp α.asIso.hom.comm⟩
  invFun ι :=
    Aut.of (FixedDimHypercube.mkIso ι.1.asIso
      ((piMap_comp_prodGraph_eq_iff f f ι.1.asIso.hom).mpr ι.2))
  left_inv α := Aut.ext (Iso.ext (FixedDimHypercube.hom_ext rfl))
  right_inv ι := Subtype.ext (Aut.ext (Iso.ext rfl))
  map_mul' α β := by
    apply Subtype.ext; apply Aut.ext; apply Iso.ext
    simp only [Subgroup.coe_mul, Aut.mul_asIso, Iso.trans_hom]; rfl

end Automorphisms

end FixedDimCategory

/-! ### Two-way isomorphism separation and intended-domain witnesses -/

section SeparationAndWitnesses

private lemma pi_zero_comp_iso_mem_latinHomSet {C : Type u} [Category.{v, u} C]
    [HasFiniteProducts C] {X : C} (e : X ≅ X) :
    (Pi.π (fun _ : Fin 1 ↦ X) 0 ≫ e.hom) ∈ latinHomSet X 1 := by
  rw [mem_latinHomSet_iff]
  refine ⟨Nat.zero_lt_one, fun s ↦ ?_⟩
  cases s using Fin.lastCases with
  | last => rw [prodGraph_comp_dropProj_last]; infer_instance
  | cast j =>
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    have heq : prodGraph X (Pi.π (fun _ : Fin 1 ↦ X) 0 ≫ e.hom) ≫
        dropProj X 1 (0 : Fin 1).castSucc = (Limits.Pi.mapIso fun _ : Fin 1 ↦ e).hom := by
      apply Pi.hom_ext; intro k
      have hk : k = 0 := Subsingleton.elim k 0; subst hk
      have hsa : ((0 : Fin 1).castSucc).succAbove (0 : Fin 1) = Fin.last 1 := rfl
      rw [Category.assoc, dropProj_comp_π, hsa, prodGraph_comp_π_last, Limits.Pi.mapIso_hom_π]
    have : IsIso (Limits.Pi.mapIso fun _ : Fin 1 ↦ e).hom := Iso.isIso_hom _
    rwa [heq]

/-- Unary morphism `t ↦ t₀ + 1` on `Fin 3`. -/
noncomputable def finThreeShiftOneHom : (∏ᶜ fun _ : Fin 1 ↦ Fin 3) ⟶ Fin 3 :=
  Pi.π (fun _ : Fin 1 ↦ Fin 3) 0 ≫ (Equiv.addRight (1 : Fin 3)).toIso.hom

/-- Unary morphism `t ↦ t₀ + 2` on `Fin 3`. -/
noncomputable def finThreeShiftTwoHom : (∏ᶜ fun _ : Fin 1 ↦ Fin 3) ⟶ Fin 3 :=
  Pi.π (fun _ : Fin 1 ↦ Fin 3) 0 ≫ (Equiv.addRight (2 : Fin 3)).toIso.hom

/-- `finThreeShiftOneHom` belongs to `latinHomSet (Fin 3) 1`. -/
theorem finThreeShiftOneHom_mem_latinHomSet : finThreeShiftOneHom ∈ latinHomSet (Fin 3) 1 :=
  pi_zero_comp_iso_mem_latinHomSet (Equiv.addRight (1 : Fin 3)).toIso

/-- `finThreeShiftTwoHom` belongs to `latinHomSet (Fin 3) 1`. -/
theorem finThreeShiftTwoHom_mem_latinHomSet : finThreeShiftTwoHom ∈ latinHomSet (Fin 3) 1 :=
  pi_zero_comp_iso_mem_latinHomSet (Equiv.addRight (2 : Fin 3)).toIso

/-- Fixed-dimension Latin hypercube `x ↦ (x, x + 1)` on `Fin 3`. -/
noncomputable abbrev finThreeShiftOneFixed : FixedDimHypercube (Type 0) 1 :=
  FixedDimHypercube.ofLatinHom finThreeShiftOneHom finThreeShiftOneHom_mem_latinHomSet

/-- Fixed-dimension Latin hypercube `x ↦ (x, x + 2)` on `Fin 3`. -/
noncomputable abbrev finThreeShiftTwoFixed : FixedDimHypercube (Type 0) 1 :=
  FixedDimHypercube.ofLatinHom finThreeShiftTwoHom finThreeShiftTwoHom_mem_latinHomSet

/-- First separation direction: `finThreeShiftOneFixed` (`x ↦ (x, x + 1)`) and
`finThreeShiftTwoFixed` (`x ↦ (x, x + 2)`) are isomorphic in `FixedDimHypercube (Type 0) 1`
(via `x ↦ 2 * x`), yet their underlying morphisms do not satisfy `AreIsomorphicHypercubes`. -/
theorem nonempty_iso_finThreeShift_not_areIsomorphicHypercubes :
    Nonempty (finThreeShiftOneFixed ≅ finThreeShiftTwoFixed) ∧
      ¬ AreIsomorphicHypercubes finThreeShiftOneFixed.hom finThreeShiftTwoFixed.hom := by
  refine ⟨?_, ?_⟩
  · let mulTwo : Fin 3 ≅ Fin 3 :=
      { hom := ↾fun x : Fin 3 ↦ 2 * x, inv := ↾fun x : Fin 3 ↦ 2 * x
        hom_inv_id := by ext x; fin_cases x <;> decide
        inv_hom_id := by ext x; fin_cases x <;> decide }
    refine ⟨FixedDimHypercube.mkIso mulTwo ?_⟩
    dsimp only [finThreeShiftOneFixed, finThreeShiftTwoFixed, FixedDimHypercube.ofLatinHom]
    rw [piMap_comp_prodGraph_eq_iff, finThreeShiftOneHom, finThreeShiftTwoHom,
      Limits.Pi.map_π_assoc, Category.assoc]
    congr 1; ext x; fin_cases x <;> decide
  · intro hiso
    obtain ⟨α, hα⟩ := (areIsomorphicHypercubes_iff _ _).mp hiso
    have hdrop := congrArg (· ≫ dropProj (Fin 3) 1 (Fin.last 1)) hα
    simp only [Category.assoc, prodGraph_comp_dropProj_last, Category.comp_id] at hdrop
    rw [hdrop, Category.id_comp] at hα
    have hfeq := (prodGraph_inj (Fin 3) finThreeShiftTwoHom finThreeShiftOneHom).mp hα
    let z0 : ∏ᶜ fun _ : Fin 1 ↦ Fin 3 := Pi.lift ![↾fun _ : PUnit ↦ (0 : Fin 3)] PUnit.unit
    have hz : finThreeShiftTwoHom z0 = finThreeShiftOneHom z0 := congrArg (fun f ↦ f z0) hfeq
    have h2 : finThreeShiftTwoHom z0 = 2 := by simp [finThreeShiftTwoHom, z0]
    have h1 : finThreeShiftOneHom z0 = 1 := by simp [finThreeShiftOneHom, z0]
    exact (by decide : (2 : Fin 3) ≠ 1) (h2.symm.trans (hz.trans h1))

/-- Fixed-dimension Latin hypercube `t₀ ↦ (t₀, t₀)` on `Fin 2`. -/
noncomputable abbrev finTwoDiagFixed : FixedDimHypercube (Type 0) 1 where
  carrier := Fin 2
  hom := prodGraph (Fin 2) (Pi.π (fun _ : Fin 1 ↦ Fin 2) 0)
  isLatinHypercube := by
    have hmem := pi_zero_comp_iso_mem_latinHomSet (Iso.refl (Fin 2))
    rwa [mem_latinHomSet_iff, Iso.refl_hom, Category.comp_id] at hmem

/-- Fixed-dimension Latin hypercube `t₀ ↦ (t₀ + 1, t₀ + 1)` on `Fin 2`. -/
noncomputable abbrev finTwoShiftedDiagFixed : FixedDimHypercube (Type 0) 1 where
  carrier := Fin 2
  hom := (Limits.Pi.mapIso fun _ : Fin 1 ↦ (Equiv.addRight (1 : Fin 2)).toIso).hom ≫
    finTwoDiagFixed.hom
  isLatinHypercube :=
    have : IsIso (Limits.Pi.mapIso fun _ : Fin 1 ↦ (Equiv.addRight (1 : Fin 2)).toIso).hom :=
      Iso.isIso_hom _
    finTwoDiagFixed.isLatinHypercube.comp_iso_left _

/-- Second separation direction: `finTwoDiagFixed` (`t₀ ↦ (t₀, t₀)`) and `finTwoShiftedDiagFixed`
(`t₀ ↦ (t₀ + 1, t₀ + 1)`) satisfy `AreIsomorphicHypercubes`, yet admit no isomorphism in
`FixedDimHypercube (Type 0) 1`. -/
theorem areIsomorphicHypercubes_finTwoDiag_isEmpty_iso :
    AreIsomorphicHypercubes finTwoDiagFixed.hom finTwoShiftedDiagFixed.hom ∧
      IsEmpty (finTwoDiagFixed ≅ finTwoShiftedDiagFixed) := by
  refine ⟨?_, ⟨fun e ↦ ?_⟩⟩
  · rw [areIsomorphicHypercubes_iff]
    exact ⟨(Limits.Pi.mapIso fun _ : Fin 1 ↦ (Equiv.addRight (1 : Fin 2)).toIso).symm,
      Iso.inv_hom_id_assoc _ _⟩
  · have hcomm := congrArg (· ≫ Pi.π (fun _ : Fin 2 ↦ Fin 2) (0 : Fin 1).castSucc) e.hom.comm
    have hlhs : Limits.Pi.map (fun _ : Fin 1 ↦ e.hom.hom) ≫ finTwoShiftedDiagFixed.hom ≫
        Pi.π (fun _ : Fin 2 ↦ Fin 2) (0 : Fin 1).castSucc =
        Pi.π (fun _ : Fin 1 ↦ Fin 2) 0 ≫ e.hom.hom ≫
          ((Equiv.addRight (1 : Fin 2)).toIso).hom := by
      change Limits.Pi.map (fun _ : Fin 1 ↦ e.hom.hom) ≫
        (Limits.Pi.mapIso fun _ : Fin 1 ↦ (Equiv.addRight (1 : Fin 2)).toIso).hom ≫
        prodGraph (Fin 2) (Pi.π (fun _ : Fin 1 ↦ Fin 2) 0) ≫
        Pi.π (fun _ : Fin 2 ↦ Fin 2) (0 : Fin 1).castSucc = _
      rw [prodGraph_comp_π_castSucc, Limits.Pi.mapIso_hom_π, Limits.Pi.map_π_assoc]
    have hrhs : finTwoDiagFixed.hom ≫ Limits.Pi.map (fun _ : Fin 2 ↦ e.hom.hom) ≫
        Pi.π (fun _ : Fin 2 ↦ Fin 2) (0 : Fin 1).castSucc =
        Pi.π (fun _ : Fin 1 ↦ Fin 2) 0 ≫ e.hom.hom := by
      rw [Limits.Pi.map_π, prodGraph_comp_π_castSucc_assoc]
    rw [Category.assoc, hlhs, Category.assoc, hrhs] at hcomm
    let z0 : ∏ᶜ fun _ : Fin 1 ↦ Fin 2 := Pi.lift ![↾fun _ : PUnit ↦ (0 : Fin 2)] PUnit.unit
    have hz := congrArg (fun f ↦ f z0) hcomm
    change e.hom.hom (Pi.π (fun _ : Fin 1 ↦ Fin 2) 0 z0) + 1 =
      e.hom.hom (Pi.π (fun _ : Fin 1 ↦ Fin 2) 0 z0) at hz
    generalize e.hom.hom (Pi.π (fun _ : Fin 1 ↦ Fin 2) 0 z0) = y at hz
    fin_cases y <;> exact (by decide : _ ≠ _) hz

private lemma isTransversalSubset_diag (X : Type) [Fintype X] :
    IsTransversalSubset
      ((Finset.univ.map ⟨fun x : X ↦ ![x, x, x], fun _ _ h ↦ congrFun h 0⟩ :
        Finset (Fin 3 → X)) : Set (Fin 3 → X)) := by
  refine ⟨by decide, fun x ↦ ![x, x, x], fun i ↦ ?_, ?_⟩
  · have hid : (fun x : X ↦ (![x, x, x] : Fin 3 → X) i) = id := by ext x; fin_cases i <;> rfl
    rw [hid]; exact Function.bijective_id
  · ext t
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]; rfl

/-- For `d > 0`, the diagonal morphism `diagMorph X (d + 1)` is a transversal. -/
theorem isTransversal_diagMorph {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]
    (X : C) {d : ℕ} (hd : 0 < d) : IsTransversal (diagMorph X (d + 1)) :=
  ⟨hd, fun i ↦ by rw [diagMorph_comp_π]; infer_instance⟩

/-- Standalone witness that the diagonal of `ZMod 3` is a `2`-dimensional transversal subset. -/
theorem isTransversalSubset_zmodThree_diag :
    IsTransversalSubset
      ((Finset.univ.map ⟨fun x : ZMod 3 ↦ ![x, x, x], fun _ _ h ↦ congrFun h 0⟩ :
        Finset (Fin 3 → ZMod 3)) : Set (Fin 3 → ZMod 3)) :=
  isTransversalSubset_diag (ZMod 3)

/-- Standalone witness that the diagonal transversal `diagMorph (ZMod 3) 3` is contained in the
graph Latin square `subsetHypercubeHom (graphSubset (fun x : Fin 2 → ZMod 3 ↦ -x 0 - x 1))`. -/
theorem transversalContainedIn_zmodThree_diag :
    TransversalContainedIn (diagMorph (ZMod 3) 3)
      (subsetHypercubeHom (graphSubset (fun x : Fin 2 → ZMod 3 ↦ -x 0 - x 1))) := by
  let L : Set (Fin 3 → ZMod 3) := graphSubset (fun x : Fin 2 → ZMod 3 ↦ -x 0 - x 1)
  have hmem : ∀ x : ZMod 3, ![x, x, x] ∈ L := fun x ↦ by
    rw [mem_graphSubset_iff]; fin_cases x <;> decide
  refine ⟨↾fun x : ZMod 3 ↦ ⟨![x, x, x], hmem x⟩, Pi.hom_ext _ _ fun i ↦ ?_⟩
  rw [diagMorph_comp_π, Category.assoc, subsetHypercubeHom_comp_π]
  ext x; fin_cases i <;> rfl

/-- Intended-domain witness on `ZMod 3` (`d = 2`): the diagonal `x ↦ ![x, x, x]` forms a
transversal subset contained in `graphSubset (fun x : Fin 2 → ZMod 3 ↦ -x 0 - x 1)` with
alternating sum `0`. -/
theorem zmodThree_diagonal_transversal_witness :
    let L : Set (Fin 3 → ZMod 3) := graphSubset (fun x : Fin 2 → ZMod 3 ↦ -x 0 - x 1)
    let diag : ZMod 3 ↪ (Fin 3 → ZMod 3) := ⟨fun x ↦ ![x, x, x], fun _ _ h ↦ congrFun h 0⟩
    let T : Finset (Fin 3 → ZMod 3) := Finset.univ.map diag
    IsLatinHypercubeSubset L ∧ IsTransversalSubset (T : Set (Fin 3 → ZMod 3)) ∧
      (T : Set (Fin 3 → ZMod 3)) ⊆ L ∧ (∑ x ∈ T, altSum x) = 0 := by
  dsimp only
  have hlat : IsLatinMap (fun x : Fin 2 → ZMod 3 ↦ -x 0 - x 1) := by
    rw [isLatinMap_fin_iff]; intro s y c
    refine ⟨-c - y 0, ?_, fun a ha ↦ ?_⟩
    · fin_cases s
      · change -(-c - y 0) - y 0 = c; ring
      · change -y 0 - (-c - y 0) = c; ring
    · fin_cases s
      · change -a - y 0 = c at ha; rw [← ha]; ring
      · change -y 0 - a = c at ha; rw [← ha]; ring
  have hL : IsLatinHypercubeSubset (graphSubset (fun x : Fin 2 → ZMod 3 ↦ -x 0 - x 1)) :=
    (isLatinMap_iff_isLatinHypercubeSubset_graphSubset (by decide : 0 < 2) _).mp hlat
  have hT := isTransversalSubset_diag (ZMod 3)
  refine ⟨hL, hT, fun t ht ↦ ?_,
    by rw [sum_altSum_transversal_eq _ hT, involutionSum_zmod 3]; decide⟩
  rw [Finset.mem_coe, Finset.mem_map] at ht
  obtain ⟨x, _, rfl⟩ := ht
  rw [mem_graphSubset_iff]; fin_cases x <;> decide

/-- Intended-domain witness on `ZMod 4` (`d = 2`): the diagonal `x ↦ ![x, x, x]` is a
`2`-dimensional transversal whose alternating sum equals `involutionSum (ZMod 4) = 2 ≠ 0`, and
consequently the Latin square `(x₀, x₁) ↦ x₁ - x₀` on `ZMod 4` admits no transversal. -/
theorem zmodFour_transversal_and_no_sub_transversal :
    let diag : ZMod 4 ↪ (Fin 3 → ZMod 4) := ⟨fun x ↦ ![x, x, x], fun _ _ h ↦ congrFun h 0⟩
    let T : Finset (Fin 3 → ZMod 4) := Finset.univ.map diag
    let L : Set (Fin 3 → ZMod 4) := graphSubset (fun x : Fin 2 → ZMod 4 ↦ x 1 - x 0)
    IsTransversalSubset (T : Set (Fin 3 → ZMod 4)) ∧ involutionSum (ZMod 4) = (2 : ZMod 4) ∧
      (2 : ZMod 4) ≠ 0 ∧ (∑ x ∈ T, altSum x) = (2 : ZMod 4) ∧ IsLatinHypercubeSubset L ∧
      ¬ ∃ S : Finset (Fin 3 → ZMod 4),
        IsTransversalSubset (S : Set (Fin 3 → ZMod 4)) ∧ (S : Set (Fin 3 → ZMod 4)) ⊆ L := by
  dsimp only
  have hT := isTransversalSubset_diag (ZMod 4)
  have hinv : involutionSum (ZMod 4) = (2 : ZMod 4) := by rw [involutionSum_zmod 4]; decide
  have hne : (2 : ZMod 4) ≠ 0 := by decide
  have hlat : IsLatinMap (fun x : Fin 2 → ZMod 4 ↦ x 1 - x 0) := by
    rw [isLatinMap_fin_iff]; intro s y c
    fin_cases s
    · refine ⟨y 0 - c, by change y 0 - (y 0 - c) = c; ring, fun a ha ↦ ?_⟩
      change y 0 - a = c at ha; rw [← ha]; ring
    · refine ⟨c + y 0, by change (c + y 0) - y 0 = c; ring, fun a ha ↦ ?_⟩
      change a - y 0 = c at ha; rw [← ha]; ring
  have hL : IsLatinHypercubeSubset (graphSubset (fun x : Fin 2 → ZMod 4 ↦ x 1 - x 0)) :=
    (isLatinMap_iff_isLatinHypercubeSubset_graphSubset (by decide : 0 < 2) _).mp hlat
  refine ⟨hT, hinv, hne, by rw [sum_altSum_transversal_eq _ hT, hinv]; decide, hL, ?_⟩
  rintro ⟨S, hS, hSL⟩
  have hsum1 : (∑ x ∈ S, altSum x) = (2 : ZMod 4) := by
    rw [sum_altSum_transversal_eq S hS, hinv]; decide
  have hsum0 : (∑ x ∈ S, altSum x) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxL := (mem_graphSubset_iff _ x).mp (hSL hx)
    rw [altSum_apply, Fin.sum_univ_three]
    change (1 : ℤ) • x 0 + (-1 : ℤ) • x 1 + (1 : ℤ) • x (Fin.last 2) = 0
    rw [← hxL]
    change (1 : ℤ) • x 0 + (-1 : ℤ) • x 1 + (1 : ℤ) • (x 1 - x 0) = 0
    simp only [one_zsmul, neg_one_zsmul]; ring
  exact hne (hsum1.symm.trans hsum0)

end SeparationAndWitnesses

end Papers.arxiv_2402_19077
