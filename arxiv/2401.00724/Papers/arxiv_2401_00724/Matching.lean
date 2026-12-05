module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "A Note on Matching Variables
   to Equations", arXiv:2401.00724, https://arxiv.org/abs/2401.00724. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.ThinSum
public import Mathlib.Algebra.BigOperators.Finprod
public import Papers.arxiv_2401_00724.CofinitaryExchange

import Mathlib.Algebra.Field.Rat

/-!
# Matching Variables to Equations via Thin-Sum Matroids (`arXiv:2401.00724`)

This module formalizes Section 2's thin-sum citation and the main theorem of Section 1 /
Section 3 in Attila Joó, *"A Note on Matching Variables to Equations"* (`arXiv:2401.00724`),
under standard Lean axioms:

- `Papers.arxiv_2401_00724.thm_thin_cofin`: Corollary 3.4 of Afzali Borujeni and Bowler
  (`\label{thm: thin cofin}`, Theorem 2.2), stating that thin independence in a thin family
  defines a cofinitary matroid.
- `Papers.arxiv_2401_00724.thm_main`: Theorem 1.1, showing that any
  homogeneous linear system `a : I × J → F` over a field `F` with finite row supports and only
  the trivial solution admits an injection `φ : J → I` with `a (φ j, j) ≠ 0` for all `j : J`.
- `Papers.arxiv_2401_00724.thm_main_curry` and
  `Papers.arxiv_2401_00724.thm_main_infinite_witness`: curried convenience form and an
  infinite non-identity witness over `ℚ` on `ℕ × ℕ`.
-/

public section

namespace Papers.arxiv_2401_00724

open Matroid Set

section Matching

/-- **Afzali Borujeni–Bowler Thin-Sum Matroid Theorem** (`\label{thm: thin cofin}`,
Theorem 2.2): thin independence in any thin family `f : α → X → F` on `E` over a field `F`
defines a cofinitary matroid on ground set `E`. -/
theorem thm_thin_cofin {α X F : Type*} [Field F] (f : α → X → F) (E : Set α)
    (hf : IsThinOn f E) :
    ∃ M : Matroid α, M.E = E ∧ M.Cofinitary ∧ ∀ I, M.Indep I ↔ ThinIndep f E I :=
  ⟨thinSumMatroid f E hf, thinSumMatroid_ground f E hf, inferInstance,
    fun _ ↦ thinSumMatroid_indep_iff f E hf⟩

private noncomputable def matchingFamily {I J F : Type*} [Field F] (a : I × J → F) :
    (I ⊕ J) → I → F := by
  classical
  exact fun k i ↦ match k with
    | Sum.inl i₀ => if i = i₀ then 1 else 0
    | Sum.inr j => a (i, j)

private theorem matchingFamily_inl_self {I J F : Type*} [Field F] (a : I × J → F) (i : I) :
    matchingFamily a (Sum.inl i) i = 1 := by
  classical
  change (if i = i then (1 : F) else 0) = 1
  simp

private theorem matchingFamily_inl_ne {I J F : Type*} [Field F] (a : I × J → F) {i₀ i : I}
    (hne : i ≠ i₀) : matchingFamily a (Sum.inl i₀) i = 0 := by
  classical
  change (if i = i₀ then (1 : F) else 0) = 0
  simp [hne]

private theorem matchingFamily_inr {I J F : Type*} [Field F] (a : I × J → F) (j : J) (i : I) :
    matchingFamily a (Sum.inr j) i = a (i, j) :=
  rfl

private theorem matchingFamily_isThinOn {I J F : Type*} [Field F] (a : I × J → F)
    (hrow : ∀ i : I, {j : J | a (i, j) ≠ 0}.Finite) :
    IsThinOn (matchingFamily a) (Set.univ : Set (I ⊕ J)) := by
  rw [isThinOn_iff]
  intro i
  refine ((finite_singleton (Sum.inl i)).union ((hrow i).image Sum.inr)).subset ?_
  rintro (i₀ | j) ⟨_, hne⟩
  · left
    by_contra hne_i
    have hi : i ≠ i₀ := fun h ↦ hne_i (congrArg Sum.inl h.symm)
    exact hne (matchingFamily_inl_ne a hi)
  · right
    exact ⟨j, hne, rfl⟩

private theorem matchingFamily_isBase_inl {I J F : Type*} [Field F] (a : I × J → F)
    (hf : IsThinOn (matchingFamily a) (Set.univ : Set (I ⊕ J))) :
    (thinSumMatroid (matchingFamily a) Set.univ hf).IsBase (Set.range Sum.inl) := by
  classical
  let M := thinSumMatroid (matchingFamily a) Set.univ hf
  rw [isBase_iff_maximal_indep]
  refine ⟨?_, fun K hK hsub k hk ↦ ?_⟩
  · rw [show M.Indep (Set.range Sum.inl) ↔
      ThinIndep (matchingFamily a) Set.univ (Set.range Sum.inl)
      from thinSumMatroid_indep_iff (matchingFamily a) Set.univ hf, thinIndep_iff]
    refine ⟨subset_univ _, fun c hsum ⟨k, hk⟩ ↦ ?_⟩
    rcases hk with ⟨i₀, rfl⟩
    have h0 := hsum i₀
    have hsingle : (∑ᶠ x : Set.range (Sum.inl : I → I ⊕ J),
        c x * matchingFamily a x.1 i₀) =
        c ⟨Sum.inl i₀, mem_range_self i₀⟩ * matchingFamily a (Sum.inl i₀) i₀ := by
      refine finsum_eq_single (fun x : Set.range (Sum.inl : I → I ⊕ J) ↦
        c x * matchingFamily a x.1 i₀) ⟨Sum.inl i₀, mem_range_self i₀⟩ fun x hx ↦ ?_
      rcases x.2 with ⟨i₁, hi₁⟩
      have hne : i₀ ≠ i₁ := fun h ↦ hx (Subtype.ext (by rw [← hi₁, h]))
      rw [← hi₁, matchingFamily_inl_ne a hne, mul_zero]
    rw [hsingle, matchingFamily_inl_self a i₀, mul_one] at h0
    exact h0
  · by_contra hk_not
    have hK_thin : ThinIndep (matchingFamily a) Set.univ K :=
      (thinSumMatroid_indep_iff (matchingFamily a) Set.univ hf).mp hK
    rw [thinIndep_iff] at hK_thin
    rcases k with i₀ | j
    · exact hk_not (mem_range_self i₀)
    · let c : K → F := fun x ↦ match x.1 with
        | Sum.inl i => - a (i, j)
        | Sum.inr j' => if j' = j then 1 else 0
      have hsum : ∀ i : I, ∑ᶠ x : K, c x * matchingFamily a x.1 i = 0 := fun i ↦ by
        let k₁ : K := ⟨Sum.inl i, hsub (mem_range_self i)⟩
        let k₂ : K := ⟨Sum.inr j, hk⟩
        have hne : k₁ ≠ k₂ := fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)
        have hsupp : Function.support (fun x : K ↦ c x * matchingFamily a x.1 i) ⊆
            ({k₁, k₂} : Finset K) := by
          intro x hx
          rw [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
          rcases hx_eq : x.1 with i₁ | j₁
          · left
            by_contra hx1
            have hi : i ≠ i₁ := fun h ↦ hx1 (Subtype.ext (hx_eq.trans (congrArg Sum.inl h.symm)))
            rw [Function.mem_support, ne_eq] at hx
            exact hx (by rw [hx_eq, matchingFamily_inl_ne a hi, mul_zero])
          · right
            by_contra hx2
            have hj : j₁ ≠ j := fun h ↦ hx2 (Subtype.ext (hx_eq.trans (congrArg Sum.inr h)))
            have hcx : c x = 0 := by
              change (match x.1 with
                | Sum.inl i => -a (i, j)
                | Sum.inr j' => if j' = j then 1 else 0) = 0
              rw [hx_eq]
              exact ite_eq_right_iff.mpr fun h ↦ (hj h).elim
            rw [Function.mem_support, ne_eq] at hx
            exact hx (by rw [hcx, zero_mul])
        rw [finsum_eq_finsetSum_of_support_subset _ hsupp, Finset.sum_pair hne]
        have hc1 : c k₁ = - a (i, j) := rfl
        have hc2 : c k₂ = 1 := by
          change (match k₂.1 with
            | Sum.inl i => -a (i, j)
            | Sum.inr j' => if j' = j then 1 else 0) = 1
          simp [k₂]
        rw [hc1, hc2, matchingFamily_inl_self a i, matchingFamily_inr, mul_one, one_mul,
          neg_add_cancel]
      have hc2_zero : c ⟨Sum.inr j, hk⟩ = 0 := hK_thin.2 c hsum ⟨Sum.inr j, hk⟩
      have hc2_one : c ⟨Sum.inr j, hk⟩ = 1 := by
        change (match (Sum.inr j : I ⊕ J) with
          | Sum.inl i => -a (i, j)
          | Sum.inr j' => if j' = j then 1 else 0) = 1
        simp
      exact one_ne_zero (hc2_one.symm.trans hc2_zero)

private theorem matchingFamily_indep_inr {I J F : Type*} [Field F] (a : I × J → F)
    (hf : IsThinOn (matchingFamily a) (Set.univ : Set (I ⊕ J)))
    (htriv : ∀ x : J → F, (∀ i : I, ∑ᶠ j : J, a (i, j) * x j = 0) → x = 0) :
    (thinSumMatroid (matchingFamily a) Set.univ hf).Indep (Set.range Sum.inr) := by
  classical
  rw [thinSumMatroid_indep_iff, thinIndep_iff]
  refine ⟨subset_univ _, fun c hsum ⟨k, hk⟩ ↦ ?_⟩
  rcases hk with ⟨j₀, rfl⟩
  let x : J → F := fun j ↦ c ⟨Sum.inr j, mem_range_self j⟩
  let e : J ≃ Set.range (Sum.inr : J → I ⊕ J) :=
    { toFun := fun j ↦ ⟨Sum.inr j, mem_range_self j⟩
      invFun := fun k ↦ Classical.choose k.2
      left_inv := fun j ↦ Sum.inr.inj (Classical.choose_spec (mem_range_self j))
      right_inv := fun k ↦ Subtype.ext (Classical.choose_spec k.2) }
  have hzero : x = 0 := htriv x fun i ↦ by
    have hi := hsum i
    have hcomp : (∑ᶠ j : J, a (i, j) * x j) =
        ∑ᶠ k : Set.range (Sum.inr : J → I ⊕ J), c k * matchingFamily a k.1 i := by
      rw [← finsum_comp_equiv e]
      congr 1 with j
      change a (i, j) * x j = c (e j) * matchingFamily a (Sum.inr j) i
      rw [matchingFamily_inr, mul_comm]
      rfl
    rw [hcomp, hi]
  exact congrFun hzero j₀

/-- **Matching Variables to Equations** (`\label{thm: main}`, Theorem 1.1): let `F` be a field
and `a : I × J → F` a matrix whose rows `{j : J | a (i, j) ≠ 0}` are finite for every `i : I`. If
the homogeneous linear system `∑ᶠ j : J, a (i, j) * x j = 0` (`∀ i : I`) has only the trivial
solution `x = 0`, then there exists an injection `φ : J → I` such that `a (φ j, j) ≠ 0` for
every `j : J`. -/
theorem thm_main {I J F : Type*} [Field F] (a : I × J → F)
    (hrow : ∀ i : I, {j : J | a (i, j) ≠ 0}.Finite)
    (htriv : ∀ x : J → F, (∀ i : I, ∑ᶠ j : J, a (i, j) * x j = 0) → x = 0) :
    ∃ φ : J → I, Function.Injective φ ∧ ∀ j : J, a (φ j, j) ≠ 0 := by
  classical
  let hf : IsThinOn (matchingFamily a) Set.univ := matchingFamily_isThinOn a hrow
  let M : Matroid (I ⊕ J) := thinSumMatroid (matchingFamily a) Set.univ hf
  have hB_base : M.IsBase (Set.range Sum.inl) := matchingFamily_isBase_inl a hf
  have hJ_ind : M.Indep (Set.range Sum.inr) := matchingFamily_indep_inr a hf htriv
  obtain ⟨ψ, hψ_inj, hψ_base⟩ := cor_reduced_dual_of_AP M hJ_ind hB_base
  let φ : J → I := fun j ↦ Classical.choose (ψ ⟨Sum.inr j, mem_range_self j⟩).2
  have hφ_eq : ∀ j : J, Sum.inl (φ j) = (ψ ⟨Sum.inr j, mem_range_self j⟩).1 := fun j ↦
    Classical.choose_spec (ψ ⟨Sum.inr j, mem_range_self j⟩).2
  have hφ_inj : Function.Injective φ := fun j₁ j₂ heq ↦ by
    have hψ_eq : ψ ⟨Sum.inr j₁, mem_range_self j₁⟩ = ψ ⟨Sum.inr j₂, mem_range_self j₂⟩ :=
      Subtype.ext (by rw [← hφ_eq j₁, ← hφ_eq j₂, heq])
    exact Sum.inr.inj (congrArg Subtype.val (hψ_inj hψ_eq))
  refine ⟨φ, hφ_inj, fun j ha ↦ ?_⟩
  let B' : Set (I ⊕ J) :=
    insert (Sum.inr j) (Set.range Sum.inl \ {Sum.inl (φ j)})
  have hB'_base : M.IsBase B' := by
    convert hψ_base ⟨Sum.inr j, mem_range_self j⟩ using 2
    rw [hφ_eq j]
  have hmem_not : Sum.inl (φ j) ∉ B' := by
    rintro (hEq | ⟨_, hne⟩)
    · exact Sum.inl_ne_inr hEq
    · exact hne rfl
  have hins_ind : M.Indep (insert (Sum.inl (φ j)) B') := by
    rw [show M.Indep (insert (Sum.inl (φ j)) B') ↔
      ThinIndep (matchingFamily a) Set.univ (insert (Sum.inl (φ j)) B')
      from thinSumMatroid_indep_iff (matchingFamily a) Set.univ hf, thinIndep_iff]
    refine ⟨subset_univ _, fun c hsum k ↦ ?_⟩
    have hc_head : c ⟨Sum.inl (φ j), mem_insert _ _⟩ = 0 := by
      have h0 := hsum (φ j)
      have hsingle :
          (∑ᶠ x : ↑(insert (Sum.inl (φ j)) B'), c x * matchingFamily a x.1 (φ j)) =
            c ⟨Sum.inl (φ j), mem_insert _ _⟩ * matchingFamily a (Sum.inl (φ j)) (φ j) := by
        refine finsum_eq_single
          (fun x : ↑(insert (Sum.inl (φ j)) B') ↦ c x * matchingFamily a x.1 (φ j))
          ⟨Sum.inl (φ j), mem_insert _ _⟩ fun x hx ↦ ?_
        have hxB' : x.1 ∈ B' := by
          rcases x.2 with hEq | hxB'
          · exact (hx (Subtype.ext hEq)).elim
          · exact hxB'
        rcases hxB' with hx_inr | ⟨⟨i', hi'⟩, hne'⟩
        · rw [hx_inr, matchingFamily_inr, ha, mul_zero]
        · have hi_ne : φ j ≠ i' := fun h ↦ hx (Subtype.ext (by rw [← hi', h]))
          rw [← hi', matchingFamily_inl_ne a hi_ne, mul_zero]
      rw [hsingle, matchingFamily_inl_self a (φ j), mul_one] at h0
      exact h0
    let c' : B' → F := fun x ↦ c ⟨x.1, mem_insert_of_mem _ x.2⟩
    have hsum' : ∀ i : I, ∑ᶠ x : B', c' x * matchingFamily a x.1 i = 0 := fun i ↦ by
      have hi := hsum i
      let f₀ : (I ⊕ J) → F := fun y ↦
        if hy : y ∈ B' then c' ⟨y, hy⟩ * matchingFamily a y i else 0
      have hsupp_sub_B' : Function.support f₀ ⊆ B' := fun y hy ↦ by
        by_contra hyB'
        exact hy (dite_eq_right_iff.mpr fun h ↦ (hyB' h).elim)
      have hsupp_sub_ins : Function.support f₀ ⊆ insert (Sum.inl (φ j)) B' :=
        hsupp_sub_B'.trans (subset_insert _ _)
      have hf₀_ins : (∑ᶠ x : ↑(insert (Sum.inl (φ j)) B'), c x * matchingFamily a x.1 i) =
          ∑ᶠ y : I ⊕ J, f₀ y := by
        have hfun : (fun x : ↑(insert (Sum.inl (φ j)) B') ↦ c x * matchingFamily a x.1 i) =
            fun x ↦ f₀ x.1 := by
          ext x
          dsimp only [f₀, c']
          split_ifs with hxB'
          · rfl
          · have hEq : x.1 = Sum.inl (φ j) := (x.2).resolve_right hxB'
            have hcx : c x = 0 := by
              rw [show x = ⟨Sum.inl (φ j), mem_insert _ _⟩ from Subtype.ext hEq]
              exact hc_head
            rw [hcx, zero_mul]
        rw [hfun, finsum_set_coe_eq_finsum_mem (f := f₀) (insert (Sum.inl (φ j)) B'),
          ← finsum_mem_inter_support, inter_eq_self_of_subset_right hsupp_sub_ins,
          finsum_mem_support]
      have hf₀_B' : (∑ᶠ x : B', c' x * matchingFamily a x.1 i) = ∑ᶠ y : I ⊕ J, f₀ y := by
        have hfun : (fun x : B' ↦ c' x * matchingFamily a x.1 i) = fun x ↦ f₀ x.1 :=
          funext fun x ↦ by
            dsimp only [f₀, c']
            exact (dite_eq_left_iff.mpr fun hnot ↦ (hnot x.2).elim).symm
        rw [hfun, finsum_set_coe_eq_finsum_mem (f := f₀) B', ← finsum_mem_inter_support,
          inter_eq_self_of_subset_right hsupp_sub_B', finsum_mem_support]
      rw [hf₀_B', ← hf₀_ins, hi]
    have hB'_thin : ThinIndep (matchingFamily a) Set.univ B' :=
      (thinSumMatroid_indep_iff (matchingFamily a) Set.univ hf).mp hB'_base.indep
    rw [thinIndep_iff] at hB'_thin
    have hc'_zero : ∀ x : B', c' x = 0 := hB'_thin.2 c' hsum'
    rcases k with ⟨y, hEq | hyB'⟩
    · subst hEq
      exact hc_head
    · exact hc'_zero ⟨y, hyB'⟩
  have heq_B' : insert (Sum.inl (φ j)) B' = B' :=
    (hB'_base.eq_of_subset_indep hins_ind (subset_insert _ _)).symm
  exact hmem_not (heq_B' ▸ mem_insert (Sum.inl (φ j)) B')

/-- Curried variant of `thm_main` taking a coefficient function `a : I → J → F`. -/
theorem thm_main_curry {I J F : Type*} [Field F] (a : I → J → F)
    (hrow : ∀ i : I, {j : J | a i j ≠ 0}.Finite)
    (htriv : ∀ x : J → F, (∀ i : I, ∑ᶠ j : J, a i j * x j = 0) → x = 0) :
    ∃ φ : J → I, Function.Injective φ ∧ ∀ j : J, a (φ j) j ≠ 0 :=
  thm_main (fun p : I × J ↦ a p.1 p.2) hrow htriv

/-- Infinite non-vacuity witness for `thm_main`: on `ℕ × ℕ` over `ℚ`, the infinite
block-permuted system where row `2 * k` requires `x (2 * k + 1) = 0` and row `2 * k + 1`
requires `x (2 * k) + x (2 * k + 1) = 0` has finite row supports and only the trivial solution,
yet vanishes identically on the diagonal `(2 * k, 2 * k)`. -/
theorem thm_main_infinite_witness :
    ∃ (a : ℕ × ℕ → ℚ),
      (∀ i : ℕ, {j : ℕ | a (i, j) ≠ 0}.Finite) ∧
      (∀ x : ℕ → ℚ, (∀ i : ℕ, ∑ᶠ j : ℕ, a (i, j) * x j = 0) → x = 0) ∧
      (∀ k : ℕ, a (2 * k, 2 * k) = 0) ∧
      (∃ φ : ℕ → ℕ, Function.Injective φ ∧ ∀ j : ℕ, a (φ j, j) ≠ 0) := by
  let a : ℕ × ℕ → ℚ := fun p ↦
    if p.1 % 2 = 0 then (if p.2 = p.1 + 1 then 1 else 0)
    else (if p.2 = p.1 - 1 ∨ p.2 = p.1 then 1 else 0)
  have hrow : ∀ i : ℕ, {j : ℕ | a (i, j) ≠ 0}.Finite := fun i ↦ by
    refine (((finite_singleton (i - 1)).union (finite_singleton i)).union
      (finite_singleton (i + 1))).subset fun j hj ↦ ?_
    change a (i, j) ≠ 0 at hj
    dsimp only [a] at hj
    split_ifs at hj with h1 h2 h3
    · exact Or.inr h2
    · exact (hj rfl).elim
    · rcases h3 with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
    · exact (hj rfl).elim
  have htriv : ∀ x : ℕ → ℚ, (∀ i : ℕ, ∑ᶠ j : ℕ, a (i, j) * x j = 0) → x = 0 := by
    intro x hx
    ext n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hodd := hx (2 * k + 1)
      have heven := hx (2 * k)
      have hsupp_e : Function.support (fun j : ℕ ↦ a (2 * k, j) * x j) ⊆
          ({2 * k + 1} : Finset ℕ) := by
        intro j hj
        have ha : a (2 * k, j) ≠ 0 := left_ne_zero_of_mul hj
        dsimp only [a] at ha
        rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim] at ha
        split_ifs at ha with hjk
        · simp [hjk]
        · exact (ha rfl).elim
      have hval_e : x (2 * k + 1) = 0 := by
        have h1 : (∑ᶠ j : ℕ, a (2 * k, j) * x j) = a (2 * k, 2 * k + 1) * x (2 * k + 1) := by
          rw [finsum_eq_finsetSum_of_support_subset _ hsupp_e, Finset.sum_singleton]
        have ha1 : a (2 * k, 2 * k + 1) = 1 := by
          dsimp only [a]
          rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
            ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        rw [h1, ha1, one_mul] at heven
        exact heven
      have hsupp_o : Function.support (fun j : ℕ ↦ a (2 * k + 1, j) * x j) ⊆
          ({2 * k, 2 * k + 1} : Finset ℕ) := by
        intro j hj
        have ha : a (2 * k + 1, j) ≠ 0 := left_ne_zero_of_mul hj
        dsimp only [a] at ha
        rw [ite_eq_right_iff.mpr fun h ↦ by omega] at ha
        split_ifs at ha with hjk
        · rcases hjk with rfl | rfl <;> simp
        · exact (ha rfl).elim
      have hsum_o : (∑ᶠ j : ℕ, a (2 * k + 1, j) * x j) = x (2 * k) + x (2 * k + 1) := by
        rw [finsum_eq_finsetSum_of_support_subset _ hsupp_o,
          Finset.sum_pair (by omega : 2 * k ≠ 2 * k + 1)]
        have ha1 : a (2 * k + 1, 2 * k) = 1 := by
          dsimp only [a]
          rw [ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_left_iff.mpr fun h ↦ (h (Or.inl (by omega))).elim]
        have ha2 : a (2 * k + 1, 2 * k + 1) = 1 := by
          dsimp only [a]
          rw [ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_left_iff.mpr fun h ↦ (h (Or.inr rfl)).elim]
        rw [ha1, ha2, one_mul, one_mul]
      rw [hsum_o, hval_e, add_zero] at hodd
      exact hodd
    · have heven := hx (2 * k)
      have hsupp_e : Function.support (fun j : ℕ ↦ a (2 * k, j) * x j) ⊆
          ({2 * k + 1} : Finset ℕ) := by
        intro j hj
        have ha : a (2 * k, j) ≠ 0 := left_ne_zero_of_mul hj
        dsimp only [a] at ha
        rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim] at ha
        split_ifs at ha with hjk
        · simp [hjk]
        · exact (ha rfl).elim
      have h1 : (∑ᶠ j : ℕ, a (2 * k, j) * x j) = a (2 * k, 2 * k + 1) * x (2 * k + 1) := by
        rw [finsum_eq_finsetSum_of_support_subset _ hsupp_e, Finset.sum_singleton]
      have ha1 : a (2 * k, 2 * k + 1) = 1 := by
        dsimp only [a]
        rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      rw [h1, ha1, one_mul] at heven
      exact heven
  have hdiag : ∀ k : ℕ, a (2 * k, 2 * k) = 0 := fun k ↦ by
    dsimp only [a]
    rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
      ite_eq_right_iff.mpr fun h ↦ by omega]
  exact ⟨a, hrow, htriv, hdiag, thm_main a hrow htriv⟩

end Matching

end Papers.arxiv_2401_00724
