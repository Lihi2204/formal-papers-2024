module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Levin, Alexander Zuevsky, "The
   hierarchies of identities and closed products for multiple complexes", arXiv:2405.16271,
   https://arxiv.org/abs/2405.16271. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_16271/README.md.
-/

public import Papers.arxiv_2405_16271.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two- and Three-Element Closed Products

This module formalizes the two-element and three-element closed-product criteria from Sections 5.1
and 5.2 of Levin and Zuevsky, *The hierarchies of identities and closed products
for multiple complexes* (`arXiv:2405.16271`), stated on canonical noncommutative algebra
derivations `TauCeti.derivationLieAlgebra R A`.

## Main declarations

* Two-element closed products (Section 5.1):
  `Papers.arxiv_2405_16271.multiProd_swap_deriv_of_isZeroProduct`,
  `Papers.arxiv_2405_16271.closed_twoElem_sameDiff`,
  `Papers.arxiv_2405_16271.closed_twoElem_oppDiff_direct`,
  `Papers.arxiv_2405_16271.closed_twoElem_oppDiff`,
  `Papers.arxiv_2405_16271.closed_twoElem_oppDiff_of_vanishesPair`.
* Two differentials and three elements (Section 5.2):
  `Papers.arxiv_2405_16271.apply_multiProd_threeElem`,
  `Papers.arxiv_2405_16271.apply_multiProd_threeElem_of_deriv_eq_zero`,
  `Papers.arxiv_2405_16271.closed_threeElem_case1`,
  `Papers.arxiv_2405_16271.closed_threeElem_case2`,
  `Papers.arxiv_2405_16271.closed_threeElem_case3`,
  `Papers.arxiv_2405_16271.closed_threeElem_case4`,
  `Papers.arxiv_2405_16271.closed_threeElem_case5`,
  `Papers.arxiv_2405_16271.multiProd_threeElem_eq_zero_case6`,
  `Papers.arxiv_2405_16271.closed_threeElem_case6`.

## Source correspondence

* `identZ.tex` (Section 5, lines 3212–3331):
  - Two-element closed products (lines 3212–3287):
    `multiProd_swap_deriv_of_isZeroProduct`, `closed_twoElem_sameDiff`,
    `closed_twoElem_oppDiff_direct`, `closed_twoElem_oppDiff`,
    `closed_twoElem_oppDiff_of_vanishesPair`.
  - Two differentials, three elements (lines 3290–3331):
    `apply_multiProd_threeElem`, `apply_multiProd_threeElem_of_deriv_eq_zero`,
    `closed_threeElem_case1` through `closed_threeElem_case6`.

## Formalization Notes

* In Section 5.1, case 3 (lines 3264–3286), the hypotheses `d_a \phi, \psi \in \mathcal{I}(2)`
  and `d_a d_{\bar a} \phi = d_{\bar a} d_a \phi = 0` alone do not imply
  `d_a(\dots, d_{\bar a}\phi, \dots, \psi, \dots) = 0`: the Leibniz expansion yields the term
  `(\dots, d_{\bar a}\phi, \dots, d_a\psi, \dots)` rather than
  `(\dots, d_a\phi, \dots, d_{\bar a}\psi, \dots)`. Assuming the global operator identity
  `d_a \circ d_{\bar a} = 0` (`IsZeroProduct d a a.opp`) yields the sharp sufficient condition
  proved in `closed_twoElem_oppDiff_of_vanishesPair` (counterexample in
  `Papers.arxiv_2405_16271.Counterexamples`).
-/

public section

namespace Papers.arxiv_2405_16271

open scoped BigOperators

/-! ### Two-element closed products -/

section TwoElement

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Differential swap identity under a global zero-product relation `d a ∘ d b = 0`: applying
`d a ∘ d b` to a product with closed completions on `{i, j}` equates the two mixed-derivative
terms up to a sign. -/
theorem multiProd_swap_deriv_of_isZeroProduct
    {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a b : DiffDir}
    (hzero : IsZeroProduct d a b) {l : ℕ} {f : Fin l → A} {i j : Fin l} (hij : i ≠ j)
    (hclosed_b : IsClosedCompletion R (d b) f {i, j})
    (hclosed_ai :
      IsClosedCompletion R (d a) (Function.update f i ((d b : Module.End R A) (f i))) {i, j})
    (hclosed_aj :
      IsClosedCompletion R (d a) (Function.update f j ((d b : Module.End R A) (f j))) {i, j}) :
    multiProd R l
        (Function.update (Function.update f i ((d b : Module.End R A) (f i))) j
          ((d a : Module.End R A) (f j))) =
      -multiProd R l
        (Function.update (Function.update f i ((d a : Module.End R A) (f i))) j
          ((d b : Module.End R A) (f j))) := by
  have h0 : (d a : Module.End R A) ((d b : Module.End R A) (multiProd R l f)) = 0 :=
    hzero.apply (multiProd R l f)
  rw [apply_multiProd_of_isClosedCompletion hclosed_b, Finset.sum_pair hij, map_add,
    apply_multiProd_of_isClosedCompletion hclosed_ai, Finset.sum_pair hij,
    apply_multiProd_of_isClosedCompletion hclosed_aj, Finset.sum_pair hij] at h0
  have h1 :
      multiProd R l
        (Function.update (Function.update f i ((d b : Module.End R A) (f i))) i
          ((d a : Module.End R A)
            (Function.update f i ((d b : Module.End R A) (f i)) i))) = 0 := by
    rw [Function.update_self, hzero.apply (f i), Function.update_idem, multiProd_update_zero]
  have h2 :
      Function.update (Function.update f i ((d b : Module.End R A) (f i))) j
          ((d a : Module.End R A)
            (Function.update f i ((d b : Module.End R A) (f i)) j)) =
        Function.update (Function.update f i ((d b : Module.End R A) (f i))) j
          ((d a : Module.End R A) (f j)) := by
    rw [Function.update_of_ne hij.symm]
  have h3 :
      Function.update (Function.update f j ((d b : Module.End R A) (f j))) i
          ((d a : Module.End R A)
            (Function.update f j ((d b : Module.End R A) (f j)) i)) =
        Function.update (Function.update f i ((d a : Module.End R A) (f i))) j
          ((d b : Module.End R A) (f j)) := by
    rw [Function.update_of_ne hij, Function.update_comm hij]
  have h4 :
      multiProd R l
        (Function.update (Function.update f j ((d b : Module.End R A) (f j))) j
          ((d a : Module.End R A)
            (Function.update f j ((d b : Module.End R A) (f j)) j))) = 0 := by
    rw [Function.update_self, hzero.apply (f j), Function.update_idem, multiProd_update_zero]
  rw [h1, h2, h3, h4, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Two-element closed product with a single differential (`D`): if `f i = D φ`, `f j = ψ` at
distinct slots with a closed completion on `{i, j}`, `D (D φ) = 0`, and `(D φ, D ψ)` vanishes when
distributed, then `D (multiProd R l f) = 0`. -/
theorem closed_twoElem_sameDiff {D : TauCeti.derivationLieAlgebra R A} {l : ℕ} {f : Fin l → A}
    {i j : Fin l} (hij : i ≠ j) {φ ψ : A} (hfi : f i = (D : Module.End R A) φ) (hfj : f j = ψ)
    (hclosed : IsClosedCompletion R D f {i, j})
    (hvan : VanishesPair R ((D : Module.End R A) φ) ((D : Module.End R A) ψ))
    (hd2 : (D : Module.End R A) ((D : Module.End R A) φ) = 0) :
    (D : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_of_isClosedCompletion hclosed, Finset.sum_pair hij, hfi, hfj, hd2,
    multiProd_update_zero, zero_add]
  exact hvan.apply l (Function.update f j ((D : Module.End R A) ψ)) i j hij
    (by rw [Function.update_of_ne hij, hfi]) (Function.update_self j ((D : Module.End R A) ψ) f)

/-- Direct Leibniz criterion for a two-element product `(…, d_{\bar a} φ, …, ψ, …)`: if
`d a (d a.opp φ) = 0` and `(d a.opp φ, d a ψ)` vanishes when distributed, then the product is
`d a`-closed. -/
theorem closed_twoElem_oppDiff_direct {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {a : DiffDir} {l : ℕ} {f : Fin l → A} {i j : Fin l} (hij : i ≠ j) {φ ψ : A}
    (hfi : f i = (d a.opp : Module.End R A) φ) (hfj : f j = ψ)
    (hclosed : IsClosedCompletion R (d a) f {i, j})
    (hvan : VanishesPair R ((d a.opp : Module.End R A) φ) ((d a : Module.End R A) ψ))
    (hd : (d a : Module.End R A) ((d a.opp : Module.End R A) φ) = 0) :
    (d a : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_of_isClosedCompletion hclosed, Finset.sum_pair hij, hfi, hfj, hd,
    multiProd_update_zero, zero_add]
  exact hvan.apply l (Function.update f j ((d a : Module.End R A) ψ)) i j hij
    (by rw [Function.update_of_ne hij, hfi])
    (Function.update_self j ((d a : Module.End R A) ψ) f)

/-- Two-element closed product with opposite differentials: if `d a ∘ d a.opp = 0` globally,
`(d a φ, d a.opp ψ)` vanishes when distributed, and completions matching `f` outside `{i, j}` are
closed for both `d a` and `d a.opp`, then `(…, d_{\bar a} φ, …, ψ, …)` is `d a`-closed. -/
theorem closed_twoElem_oppDiff {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir}
    {l : ℕ} {f : Fin l → A} {i j : Fin l} (hij : i ≠ j) {φ ψ : A}
    (hfi : f i = (d a.opp : Module.End R A) φ) (hfj : f j = ψ)
    (hzero : IsZeroProduct d a a.opp)
    (hclosed_a : ∀ g : Fin l → A,
      (∀ k ∈ ({i, j} : Finset (Fin l))ᶜ, g k = f k) → IsClosedCompletion R (d a) g {i, j})
    (hclosed_opp : ∀ g : Fin l → A,
      (∀ k ∈ ({i, j} : Finset (Fin l))ᶜ, g k = f k) → IsClosedCompletion R (d a.opp) g {i, j})
    (hvan : VanishesPair R ((d a : Module.End R A) φ) ((d a.opp : Module.End R A) ψ)) :
    (d a : Module.End R A) (multiProd R l f) = 0 := by
  let f₀ : Fin l → A := Function.update f i φ
  have hf₀_compl : ∀ k ∈ ({i, j} : Finset (Fin l))ᶜ, f₀ k = f k := by
    intro k hk
    have hki : k ≠ i := fun hEq ↦ (Finset.mem_compl.mp hk) (by simp [hEq])
    exact Function.update_of_ne hki φ f
  have hf₀_i : f₀ i = φ := Function.update_self i φ f
  have hf₀_j : f₀ j = ψ := by simp [f₀, hij.symm, hfj]
  have hf_eq : Function.update f₀ i ((d a.opp : Module.End R A) (f₀ i)) = f := by
    rw [hf₀_i]
    ext k
    by_cases hk : k = i
    · subst hk
      simp [f₀, hfi]
    · simp [f₀, hk]
  have hcl_f : IsClosedCompletion R (d a) f {i, j} := hclosed_a f fun _ _ ↦ rfl
  have hcl_f₀ : IsClosedCompletion R (d a.opp) f₀ {i, j} := hclosed_opp f₀ hf₀_compl
  have hcl_ai :
      IsClosedCompletion R (d a)
        (Function.update f₀ i ((d a.opp : Module.End R A) (f₀ i))) {i, j} := by
    rw [hf_eq]
    exact hcl_f
  have hcl_aj :
      IsClosedCompletion R (d a)
        (Function.update f₀ j ((d a.opp : Module.End R A) (f₀ j))) {i, j} := by
    refine hclosed_a _ fun k hk ↦ ?_
    have hkj : k ≠ j := fun hEq ↦ (Finset.mem_compl.mp hk) (by simp [hEq])
    rw [Function.update_of_ne hkj, hf₀_compl k hk]
  have hswap := multiProd_swap_deriv_of_isZeroProduct hzero hij hcl_f₀ hcl_ai hcl_aj
  rw [hf_eq, hf₀_i, hf₀_j] at hswap
  have hvan_rhs :
      multiProd R l
        (Function.update (Function.update f₀ i ((d a : Module.End R A) φ)) j
          ((d a.opp : Module.End R A) ψ)) = 0 := by
    refine hvan.apply l _ i j hij ?_ ?_
    · rw [Function.update_of_ne hij, Function.update_self]
    · exact Function.update_self j ((d a.opp : Module.End R A) ψ)
        (Function.update f₀ i ((d a : Module.End R A) φ))
  rw [apply_multiProd_of_isClosedCompletion hcl_f, Finset.sum_pair hij, hfi, hfj, hzero.apply φ,
    multiProd_update_zero, zero_add, hswap, hvan_rhs, neg_zero]

/-- Two-element closed product with opposite differentials under pair vanishing `(d a φ, ψ)`: if
`d a ∘ d a.opp = 0` globally, `d a.opp (d a φ) = 0`, `(d a φ, ψ)` vanishes when distributed, and
completions matching `f` outside `{i, j}` are closed for both `d a` and `d a.opp`, then
`(…, d_{\bar a} φ, …, ψ, …)` is `d a`-closed. -/
theorem closed_twoElem_oppDiff_of_vanishesPair {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {a : DiffDir} {l : ℕ} {f : Fin l → A} {i j : Fin l} (hij : i ≠ j) {φ ψ : A}
    (hfi : f i = (d a.opp : Module.End R A) φ) (hfj : f j = ψ)
    (hzero : IsZeroProduct d a a.opp)
    (hd_opp : (d a.opp : Module.End R A) ((d a : Module.End R A) φ) = 0)
    (hvan : VanishesPair R ((d a : Module.End R A) φ) ψ)
    (hclosed_a : ∀ g : Fin l → A,
      (∀ k ∈ ({i, j} : Finset (Fin l))ᶜ, g k = f k) → IsClosedCompletion R (d a) g {i, j})
    (hclosed_opp : ∀ g : Fin l → A,
      (∀ k ∈ ({i, j} : Finset (Fin l))ᶜ, g k = f k) → IsClosedCompletion R (d a.opp) g {i, j}) :
    (d a : Module.End R A) (multiProd R l f) = 0 := by
  let f₀ : Fin l → A := Function.update f i φ
  let g₁ : Fin l → A := Function.update f i ((d a : Module.End R A) φ)
  have hf₀_compl : ∀ k ∈ ({i, j} : Finset (Fin l))ᶜ, f₀ k = f k := by
    intro k hk
    have hki : k ≠ i := fun hEq ↦ (Finset.mem_compl.mp hk) (by simp [hEq])
    exact Function.update_of_ne hki φ f
  have hg₁_compl : ∀ k ∈ ({i, j} : Finset (Fin l))ᶜ, g₁ k = f k := by
    intro k hk
    have hki : k ≠ i := fun hEq ↦ (Finset.mem_compl.mp hk) (by simp [hEq])
    exact Function.update_of_ne hki ((d a : Module.End R A) φ) f
  have hg₁_i : g₁ i = (d a : Module.End R A) φ :=
    Function.update_self i ((d a : Module.End R A) φ) f
  have hg₁_j : g₁ j = ψ := by simp [g₁, hij.symm, hfj]
  have hg₁_zero : multiProd R l g₁ = 0 := hvan.apply l g₁ i j hij hg₁_i hg₁_j
  have hg₁_deriv : (d a.opp : Module.End R A) (multiProd R l g₁) = 0 := by
    rw [hg₁_zero, map_zero]
  rw [apply_multiProd_of_isClosedCompletion (hclosed_opp g₁ hg₁_compl),
    Finset.sum_pair hij] at hg₁_deriv
  rw [hg₁_i, hg₁_j, hd_opp, multiProd_update_zero, zero_add] at hg₁_deriv
  have hf₀_i : f₀ i = φ := Function.update_self i φ f
  have hf₀_j : f₀ j = ψ := by simp [f₀, hij.symm, hfj]
  have hf_eq : Function.update f₀ i ((d a.opp : Module.End R A) (f₀ i)) = f := by
    rw [hf₀_i]
    ext k
    by_cases hk : k = i
    · subst hk
      simp [f₀, hfi]
    · simp [f₀, hk]
  have hg₁_eq : Function.update f₀ i ((d a : Module.End R A) (f₀ i)) = g₁ := by
    rw [hf₀_i]
    exact Function.update_idem φ ((d a : Module.End R A) φ) f
  have hcl_f : IsClosedCompletion R (d a) f {i, j} := hclosed_a f fun _ _ ↦ rfl
  have hcl_f₀ : IsClosedCompletion R (d a.opp) f₀ {i, j} := hclosed_opp f₀ hf₀_compl
  have hcl_ai :
      IsClosedCompletion R (d a)
        (Function.update f₀ i ((d a.opp : Module.End R A) (f₀ i))) {i, j} := by
    rw [hf_eq]
    exact hcl_f
  have hcl_aj :
      IsClosedCompletion R (d a)
        (Function.update f₀ j ((d a.opp : Module.End R A) (f₀ j))) {i, j} := by
    refine hclosed_a _ fun k hk ↦ ?_
    have hkj : k ≠ j := fun hEq ↦ (Finset.mem_compl.mp hk) (by simp [hEq])
    rw [Function.update_of_ne hkj, hf₀_compl k hk]
  have hswap := multiProd_swap_deriv_of_isZeroProduct hzero hij hcl_f₀ hcl_ai hcl_aj
  rw [hf_eq, hg₁_eq, hf₀_j, hg₁_deriv, neg_zero] at hswap
  rw [apply_multiProd_of_isClosedCompletion hcl_f, Finset.sum_pair hij, hfi, hfj, hzero.apply φ,
    multiProd_update_zero, zero_add, hswap]

end TwoElement

/-! ### Two differentials, three elements -/

section ThreeElement

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Leibniz expansion of `d a` on the three-element product
`(…, d_{\bar a} φ, …, d_a ψ, …, χ^r, …)` with a closed completion outside
`insert i₁ (insert i₂ T)`. -/
theorem apply_multiProd_threeElem {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir}
    {l : ℕ} {f : Fin l → A} {i₁ i₂ : Fin l} {T : Finset (Fin l)}
    (h12 : i₁ ≠ i₂) (h1T : i₁ ∉ T) (h2T : i₂ ∉ T) {φ ψ χ : A}
    (hf1 : f i₁ = (d a.opp : Module.End R A) φ) (hf2 : f i₂ = (d a : Module.End R A) ψ)
    (hfT : ∀ t ∈ T, f t = χ)
    (hclosed : IsClosedCompletion R (d a) f (insert i₁ (insert i₂ T))) :
    (d a : Module.End R A) (multiProd R l f) =
      multiProd R l
          (Function.update f i₁ ((d a : Module.End R A) ((d a.opp : Module.End R A) φ))) +
        multiProd R l
          (Function.update f i₂ ((d a : Module.End R A) ((d a : Module.End R A) ψ))) +
        ∑ t ∈ T, multiProd R l (Function.update f t ((d a : Module.End R A) χ)) := by
  have h1_notMem : i₁ ∉ insert i₂ T := by simp [h12, h1T]
  rw [apply_multiProd_of_isClosedCompletion hclosed, Finset.sum_insert h1_notMem,
    Finset.sum_insert h2T, hf1, hf2, ← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [hfT t ht]

/-- Specialization of `apply_multiProd_threeElem` when `d a (d a.opp φ) = 0` and
`d a (d a ψ) = 0`. -/
theorem apply_multiProd_threeElem_of_deriv_eq_zero
    {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir}
    {l : ℕ} {f : Fin l → A} {i₁ i₂ : Fin l} {T : Finset (Fin l)}
    (h12 : i₁ ≠ i₂) (h1T : i₁ ∉ T) (h2T : i₂ ∉ T) {φ ψ χ : A}
    (hf1 : f i₁ = (d a.opp : Module.End R A) φ) (hf2 : f i₂ = (d a : Module.End R A) ψ)
    (hfT : ∀ t ∈ T, f t = χ)
    (hd1 : (d a : Module.End R A) ((d a.opp : Module.End R A) φ) = 0)
    (hd2 : (d a : Module.End R A) ((d a : Module.End R A) ψ) = 0)
    (hclosed : IsClosedCompletion R (d a) f (insert i₁ (insert i₂ T))) :
    (d a : Module.End R A) (multiProd R l f) =
      ∑ t ∈ T, multiProd R l (Function.update f t ((d a : Module.End R A) χ)) := by
  rw [apply_multiProd_threeElem h12 h1T h2T hf1 hf2 hfT hclosed, hd1, hd2,
    multiProd_update_zero, multiProd_update_zero, zero_add, zero_add]

/-- Three-element closed product when `(d_{\bar a} φ, d_a ψ)` vanishes when distributed: the
product itself vanishes and is therefore `d_a`-closed. -/
theorem closed_threeElem_case1 {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir}
    {l : ℕ} {f : Fin l → A} {i₁ i₂ : Fin l} (h12 : i₁ ≠ i₂) {φ ψ : A}
    (hf1 : f i₁ = (d a.opp : Module.End R A) φ) (hf2 : f i₂ = (d a : Module.End R A) ψ)
    (hvan : VanishesPair R ((d a.opp : Module.End R A) φ) ((d a : Module.End R A) ψ)) :
    (d a : Module.End R A) (multiProd R l f) = 0 := by
  rw [hvan.apply l f i₁ i₂ h12 hf1 hf2, map_zero]

/-- Three-element closed product when `(d_{\bar a} φ, d_a χ)` vanishes when distributed. -/
theorem closed_threeElem_case2 {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir}
    {l : ℕ} {f : Fin l → A} {i₁ i₂ : Fin l} {T : Finset (Fin l)}
    (h12 : i₁ ≠ i₂) (h1T : i₁ ∉ T) (h2T : i₂ ∉ T) {φ ψ χ : A}
    (hf1 : f i₁ = (d a.opp : Module.End R A) φ) (hf2 : f i₂ = (d a : Module.End R A) ψ)
    (hfT : ∀ t ∈ T, f t = χ)
    (hd1 : (d a : Module.End R A) ((d a.opp : Module.End R A) φ) = 0)
    (hd2 : (d a : Module.End R A) ((d a : Module.End R A) ψ) = 0)
    (hclosed : IsClosedCompletion R (d a) f (insert i₁ (insert i₂ T)))
    (hvan : VanishesPair R ((d a.opp : Module.End R A) φ) ((d a : Module.End R A) χ)) :
    (d a : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_threeElem_of_deriv_eq_zero h12 h1T h2T hf1 hf2 hfT hd1 hd2 hclosed]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have h1t : i₁ ≠ t := fun hEq ↦ h1T (hEq ▸ ht)
  exact hvan.apply l (Function.update f t ((d a : Module.End R A) χ)) i₁ t h1t
    (by rw [Function.update_of_ne h1t, hf1])
    (Function.update_self t ((d a : Module.End R A) χ) f)

/-- Three-element closed product when `(d_a ψ, d_a χ)` vanishes when distributed. -/
theorem closed_threeElem_case3 {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir}
    {l : ℕ} {f : Fin l → A} {i₁ i₂ : Fin l} {T : Finset (Fin l)}
    (h12 : i₁ ≠ i₂) (h1T : i₁ ∉ T) (h2T : i₂ ∉ T) {φ ψ χ : A}
    (hf1 : f i₁ = (d a.opp : Module.End R A) φ) (hf2 : f i₂ = (d a : Module.End R A) ψ)
    (hfT : ∀ t ∈ T, f t = χ)
    (hd1 : (d a : Module.End R A) ((d a.opp : Module.End R A) φ) = 0)
    (hd2 : (d a : Module.End R A) ((d a : Module.End R A) ψ) = 0)
    (hclosed : IsClosedCompletion R (d a) f (insert i₁ (insert i₂ T)))
    (hvan : VanishesPair R ((d a : Module.End R A) ψ) ((d a : Module.End R A) χ)) :
    (d a : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_threeElem_of_deriv_eq_zero h12 h1T h2T hf1 hf2 hfT hd1 hd2 hclosed]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have h2t : i₂ ≠ t := fun hEq ↦ h2T (hEq ▸ ht)
  exact hvan.apply l (Function.update f t ((d a : Module.End R A) χ)) i₂ t h2t
    (by rw [Function.update_of_ne h2t, hf2])
    (Function.update_self t ((d a : Module.End R A) χ) f)

/-- Three-element closed product when `(ψ, d_a χ)` vanishes when distributed and
`d_a (d_a χ) = 0`. -/
theorem closed_threeElem_case4 {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir}
    {l : ℕ} {f : Fin l → A} {i₁ i₂ : Fin l} {T : Finset (Fin l)}
    (h12 : i₁ ≠ i₂) (h1T : i₁ ∉ T) (h2T : i₂ ∉ T) {φ ψ χ : A}
    (hf1 : f i₁ = (d a.opp : Module.End R A) φ) (hf2 : f i₂ = (d a : Module.End R A) ψ)
    (hfT : ∀ t ∈ T, f t = χ)
    (hd1 : (d a : Module.End R A) ((d a.opp : Module.End R A) φ) = 0)
    (hd2 : (d a : Module.End R A) ((d a : Module.End R A) ψ) = 0)
    (hdχ : (d a : Module.End R A) ((d a : Module.End R A) χ) = 0)
    (hclosed : ∀ g : Fin l → A,
      (∀ k ∈ (insert i₁ (insert i₂ T))ᶜ, g k = f k) →
        IsClosedCompletion R (d a) g (insert i₁ (insert i₂ T)))
    (hvan : VanishesPair R ψ ((d a : Module.End R A) χ)) :
    (d a : Module.End R A) (multiProd R l f) = 0 := by
  have hcl_f : IsClosedCompletion R (d a) f (insert i₁ (insert i₂ T)) :=
    hclosed f fun _ _ ↦ rfl
  rw [apply_multiProd_threeElem_of_deriv_eq_zero h12 h1T h2T hf1 hf2 hfT hd1 hd2 hcl_f]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have h1t : i₁ ≠ t := fun hEq ↦ h1T (hEq ▸ ht)
  have h2t : i₂ ≠ t := fun hEq ↦ h2T (hEq ▸ ht)
  let g : Fin l → A := Function.update (Function.update f t ((d a : Module.End R A) χ)) i₂ ψ
  have hg_compl : ∀ k ∈ (insert i₁ (insert i₂ T))ᶜ, g k = f k := by
    intro k hk
    have hk_notMem : k ∉ insert i₁ (insert i₂ T) := Finset.mem_compl.mp hk
    have hk2 : k ≠ i₂ := fun hEq ↦ hk_notMem (by simp [hEq])
    have hkt : k ≠ t := fun hEq ↦ hk_notMem (by simp [hEq, ht])
    simp [g, hk2, hkt]
  have hg_i₁ : g i₁ = (d a.opp : Module.End R A) φ := by simp [g, h12, h1t, hf1]
  have hg_i₂ : g i₂ = ψ := by simp [g]
  have hg_t : g t = (d a : Module.End R A) χ := by simp [g, h2t.symm]
  have hg_zero : multiProd R l g = 0 := hvan.apply l g i₂ t h2t hg_i₂ hg_t
  have hg_deriv : (d a : Module.End R A) (multiProd R l g) = 0 := by rw [hg_zero, map_zero]
  have h1_notMem : i₁ ∉ insert i₂ T := by simp [h12, h1T]
  rw [apply_multiProd_of_isClosedCompletion (hclosed g hg_compl), Finset.sum_insert h1_notMem,
    Finset.sum_insert h2T] at hg_deriv
  have hterm1 :
      multiProd R l (Function.update g i₁ ((d a : Module.End R A) (g i₁))) = 0 := by
    rw [hg_i₁, hd1, multiProd_update_zero]
  have hterm2 :
      Function.update g i₂ ((d a : Module.End R A) (g i₂)) =
        Function.update f t ((d a : Module.End R A) χ) := by
    rw [hg_i₂]
    ext k
    by_cases hk2 : k = i₂
    · subst hk2
      simp [g, h2t, hf2]
    · simp [g, hk2]
  have hsumT :
      ∑ u ∈ T, multiProd R l (Function.update g u ((d a : Module.End R A) (g u))) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    by_cases hut : u = t
    · subst hut
      rw [hg_t, hdχ, multiProd_update_zero]
    · have hu2 : i₂ ≠ u := fun hEq ↦ h2T (hEq ▸ hu)
      refine hvan.apply l (Function.update g u ((d a : Module.End R A) (g u))) i₂ t h2t ?_ ?_
      · rw [Function.update_of_ne hu2, hg_i₂]
      · rw [Function.update_of_ne (Ne.symm hut), hg_t]
  rw [hterm1, hterm2, hsumT, zero_add, add_zero] at hg_deriv
  exact hg_deriv

/-- Three-element closed product when `(φ, d_a χ)` vanishes when distributed and
`d_{\bar a} (d_a χ) = 0`. -/
theorem closed_threeElem_case5 {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir}
    {l : ℕ} {f : Fin l → A} {i₁ i₂ : Fin l} {T : Finset (Fin l)}
    (h12 : i₁ ≠ i₂) (h1T : i₁ ∉ T) (h2T : i₂ ∉ T) {φ ψ χ : A}
    (hf1 : f i₁ = (d a.opp : Module.End R A) φ) (hf2 : f i₂ = (d a : Module.End R A) ψ)
    (hfT : ∀ t ∈ T, f t = χ)
    (hd1 : (d a : Module.End R A) ((d a.opp : Module.End R A) φ) = 0)
    (hd2 : (d a : Module.End R A) ((d a : Module.End R A) ψ) = 0)
    (hdχ : (d a.opp : Module.End R A) ((d a : Module.End R A) χ) = 0)
    (hclosed_a : IsClosedCompletion R (d a) f (insert i₁ (insert i₂ T)))
    (hclosed_opp : ∀ g : Fin l → A,
      (∀ k ∈ (insert i₁ (insert i₂ T))ᶜ, g k = f k) →
        IsClosedCompletion R (d a.opp) g (insert i₁ (insert i₂ T)))
    (hvan : VanishesPair R φ ((d a : Module.End R A) χ)) :
    (d a : Module.End R A) (multiProd R l f) = 0 := by
  rw [apply_multiProd_threeElem_of_deriv_eq_zero h12 h1T h2T hf1 hf2 hfT hd1 hd2 hclosed_a]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have h1t : i₁ ≠ t := fun hEq ↦ h1T (hEq ▸ ht)
  let g : Fin l → A := Function.update (Function.update f t ((d a : Module.End R A) χ)) i₁ φ
  have hg_compl : ∀ k ∈ (insert i₁ (insert i₂ T))ᶜ, g k = f k := by
    intro k hk
    have hk_notMem : k ∉ insert i₁ (insert i₂ T) := Finset.mem_compl.mp hk
    have hk1 : k ≠ i₁ := fun hEq ↦ hk_notMem (by simp [hEq])
    have hkt : k ≠ t := fun hEq ↦ hk_notMem (by simp [hEq, ht])
    simp [g, hk1, hkt]
  have hg_i₁ : g i₁ = φ := by simp [g]
  have hg_t : g t = (d a : Module.End R A) χ := by simp [g, h1t.symm]
  have hg_zero : multiProd R l g = 0 := hvan.apply l g i₁ t h1t hg_i₁ hg_t
  have hg_deriv : (d a.opp : Module.End R A) (multiProd R l g) = 0 := by
    rw [hg_zero, map_zero]
  have h1_notMem : i₁ ∉ insert i₂ T := by simp [h12, h1T]
  rw [apply_multiProd_of_isClosedCompletion (hclosed_opp g hg_compl), Finset.sum_insert h1_notMem,
    Finset.sum_insert h2T] at hg_deriv
  have hterm1 :
      Function.update g i₁ ((d a.opp : Module.End R A) (g i₁)) =
        Function.update f t ((d a : Module.End R A) χ) := by
    rw [hg_i₁]
    ext k
    by_cases hk1 : k = i₁
    · subst hk1
      simp [g, h1t, hf1]
    · simp [g, hk1]
  have hterm2 :
      multiProd R l (Function.update g i₂ ((d a.opp : Module.End R A) (g i₂))) = 0 := by
    have h2t : i₂ ≠ t := fun hEq ↦ h2T (hEq ▸ ht)
    refine hvan.apply l (Function.update g i₂ ((d a.opp : Module.End R A) (g i₂))) i₁ t h1t ?_ ?_
    · rw [Function.update_of_ne h12, hg_i₁]
    · rw [Function.update_of_ne h2t.symm, hg_t]
  have hsumT :
      ∑ u ∈ T, multiProd R l (Function.update g u ((d a.opp : Module.End R A) (g u))) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    by_cases hut : u = t
    · subst hut
      rw [hg_t, hdχ, multiProd_update_zero]
    · have hu1 : i₁ ≠ u := fun hEq ↦ h1T (hEq ▸ hu)
      refine hvan.apply l (Function.update g u ((d a.opp : Module.End R A) (g u))) i₁ t h1t ?_ ?_
      · rw [Function.update_of_ne hu1, hg_i₁]
      · rw [Function.update_of_ne (Ne.symm hut), hg_t]
  rw [hterm1, hterm2, hsumT, zero_add, add_zero] at hg_deriv
  exact hg_deriv

/-- If `(φ, d_a ψ)` vanishes when distributed, `d_{\bar a} (d_a ψ) = 0`, and the auxiliary tuple
obtained by replacing `d_{\bar a} φ` with `φ` has a `d_{\bar a}`-closed completion on
`insert i₁ (insert i₂ T)`, then the product `multiProd R l f` already vanishes. -/
theorem multiProd_threeElem_eq_zero_case6 {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {a : DiffDir} {l : ℕ} {f : Fin l → A} {i₁ i₂ : Fin l} {T : Finset (Fin l)}
    (h12 : i₁ ≠ i₂) (h1T : i₁ ∉ T) (h2T : i₂ ∉ T) {φ ψ : A}
    (hf1 : f i₁ = (d a.opp : Module.End R A) φ) (hf2 : f i₂ = (d a : Module.End R A) ψ)
    (hdψ : (d a.opp : Module.End R A) ((d a : Module.End R A) ψ) = 0)
    (hclosed_opp : IsClosedCompletion R (d a.opp) (Function.update f i₁ φ)
      (insert i₁ (insert i₂ T)))
    (hvan : VanishesPair R φ ((d a : Module.End R A) ψ)) :
    multiProd R l f = 0 := by
  let g : Fin l → A := Function.update f i₁ φ
  have hg_i₁ : g i₁ = φ := by simp [g]
  have hg_i₂ : g i₂ = (d a : Module.End R A) ψ := by simp [g, h12.symm, hf2]
  have hg_zero : multiProd R l g = 0 := hvan.apply l g i₁ i₂ h12 hg_i₁ hg_i₂
  have hg_deriv : (d a.opp : Module.End R A) (multiProd R l g) = 0 := by
    rw [hg_zero, map_zero]
  have h1_notMem : i₁ ∉ insert i₂ T := by simp [h12, h1T]
  rw [apply_multiProd_of_isClosedCompletion hclosed_opp, Finset.sum_insert h1_notMem,
    Finset.sum_insert h2T] at hg_deriv
  have hterm1 : Function.update g i₁ ((d a.opp : Module.End R A) (g i₁)) = f := by
    rw [hg_i₁]
    ext k
    by_cases hk1 : k = i₁
    · subst hk1
      simp [g, hf1]
    · simp [g, hk1]
  have hterm2 :
      multiProd R l (Function.update g i₂ ((d a.opp : Module.End R A) (g i₂))) = 0 := by
    rw [hg_i₂, hdψ, multiProd_update_zero]
  have hsumT :
      ∑ u ∈ T, multiProd R l (Function.update g u ((d a.opp : Module.End R A) (g u))) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hu1 : i₁ ≠ u := fun hEq ↦ h1T (hEq ▸ hu)
    have hu2 : i₂ ≠ u := fun hEq ↦ h2T (hEq ▸ hu)
    refine hvan.apply l (Function.update g u ((d a.opp : Module.End R A) (g u))) i₁ i₂ h12 ?_ ?_
    · rw [Function.update_of_ne hu1, hg_i₁]
    · rw [Function.update_of_ne hu2, hg_i₂]
  rw [hterm1, hterm2, hsumT, zero_add, add_zero] at hg_deriv
  exact hg_deriv

/-- Three-element closed product when `(φ, d_a ψ)` vanishes when distributed and
`d_{\bar a} (d_a ψ) = 0`. -/
theorem closed_threeElem_case6 {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir}
    {l : ℕ} {f : Fin l → A} {i₁ i₂ : Fin l} {T : Finset (Fin l)}
    (h12 : i₁ ≠ i₂) (h1T : i₁ ∉ T) (h2T : i₂ ∉ T) {φ ψ : A}
    (hf1 : f i₁ = (d a.opp : Module.End R A) φ) (hf2 : f i₂ = (d a : Module.End R A) ψ)
    (hdψ : (d a.opp : Module.End R A) ((d a : Module.End R A) ψ) = 0)
    (hclosed_opp : IsClosedCompletion R (d a.opp) (Function.update f i₁ φ)
      (insert i₁ (insert i₂ T)))
    (hvan : VanishesPair R φ ((d a : Module.End R A) ψ)) :
    (d a : Module.End R A) (multiProd R l f) = 0 := by
  rw [multiProd_threeElem_eq_zero_case6 h12 h1T h2T hf1 hf2 hdψ hclosed_opp hvan, map_zero]

end ThreeElement

end Papers.arxiv_2405_16271
