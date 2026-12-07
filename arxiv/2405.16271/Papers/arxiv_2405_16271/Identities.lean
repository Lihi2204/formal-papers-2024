module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Levin, Alexander Zuevsky, "The
   hierarchies of identities and closed products for multiple complexes", arXiv:2405.16271,
   https://arxiv.org/abs/2405.16271. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2405_16271.Hierarchy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Families of Differential Identities for Multiple Complexes

This module formalizes all Section 3 identity families from Levin and Zuevsky, *The hierarchies of
identities and closed products for multiple complexes* (`arXiv:2405.16271`, Section 3).

## Main declarations

* `Papers.arxiv_2405_16271.add_deriv_eq_zero_of_vanishesPair`, `transfer_deriv_of_vanishesPair`,
  `transfer_two_deriv_of_vanishesPair`, `two_nsmul_multiProd_eq_zero_of_vanishesPair_deriv`,
  `vanishesPair_deriv`, `vanishesPair_deriv_of_isUnit_two`, `isDistributedIdeal_deriv_pair`,
  `iterated_deriv_of_vanishesPair`:
  transfer of differentials and pair-vanishing identities for `\mathcal{I}(2)` pairs.
* `Papers.arxiv_2405_16271.two_elements_single_deriv_of_closedCompletion`,
  `two_elements_single_deriv_of_totalMaxPower`, `two_elements_single_deriv_of_separateMaxPower`:
  single-differential identities for mixed distributed powers of two elements.
* `Papers.arxiv_2405_16271.second_identity_of_maxPower`,
  `second_identity_summand_eq_zero_of_vanishesPair`, `iterated_identity_of_maxPower`,
  `iterated_identity_of_maxPower_of_zero_comp`:
  second-order and `n`-fold identities for identical elements at maximal distributed power.
* `Papers.arxiv_2405_16271.general_poly_deriv_sum_eq`, `general_poly_identity`,
  `single_element_higher_order_identity`, `multi_element_single_deriv_identity`,
  `general_poly_second_deriv_identity`, `multiProd_applyWordTuple_eq_zero_of_hasMaxDiffOrder`,
  `multiProd_eq_zero_of_totalMaxPower`, `totalMaxPower_single_deriv_identity`,
  `multiProd_eq_zero_of_totalMaxOrder`:
  higher-order, multi-element, and polynomial differential-order/power identities, plus total
  maximal power and total maximal order vanishing.

## Source correspondence

* `identZ.tex` (Section 3, lines 2101–2710):
  - Section 3.1 (Eqs. (3.1), (3.2), lines 2119–2228):
    `add_deriv_eq_zero_of_vanishesPair`, `transfer_deriv_of_vanishesPair`,
    `transfer_two_deriv_of_vanishesPair`, `two_nsmul_multiProd_eq_zero_of_vanishesPair_deriv`,
    `vanishesPair_deriv`, `vanishesPair_deriv_of_isUnit_two`, `isDistributedIdeal_deriv_pair`,
    `iterated_deriv_of_vanishesPair`.
  - Section 3.2 (lines 2231–2282): `two_elements_single_deriv_of_closedCompletion`,
    `two_elements_single_deriv_of_totalMaxPower`, `two_elements_single_deriv_of_separateMaxPower`.
  - Section 3.3 (Eqs. (3.3), (3.4), lines 2285–2391):
    `second_identity_of_maxPower`, `second_identity_summand_eq_zero_of_vanishesPair`,
    `iterated_identity_of_maxPower`, `iterated_identity_of_maxPower_of_zero_comp` (together with
    `first_hierarchy_identity` from `Hierarchy`).
  - Section 3.4 (Eq. (3.5), lines 2393–2460): `single_element_higher_order_identity`.
  - Section 3.5 (Eq. (3.6), lines 2463–2573): `multi_element_single_deriv_identity`.
  - Section 3.6 (Eq. (3.7), lines 2575–2710): `general_poly_deriv_sum_eq`,
    `general_poly_identity`, `general_poly_second_deriv_identity`,
    `multiProd_applyWordTuple_eq_zero_of_hasMaxDiffOrder`, `multiProd_eq_zero_of_totalMaxPower`,
    `totalMaxPower_single_deriv_identity`, `multiProd_eq_zero_of_totalMaxOrder`.

## Formalization Notes

Five routine formalization choices arise relative to the printed notation in Section 3 of
`identZ.tex`:
1. In Section 3.1 (lines 2205–2207), inferring `d_a \phi, d_a \psi \in \mathcal{I}(2)` from
   Eq. (3.2) at `a = b` uses `2`-torsion-freeness (automatic over `\mathbb{C}` as used in
   the paper, but failing in characteristic `2`, as proved by
   `exists_counterexample_vanishesPair_deriv_charTwo` in `Counterexamples.lean`); we state the
   unconditional `2 • x = 0` identity (`two_nsmul_multiProd_eq_zero_of_vanishesPair_deriv`) and the
   `2`-torsion-free / `IsUnit (2 : R)` deductions (`vanishesPair_deriv`,
   `vanishesPair_deriv_of_isUnit_two`, `isDistributedIdeal_deriv_pair`).
2. In Eq. (3.4) (line 2333), the inner summation upper limit printed as `q(\phi) - 1`
   represents the `q(\phi) - 1` indices `j \ne i` in `\{1, \ldots, q(\phi)\}`; here we sum over
   `j \in T.erase i`.
3. In the schematic `n`-fold display of Section 3.3 (lines 2369–2385), applying `n` differentials
   distributes total differential order `n` across the `q(\phi)` slots (rather than placing
   repeated full prefixes on multiple slots simultaneously); `iterated_identity_of_maxPower` gives
   the exact general expansion and `iterated_identity_of_maxPower_of_zero_comp` gives the exact
   distinct-slot specialization when pairwise compositions vanish.
4. In the second line of eq. (3.6) (line 2545), the untouched factors carry their original
   sub-maximal powers `r_{\hat{i}}` from line 2537 rather than `q(\phi_{\hat{i}})`.
5. In Section 3.6 (lines 2683–2698), the heuristic total-maximal-differentiation-order remark
   `\sum_{i=1}^t p_i(\phi_i) = p` is modeled in `multiProd_eq_zero_of_totalMaxOrder` via a
   `ℤ`-graded algebra cutoff (`𝒜 k = ⊥` for `k ≥ p`) with a homogeneous degree-`1` derivation.
-/

public section

namespace Papers.arxiv_2405_16271

open scoped BigOperators

/-! ### Transfer of differentials for vanishing pairs -/

section PairTransfer

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Sum form of the first differential identity for a vanishing pair `(φ, ψ)`: applying any
derivation `D` to a product with `φ` at `i` and `ψ` at `j ≠ i` annihilates all other slots. -/
theorem add_deriv_eq_zero_of_vanishesPair {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {i j : Fin l} {φ ψ : A} (hij : i ≠ j) (hfi : f i = φ) (hfj : f j = ψ)
    (hpair : VanishesPair R φ ψ) :
    multiProd R l (Function.update f i ((D : Module.End R A) φ)) +
      multiProd R l (Function.update f j ((D : Module.End R A) ψ)) = 0 := by
  have h0 : (D : Module.End R A) (multiProd R l f) = 0 := by
    rw [hpair.apply l f i j hij hfi hfj, map_zero]
  rw [deriv_map_multiProd D, ← Finset.sum_add_sum_compl ({i, j} : Finset (Fin l))] at h0
  have hcompl : ∑ k ∈ ({i, j} : Finset (Fin l))ᶜ,
      multiProd R l (Function.update f k ((D : Module.End R A) (f k))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k ≠ i ∧ k ≠ j := by simpa using Finset.mem_compl.mp hk
    refine hpair.apply l (Function.update f k ((D : Module.End R A) (f k))) i j hij ?_ ?_
    · rw [Function.update_of_ne hk'.1.symm, hfi]
    · rw [Function.update_of_ne hk'.2.symm, hfj]
  rw [hcompl, add_zero, Finset.sum_pair hij, hfi, hfj] at h0
  exact h0

/-- Transfer of a single differential between elements of a vanishing pair with a sign flip. -/
theorem transfer_deriv_of_vanishesPair {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {i j : Fin l} {φ ψ : A} (hij : i ≠ j) (hfi : f i = φ) (hfj : f j = ψ)
    (hpair : VanishesPair R φ ψ) :
    multiProd R l (Function.update f i ((D : Module.End R A) φ)) =
      -multiProd R l (Function.update f j ((D : Module.End R A) ψ)) :=
  eq_neg_of_add_eq_zero_left (add_deriv_eq_zero_of_vanishesPair hij hfi hfj hpair)

/-- Second-order differential transfer for a vanishing pair `(φ, ψ)` when `D₂ (D₁ φ) = 0` and
`D₂ (D₁ ψ) = 0`. -/
theorem transfer_two_deriv_of_vanishesPair {D₁ D₂ : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {i j : Fin l} {φ ψ : A} (hij : i ≠ j) (hfi : f i = φ) (hfj : f j = ψ)
    (hpair : VanishesPair R φ ψ)
    (hφ : (D₂ : Module.End R A) ((D₁ : Module.End R A) φ) = 0)
    (hψ : (D₂ : Module.End R A) ((D₁ : Module.End R A) ψ) = 0) :
    multiProd R l
        (Function.update (Function.update f i ((D₁ : Module.End R A) φ)) j
          ((D₂ : Module.End R A) ψ)) =
      -multiProd R l
        (Function.update (Function.update f i ((D₂ : Module.End R A) φ)) j
          ((D₁ : Module.End R A) ψ)) := by
  let d₁ : Module.End R A := D₁
  let d₂ : Module.End R A := D₂
  have h1 : d₂ (multiProd R l (Function.update f i (d₁ φ)) +
      multiProd R l (Function.update f j (d₁ ψ))) = 0 := by
    rw [add_deriv_eq_zero_of_vanishesPair hij hfi hfj hpair, map_zero]
  rw [map_add, deriv_map_multiProd D₂, deriv_map_multiProd D₂, ← Finset.sum_add_distrib,
    ← Finset.sum_add_sum_compl ({i, j} : Finset (Fin l))] at h1
  have hcompl : ∑ k ∈ ({i, j} : Finset (Fin l))ᶜ,
      (multiProd R l (Function.update (Function.update f i (d₁ φ)) k
          (d₂ (Function.update f i (d₁ φ) k))) +
        multiProd R l (Function.update (Function.update f j (d₁ ψ)) k
          (d₂ (Function.update f j (d₁ ψ) k)))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k ≠ i ∧ k ≠ j := by simpa using Finset.mem_compl.mp hk
    let gk : Fin l → A := Function.update f k (d₂ (f k))
    have hgi : gk i = φ := by simp [gk, hk'.1.symm, hfi]
    have hgj : gk j = ψ := by simp [gk, hk'.2.symm, hfj]
    have hcomm_i : Function.update (Function.update f i (d₁ φ)) k
        (d₂ (Function.update f i (d₁ φ) k)) = Function.update gk i (d₁ φ) := by
      rw [Function.update_of_ne hk'.1, Function.update_comm hk'.1.symm]
    have hcomm_j : Function.update (Function.update f j (d₁ ψ)) k
        (d₂ (Function.update f j (d₁ ψ) k)) = Function.update gk j (d₁ ψ) := by
      rw [Function.update_of_ne hk'.2, Function.update_comm hk'.2.symm]
    rw [hcomm_i, hcomm_j]
    exact add_deriv_eq_zero_of_vanishesPair hij hgi hgj hpair
  rw [hcompl, add_zero, Finset.sum_pair hij] at h1
  have hi_term : multiProd R l (Function.update (Function.update f i (d₁ φ)) i
      (d₂ (Function.update f i (d₁ φ) i))) = 0 := by simp [d₁, d₂, hφ]
  have hj_term : multiProd R l (Function.update (Function.update f j (d₁ ψ)) j
      (d₂ (Function.update f j (d₁ ψ) j))) = 0 := by simp [d₁, d₂, hψ]
  have hi_other : Function.update (Function.update f j (d₁ ψ)) i
      (d₂ (Function.update f j (d₁ ψ) i)) =
      Function.update (Function.update f i (d₂ φ)) j (d₁ ψ) := by
    rw [Function.update_of_ne hij, hfi, Function.update_comm hij]
  have hj_other : Function.update (Function.update f i (d₁ φ)) j
      (d₂ (Function.update f i (d₁ φ) j)) =
      Function.update (Function.update f i (d₁ φ)) j (d₂ ψ) := by
    rw [Function.update_of_ne hij.symm, hfj]
  rw [hi_term, hj_term, zero_add, add_zero, hi_other, hj_other, add_comm] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- Unconditional characteristic-free consequence of the second-order transfer identity for
`D₁ = D₂ = D`: twice any multiple product containing `D φ` and `D ψ` at distinct slots vanishes. -/
theorem two_nsmul_multiProd_eq_zero_of_vanishesPair_deriv {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {f : Fin l → A} {i j : Fin l} {φ ψ : A} (hij : i ≠ j)
    (hfi : f i = (D : Module.End R A) φ) (hfj : f j = (D : Module.End R A) ψ)
    (hpair : VanishesPair R φ ψ)
    (hφ : (D : Module.End R A) ((D : Module.End R A) φ) = 0)
    (hψ : (D : Module.End R A) ((D : Module.End R A) ψ) = 0) :
    2 • multiProd R l f = 0 := by
  let g : Fin l → A := Function.update (Function.update f i φ) j ψ
  have hgi : g i = φ := by simp [g, hij]
  have hgj : g j = ψ := by simp [g]
  have hrec : Function.update (Function.update g i ((D : Module.End R A) φ)) j
      ((D : Module.End R A) ψ) = f := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [hfj]
    · by_cases hki : k = i
      · subst hki; simp [hkj, hfi]
      · simp [g, hkj, hki]
  have hneg := transfer_two_deriv_of_vanishesPair (D₁ := D) (D₂ := D) hij hgi hgj hpair hφ hψ
  rw [hrec] at hneg
  rw [two_nsmul]
  exact add_eq_zero_iff_eq_neg.mpr hneg

/-- If `(φ, ψ)` is a vanishing pair with `D (D φ) = 0`, `D (D ψ) = 0`, and `A` has no `2`-torsion,
then `(D φ, D ψ)` is again a vanishing pair. -/
theorem vanishesPair_deriv {D : TauCeti.derivationLieAlgebra R A} {φ ψ : A}
    (hpair : VanishesPair R φ ψ)
    (hφ : (D : Module.End R A) ((D : Module.End R A) φ) = 0)
    (hψ : (D : Module.End R A) ((D : Module.End R A) ψ) = 0)
    (h2 : ∀ x : A, 2 • x = 0 → x = 0) :
    VanishesPair R ((D : Module.End R A) φ) ((D : Module.End R A) ψ) := by
  rw [vanishesPair_iff]
  intro l f i j hij hfi hfj
  exact h2 _ (two_nsmul_multiProd_eq_zero_of_vanishesPair_deriv hij hfi hfj hpair hφ hψ)

/-- Specialization of `vanishesPair_deriv` when `2` is a unit in the base ring `R`. -/
theorem vanishesPair_deriv_of_isUnit_two {D : TauCeti.derivationLieAlgebra R A} {φ ψ : A}
    (h2 : IsUnit (2 : R)) (hpair : VanishesPair R φ ψ)
    (hφ : (D : Module.End R A) ((D : Module.End R A) φ) = 0)
    (hψ : (D : Module.End R A) ((D : Module.End R A) ψ) = 0) :
    VanishesPair R ((D : Module.End R A) φ) ((D : Module.End R A) ψ) := by
  obtain ⟨u, hu⟩ := h2
  refine vanishesPair_deriv hpair hφ hψ fun x hx ↦ ?_
  have hsmul : (u : R) • x = 0 := by rw [hu, two_smul, ← two_nsmul]; exact hx
  calc
    x = (1 : R) • x := (one_smul R x).symm
    _ = ((u⁻¹ : Rˣ) : R) • ((u : R) • x) := by rw [← mul_smul, Units.inv_mul]
    _ = 0 := by rw [hsmul, smul_zero]

/-- If `{φ, ψ}` lies in the order-`2` distributed ideal `I(2)`, `D (D φ) = 0`, `D (D ψ) = 0`, and
`A` has no `2`-torsion, then `{D φ, D ψ}` also lies in `I(2)`. -/
theorem isDistributedIdeal_deriv_pair {D : TauCeti.derivationLieAlgebra R A} {φ ψ : A}
    (hideal : IsDistributedIdeal R 2 {φ, ψ})
    (hφ : (D : Module.End R A) ((D : Module.End R A) φ) = 0)
    (hψ : (D : Module.End R A) ((D : Module.End R A) ψ) = 0)
    (h2 : ∀ x : A, 2 • x = 0 → x = 0) :
    IsDistributedIdeal R 2 {(D : Module.End R A) φ, (D : Module.End R A) ψ} := by
  rw [isDistributedIdeal_iff]
  intro l f s hs hfs
  rw [Finset.card_eq_two] at hs
  rcases hs with ⟨i, j, hij, rfl⟩
  have hi : f i = (D : Module.End R A) φ ∨ f i = (D : Module.End R A) ψ := hfs i (by simp)
  have hj : f j = (D : Module.End R A) φ ∨ f j = (D : Module.End R A) ψ := hfs j (by simp)
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact (vanishesPair_deriv (hideal.vanishesPair (by simp) (by simp)) hφ hφ h2).apply
      l f i j hij hi hj
  · exact (vanishesPair_deriv (hideal.vanishesPair (by simp) (by simp)) hφ hψ h2).apply
      l f i j hij hi hj
  · exact (vanishesPair_deriv (hideal.vanishesPair (by simp) (by simp)) hψ hφ h2).apply
      l f i j hij hi hj
  · exact (vanishesPair_deriv (hideal.vanishesPair (by simp) (by simp)) hψ hψ h2).apply
      l f i j hij hi hj

/-- Higher iterated differential identities obtained by applying an arbitrary sequence `dirs` of
directional differentials to a vanishing pair at slots `{i, j}`. -/
theorem iterated_deriv_of_vanishesPair (d : DiffDir → TauCeti.derivationLieAlgebra R A) {l : ℕ}
    {f : Fin l → A} {i j : Fin l} {φ ψ : A} (hij : i ≠ j)
    (hfi : f i = φ) (hfj : f j = ψ) (hpair : VanishesPair R φ ψ) (dirs : List DiffDir) :
    ∑ π : Fin dirs.length → ({i, j} : Finset (Fin l)),
      multiProd R l (applyWordTuple d (slotWords dirs π) f) = 0 := by
  refine iterated_deriv_sum_eq_zero_of_vanishesOnSlots d ?_ dirs
  intro g hg
  refine hpair.apply l g i j hij ?_ ?_
  · rw [hg i (by simp), hfi]
  · rw [hg j (by simp), hfj]

end PairTransfer

/-! ### Single differential with two kinds of elements -/

section TwoElements

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Single-differential identity for mixed distributed powers of two elements `φ` (on `T₁`) and
`ψ` (on `T₂`) when the product vanishes and `T₁ ∪ T₂` has a closed completion. -/
theorem two_elements_single_deriv_of_closedCompletion {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {f : Fin l → A} {T₁ T₂ : Finset (Fin l)} {φ ψ : A}
    (hdisj : Disjoint T₁ T₂) (hT₁ : ∀ i ∈ T₁, f i = φ) (hT₂ : ∀ j ∈ T₂, f j = ψ)
    (hf0 : multiProd R l f = 0) (hclosed : IsClosedCompletion R D f (T₁ ∪ T₂)) :
    ∑ i ∈ T₁, multiProd R l (Function.update f i ((D : Module.End R A) φ)) +
      ∑ j ∈ T₂, multiProd R l (Function.update f j ((D : Module.End R A) ψ)) = 0 := by
  have h0 : (D : Module.End R A) (multiProd R l f) = 0 := by rw [hf0, map_zero]
  rw [apply_multiProd_of_isClosedCompletion hclosed, Finset.sum_union hdisj] at h0
  rw [← h0]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [hT₁ i hi]
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [hT₂ j hj]

/-- Single-differential identity for mixed distributed powers of `φ` and `ψ` reaching a joint
total maximal power `T₁.card + T₂.card` in a distributed ideal `I` containing `φ` and `ψ`. -/
theorem two_elements_single_deriv_of_totalMaxPower {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {f : Fin l → A} {T₁ T₂ : Finset (Fin l)} {φ ψ : A} {I : Set A}
    (hdisj : Disjoint T₁ T₂) (hT₁ : ∀ i ∈ T₁, f i = φ) (hT₂ : ∀ j ∈ T₂, f j = ψ)
    (hφ : φ ∈ I) (hψ : ψ ∈ I) (hideal : IsDistributedIdeal R (T₁.card + T₂.card) I) :
    ∑ i ∈ T₁, multiProd R l (Function.update f i ((D : Module.End R A) φ)) +
      ∑ j ∈ T₂, multiProd R l (Function.update f j ((D : Module.End R A) ψ)) = 0 := by
  have hcard : (T₁ ∪ T₂).card = T₁.card + T₂.card := Finset.card_union_of_disjoint hdisj
  have hmem : ∀ s ∈ T₁ ∪ T₂, f s ∈ I := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs₁ | hs₂
    · simpa [hT₁ s hs₁] using hφ
    · simpa [hT₂ s hs₂] using hψ
  have hf0 : multiProd R l f = 0 := hideal.apply l f (T₁ ∪ T₂) hcard hmem
  have hclosed : IsClosedCompletion R D f (T₁ ∪ T₂) := by
    rw [isClosedCompletion_iff]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_not : k ∉ T₁ ∪ T₂ := Finset.mem_compl.mp hk
    refine hideal.apply l (Function.update f k ((D : Module.End R A) (f k))) (T₁ ∪ T₂) hcard
      fun s hs ↦ ?_
    rw [Function.update_of_ne (by rintro rfl; exact hk_not hs)]
    exact hmem s hs
  exact two_elements_single_deriv_of_closedCompletion hdisj hT₁ hT₂ hf0 hclosed

/-- Single-differential identity for mixed distributed powers of `φ` and `ψ` when at least one of
`φ` or `ψ` reaches its separate distributed maximal power. -/
theorem two_elements_single_deriv_of_separateMaxPower {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {f : Fin l → A} {T₁ T₂ : Finset (Fin l)} {φ ψ : A}
    (hdisj : Disjoint T₁ T₂) (hT₁ : ∀ i ∈ T₁, f i = φ) (hT₂ : ∀ j ∈ T₂, f j = ψ)
    (hpow : HasDistributedMaxPower R φ T₁.card ∨ HasDistributedMaxPower R ψ T₂.card) :
    ∑ i ∈ T₁, multiProd R l (Function.update f i ((D : Module.End R A) φ)) +
      ∑ j ∈ T₂, multiProd R l (Function.update f j ((D : Module.End R A) ψ)) = 0 := by
  rcases hpow with hφ | hψ
  · rw [first_hierarchy_identity rfl hT₁ hφ, zero_add]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_not : j ∉ T₁ := Finset.disjoint_right.mp hdisj hj
    refine hφ.apply l (Function.update f j ((D : Module.End R A) ψ)) T₁ rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (by rintro rfl; exact hj_not hi), hT₁ i hi]
  · rw [first_hierarchy_identity rfl hT₂ hψ, add_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_not : i ∉ T₂ := Finset.disjoint_left.mp hdisj hi
    refine hψ.apply l (Function.update f i ((D : Module.End R A) φ)) T₂ rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (by rintro rfl; exact hi_not hj), hT₂ j hj]

end TwoElements

/-! ### Two differentials and `n`-fold identities for identical elements -/

section IdenticalElements

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Second identity for `q` identical copies of `φ` at maximal distributed power when
`D₂ (D₁ φ) = 0`: summing over all ordered pairs `(i, j)` of distinct slots in `T` of replacing
slot `i` by `D₁ φ` and slot `j` by `D₂ φ` vanishes. -/
theorem second_identity_of_maxPower {D₁ D₂ : TauCeti.derivationLieAlgebra R A} {l q : ℕ}
    {f : Fin l → A} {T : Finset (Fin l)} {φ : A} (hTcard : T.card = q) (hT : ∀ i ∈ T, f i = φ)
    (hpow : HasDistributedMaxPower R φ q)
    (hzero : (D₂ : Module.End R A) ((D₁ : Module.End R A) φ) = 0) :
    ∑ i ∈ T, ∑ j ∈ T.erase i,
      multiProd R l
        (Function.update (Function.update f i ((D₁ : Module.End R A) φ)) j
          ((D₂ : Module.End R A) φ)) = 0 := by
  let d₁ : Module.End R A := D₁
  let d₂ : Module.End R A := D₂
  have h0 : d₂ (∑ i ∈ T, multiProd R l (Function.update f i (d₁ φ))) = 0 := by
    rw [first_hierarchy_identity hTcard hT hpow, map_zero]
  rw [map_sum] at h0
  dsimp only [d₂] at h0
  simp_rw [deriv_map_multiProd D₂, ← Finset.sum_add_sum_compl T] at h0
  rw [Finset.sum_add_distrib] at h0
  have hcompl : ∑ i ∈ T, ∑ k ∈ Tᶜ,
      multiProd R l (Function.update (Function.update f i (d₁ φ)) k
        (d₂ (Function.update f i (d₁ φ) k))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_not : k ∉ T := Finset.mem_compl.mp hk
    let gk : Fin l → A := Function.update f k (d₂ (f k))
    have hgk : ∀ i ∈ T, gk i = φ := fun i hi ↦ by
      dsimp only [gk]; rw [Function.update_of_ne (by rintro rfl; exact hk_not hi), hT i hi]
    have hcomm : ∀ i ∈ T,
        Function.update (Function.update f i (d₁ φ)) k (d₂ (Function.update f i (d₁ φ) k)) =
          Function.update gk i (d₁ φ) := fun i hi ↦ by
      have hki : k ≠ i := fun hEq ↦ hk_not (hEq ▸ hi)
      rw [Function.update_of_ne hki, Function.update_comm hki.symm]
    calc
      ∑ i ∈ T, multiProd R l (Function.update (Function.update f i (d₁ φ)) k
          (d₂ (Function.update f i (d₁ φ) k))) =
        ∑ i ∈ T, multiProd R l (Function.update gk i (d₁ φ)) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hcomm i hi]
      _ = 0 := first_hierarchy_identity hTcard hgk hpow
  rw [hcompl, add_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.add_sum_erase T _ hi]
  have hself : multiProd R l (Function.update (Function.update f i (d₁ φ)) i
      (d₂ (Function.update f i (d₁ φ) i))) = 0 := by simp [d₁, d₂, hzero]
  rw [hself, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1, hT j (Finset.mem_erase.mp hj).2]

/-- When `(D₁ φ, D₂ φ)` forms a vanishing pair, every individual summand of
`second_identity_of_maxPower` vanishes. -/
theorem second_identity_summand_eq_zero_of_vanishesPair {D₁ D₂ : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {f : Fin l → A} {T : Finset (Fin l)} {φ : A}
    (hpair : VanishesPair R ((D₁ : Module.End R A) φ) ((D₂ : Module.End R A) φ))
    {i j : Fin l} (hj : j ∈ T.erase i) :
    multiProd R l
      (Function.update (Function.update f i ((D₁ : Module.End R A) φ)) j
        ((D₂ : Module.End R A) φ)) = 0 := by
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  refine hpair.apply l
    (Function.update (Function.update f i ((D₁ : Module.End R A) φ)) j ((D₂ : Module.End R A) φ))
    i j hji.symm ?_ ?_
  · simp [hji.symm]
  · simp

/-- General `n`-fold differential identity for `q` identical copies of `φ` at maximal distributed
power, distributing an arbitrary sequence `dirs` of directional differentials across `T`. -/
theorem iterated_identity_of_maxPower (d : DiffDir → TauCeti.derivationLieAlgebra R A) {l q : ℕ}
    {f : Fin l → A} {T : Finset (Fin l)} {φ : A} (hTcard : T.card = q)
    (hT : ∀ i ∈ T, f i = φ) (hpow : HasDistributedMaxPower R φ q) (dirs : List DiffDir) :
    ∑ π : Fin dirs.length → T,
      multiProd R l (applyWordTuple d (slotWords dirs π) f) = 0 := by
  refine iterated_deriv_sum_eq_zero_of_vanishesOnSlots d ?_ dirs
  intro g hg
  refine hpow.apply l g T hTcard fun i hi ↦ ?_
  rw [hg i hi, hT i hi]

/-- Distinct-slot `n`-fold differential identity for `q` identical copies of `φ` at maximal
distributed power when pairwise ordered compositions `d dirs[r] (d dirs[s] φ)` (`r < s`) vanish:
only injective assignments `emb : Fin dirs.length ↪ T` survive. -/
theorem iterated_identity_of_maxPower_of_zero_comp (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    {l q : ℕ} {f : Fin l → A} {T : Finset (Fin l)} {φ : A} (hTcard : T.card = q)
    (hT : ∀ i ∈ T, f i = φ) (hpow : HasDistributedMaxPower R φ q) (dirs : List DiffDir)
    (hzero : ∀ r s : Fin dirs.length, r < s →
      (d dirs[r] : Module.End R A) ((d dirs[s] : Module.End R A) φ) = 0) :
    ∑ emb : Fin dirs.length ↪ T,
      multiProd R l (applyWordTuple d (slotWords dirs emb) f) = 0 := by
  have hall := iterated_identity_of_maxPower d hTcard hT hpow dirs
  have hfilt :
      ∑ π ∈ Finset.univ.filter (fun π : Fin dirs.length → T ↦ Function.Injective π),
        multiProd R l (applyWordTuple d (slotWords dirs π) f) = 0 := by
    rw [← hall]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun π _ hπ ↦
      multiProd_applyWordTuple_slotWords_eq_zero_of_not_injective d hT dirs hzero
        (by simpa using hπ)
  rw [← hfilt, ← Finset.sum_coe_sort
    (Finset.univ.filter fun π : Fin dirs.length → T ↦ Function.Injective π)]
  refine Fintype.sum_equiv
    { toFun := fun emb ↦ ⟨emb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb.injective⟩⟩
      invFun := fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

end IdenticalElements

/-! ### Higher-order, multi-element, polynomial, and total-bound identities -/

section PolynomialIdentities

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Derivative expansion for the general polynomial sum of multiple products where the `m`-th term
reaches the distributed maximal power `q m` of `(D ^ (p m)) (φ m)` on `T m`. -/
theorem general_poly_deriv_sum_eq {ι : Type*} {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {I : Finset ι} {φ : ι → A} {p q : ι → ℕ} {f : ι → Fin l → A} {T : ι → Finset (Fin l)}
    (hcard : ∀ m ∈ I, (T m).card = q m)
    (hval : ∀ m ∈ I, ∀ s ∈ T m, f m s = ((D : Module.End R A) ^ (p m)) (φ m))
    (hpow : ∀ m ∈ I, HasDistributedMaxPower R (((D : Module.End R A) ^ (p m)) (φ m)) (q m)) :
    (D : Module.End R A) (∑ m ∈ I, multiProd R l (f m)) =
      ∑ m ∈ I, ∑ s ∈ T m,
        multiProd R l (Function.update (f m) s (((D : Module.End R A) ^ (p m + 1)) (φ m))) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [deriv_multiProd_eq_sum_of_maxPower (hcard m hm) (hval m hm) (hpow m hm)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [pow_succ', mul_apply_eq_comp]

/-- Most general single-differential polynomial identity: if each summand `f m` (`m ∈ I`) carries
`q m` distributed copies of `(D ^ (p m)) (φ m)` at maximal distributed power on `T m`, then
stepping any copy in `T m` to order `p m + 1` and summing over `m ∈ I` and `s ∈ T m` yields `0`. -/
theorem general_poly_identity {ι : Type*} {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {I : Finset ι} {φ : ι → A} {p q : ι → ℕ} {f : ι → Fin l → A} {T : ι → Finset (Fin l)}
    (hcard : ∀ m ∈ I, (T m).card = q m)
    (hval : ∀ m ∈ I, ∀ s ∈ T m, f m s = ((D : Module.End R A) ^ (p m)) (φ m))
    (hpow : ∀ m ∈ I, HasDistributedMaxPower R (((D : Module.End R A) ^ (p m)) (φ m)) (q m)) :
    ∑ m ∈ I, ∑ s ∈ T m,
      multiProd R l (Function.update (f m) s (((D : Module.End R A) ^ (p m + 1)) (φ m))) = 0 := by
  rw [← general_poly_deriv_sum_eq hcard hval hpow]
  have hsum : ∑ m ∈ I, multiProd R l (f m) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ (hpow m hm).apply l (f m) (T m) (hcard m hm) (hval m hm)
  rw [hsum, map_zero]

/-- Higher-order single-element identity: specialization of `general_poly_identity` to a single
element `φ` with varying differential orders `p m`. -/
theorem single_element_higher_order_identity {ι : Type*} {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {I : Finset ι} {φ : A} {p q : ι → ℕ} {f : ι → Fin l → A} {T : ι → Finset (Fin l)}
    (hcard : ∀ m ∈ I, (T m).card = q m)
    (hval : ∀ m ∈ I, ∀ s ∈ T m, f m s = ((D : Module.End R A) ^ (p m)) φ)
    (hpow : ∀ m ∈ I, HasDistributedMaxPower R (((D : Module.End R A) ^ (p m)) φ) (q m)) :
    ∑ m ∈ I, ∑ s ∈ T m,
      multiProd R l (Function.update (f m) s (((D : Module.End R A) ^ (p m + 1)) φ)) = 0 :=
  general_poly_identity hcard hval hpow

/-- Multi-element zeroth-order identity: specialization of `general_poly_identity` with `p m = 0`
for distinct elements `φ m`. -/
theorem multi_element_single_deriv_identity {ι : Type*} {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {I : Finset ι} {φ : ι → A} {q : ι → ℕ} {f : ι → Fin l → A} {T : ι → Finset (Fin l)}
    (hcard : ∀ m ∈ I, (T m).card = q m)
    (hval : ∀ m ∈ I, ∀ s ∈ T m, f m s = φ m)
    (hpow : ∀ m ∈ I, HasDistributedMaxPower R (φ m) (q m)) :
    ∑ m ∈ I, ∑ s ∈ T m, multiProd R l (Function.update (f m) s ((D : Module.End R A) (φ m))) =
      0 := by
  simpa using general_poly_identity (p := fun _ ↦ 0) hcard hval hpow

/-- Applying a second derivation `D₂` to the general polynomial identity when
`D₂ ((D₁ ^ (p m + 1)) (φ m)) = 0` for all `m ∈ I` yields the double distinct-slot identity. -/
theorem general_poly_second_deriv_identity {ι : Type*} {D₁ D₂ : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {I : Finset ι} {φ : ι → A} {p q : ι → ℕ} {f : ι → Fin l → A} {T : ι → Finset (Fin l)}
    (hcard : ∀ m ∈ I, (T m).card = q m)
    (hval : ∀ m ∈ I, ∀ s ∈ T m, f m s = ((D₁ : Module.End R A) ^ (p m)) (φ m))
    (hpow : ∀ m ∈ I, HasDistributedMaxPower R (((D₁ : Module.End R A) ^ (p m)) (φ m)) (q m))
    (hzero : ∀ m ∈ I, (D₂ : Module.End R A) (((D₁ : Module.End R A) ^ (p m + 1)) (φ m)) = 0) :
    ∑ m ∈ I, ∑ s ∈ T m, ∑ t ∈ (T m).erase s,
      multiProd R l
        (Function.update
          (Function.update (f m) s (((D₁ : Module.End R A) ^ (p m + 1)) (φ m)))
          t ((D₂ : Module.End R A) (((D₁ : Module.End R A) ^ (p m)) (φ m)))) = 0 := by
  let d₁ : Module.End R A := D₁
  let d₂ : Module.End R A := D₂
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hstep : d₁ ((d₁ ^ (p m)) (φ m)) = (d₁ ^ (p m + 1)) (φ m) := by
    rw [pow_succ', mul_apply_eq_comp]
  have hz : d₂ (d₁ ((d₁ ^ (p m)) (φ m))) = 0 := by rw [hstep]; exact hzero m hm
  have h2 := second_identity_of_maxPower (D₁ := D₁) (D₂ := D₂)
    (hcard m hm) (hval m hm) (hpow m hm) hz
  rw [← h2]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hstep]

/-- Trivialization under maximal differential order: if some slot `j` already contains
`(D ^ r) ψ` with `HasMaxDiffOrder D ψ p` and `p ≤ r`, then every differential-word image of `f`
vanishes. -/
theorem multiProd_applyWordTuple_eq_zero_of_hasMaxDiffOrder
    (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    {D : TauCeti.derivationLieAlgebra R A} {l p r : ℕ} {f : Fin l → A} {j : Fin l} {ψ : A}
    (hfj : f j = ((D : Module.End R A) ^ r) ψ) (hord : HasMaxDiffOrder D ψ p) (hpr : p ≤ r)
    (W : Fin l → DiffWord) :
    multiProd R l (applyWordTuple d W f) = 0 := by
  refine multiProd_eq_zero_of_exists_zero R ⟨j, ?_⟩
  rw [applyWordTuple_apply, hfj,
    Module.End.pow_map_zero_of_le hpr ((hasMaxDiffOrder_iff D ψ p).mp hord), map_zero]

/-- Total maximal power vanishing: if pairwise disjoint slot blocks `T m` (`m ∈ K`) have total
cardinality `q` and every entry in these blocks lies in a distributed ideal `I` of order `q`, then
the multiple product vanishes. -/
theorem multiProd_eq_zero_of_totalMaxPower {ι : Type*} {l q : ℕ}
    {f : Fin l → A} {K : Finset ι} {T : ι → Finset (Fin l)} {I : Set A}
    (hdisj : Set.PairwiseDisjoint (K : Set ι) T)
    (hsum : ∑ m ∈ K, (T m).card = q)
    (hmem : ∀ m ∈ K, ∀ s ∈ T m, f s ∈ I)
    (hideal : IsDistributedIdeal R q I) :
    multiProd R l f = 0 := by
  have hcard : (K.biUnion T).card = q := by rw [Finset.card_biUnion hdisj, hsum]
  refine hideal.apply l f (K.biUnion T) hcard fun s hs ↦ ?_
  obtain ⟨m, hmK, hsm⟩ := Finset.mem_biUnion.mp hs
  exact hmem m hmK s hsm

/-- Single-differential identity arising from total maximal power vanishing across pairwise
disjoint slot blocks `T m` (`m ∈ K`). -/
theorem totalMaxPower_single_deriv_identity {ι : Type*}
    {D : TauCeti.derivationLieAlgebra R A} {l q : ℕ} {f : Fin l → A} {K : Finset ι}
    {T : ι → Finset (Fin l)} {I : Set A} (hdisj : Set.PairwiseDisjoint (K : Set ι) T)
    (hsum : ∑ m ∈ K, (T m).card = q)
    (hmem : ∀ m ∈ K, ∀ s ∈ T m, f s ∈ I)
    (hideal : IsDistributedIdeal R q I) :
    ∑ m ∈ K, ∑ s ∈ T m, multiProd R l (Function.update f s ((D : Module.End R A) (f s))) = 0 := by
  have hcard : (K.biUnion T).card = q := by rw [Finset.card_biUnion hdisj, hsum]
  have h0 : (D : Module.End R A) (multiProd R l f) = 0 := by
    rw [multiProd_eq_zero_of_totalMaxPower hdisj hsum hmem hideal, map_zero]
  rw [deriv_map_multiProd D, ← Finset.sum_add_sum_compl (K.biUnion T)] at h0
  have hcompl : ∑ k ∈ (K.biUnion T)ᶜ,
      multiProd R l (Function.update f k ((D : Module.End R A) (f k))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_not : k ∉ K.biUnion T := Finset.mem_compl.mp hk
    refine hideal.apply l (Function.update f k ((D : Module.End R A) (f k))) (K.biUnion T) hcard
      fun s hs ↦ ?_
    rw [Function.update_of_ne (by rintro rfl; exact hk_not hs)]
    obtain ⟨m, hmK, hsm⟩ := Finset.mem_biUnion.mp hs
    exact hmem m hmK s hsm
  rw [hcompl, add_zero, Finset.sum_biUnion hdisj] at h0
  exact h0

/-- Total maximal order vanishing in a `ℤ`-graded algebra: if `D` is homogeneous of degree `1`,
grades at or above `p` vanish, every base factor has nonnegative degree, and the differential
orders across `S` sum to at least `p`, then `multiProd R l f = 0`. -/
theorem multiProd_eq_zero_of_totalMaxOrder {𝒜 : ℤ → Submodule R A} [SetLike.GradedMonoid 𝒜]
    {D : TauCeti.derivationLieAlgebra R A} {l p : ℕ} {f φ : Fin l → A} {S : Finset (Fin l)}
    {ord : Fin l → ℕ} {baseDeg : Fin l → ℤ}
    (hD : IsHomogeneousDiff 𝒜 (1 : ℤ) D)
    (hcut : ∀ k : ℤ, (p : ℤ) ≤ k → 𝒜 k = ⊥)
    (hnonneg : ∀ i : Fin l, 0 ≤ baseDeg i)
    (hS : ∀ i ∈ S, f i = ((D : Module.End R A) ^ ord i) (φ i) ∧ φ i ∈ 𝒜 (baseDeg i))
    (hSc : ∀ i ∉ S, f i ∈ 𝒜 (baseDeg i))
    (hord : p ≤ ∑ i ∈ S, ord i) :
    multiProd R l f = 0 := by
  let deg : Fin l → ℤ := fun i ↦ if i ∈ S then baseDeg i + (ord i : ℤ) else baseDeg i
  have hmem : ∀ i : Fin l, f i ∈ 𝒜 (deg i) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨hfi, hφi⟩ := hS i hi
      simp only [deg, hi, ↓reduceIte, hfi]
      simpa using hD.iterate_mem (ord i) hφi
    · simp only [deg, hi, ↓reduceIte]
      exact hSc i hi
  have hprod_mem : multiProd R l f ∈ 𝒜 (∑ i : Fin l, deg i) := multiProd_mem_grade R 𝒜 hmem
  have hdeg_ge : (p : ℤ) ≤ ∑ i : Fin l, deg i := by
    have hsplit : ∑ i : Fin l, deg i = (∑ i : Fin l, baseDeg i) + ∑ i ∈ S, (ord i : ℤ) := by
      have hite : ∀ i : Fin l, deg i = baseDeg i + if i ∈ S then (ord i : ℤ) else 0 := fun i ↦ by
        by_cases hi : i ∈ S <;> simp [deg, hi]
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsplit]
    have hbase : (0 : ℤ) ≤ ∑ i : Fin l, baseDeg i := Finset.sum_nonneg fun i _ ↦ hnonneg i
    have hord' : (p : ℤ) ≤ ∑ i ∈ S, (ord i : ℤ) := by exact_mod_cast hord
    omega
  rw [hcut _ hdeg_ge] at hprod_mem
  exact (Submodule.mem_bot R).mp hprod_mem

end PolynomialIdentities

end Papers.arxiv_2405_16271
