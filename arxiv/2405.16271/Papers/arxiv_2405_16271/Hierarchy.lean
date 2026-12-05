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

public import Papers.arxiv_2405_16271.WordActions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Hierarchies of Differential Identities and Closed Products

This module formalizes the general hierarchy of differential identities, iterated `l`-ary Leibniz
expansions, admissibility-filtered hierarchy sums, finite-order termination, and the
closed-product corollary from Levin and Zuevsky, *The hierarchies of identities and closed
products for multiple complexes* (`arXiv:2405.16271`, Section 2).

## Main declarations

* `Papers.arxiv_2405_16271.IsClosedProd`, `Papers.arxiv_2405_16271.isClosedProd_iff`:
  predicate expressing that an element `Γ` is closed under a derivation
  (`(D : Module.End R A) Γ = 0`).
* `Papers.arxiv_2405_16271.evalDiffWord_dirSeqToWord_multiProd`,
  `Papers.arxiv_2405_16271.iterated_deriv_multiProd_eq_sum`:
  iterated `l`-ary Leibniz expansions for directional word sequences and powers of a single
  derivation on an active slot subset `S`.
* `Papers.arxiv_2405_16271.IsSubMaxPower`, `Papers.arxiv_2405_16271.isSubMaxPower_iff`,
  `Papers.arxiv_2405_16271.IsAdmissibleAssignment`,
  `Papers.arxiv_2405_16271.isAdmissibleAssignment_iff`,
  `Papers.arxiv_2405_16271.evalDiffWord_eq_zero_of_not_isAdmissibleWord`,
  `Papers.arxiv_2405_16271.multiProd_eq_zero_of_not_isSubMaxPower`,
  `Papers.arxiv_2405_16271.multiProd_applyWordTuple_eq_zero_of_not_isAdmissibleAssignment`:
  sub-maximal power and admissibility predicates and vanishing of non-admissible summands.
* `Papers.arxiv_2405_16271.evalDiffWord_dirSeqToWord_multiProd_eq_sum_admissible`,
  `Papers.arxiv_2405_16271.hierarchy_identity_of_closedCompletion`,
  `Papers.arxiv_2405_16271.iterated_deriv_sum_eq_zero_of_vanishesOnSlots`,
  `Papers.arxiv_2405_16271.hierarchy_identity_of_vanishesOnSlots`,
  `Papers.arxiv_2405_16271.deriv_multiProd_eq_sum_of_maxPower`,
  `Papers.arxiv_2405_16271.first_hierarchy_identity`,
  `Papers.arxiv_2405_16271.hierarchy_step_of_sum_eq_zero`,
  `Papers.arxiv_2405_16271.iterated_deriv_multiProd_eq_zero_of_sum_maxOrd_lt`:
  the first hierarchy identity, general admissibility-filtered hierarchy identities (with or
  without closed completions), step invariance, and finite-order termination.
* `Papers.arxiv_2405_16271.isClosedProd_of_deriv_eq_hierarchy`,
  `Papers.arxiv_2405_16271.isClosedProd_of_sum_deriv_eq_zero`,
  `Papers.arxiv_2405_16271.isClosedProd_multiProd_of_update_eq_zero`:
  closed-product consequences of the hierarchy.

## Source correspondence

* `identZ.tex` (Section 2, lines 1756–2057):
  - Theorem 1 (`\label{buldo}`, `\eqref{pordo}`, `\eqref{hier}`, lines 1756–2022):
    `first_hierarchy_identity`, `hierarchy_identity_of_closedCompletion`,
    `hierarchy_identity_of_vanishesOnSlots`, `hierarchy_step_of_sum_eq_zero`,
    `iterated_deriv_multiProd_eq_zero_of_sum_maxOrd_lt`.
  - Corollary of Theorem 1 (lines 2028–2057): `IsClosedProd`,
    `isClosedProd_of_deriv_eq_hierarchy`, `isClosedProd_of_sum_deriv_eq_zero`,
    `isClosedProd_multiProd_of_update_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_16271

open scoped BigOperators

/-! ### Closed multiple products -/

section ClosedProd

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- An element `Γ : A` is closed with respect to a derivation
`D : TauCeti.derivationLieAlgebra R A` if `(D : Module.End R A) Γ = 0`. -/
def IsClosedProd (D : TauCeti.derivationLieAlgebra R A) (Γ : A) : Prop :=
  (D : Module.End R A) Γ = 0

@[simp]
theorem isClosedProd_iff (D : TauCeti.derivationLieAlgebra R A) (Γ : A) :
    IsClosedProd D Γ ↔ (D : Module.End R A) Γ = 0 :=
  Iff.rfl

end ClosedProd

/-! ### Iterated Leibniz expansion, general hierarchy, and closed-product corollary -/

section IteratedLeibniz

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private def finSuccPiEquiv {α : Type*} (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun π := (π 0, fun k ↦ π k.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv π := by
    ext k
    refine Fin.cases ?_ ?_ k <;> simp
  right_inv p := by
    rcases p with ⟨a, f⟩
    ext
    · simp
    · simp

/-- Iterated `l`-ary Leibniz formula on an active slot subset `S` whose completions matching `f`
outside `S` are closed under all directional differentials (`\eqref{papa}`). -/
theorem evalDiffWord_dirSeqToWord_multiProd (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    {l : ℕ} {f : Fin l → A} {S : Finset (Fin l)}
    (hcompl : ∀ (a : DiffDir) (g : Fin l → A),
      (∀ j ∈ Sᶜ, g j = f j) → IsClosedCompletion R (d a) g S)
    (dirs : List DiffDir) :
    evalDiffWord d (dirSeqToWord dirs) (multiProd R l f) =
      ∑ π : Fin dirs.length → S,
        multiProd R l (applyWordTuple d (slotWords dirs π) f) := by
  induction dirs with
  | nil =>
    simp [applyWordTuple_nil]
  | cons a dirs' ih =>
    rw [evalDiffWord_dirSeqToWord_cons, ih, map_sum]
    have hstep : ∀ π' : Fin dirs'.length → S,
        (d a : Module.End R A) (multiProd R l (applyWordTuple d (slotWords dirs' π') f)) =
          ∑ s : S,
            multiProd R l (applyWordTuple d (slotWords (a :: dirs') (Fin.cons s π')) f) := by
      intro π'
      have hcl : IsClosedCompletion R (d a) (applyWordTuple d (slotWords dirs' π') f) S := by
        refine hcompl a _ fun j hj ↦ ?_
        rw [applyWordTuple_apply, slotWords_eq_nil_of_notMem dirs' π' (Finset.mem_compl.mp hj)]
        simp
      rw [apply_multiProd_of_isClosedCompletion hcl, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [update_applyWordTuple_eq, slotWords_cons_finCons]
    simp_rw [hstep]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (finSuccPiEquiv dirs'.length).symm _ _ fun _ ↦ rfl

/-- Iterated `n`-fold Leibniz expansion of a single derivation `D` on an active slot subset `S`
whose completions matching `f` outside `S` are `D`-closed (`\eqref{papa}`). -/
theorem iterated_deriv_multiProd_eq_sum (D : TauCeti.derivationLieAlgebra R A) {l : ℕ}
    {f : Fin l → A} {S : Finset (Fin l)}
    (hcompl : ∀ g : Fin l → A, (∀ j ∈ Sᶜ, g j = f j) → IsClosedCompletion R D g S) (n : ℕ) :
    ((D : Module.End R A) ^ n) (multiProd R l f) =
      ∑ π : Fin n → S,
        multiProd R l
          (fun i ↦ ((D : Module.End R A) ^
            (Finset.univ.filter fun k : Fin n ↦ (π k).1 = i).card) (f i)) := by
  let d : DiffDir → TauCeti.derivationLieAlgebra R A := fun _ ↦ D
  have h1 := evalDiffWord_dirSeqToWord_multiProd d (S := S) (fun _ ↦ hcompl)
    (List.replicate n .horiz)
  rw [evalDiffWord_dirSeqToWord_replicate] at h1
  rw [h1]
  have hlen : (List.replicate n DiffDir.horiz).length = n := List.length_replicate
  refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hlen) (Equiv.refl S)) _ _ fun π ↦ ?_
  congr 1
  ext i
  rw [applyWordTuple_apply, evalDiffWord_slotWords_replicate]
  congr 2
  refine Finset.card_bij (fun k _ ↦ finCongr hlen k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa [Equiv.arrowCongr_apply] using hk
  · intro k₁ _ k₂ _ h
    exact (finCongr hlen).injective h
  · intro k hk
    refine ⟨(finCongr hlen).symm k, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa [Equiv.arrowCongr_apply] using hk

/-- A differential word failing the recurrence admissibility condition evaluates to `0` whenever
finite values of `maxOrd : DiffDir → A → WithTop ℕ` bound maximal differential orders. -/
theorem evalDiffWord_eq_zero_of_not_isAdmissibleWord
    {d : DiffDir → TauCeti.derivationLieAlgebra R A} {maxOrd : DiffDir → A → WithTop ℕ}
    (hord : ∀ (a : DiffDir) (y : A) (p : ℕ), maxOrd a y = p → HasMaxDiffOrder (d a) y p)
    {J : DiffWord} {x : A} (hJ : ¬ IsAdmissibleWord d maxOrd J x) :
    evalDiffWord d J x = 0 := by
  induction J with
  | nil => exact absurd (isAdmissibleWord_nil d maxOrd x) hJ
  | cons ar J' ih =>
    rcases ar with ⟨a, r⟩
    rw [isAdmissibleWord_cons, not_and_or] at hJ
    rw [evalDiffWord_cons, LinearMap.comp_apply]
    rcases hJ with hJ' | hr
    · rw [ih hJ', map_zero]
    · cases hp : maxOrd a (evalDiffWord d J' x) with
      | top =>
        rw [hp] at hr
        exact absurd (WithTop.coe_lt_top r) hr
      | coe p =>
        rw [hp] at hr
        have hpr : p ≤ r := by simpa using hr
        exact Module.End.pow_map_zero_of_le hpr
          ((hasMaxDiffOrder_iff (d a) _ _).mp (hord a (evalDiffWord d J' x) p hp))

/-- Every element appearing among the active slots `S` of a tuple `g` occurs strictly fewer times
than its maximal distributed power `maxPow : A → WithTop ℕ` (`⊤` denoting no finite distributed
maximal power, matching `1 ≤ q_i < q(\mathcal{D}_{\bm{J}_i})`). -/
def IsSubMaxPower (maxPow : A → WithTop ℕ) {l : ℕ} (S : Finset (Fin l)) (g : Fin l → A) : Prop :=
  ∀ (y : A) (T : Finset (Fin l)),
    T ⊆ S → T.Nonempty → (∀ i ∈ T, g i = y) → (T.card : WithTop ℕ) < maxPow y

omit [Ring A] in
/-- Characterization of `IsSubMaxPower`. -/
theorem isSubMaxPower_iff {maxPow : A → WithTop ℕ} {l : ℕ} {S : Finset (Fin l)} {g : Fin l → A} :
    IsSubMaxPower maxPow S g ↔
      ∀ (y : A) (T : Finset (Fin l)),
        T ⊆ S → T.Nonempty → (∀ i ∈ T, g i = y) → (T.card : WithTop ℕ) < maxPow y :=
  Iff.rfl

/-- A multiple product vanishes if its active slots `S` fail the sub-maximal distributed power
condition `IsSubMaxPower`, whenever every finite value `maxPow y = q` certifies
`HasDistributedMaxPower R y q`. -/
theorem multiProd_eq_zero_of_not_isSubMaxPower {maxPow : A → WithTop ℕ}
    (hpow : ∀ (y : A) (q : ℕ), maxPow y = q → HasDistributedMaxPower R y q)
    {l : ℕ} {S : Finset (Fin l)} {g : Fin l → A} (hg : ¬ IsSubMaxPower maxPow S g) :
    multiProd R l g = 0 := by
  rw [isSubMaxPower_iff] at hg
  push Not at hg
  obtain ⟨y, T, -, -, hT, hcard⟩ := hg
  cases hq : maxPow y with
  | top =>
    rw [hq] at hcard
    exact absurd (WithTop.coe_lt_top T.card) (not_lt_of_ge hcard)
  | coe q =>
    rw [hq] at hcard
    have hqle : q ≤ T.card := by simpa using hcard
    exact (hpow y q hq).of_ge_card hqle hT

/-- An assignment `π : Fin dirs.length → S` is admissible with respect to maximal differential
orders `maxOrd : DiffDir → A → WithTop ℕ` and maximal distributed powers `maxPow : A → WithTop ℕ`
if every active slot satisfies word admissibility and no element reaches its maximal distributed
power on `S`. -/
def IsAdmissibleAssignment (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    (maxOrd : DiffDir → A → WithTop ℕ) (maxPow : A → WithTop ℕ)
    {l : ℕ} (S : Finset (Fin l)) (f : Fin l → A) (dirs : List DiffDir)
    (π : Fin dirs.length → S) : Prop :=
  (∀ i ∈ S, IsAdmissibleWord d maxOrd (slotWords dirs π i) (f i)) ∧
    IsSubMaxPower maxPow S (applyWordTuple d (slotWords dirs π) f)

/-- Characterization of `IsAdmissibleAssignment`. -/
theorem isAdmissibleAssignment_iff {d : DiffDir → TauCeti.derivationLieAlgebra R A}
    {maxOrd : DiffDir → A → WithTop ℕ} {maxPow : A → WithTop ℕ} {l : ℕ} {S : Finset (Fin l)}
    {f : Fin l → A} {dirs : List DiffDir} {π : Fin dirs.length → S} :
    IsAdmissibleAssignment d maxOrd maxPow S f dirs π ↔
      (∀ i ∈ S, IsAdmissibleWord d maxOrd (slotWords dirs π i) (f i)) ∧
        IsSubMaxPower maxPow S (applyWordTuple d (slotWords dirs π) f) :=
  Iff.rfl

/-- Every non-admissible assignment produces a vanishing summand in the iterated Leibniz sum. -/
theorem multiProd_applyWordTuple_eq_zero_of_not_isAdmissibleAssignment
    (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    {maxOrd : DiffDir → A → WithTop ℕ} {maxPow : A → WithTop ℕ}
    (hord : ∀ (a : DiffDir) (y : A) (p : ℕ), maxOrd a y = p → HasMaxDiffOrder (d a) y p)
    (hpow : ∀ (y : A) (q : ℕ), maxPow y = q → HasDistributedMaxPower R y q)
    {l : ℕ} {S : Finset (Fin l)} {f : Fin l → A} {dirs : List DiffDir}
    {π : Fin dirs.length → S}
    (hnot : ¬ IsAdmissibleAssignment d maxOrd maxPow S f dirs π) :
    multiProd R l (applyWordTuple d (slotWords dirs π) f) = 0 := by
  rw [isAdmissibleAssignment_iff, not_and_or] at hnot
  rcases hnot with hword | hsub
  · push Not at hword
    obtain ⟨i, -, hi⟩ := hword
    refine multiProd_eq_zero_of_exists_zero R ⟨i, ?_⟩
    rw [applyWordTuple_apply]
    exact evalDiffWord_eq_zero_of_not_isAdmissibleWord hord hi
  · exact multiProd_eq_zero_of_not_isSubMaxPower hpow hsub

/-- On a closed completion for `S` (`\eqref{papa}`), evaluating `evalDiffWord d (dirSeqToWord dirs)`
on `multiProd R l f` restricts to any finset `F` containing all admissible assignments. -/
theorem evalDiffWord_dirSeqToWord_multiProd_eq_sum_admissible
    (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    {maxOrd : DiffDir → A → WithTop ℕ} {maxPow : A → WithTop ℕ}
    (hord : ∀ (a : DiffDir) (y : A) (p : ℕ), maxOrd a y = p → HasMaxDiffOrder (d a) y p)
    (hpow : ∀ (y : A) (q : ℕ), maxPow y = q → HasDistributedMaxPower R y q)
    {l : ℕ} {f : Fin l → A} {S : Finset (Fin l)}
    (hcompl : ∀ (a : DiffDir) (g : Fin l → A),
      (∀ j ∈ Sᶜ, g j = f j) → IsClosedCompletion R (d a) g S)
    (dirs : List DiffDir) {F : Finset (Fin dirs.length → S)}
    (hF : ∀ π, IsAdmissibleAssignment d maxOrd maxPow S f dirs π → π ∈ F) :
    evalDiffWord d (dirSeqToWord dirs) (multiProd R l f) =
      ∑ π ∈ F, multiProd R l (applyWordTuple d (slotWords dirs π) f) := by
  rw [evalDiffWord_dirSeqToWord_multiProd d hcompl dirs]
  symm
  refine Finset.sum_subset (Finset.subset_univ F) fun π _ hπF ↦ ?_
  exact multiProd_applyWordTuple_eq_zero_of_not_isAdmissibleAssignment d hord hpow
    fun hadm ↦ hπF (hF π hadm)

/-- General hierarchy identity on a closed completion (`\eqref{papa}`, `\eqref{hier}`): applying any
sequence of directional differentials `dirs` to a vanishing multiple product whose completions
matching `f` outside `S` are closed yields a vanishing sum over any finset `F` containing all
admissible assignments. -/
theorem hierarchy_identity_of_closedCompletion
    (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    {maxOrd : DiffDir → A → WithTop ℕ} {maxPow : A → WithTop ℕ}
    (hord : ∀ (a : DiffDir) (y : A) (p : ℕ), maxOrd a y = p → HasMaxDiffOrder (d a) y p)
    (hpow : ∀ (y : A) (q : ℕ), maxPow y = q → HasDistributedMaxPower R y q)
    {l : ℕ} {f : Fin l → A} {S : Finset (Fin l)}
    (hcompl : ∀ (a : DiffDir) (g : Fin l → A),
      (∀ j ∈ Sᶜ, g j = f j) → IsClosedCompletion R (d a) g S)
    (hf0 : multiProd R l f = 0)
    (dirs : List DiffDir) {F : Finset (Fin dirs.length → S)}
    (hF : ∀ π, IsAdmissibleAssignment d maxOrd maxPow S f dirs π → π ∈ F) :
    ∑ π ∈ F, multiProd R l (applyWordTuple d (slotWords dirs π) f) = 0 := by
  rw [← evalDiffWord_dirSeqToWord_multiProd_eq_sum_admissible d hord hpow hcompl dirs hF,
    hf0, map_zero]

/-- Iterated differential identity from distributed vanishing on `T`, requiring no closedness
hypothesis on the completion `Tᶜ`: if every tuple agreeing with `f` on `T` has vanishing product,
then distributing any sequence `dirs` of directional differentials across `T` sums to `0`. -/
theorem iterated_deriv_sum_eq_zero_of_vanishesOnSlots
    (d : DiffDir → TauCeti.derivationLieAlgebra R A) {l : ℕ} {T : Finset (Fin l)} {f : Fin l → A}
    (hvan : ∀ g : Fin l → A, (∀ i ∈ T, g i = f i) → multiProd R l g = 0)
    (dirs : List DiffDir) :
    ∑ π : Fin dirs.length → T,
      multiProd R l (applyWordTuple d (slotWords dirs π) f) = 0 := by
  have hgen : ∀ (ds : List DiffDir) (g : Fin l → A),
      (∀ i ∈ T, g i = f i) →
      ∑ π : Fin ds.length → T,
        multiProd R l (applyWordTuple d (slotWords ds π) g) = 0 := by
    intro ds
    induction ds with
    | nil =>
      intro g hg
      simpa [applyWordTuple_nil] using hvan g hg
    | cons a dirs' ih =>
      intro g hg
      have h0 : (d a : Module.End R A) (∑ π' : Fin dirs'.length → T,
          multiProd R l (applyWordTuple d (slotWords dirs' π') g)) = 0 := by
        rw [ih g hg, map_zero]
      rw [map_sum] at h0
      simp_rw [deriv_map_multiProd (d a), ← Finset.sum_add_sum_compl T] at h0
      rw [Finset.sum_add_distrib] at h0
      have hcompl_zero :
          ∑ π' : Fin dirs'.length → T, ∑ k ∈ Tᶜ,
            multiProd R l
              (Function.update (applyWordTuple d (slotWords dirs' π') g) k
                ((d a : Module.End R A) (applyWordTuple d (slotWords dirs' π') g k))) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_not : k ∉ T := Finset.mem_compl.mp hk
        let gk : Fin l → A := Function.update g k ((d a : Module.End R A) (g k))
        have hgk : ∀ i ∈ T, gk i = f i := by
          intro i hi
          have hik : i ≠ k := fun hEq ↦ hk_not (hEq ▸ hi)
          dsimp only [gk]
          rw [Function.update_of_ne hik, hg i hi]
        have hrewrite : ∀ π' : Fin dirs'.length → T,
            Function.update (applyWordTuple d (slotWords dirs' π') g) k
              ((d a : Module.End R A) (applyWordTuple d (slotWords dirs' π') g k)) =
              applyWordTuple d (slotWords dirs' π') gk := by
          intro π'
          ext j
          by_cases hjk : j = k
          · subst hjk
            simp only [Function.update_self, applyWordTuple_apply,
              slotWords_eq_nil_of_notMem dirs' π' hk_not, evalDiffWord_nil, LinearMap.id_apply,
              gk]
          · simp [hjk, gk]
        simp_rw [hrewrite]
        exact ih gk hgk
      rw [hcompl_zero, add_zero] at h0
      rw [← h0]
      symm
      have hstep : ∀ π' : Fin dirs'.length → T,
          ∑ k ∈ T,
            multiProd R l
              (Function.update (applyWordTuple d (slotWords dirs' π') g) k
                ((d a : Module.End R A) (applyWordTuple d (slotWords dirs' π') g k))) =
            ∑ s : T,
              multiProd R l (applyWordTuple d (slotWords (a :: dirs') (Fin.cons s π')) g) := by
        intro π'
        rw [← Finset.sum_coe_sort T]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [update_applyWordTuple_eq, slotWords_cons_finCons]
      simp_rw [hstep]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (finSuccPiEquiv dirs'.length).symm _ _ fun _ ↦ rfl
  exact hgen dirs f fun _ _ ↦ rfl

/-- Admissibility-filtered hierarchy identity from distributed vanishing on `T`, requiring no
closedness hypothesis on the completion `Tᶜ`. -/
theorem hierarchy_identity_of_vanishesOnSlots
    (d : DiffDir → TauCeti.derivationLieAlgebra R A)
    {maxOrd : DiffDir → A → WithTop ℕ} {maxPow : A → WithTop ℕ}
    (hord : ∀ (a : DiffDir) (y : A) (p : ℕ), maxOrd a y = p → HasMaxDiffOrder (d a) y p)
    (hpow : ∀ (y : A) (q : ℕ), maxPow y = q → HasDistributedMaxPower R y q)
    {l : ℕ} {T : Finset (Fin l)} {f : Fin l → A}
    (hvan : ∀ g : Fin l → A, (∀ i ∈ T, g i = f i) → multiProd R l g = 0)
    (dirs : List DiffDir) {F : Finset (Fin dirs.length → T)}
    (hF : ∀ π, IsAdmissibleAssignment d maxOrd maxPow T f dirs π → π ∈ F) :
    ∑ π ∈ F, multiProd R l (applyWordTuple d (slotWords dirs π) f) = 0 := by
  rw [← iterated_deriv_sum_eq_zero_of_vanishesOnSlots d hvan dirs]
  refine Finset.sum_subset (Finset.subset_univ F) fun π _ hπF ↦ ?_
  exact multiProd_applyWordTuple_eq_zero_of_not_isAdmissibleAssignment d hord hpow
    fun hadm ↦ hπF (hF π hadm)

/-- Applying a derivation `D` to a multiple product containing `q` copies of an element `φ` of
distributed maximal power `q` on `T` automatically annihilates all slots outside `T`. -/
theorem deriv_multiProd_eq_sum_of_maxPower {D : TauCeti.derivationLieAlgebra R A} {l q : ℕ}
    {f : Fin l → A} {T : Finset (Fin l)} {φ : A} (hTcard : T.card = q)
    (hT : ∀ s ∈ T, f s = φ) (hpow : HasDistributedMaxPower R φ q) :
    (D : Module.End R A) (multiProd R l f) =
      ∑ s ∈ T, multiProd R l (Function.update f s ((D : Module.End R A) φ)) := by
  rw [deriv_map_multiProd D, ← Finset.sum_add_sum_compl T]
  have hcompl :
      ∑ k ∈ Tᶜ, multiProd R l (Function.update f k ((D : Module.End R A) (f k))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_not : k ∉ T := Finset.mem_compl.mp hk
    refine hpow.apply l (Function.update f k ((D : Module.End R A) (f k))) T hTcard fun s hs ↦ ?_
    have hsk : s ≠ k := fun hEq ↦ hk_not (hEq ▸ hs)
    rw [Function.update_of_ne hsk, hT s hs]
  rw [hcompl, add_zero]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hT s hs]

/-- First identity of the hierarchy: if `f` has `q` copies of `φ` on `T` and
`HasDistributedMaxPower R φ q`, then summing the replacement of each copy by
`(D : Module.End R A) φ` vanishes. -/
theorem first_hierarchy_identity {D : TauCeti.derivationLieAlgebra R A} {l q : ℕ} {f : Fin l → A}
    {T : Finset (Fin l)} {φ : A} (hTcard : T.card = q) (hT : ∀ s ∈ T, f s = φ)
    (hpow : HasDistributedMaxPower R φ q) :
    ∑ s ∈ T, multiProd R l (Function.update f s ((D : Module.End R A) φ)) = 0 := by
  rw [← deriv_multiProd_eq_sum_of_maxPower hTcard hT hpow, hpow.apply l f T hTcard hT, map_zero]

/-- Step invariance of the hierarchy: applying a derivation `D` to a vanishing finite sum of
multiple products with closed completions produces the next vanishing identity. -/
theorem hierarchy_step_of_sum_eq_zero {ι : Type*} {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {I : Finset ι} {g : ι → Fin l → A} {S : ι → Finset (Fin l)}
    (hsum : ∑ m ∈ I, multiProd R l (g m) = 0)
    (hclosed : ∀ m ∈ I, IsClosedCompletion R D (g m) (S m)) :
    ∑ m ∈ I, ∑ i ∈ S m,
      multiProd R l (Function.update (g m) i ((D : Module.End R A) (g m i))) = 0 := by
  have h0 : (D : Module.End R A) (∑ m ∈ I, multiProd R l (g m)) = 0 := by
    rw [hsum, map_zero]
  rw [map_sum] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  exact (apply_multiProd_of_isClosedCompletion (hclosed m hm)).symm

/-- Termination of a single-differential hierarchy branch: if every active slot `i ∈ S` has
maximal differential order `p i` under `D`, completions matching `f` outside `S` are `D`-closed,
and `∑ i ∈ S, (p i - 1) < n`, then every summand in the `n`-fold Leibniz expansion vanishes and
`((D : Module.End R A) ^ n) (multiProd R l f) = 0`. -/
theorem iterated_deriv_multiProd_eq_zero_of_sum_maxOrd_lt {D : TauCeti.derivationLieAlgebra R A}
    {l n : ℕ} {f : Fin l → A} {S : Finset (Fin l)} {p : Fin l → ℕ}
    (hp : ∀ i ∈ S, HasMaxDiffOrder D (f i) (p i))
    (hcompl : ∀ g : Fin l → A, (∀ j ∈ Sᶜ, g j = f j) → IsClosedCompletion R D g S)
    (hn : ∑ i ∈ S, (p i - 1) < n) :
    ((D : Module.End R A) ^ n) (multiProd R l f) = 0 := by
  rw [iterated_deriv_multiProd_eq_sum D hcompl n]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  have hfiber :
      ∑ i ∈ S, (Finset.univ.filter fun k : Fin n ↦ (π k).1 = i).card = n := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ (π k).1 ∈ S) = Finset.univ := by
      ext k
      simp
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  rw [← hfiber] at hn
  obtain ⟨i, hiS, hilt⟩ := Finset.exists_lt_of_sum_lt hn
  refine multiProd_eq_zero_of_exists_zero R ⟨i, ?_⟩
  exact Module.End.pow_map_zero_of_le (by omega) ((hasMaxDiffOrder_iff D _ _).mp (hp i hiS))

/-- Closed-product corollary: any element `Γ` whose derivative `(d a : Module.End R A) Γ` equals
an admissible hierarchy sum from a vanishing product with closed completions (`\eqref{papa}`) is
closed under `d a`. -/
theorem isClosedProd_of_deriv_eq_hierarchy
    {d : DiffDir → TauCeti.derivationLieAlgebra R A} {a : DiffDir}
    {maxOrd : DiffDir → A → WithTop ℕ} {maxPow : A → WithTop ℕ}
    (hord : ∀ (b : DiffDir) (y : A) (p : ℕ), maxOrd b y = p → HasMaxDiffOrder (d b) y p)
    (hpow : ∀ (y : A) (q : ℕ), maxPow y = q → HasDistributedMaxPower R y q)
    {l : ℕ} {f : Fin l → A} {S : Finset (Fin l)}
    (hcompl : ∀ (b : DiffDir) (g : Fin l → A),
      (∀ j ∈ Sᶜ, g j = f j) → IsClosedCompletion R (d b) g S)
    (hf0 : multiProd R l f = 0)
    (dirs : List DiffDir) {F : Finset (Fin dirs.length → S)}
    (hF : ∀ π, IsAdmissibleAssignment d maxOrd maxPow S f dirs π → π ∈ F)
    {Γ : A}
    (hΓ : (d a : Module.End R A) Γ =
      ∑ π ∈ F, multiProd R l (applyWordTuple d (slotWords dirs π) f)) :
    IsClosedProd (d a) Γ := by
  rw [isClosedProd_iff, hΓ]
  exact hierarchy_identity_of_closedCompletion d hord hpow hcompl hf0 dirs hF

/-- A finite sum of multiple products with closed completions is closed under `D` whenever its
active-slot Leibniz sum vanishes. -/
theorem isClosedProd_of_sum_deriv_eq_zero {ι : Type*} {D : TauCeti.derivationLieAlgebra R A}
    {l : ℕ} {I : Finset ι} {g : ι → Fin l → A} {S : ι → Finset (Fin l)}
    (hclosed : ∀ m ∈ I, IsClosedCompletion R D (g m) (S m))
    (hsum : ∑ m ∈ I, ∑ i ∈ S m,
      multiProd R l (Function.update (g m) i ((D : Module.End R A) (g m i))) = 0) :
    IsClosedProd D (∑ m ∈ I, multiProd R l (g m)) := by
  rw [isClosedProd_iff, map_sum, ← hsum]
  exact Finset.sum_congr rfl fun m hm ↦ apply_multiProd_of_isClosedCompletion (hclosed m hm)

/-- A single multiple product with closed completion on `S` is closed under `D` if replacing any
active slot `i ∈ S` by `(D : Module.End R A) (g i)` yields `0`. -/
theorem isClosedProd_multiProd_of_update_eq_zero {D : TauCeti.derivationLieAlgebra R A} {l : ℕ}
    {g : Fin l → A} {S : Finset (Fin l)}
    (hclosed : IsClosedCompletion R D g S)
    (hvan : ∀ i ∈ S, multiProd R l (Function.update g i ((D : Module.End R A) (g i))) = 0) :
    IsClosedProd D (multiProd R l g) := by
  rw [isClosedProd_iff, apply_multiProd_of_isClosedCompletion hclosed]
  exact Finset.sum_eq_zero hvan

end IteratedLeibniz

end Papers.arxiv_2405_16271
