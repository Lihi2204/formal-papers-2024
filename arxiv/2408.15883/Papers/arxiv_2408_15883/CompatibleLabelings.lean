module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.Grafting
public import PaperLib.Combinatorics.RecursiveTree.RootFiber
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Init
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2408_15883.MellinWeights

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compatible Labelings (Def. 3.2), Proposition 3.3, Signed Labelings, and $\phi^3$ Counts

Formalizes Definition 3.2, Proposition 3.3, Example 3.4 / Figure 1, and the Section 3.2
negative-root signed compatible labelings of `arXiv:2408.15883v3` (`resurgent_tubings.tex`)
under standard Lean axioms:

1. **Compatible labelings & Proposition 3.3**: `IsCompatibleLabeling`, `CompatibleLabeling`,
   `compatibleLabelingCount`, `compatibleLabelingCount_eq_prod` ($L(\tau) = \prod_v
   w_{b(v,\tau)-1}$), `sum_compatibleLabelingCount_eq_anomalousDimMellinWeight`, and
   `compatibleLabelingEquivTubingVertexStructure`.
2. **Section 3.2 signed-root compatible labelings**: `IsSignedCompatibleLabeling`,
   `SignedCompatibleLabeling`, `signedCompatibleLabelingCount`,
   `signedCompatibleLabelingCount_eq_prod`, and
   `sum_signedCompatibleLabelingCount_eq_anomalousDimMellinWeight`.
3. **Example 3.4 & Figure 1 ($\phi^3$ model)**: `phi3_mellin_rescaling`,
   `phi3_mellin_rescaling_ratFunc`, `phi3Alphabet`, `admissibleWordCount_phi3_eval`, and exact
   tree/tubing/labeling counts `phi3_order1_count` (`1`), `phi3_order2_count` (`11`), and
   `phi3_order3_count` (`121 + 3 * 85 = 376`).

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`):
  - Definition 3.2 & Proposition 3.3 `\label{prop nice mellin result}`: `IsCompatibleLabeling`,
    `CompatibleLabeling`, `compatibleLabelingCount_eq_prod`.
  - Section 3.2 (negative rational roots): `IsSignedCompatibleLabeling`,
    `SignedCompatibleLabeling`, `signedCompatibleLabelingCount_eq_prod`.
  - Example 3.4 `\label{eg phi3}` & Figure 1 `\label{fig example worked out}`:
    `phi3_mellin_rescaling`, `phi3_mellin_rescaling_ratFunc`, `phi3_order1_count`,
    `phi3_order2_count`, `phi3_order3_count`.
-/

public section

namespace Papers.arxiv_2408_15883

open Finset PowerSeries
open scoped BigOperators

section RootFiberPartition

private structure UpperTubePartition (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) where
  equiv : {U // U ∈ t.upperTubes τ} ≃
    Σ v : {v // v ∈ t.vertexFinset}, Fin (t.rootMultiplicity τ v.1 - 1)
  tubeRoot_symm : ∀ v i, t.tubeRoot (equiv.symm ⟨v, i⟩).1 = v.1
  ssubset_iff : ∀ v i₁ i₂, (equiv.symm ⟨v, i₁⟩).1 ⊂ (equiv.symm ⟨v, i₂⟩).1 ↔ i₁ < i₂

private noncomputable def mkUpperTubePartition {t : OrderedTree ℕ} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset ℕ)} (hτ : t.IsBinaryTubing τ) : UpperTubePartition t τ := by
  classical
  have hup := (OrderedTree.upperTubes_and_lowerTubes_partition ht hτ).1
  let S (v : ℕ) : Finset (Finset ℕ) := t.rootFiber τ v ∩ t.upperTubes τ
  have hinj : ∀ v : {v // v ∈ t.vertexFinset},
      Set.InjOn Finset.card (S v.1 : Set (Finset ℕ)) := fun v U₁ h₁ U₂ h₂ heq ↦ by
    by_contra hne
    rcases OrderedTree.rootFiber_pairwise_ssubset_or ht hτ
        (mem_inter.mp h₁).1 (mem_inter.mp h₂).1 hne with h12 | h21
    · exact absurd heq (ne_of_lt (card_lt_card h12))
    · exact absurd heq.symm (ne_of_lt (card_lt_card h21))
  let C (v : ℕ) : Finset ℕ := (S v).image Finset.card
  let cardEquiv (v : {v // v ∈ t.vertexFinset}) : {U // U ∈ S v.1} ≃ {c // c ∈ C v.1} :=
    Equiv.ofBijective (fun U ↦ ⟨U.1.card, mem_image_of_mem _ U.2⟩)
      ⟨fun U₁ U₂ h ↦ Subtype.ext (hinj v U₁.2 U₂.2 (congrArg Subtype.val h)),
       fun ⟨c, hc⟩ ↦ by obtain ⟨U, hU, rfl⟩ := mem_image.mp hc; exact ⟨⟨U, hU⟩, rfl⟩⟩
  let finIso (v : {v // v ∈ t.vertexFinset}) :
      Fin (t.rootMultiplicity τ v.1 - 1) ≃o {c // c ∈ C v.1} :=
    (C v.1).orderIsoOfFin (by
      rw [card_image_of_injOn (hinj v)]; exact (OrderedTree.card_upperTubes_rootFiber ht hτ v.2).2)
  let iso (v : {v // v ∈ t.vertexFinset}) :
      Fin (t.rootMultiplicity τ v.1 - 1) ≃ {U // U ∈ S v.1} :=
    (finIso v).toEquiv.trans (cardEquiv v).symm
  have hiso_card : ∀ (v : {v // v ∈ t.vertexFinset}) (i : Fin (t.rootMultiplicity τ v.1 - 1)),
      (iso v i).1.card = (finIso v i).1 := fun v i ↦
    congrArg Subtype.val ((cardEquiv v).apply_symm_apply (finIso v i))
  have hiso_ss : ∀ (v : {v // v ∈ t.vertexFinset}) (i₁ i₂ : Fin (t.rootMultiplicity τ v.1 - 1)),
      (iso v i₁).1 ⊂ (iso v i₂).1 ↔ i₁ < i₂ := fun v i₁ i₂ ↦ by
    rw [show (i₁ < i₂ ↔ (iso v i₁).1.card < (iso v i₂).1.card) from by
      rw [hiso_card, hiso_card]; exact (finIso v).lt_iff_lt.symm]
    refine ⟨card_lt_card, fun hc ↦ ?_⟩
    have hne : (iso v i₁).1 ≠ (iso v i₂).1 := fun h ↦ by rw [h] at hc; exact lt_irrefl _ hc
    rcases OrderedTree.rootFiber_pairwise_ssubset_or ht hτ
        (mem_inter.mp (iso v i₁).2).1 (mem_inter.mp (iso v i₂).2).1 hne with h12 | h21
    · exact h12
    · exact absurd (card_lt_card h21) (not_lt.mpr (le_of_lt hc))
  let part : {U // U ∈ t.upperTubes τ} ≃
      Σ v : {v // v ∈ t.vertexFinset}, Fin (t.rootMultiplicity τ v.1 - 1) :=
    { toFun := fun U ↦
        have hUτ : U.1 ∈ τ := (Finset.ext_iff.mp hup U.1).mp (mem_union_left _ U.2)
        let v : {v // v ∈ t.vertexFinset} := ⟨t.tubeRoot U.1,
          (hτ.isTube hUτ).subset_vertexFinset (OrderedTree.tubeRoot_mem ht (hτ.isTube hUτ))⟩
        ⟨v, (iso v).symm ⟨U.1, mem_inter.mpr ⟨OrderedTree.mem_rootFiber_iff.mpr ⟨hUτ, rfl⟩, U.2⟩⟩⟩
      invFun := fun ⟨v, i⟩ ↦ ⟨(iso v i).1, (mem_inter.mp (iso v i).2).2⟩
      left_inv := fun U ↦ Subtype.ext (by
        dsimp only; exact congrArg Subtype.val ((iso _).apply_symm_apply _))
      right_inv := fun ⟨v, i⟩ ↦ by
        have hrt : t.tubeRoot (iso v i).1 = v.1 :=
          (OrderedTree.mem_rootFiber_iff.mp (mem_inter.mp (iso v i).2).1).2
        refine Sigma.ext (Subtype.ext hrt) ?_
        have hsub : ∀ (w : {v // v ∈ t.vertexFinset}), w = v → ∀ hmem,
            HEq ((iso w).symm ⟨(iso v i).1, hmem⟩) i := by
          rintro w rfl hmem; exact heq_of_eq ((iso w).symm_apply_apply i)
        exact hsub _ (Subtype.ext hrt) _ }
  exact ⟨part, fun v i ↦ (OrderedTree.mem_rootFiber_iff.mp (mem_inter.mp (iso v i).2).1).2, hiso_ss⟩

private noncomputable def upperTubeLabelingEquiv {K : ℕ} {Letter : Type*}
    (key : Letter → Fin K) {t : OrderedTree ℕ} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset ℕ)} (hτ : t.IsBinaryTubing τ) :
    {ℓ : {U // U ∈ t.upperTubes τ} → Letter //
      ∀ U₁ U₂ : {U // U ∈ t.upperTubes τ},
        t.tubeRoot U₁.1 = t.tubeRoot U₂.1 → U₁.1 ⊂ U₂.1 → key (ℓ U₁) ≤ key (ℓ U₂)} ≃
    ∀ v : {v // v ∈ t.vertexFinset},
      {f : Fin (t.rootMultiplicity τ v.1 - 1) → Letter // Monotone (fun i ↦ key (f i))} :=
  let up := mkUpperTubePartition ht hτ; let part := up.equiv
  { toFun := fun ℓ v ↦ ⟨fun i ↦ ℓ.1 (part.symm ⟨v, i⟩), fun i₁ i₂ hle ↦ by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact ℓ.2 _ _ ((up.tubeRoot_symm v i₁).trans (up.tubeRoot_symm v i₂).symm)
          ((up.ssubset_iff v i₁ i₂).mpr hlt)⟩
    invFun := fun g ↦ ⟨fun U ↦ (g (part U).1).1 (part U).2, fun U₁ U₂ hrt hss ↦ by
      obtain ⟨⟨v₁, i₁⟩, rfl⟩ := part.symm.surjective U₁
      obtain ⟨⟨v₂, i₂⟩, rfl⟩ := part.symm.surjective U₂
      obtain rfl : v₁ = v₂ :=
        Subtype.ext ((up.tubeRoot_symm v₁ i₁).symm.trans (hrt.trans (up.tubeRoot_symm v₂ i₂)))
      let φ : (Σ v : {v // v ∈ t.vertexFinset}, Fin (t.rootMultiplicity τ v.1 - 1)) →
          Fin K := fun q ↦ key ((g q.1).1 q.2)
      change φ (part (part.symm ⟨v₁, i₁⟩)) ≤ φ (part (part.symm ⟨v₁, i₂⟩))
      rw [part.apply_symm_apply, part.apply_symm_apply]
      exact (g v₁).2 (Fin.le_of_lt ((up.ssubset_iff v₁ i₁ i₂).mp hss))⟩
    left_inv := fun ℓ ↦ Subtype.ext (funext fun U ↦ congrArg ℓ.1 (part.left_inv U))
    right_inv := fun g ↦ funext fun v ↦ Subtype.ext (funext fun i ↦ by
      have hcast : ∀ p q : (Σ w : {v // v ∈ t.vertexFinset}, Fin (t.rootMultiplicity τ w.1 - 1)),
          p = q → (g p.1).1 p.2 = (g q.1).1 q.2 := by rintro p _ rfl; rfl
      exact hcast _ _ (part.apply_symm_apply ⟨v, i⟩)) }

end RootFiberPartition

section CompatibleLabelings

/-- Definition 3.2: a labeling `ℓ` of the upper tubes `t.upperTubes τ` with letters from
$\Omega_1 \sqcup \dots \sqcup \Omega_m$ (`|Ω_j| = a j`) is **compatible** if for any two upper
tubes `U₁ ⊂ U₂` sharing the same root, `(ℓ U₁).1 ≤ (ℓ U₂).1`. -/
def IsCompatibleLabeling {m : ℕ} (a : Fin m → ℕ) (t : OrderedTree ℕ) (τ : Finset (Finset ℕ))
    (ℓ : {U // U ∈ t.upperTubes τ} → Σ j : Fin m, Fin (a j)) : Prop :=
  ∀ U₁ U₂ : {U // U ∈ t.upperTubes τ},
    t.tubeRoot U₁.1 = t.tubeRoot U₂.1 → U₁.1 ⊂ U₂.1 → (ℓ U₁).1 ≤ (ℓ U₂).1

/-- Definitional characterization of `IsCompatibleLabeling`. -/
theorem isCompatibleLabeling_def {m : ℕ} (a : Fin m → ℕ) (t : OrderedTree ℕ)
    (τ : Finset (Finset ℕ)) (ℓ : {U // U ∈ t.upperTubes τ} → Σ j : Fin m, Fin (a j)) :
    IsCompatibleLabeling a t τ ℓ ↔
      ∀ U₁ U₂ : {U // U ∈ t.upperTubes τ},
        t.tubeRoot U₁.1 = t.tubeRoot U₂.1 → U₁.1 ⊂ U₂.1 → (ℓ U₁).1 ≤ (ℓ U₂).1 := by rfl

/-- Equivalence with the paper's contrapositive phrasing: whenever `i < j` and `ℓ U₁ ∈ Ω_i`,
`ℓ U₂ ∈ Ω_j` share the same root, `U₁ ⊂ U₂`. -/
theorem isCompatibleLabeling_iff_lt_imp_ssubset {m : ℕ} (a : Fin m → ℕ)
    {t : OrderedTree ℕ} (ht : t.IsDistinctLabels) {τ : Finset (Finset ℕ)} (hτ : t.IsBinaryTubing τ)
    (ℓ : {U // U ∈ t.upperTubes τ} → Σ j : Fin m, Fin (a j)) :
    IsCompatibleLabeling a t τ ℓ ↔
      ∀ U₁ U₂ : {U // U ∈ t.upperTubes τ},
        t.tubeRoot U₁.1 = t.tubeRoot U₂.1 → (ℓ U₁).1 < (ℓ U₂).1 → U₁.1 ⊂ U₂.1 := by
  have hup := (OrderedTree.upperTubes_and_lowerTubes_partition ht hτ).1
  constructor
  · intro h U₁ U₂ hrt hlt
    have hne : U₁.1 ≠ U₂.1 := fun heq ↦ by
      have : U₁ = U₂ := Subtype.ext heq; rw [this] at hlt; exact lt_irrefl _ hlt
    rcases OrderedTree.rootFiber_pairwise_ssubset_or ht hτ
        (OrderedTree.mem_rootFiber_iff.mpr
          ⟨(Finset.ext_iff.mp hup U₁.1).mp (mem_union_left _ U₁.2), rfl⟩)
        (OrderedTree.mem_rootFiber_iff.mpr
          ⟨(Finset.ext_iff.mp hup U₂.1).mp (mem_union_left _ U₂.2), hrt.symm⟩) hne with h12 | h21
    · exact h12
    · exact absurd (h U₂ U₁ hrt.symm h21) (not_le.mpr hlt)
  · intro h U₁ U₂ hrt hss
    by_contra hnot; exact ssubset_asymm hss (h U₂ U₁ hrt.symm (lt_of_not_ge hnot))

/-- Bundled compatible labeling of `t.upperTubes τ` with alphabet sizes `a`. -/
@[ext]
structure CompatibleLabeling {m : ℕ} (a : Fin m → ℕ) (t : OrderedTree ℕ)
    (τ : Finset (Finset ℕ)) where
  /-- Assignment of letters from $\Omega_1 \sqcup \dots \sqcup \Omega_m$ to upper tubes. -/
  toFun : {U // U ∈ t.upperTubes τ} → Σ j : Fin m, Fin (a j)
  /-- Compatibility constraint on upper tubes sharing the same root. -/
  compatible : IsCompatibleLabeling a t τ toFun

/-- Finite instance for `CompatibleLabeling a t τ`. -/
noncomputable scoped instance instFintypeCompatibleLabeling {m : ℕ} (a : Fin m → ℕ)
    (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) : Fintype (CompatibleLabeling a t τ) := by
  classical
  exact Fintype.ofEquiv
    {ℓ : {U // U ∈ t.upperTubes τ} → Σ j : Fin m, Fin (a j) // IsCompatibleLabeling a t τ ℓ}
    { toFun := fun ⟨ℓ, h⟩ ↦ ⟨ℓ, h⟩, invFun := fun ⟨ℓ, h⟩ ↦ ⟨ℓ, h⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Number $L(\tau)$ of compatible labelings of a tubing `τ`. -/
noncomputable def compatibleLabelingCount {m : ℕ} (a : Fin m → ℕ) (t : OrderedTree ℕ)
    (τ : Finset (Finset ℕ)) : ℕ :=
  Fintype.card (CompatibleLabeling a t τ)

/-- Definitional characterization of `compatibleLabelingCount`. -/
theorem compatibleLabelingCount_def {m : ℕ} (a : Fin m → ℕ) (t : OrderedTree ℕ)
    (τ : Finset (Finset ℕ)) :
    compatibleLabelingCount a t τ = Fintype.card (CompatibleLabeling a t τ) := by rfl

private noncomputable def compatibleLabelingEquivPiAdmissible {m : ℕ} (a : Fin m → ℕ)
    {t : OrderedTree ℕ} (ht : t.IsDistinctLabels) {τ : Finset (Finset ℕ)}
    (hτ : t.IsBinaryTubing τ) :
    CompatibleLabeling a t τ ≃
      ∀ v : {v // v ∈ t.vertexFinset}, AdmissibleWord a (t.rootMultiplicity τ v.1 - 1) :=
  let e0 : CompatibleLabeling a t τ ≃
      {ℓ : {U // U ∈ t.upperTubes τ} → Σ j : Fin m, Fin (a j) //
        ∀ U₁ U₂ : {U // U ∈ t.upperTubes τ},
          t.tubeRoot U₁.1 = t.tubeRoot U₂.1 → U₁.1 ⊂ U₂.1 → (ℓ U₁).1 ≤ (ℓ U₂).1} :=
    { toFun := fun ℓ ↦ ⟨ℓ.toFun, ℓ.compatible⟩, invFun := fun ℓ ↦ ⟨ℓ.1, ℓ.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  (e0.trans (upperTubeLabelingEquiv (fun x : Σ j : Fin m, Fin (a j) ↦ x.1) ht hτ)).trans
    (Equiv.piCongrRight fun _ ↦ (admissibleWordEquivFun a _).symm)

/-- Proposition 3.3: for any binary tubing `τ` of a
distinct-label plane rooted tree `t`,
$L(\tau) = \prod_{v \in V(t)} w_{b(v, \tau) - 1}$. -/
theorem compatibleLabelingCount_eq_prod {m : ℕ} (a : Fin m → ℕ) {t : OrderedTree ℕ}
    (ht : t.IsDistinctLabels) {τ : Finset (Finset ℕ)} (hτ : t.IsBinaryTubing τ) :
    compatibleLabelingCount a t τ =
      ∏ v ∈ t.vertexFinset, admissibleWordCount a (t.rootMultiplicity τ v - 1) := by
  classical
  rw [compatibleLabelingCount_def, Fintype.card_congr (compatibleLabelingEquivPiAdmissible a ht hτ),
    Fintype.card_pi]
  simp_rw [← admissibleWordCount_def]
  exact prod_coe_sort t.vertexFinset (fun v ↦ admissibleWordCount a (t.rootMultiplicity τ v - 1))

/-- Section 3.2 combinatorial-class equivalence: `CompatibleLabeling a t τ` is equivalent to
`TubingVertexStructure (AdmissibleWord a) t τ` on any binary tubing of a distinct-label tree. -/
noncomputable def compatibleLabelingEquivTubingVertexStructure {m : ℕ} (a : Fin m → ℕ)
    {t : OrderedTree ℕ} (ht : t.IsDistinctLabels) {τ : Finset (Finset ℕ)}
    (hτ : t.IsBinaryTubing τ) :
    CompatibleLabeling a t τ ≃ TubingVertexStructure (AdmissibleWord a) t τ :=
  (compatibleLabelingEquivPiAdmissible a ht hτ).trans
    { toFun := fun f ↦ ⟨f⟩, invFun := TubingVertexStructure.atVertex,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Proposition 3.3 corollary: for every unlabeled plane rooted tree `u`, summing compatible
labelings over binary tubings matches summing `anomalousDimMellinWeight` with `w_i`. -/
theorem sum_compatibleLabelingCount_eq_anomalousDimMellinWeight {m : ℕ} (a : Fin m → ℕ)
    (u : OrderedTree Unit) :
    ∑ τ ∈ u.planeBinaryTubings, compatibleLabelingCount a u.indexPreOrder τ.tubes =
      ∑ τ ∈ u.planeBinaryTubings,
        anomalousDimMellinWeight (fun i ↦ admissibleWordCount a i) u.indexPreOrder τ.tubes := by
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [compatibleLabelingCount_eq_prod a (OrderedTree.isDistinctLabels_indexPreOrder u)
    τ.isBinaryTubing, anomalousDimMellinWeight_def]

end CompatibleLabelings

section SignedCompatibleLabelings

/-- Section 3.2 compatibility predicate for labelings of `t.upperTubes τ` with positive-root
alphabets `a` and negative-root primed alphabets `b`. -/
def IsSignedCompatibleLabeling {mPos mNeg : ℕ} (a : Fin mPos → ℕ) (b : Fin mNeg → ℕ)
    (t : OrderedTree ℕ) (τ : Finset (Finset ℕ))
    (ℓ : {U // U ∈ t.upperTubes τ} →
      (Σ j : Fin mPos, Fin (a j)) ⊕ (Σ i : Fin mNeg, Fin (b i))) : Prop :=
  ∀ U₁ U₂ : {U // U ∈ t.upperTubes τ},
    t.tubeRoot U₁.1 = t.tubeRoot U₂.1 → U₁.1 ⊂ U₂.1 →
      signedLetterIdx (ℓ U₁) ≤ signedLetterIdx (ℓ U₂)

/-- Definitional characterization of `IsSignedCompatibleLabeling`. -/
theorem isSignedCompatibleLabeling_def {mPos mNeg : ℕ} (a : Fin mPos → ℕ) (b : Fin mNeg → ℕ)
    (t : OrderedTree ℕ) (τ : Finset (Finset ℕ))
    (ℓ : {U // U ∈ t.upperTubes τ} →
      (Σ j : Fin mPos, Fin (a j)) ⊕ (Σ i : Fin mNeg, Fin (b i))) :
    IsSignedCompatibleLabeling a b t τ ℓ ↔
      ∀ U₁ U₂ : {U // U ∈ t.upperTubes τ},
        t.tubeRoot U₁.1 = t.tubeRoot U₂.1 → U₁.1 ⊂ U₂.1 →
          signedLetterIdx (ℓ U₁) ≤ signedLetterIdx (ℓ U₂) := by rfl

/-- Section 3.2: compatible labeling of `t.upperTubes τ` using positive alphabets `a` and
negative-root primed alphabets `b`. -/
@[ext]
structure SignedCompatibleLabeling {mPos mNeg : ℕ} (a : Fin mPos → ℕ) (b : Fin mNeg → ℕ)
    (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) where
  /-- Assignment of positive or primed letters to upper tubes. -/
  toFun : {U // U ∈ t.upperTubes τ} →
    (Σ j : Fin mPos, Fin (a j)) ⊕ (Σ i : Fin mNeg, Fin (b i))
  /-- Compatibility constraint on upper tubes sharing the same root. -/
  compatible : IsSignedCompatibleLabeling a b t τ toFun

/-- Finite instance for `SignedCompatibleLabeling a b t τ`. -/
noncomputable scoped instance instFintypeSignedCompatibleLabeling {mPos mNeg : ℕ}
    (a : Fin mPos → ℕ) (b : Fin mNeg → ℕ) (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) :
    Fintype (SignedCompatibleLabeling a b t τ) := by
  classical
  exact Fintype.ofEquiv
    {ℓ : {U // U ∈ t.upperTubes τ} →
        (Σ j : Fin mPos, Fin (a j)) ⊕ (Σ i : Fin mNeg, Fin (b i)) //
      IsSignedCompatibleLabeling a b t τ ℓ}
    { toFun := fun ⟨ℓ, h⟩ ↦ ⟨ℓ, h⟩, invFun := fun ⟨ℓ, h⟩ ↦ ⟨ℓ, h⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Number of upper tubes of `τ` labeled by primed (negative-root) letters in `ℓ`. -/
noncomputable def SignedCompatibleLabeling.numNegLetters {mPos mNeg : ℕ} {a : Fin mPos → ℕ}
    {b : Fin mNeg → ℕ} {t : OrderedTree ℕ} {τ : Finset (Finset ℕ)}
    (ℓ : SignedCompatibleLabeling a b t τ) : ℕ :=
  ((Finset.univ : Finset {U // U ∈ t.upperTubes τ}).filter fun U ↦ (ℓ.toFun U).isRight).card

/-- Definitional characterization of `SignedCompatibleLabeling.numNegLetters`. -/
theorem SignedCompatibleLabeling.numNegLetters_def {mPos mNeg : ℕ} {a : Fin mPos → ℕ}
    {b : Fin mNeg → ℕ} {t : OrderedTree ℕ} {τ : Finset (Finset ℕ)}
    (ℓ : SignedCompatibleLabeling a b t τ) :
    ℓ.numNegLetters =
      ((Finset.univ : Finset {U // U ∈ t.upperTubes τ}).filter
        fun U ↦ (ℓ.toFun U).isRight).card := by rfl

/-- Section 3.2 parity-weighted sum $\sum_{\ell} (-1)^{\mathrm{numNegLetters}(\ell)}$ over
signed compatible labelings of `τ`. -/
noncomputable def signedCompatibleLabelingCount {mPos mNeg : ℕ} (a : Fin mPos → ℕ)
    (b : Fin mNeg → ℕ) (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) : ℤ :=
  ∑ ℓ : SignedCompatibleLabeling a b t τ, (-1 : ℤ) ^ ℓ.numNegLetters

/-- Definitional characterization of `signedCompatibleLabelingCount`. -/
theorem signedCompatibleLabelingCount_def {mPos mNeg : ℕ} (a : Fin mPos → ℕ)
    (b : Fin mNeg → ℕ) (t : OrderedTree ℕ) (τ : Finset (Finset ℕ)) :
    signedCompatibleLabelingCount a b t τ =
      ∑ ℓ : SignedCompatibleLabeling a b t τ, (-1 : ℤ) ^ ℓ.numNegLetters := by rfl

/-- Section 3.2 product formula for signed-root compatible labelings:
$\sum_{\ell} (-1)^{\mathrm{numNegLetters}(\ell)} =
\prod_{v \in V(t)} w_{b(v,\tau)-1}(a; -b)$. -/
theorem signedCompatibleLabelingCount_eq_prod {mPos mNeg : ℕ} (a : Fin mPos → ℕ)
    (b : Fin mNeg → ℕ) {t : OrderedTree ℕ} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset ℕ)} (hτ : t.IsBinaryTubing τ) :
    signedCompatibleLabelingCount a b t τ =
      ∏ v ∈ t.vertexFinset, signedAdmissibleWordCount a b (t.rootMultiplicity τ v - 1) := by
  classical
  let part := (mkUpperTubePartition ht hτ).equiv
  let e0 : SignedCompatibleLabeling a b t τ ≃
      {ℓ : {U // U ∈ t.upperTubes τ} →
          (Σ j : Fin mPos, Fin (a j)) ⊕ (Σ i : Fin mNeg, Fin (b i)) //
        ∀ U₁ U₂ : {U // U ∈ t.upperTubes τ},
          t.tubeRoot U₁.1 = t.tubeRoot U₂.1 → U₁.1 ⊂ U₂.1 →
            signedLetterIdx (ℓ U₁) ≤ signedLetterIdx (ℓ U₂)} :=
    { toFun := fun ℓ ↦ ⟨ℓ.toFun, ℓ.compatible⟩, invFun := fun ℓ ↦ ⟨ℓ.1, ℓ.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e1 := e0.trans (upperTubeLabelingEquiv signedLetterIdx ht hτ)
  let e := e1.trans (Equiv.piCongrRight fun _ ↦ (signedAdmissibleWordEquivFun a b _).symm)
  have hneg_sum : ∀ ℓ : SignedCompatibleLabeling a b t τ,
      ℓ.numNegLetters = ∑ v : {v // v ∈ t.vertexFinset}, (e ℓ v).negLen := fun ℓ ↦ by
    rw [SignedCompatibleLabeling.numNegLetters_def, card_filter]
    have hsum1 : ∑ U : {U // U ∈ t.upperTubes τ}, (if (ℓ.toFun U).isRight then 1 else 0) =
        ∑ p : (Σ v : {v // v ∈ t.vertexFinset}, Fin (t.rootMultiplicity τ v.1 - 1)),
          if (ℓ.toFun (part.symm p)).isRight then 1 else 0 :=
      Fintype.sum_equiv part _ _ fun U ↦ by rw [part.symm_apply_apply]
    rw [hsum1, Fintype.sum_sigma]; refine sum_congr rfl fun v _ ↦ ?_
    have hf : e ℓ v = (signedAdmissibleWordEquivFun a b (t.rootMultiplicity τ v.1 - 1)).symm
        (e1 ℓ v) := rfl
    rw [hf, negLen_signedAdmissibleWordEquivFun_symm]; rfl
  rw [signedCompatibleLabelingCount_def]
  have heq_sum : ∑ ℓ : SignedCompatibleLabeling a b t τ, (-1 : ℤ) ^ ℓ.numNegLetters =
      ∑ g : (∀ v : {v // v ∈ t.vertexFinset},
          SignedAdmissibleWord a b (t.rootMultiplicity τ v.1 - 1)),
        ∏ v : {v // v ∈ t.vertexFinset}, (-1 : ℤ) ^ (g v).negLen :=
    Fintype.sum_equiv e _ _ fun ℓ ↦ by rw [hneg_sum ℓ, ← prod_pow_eq_pow_sum univ]
  rw [heq_sum, ← Fintype.prod_sum
    (fun (v : {v // v ∈ t.vertexFinset})
      (w : SignedAdmissibleWord a b (t.rootMultiplicity τ v.1 - 1)) ↦ (-1 : ℤ) ^ w.negLen)]
  simp_rw [← signedAdmissibleWordCount_def]
  exact prod_coe_sort t.vertexFinset
    (fun v ↦ signedAdmissibleWordCount a b (t.rootMultiplicity τ v - 1))

/-- Section 3.2 corollary: summing signed compatible labelings over binary tubings matches
`anomalousDimMellinWeight` with signed admissible-word counts `w_i(a; -b)`. -/
theorem sum_signedCompatibleLabelingCount_eq_anomalousDimMellinWeight {mPos mNeg : ℕ}
    (a : Fin mPos → ℕ) (b : Fin mNeg → ℕ) (u : OrderedTree Unit) :
    ∑ τ ∈ u.planeBinaryTubings, signedCompatibleLabelingCount a b u.indexPreOrder τ.tubes =
      ∑ τ ∈ u.planeBinaryTubings,
        anomalousDimMellinWeight (fun i ↦ signedAdmissibleWordCount a b i)
          u.indexPreOrder τ.tubes := by
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [signedCompatibleLabelingCount_eq_prod a b (OrderedTree.isDistinctLabels_indexPreOrder u)
    τ.isBinaryTubing, anomalousDimMellinWeight_def]

end SignedCompatibleLabelings

section Phi3ExampleAndFigure1

/-- Example 3.4: $\phi^3$ Mellin transform rescaling $\rho' = \rho / 6$. -/
theorem phi3_mellin_rescaling (ρ : ℚ) (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) (h2 : ρ ≠ 2) (h3 : ρ ≠ 3) :
    ρ * (3 - ρ) * (2 - ρ) * (1 - ρ) =
      36 * ((ρ / 6) * (1 - 2 * (ρ / 6)) * (1 - 3 * (ρ / 6)) * (1 - 6 * (ρ / 6))) ∧
    1 / (ρ * (3 - ρ) * (2 - ρ) * (1 - ρ)) =
      (1 / 36) * (1 / ((ρ / 6) * (1 - 2 * (ρ / 6)) * (1 - 3 * (ρ / 6)) * (1 - 6 * (ρ / 6)))) := by
  refine ⟨by ring, ?_⟩
  have h1' : 1 - ρ ≠ 0 := sub_ne_zero.mpr h1.symm
  have h2' : 2 - ρ ≠ 0 := sub_ne_zero.mpr h2.symm
  have h3' : 3 - ρ ≠ 0 := sub_ne_zero.mpr h3.symm
  have h62 : 6 - ρ * 2 ≠ 0 := fun h ↦
    h3' (by rw [show 3 - ρ = (6 - ρ * 2) / 2 by ring, h, zero_div])
  have h63 : 6 - ρ * 3 ≠ 0 := fun h ↦
    h2' (by rw [show 2 - ρ = (6 - ρ * 3) / 3 by ring, h, zero_div])
  field_simp
  ring

/-- Example 3.4: rational function rescaling in `RatFunc ℚ`. -/
theorem phi3_mellin_rescaling_ratFunc :
    1 / ((RatFunc.X : RatFunc ℚ) * (3 - RatFunc.X) * (2 - RatFunc.X) * (1 - RatFunc.X)) =
      (1 / 36 : RatFunc ℚ) * (1 / ((RatFunc.X / 6) * (1 - 2 * (RatFunc.X / 6)) *
        (1 - 3 * (RatFunc.X / 6)) * (1 - 6 * (RatFunc.X / 6)))) := by
  have hpoly : (RatFunc.X : RatFunc ℚ) * (3 - RatFunc.X) * (2 - RatFunc.X) * (1 - RatFunc.X) =
      36 * ((RatFunc.X / 6) * (1 - 2 * (RatFunc.X / 6)) * (1 - 3 * (RatFunc.X / 6)) *
        (1 - 6 * (RatFunc.X / 6))) := by ring
  rw [hpoly, one_div, mul_inv, one_div]; ring

/-- The $\phi^3$ alphabet sizes `(2, 3, 6)` from Example 3.4. -/
def phi3Alphabet : Fin 3 → ℕ := ![2, 3, 6]

/-- Exact counts $w_0 = 1$, $w_1 = 11$, $w_2 = 6 \cdot 11 + 3 \cdot (2 + 3) + 2 \cdot 2 = 85$
for `phi3Alphabet = ![2, 3, 6]` (Example 3.4). -/
theorem admissibleWordCount_phi3_eval :
    admissibleWordCount phi3Alphabet 0 = 1 ∧
    admissibleWordCount phi3Alphabet 1 = 11 ∧
    admissibleWordCount phi3Alphabet 2 = 85 := by
  have hgen := admissibleWordSeries_mul_prod_eq_one phi3Alphabet
  have hprod : (∏ j : Fin 3, (1 - C (phi3Alphabet j : ℚ) * X)) =
      1 - C 11 * X + C 36 * X ^ 2 - C 36 * X ^ 3 := by
    rw [Fin.prod_univ_three]
    simp only [phi3Alphabet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num [map_ofNat]; ring
  rw [hprod] at hgen
  let W := PowerSeries.mk (fun n ↦ (admissibleWordCount phi3Alphabet n : ℚ))
  have hc0 := congrArg (coeff 0) hgen
  have hc1 := congrArg (coeff 1) hgen; have hc2 := congrArg (coeff 2) hgen
  have hX2_1 : coeff 1 ((X : PowerSeries ℚ) ^ 2 * W) = 0 := by
    rw [pow_two, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul]
  have hX2_2 : coeff 2 ((X : PowerSeries ℚ) ^ 2 * W) = coeff 0 W := by
    rw [pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul]
  have hX3_1 : coeff 1 ((X : PowerSeries ℚ) ^ 3 * W) = 0 := by
    rw [show (X : PowerSeries ℚ) ^ 3 * W = X * (X * (X * W)) from by ring,
      coeff_succ_X_mul, coeff_zero_X_mul]
  have hX3_2 : coeff 2 ((X : PowerSeries ℚ) ^ 3 * W) = 0 := by
    rw [show (X : PowerSeries ℚ) ^ 3 * W = X * (X * (X * W)) from by ring,
      coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul]
  have hw0 : (admissibleWordCount phi3Alphabet 0 : ℚ) = 1 := by
    simpa [W, sub_mul, add_mul, coeff_C_mul] using hc0
  have hw1 : (admissibleWordCount phi3Alphabet 1 : ℚ) = 11 := by
    have h1 : (admissibleWordCount phi3Alphabet 1 : ℚ) -
        11 * (admissibleWordCount phi3Alphabet 0 : ℚ) = 0 := by
      simpa [W, sub_mul, add_mul, mul_assoc, coeff_C_mul, hX2_1, hX3_1] using hc1
    rw [hw0] at h1; exact eq_of_sub_eq_zero (by simpa using h1)
  have hw2 : (admissibleWordCount phi3Alphabet 2 : ℚ) = 85 := by
    have h2 : (admissibleWordCount phi3Alphabet 2 : ℚ) -
        11 * (admissibleWordCount phi3Alphabet 1 : ℚ) +
        36 * (admissibleWordCount phi3Alphabet 0 : ℚ) = 0 := by
      simpa [W, sub_mul, add_mul, mul_assoc, coeff_C_mul, hX2_2, hX3_2] using hc2
    rw [hw0, hw1] at h2
    exact eq_of_sub_eq_zero (by linear_combination h2)
  exact ⟨by exact_mod_cast hw0, by exact_mod_cast hw1, by exact_mod_cast hw2⟩

private theorem card3_phi3_weight {t : OrderedTree ℕ} (ht : t.IsDistinctLabels)
    (hv : t.vertexFinset = {0, 1, 2}) {B : Finset ℕ} (hB : t.IsTube B)
    (hB_case : B = {0, 1} ∨ B = {1, 2} ∨ B = {0, 2}) {r : ℕ} (hrB : t.tubeRoot B = r)
    (hr01 : r = 0 ∨ r = 1) (hr012 : t.tubeRoot {0, 1, 2} = 0) :
    let τ : Finset (Finset ℕ) := {{0, 1, 2}, B, {0}, {1}, {2}}
    t.IsBinaryTubing τ ∧
    compatibleLabelingCount phi3Alphabet t τ = if r = 0 then 85 else 121 := by
  intro τ
  have hbt : t.IsBinaryTubing τ := by
    rw [OrderedTree.isBinaryTubing_def]
    refine ⟨?_, fun U hU ↦ ?_, by rw [hv]; simp [τ], ?_⟩
    · rcases hB_case with rfl | rfl | rfl <;> (rw [OrderedTree.isLaminar_def]; decide)
    · simp only [τ, mem_insert, mem_singleton] at hU
      rcases hU with rfl | rfl | rfl | rfl | rfl
      · exact hv ▸ OrderedTree.isTube_vertexFinset ht
      · exact hB
      · exact OrderedTree.isTube_singleton ht (by rw [hv]; decide)
      · exact OrderedTree.isTube_singleton ht (by rw [hv]; decide)
      · exact OrderedTree.isTube_singleton ht (by rw [hv]; decide)
    · rcases hB_case with rfl | rfl | rfl <;> decide
  refine ⟨hbt, ?_⟩
  have hr0 := OrderedTree.tubeRoot_singleton ht 0
  have hr1 := OrderedTree.tubeRoot_singleton ht 1; have hr2 := OrderedTree.tubeRoot_singleton ht 2
  have hrf2 : t.rootFiber τ 2 = {{2}} := by
    ext U; rw [OrderedTree.mem_rootFiber_iff]; simp only [τ, mem_insert, mem_singleton]
    refine ⟨fun ⟨hU, hrt⟩ ↦ ?_, fun hU ↦ ⟨Or.inr (Or.inr (Or.inr (Or.inr hU))), hU.symm ▸ hr2⟩⟩
    rcases hU with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (rw [hr012] at hrt; omega) | (rw [hrB] at hrt; omega) |
        (rw [hr0] at hrt; omega) | (rw [hr1] at hrt; omega)
  rw [compatibleLabelingCount_eq_prod phi3Alphabet ht hbt, hv, prod_insert (by decide),
    prod_pair (by decide),
    show t.rootMultiplicity τ 2 - 1 = 0 by rw [OrderedTree.rootMultiplicity_def, hrf2]; decide]
  rcases hr01 with rfl | rfl
  · have hrf0 : t.rootFiber τ 0 = {{0, 1, 2}, B, {0}} := by
      ext U; rw [OrderedTree.mem_rootFiber_iff]; simp only [τ, mem_insert, mem_singleton]
      refine ⟨fun ⟨hU, hrt⟩ ↦ ?_, fun hU ↦ ?_⟩
      · rcases hU with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · rw [hr1] at hrt; omega
        · rw [hr2] at hrt; omega
      · rcases hU with rfl | rfl | rfl
        · exact ⟨Or.inl rfl, hr012⟩
        · exact ⟨Or.inr (Or.inl rfl), hrB⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hr0⟩
    have hrf1 : t.rootFiber τ 1 = {{1}} := by
      ext U; rw [OrderedTree.mem_rootFiber_iff]; simp only [τ, mem_insert, mem_singleton]
      refine ⟨fun ⟨hU, hrt⟩ ↦ ?_, fun hU ↦ ⟨Or.inr (Or.inr (Or.inr (Or.inl hU))), hU.symm ▸ hr1⟩⟩
      rcases hU with rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (rw [hr012] at hrt; omega) | (rw [hrB] at hrt; omega) |
          (rw [hr0] at hrt; omega) | (rw [hr2] at hrt; omega)
    have hc3 : ({{0, 1, 2}, B, {0}} : Finset (Finset ℕ)).card = 3 := by
      rcases hB_case with rfl | rfl | rfl <;> decide
    rw [OrderedTree.rootMultiplicity_def, OrderedTree.rootMultiplicity_def, hrf0, hrf1, hc3,
      card_singleton, admissibleWordCount_phi3_eval.2.2, admissibleWordCount_phi3_eval.1]; norm_num
  · have hrf0 : t.rootFiber τ 0 = {{0, 1, 2}, {0}} := by
      ext U; rw [OrderedTree.mem_rootFiber_iff]; simp only [τ, mem_insert, mem_singleton]
      refine ⟨fun ⟨hU, hrt⟩ ↦ ?_, fun hU ↦ ?_⟩
      · rcases hU with rfl | rfl | rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr rfl | (rw [hrB] at hrt; omega) |
            (rw [hr1] at hrt; omega) | (rw [hr2] at hrt; omega)
      · rcases hU with rfl | rfl
        · exact ⟨Or.inl rfl, hr012⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hr0⟩
    have hrf1 : t.rootFiber τ 1 = {B, {1}} := by
      ext U; rw [OrderedTree.mem_rootFiber_iff]; simp only [τ, mem_insert, mem_singleton]
      refine ⟨fun ⟨hU, hrt⟩ ↦ ?_, fun hU ↦ ?_⟩
      · rcases hU with rfl | rfl | rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr rfl | (rw [hr012] at hrt; omega) |
            (rw [hr0] at hrt; omega) | (rw [hr2] at hrt; omega)
      · rcases hU with rfl | rfl
        · exact ⟨Or.inr (Or.inl rfl), hrB⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hr1⟩
    have hc2b : ({B, {1}} : Finset (Finset ℕ)).card = 2 := by
      rcases hB_case with rfl | rfl | rfl <;> decide
    rw [OrderedTree.rootMultiplicity_def, OrderedTree.rootMultiplicity_def, hrf0, hrf1,
      show ({{0, 1, 2}, {0}} : Finset (Finset ℕ)).card = 2 by decide, hc2b,
      admissibleWordCount_phi3_eval.2.1, admissibleWordCount_phi3_eval.1]; norm_num

private theorem isTube_card2_of_edge {t : OrderedTree ℕ}
    (hv : t.vertexFinset = {0, 1, 2}) (a b : ℕ) (hab : a ≠ b)
    (ha : a ∈ ({0, 1, 2} : Finset ℕ)) (hb : b ∈ ({0, 1, 2} : Finset ℕ))
    (hsub_edge : t.inducedEdgeFinset {a, b} = {(b, a)}) : t.IsTube {a, b} :=
  (OrderedTree.isTube_def t {a, b}).mpr ⟨insert_nonempty _ _, fun x hx ↦ hv ▸ (by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption),
    by rw [hsub_edge, card_singleton, card_pair hab]⟩

private theorem card3_two_tubings_sum (u : OrderedTree Unit) (B₁ B₂ B₃ : Finset ℕ)
    (hv : u.indexPreOrder.vertexFinset = {0, 1, 2}) (hnc : u.indexPreOrder.nodeCount = 3)
    (hB₁c : B₁ = {0, 1} ∨ B₁ = {1, 2} ∨ B₁ = {0, 2})
    (hB₂c : B₂ = {0, 1} ∨ B₂ = {1, 2} ∨ B₂ = {0, 2}) (hneB : B₁ ≠ B₂)
    (hB₁ : u.indexPreOrder.IsTube B₁) (hB₂ : u.indexPreOrder.IsTube B₂)
    (hnot : ¬ u.indexPreOrder.IsTube B₃)
    (hcov : ∀ {B : Finset ℕ}, B = {0, 1} ∨ B = {1, 2} ∨ B = {0, 2} → B = B₁ ∨ B = B₂ ∨ B = B₃)
    {r₁ r₂ : ℕ} (hr₁ : u.indexPreOrder.tubeRoot B₁ = r₁) (hr₂ : u.indexPreOrder.tubeRoot B₂ = r₂)
    (hr₁01 : r₁ = 0 ∨ r₁ = 1) (hr₂01 : r₂ = 0 ∨ r₂ = 1)
    (hr012 : u.indexPreOrder.tubeRoot {0, 1, 2} = 0) :
    Fintype.card u.indexPreOrder.BinaryTubing = 2 ∧
    ∑ τ ∈ u.planeBinaryTubings,
      compatibleLabelingCount phi3Alphabet u.indexPreOrder τ.tubes =
      (if r₁ = 0 then 85 else 121) + (if r₂ = 0 then 85 else 121) := by
  let t := u.indexPreOrder; have hd := OrderedTree.isDistinctLabels_indexPreOrder u
  have hw₁ := card3_phi3_weight hd hv hB₁ hB₁c hr₁ hr₁01 hr012
  have hw₂ := card3_phi3_weight hd hv hB₂ hB₂c hr₂ hr₂01 hr012
  let S₁ : Finset (Finset ℕ) := {{0, 1, 2}, B₁, {0}, {1}, {2}}
  let S₂ : Finset (Finset ℕ) := {{0, 1, 2}, B₂, {0}, {1}, {2}}
  let τ₁ : t.BinaryTubing := ⟨S₁, hw₁.1⟩; let τ₂ : t.BinaryTubing := ⟨S₂, hw₂.1⟩
  have hne : τ₁ ≠ τ₂ := fun h ↦ hneB (by
    have hS : S₁ = S₂ := congrArg OrderedTree.BinaryTubing.tubes h
    have hm : B₁ ∈ S₂ := hS ▸ mem_insert.mpr (Or.inr (mem_insert_self B₁ _))
    simp only [S₂, mem_insert, mem_singleton] at hm
    rcases hm with h0 | h1 | h2 | h3 | h4
    · exfalso; rcases hB₁c with rfl | rfl | rfl <;> revert h0 <;> decide
    · exact h1
    · exfalso; rcases hB₁c with rfl | rfl | rfl <;> revert h2 <;> decide
    · exfalso; rcases hB₁c with rfl | rfl | rfl <;> revert h3 <;> decide
    · exfalso; rcases hB₁c with rfl | rfl | rfl <;> revert h4 <;> decide)
  have huniv : u.planeBinaryTubings = {τ₁, τ₂} := by
    ext τ; simp only [OrderedTree.planeBinaryTubings_def, mem_univ, mem_insert, mem_singleton,
      true_iff]
    obtain ⟨A₁, hA₁, A₂, hA₂, hdisj, hun⟩ :=
      τ.isBinaryTubing.exists_bipartition (hv ▸ τ.isBinaryTubing.vertexFinset_mem) (by decide)
    have hc1 := (τ.isBinaryTubing.isTube hA₁).nonempty.card_pos
    have hc2 := (τ.isBinaryTubing.isTube hA₂).nonempty.card_pos
    have hsum : A₁.card + A₂.card = 3 := by rw [← card_union_of_disjoint hdisj, hun]; decide
    have hstep : ∀ {A : Finset ℕ}, A ∈ τ.tubes → A.card = 2 → τ = τ₁ ∨ τ = τ₂ := by
      intro A hA hAc
      obtain ⟨a, ha3, haB⟩ := exists_mem_notMem_of_card_lt_card
        (by rw [hAc]; decide : A.card < ({0, 1, 2} : Finset ℕ).card)
      have heq := eq_of_subset_of_card_le
        (subset_erase.mpr ⟨hv ▸ (τ.isBinaryTubing.isTube hA).subset_vertexFinset, haB⟩)
        (by rw [card_erase_of_mem ha3, hAc]; decide)
      simp only [mem_insert, mem_singleton] at ha3
      have hBc : A = {0, 1} ∨ A = {1, 2} ∨ A = {0, 2} := by
        rcases ha3 with rfl | rfl | rfl <;> rw [heq] <;> decide
      have hsub : ∀ {B₀ : Finset ℕ}, B₀ ∈ τ.tubes →
          (B₀ = {0, 1} ∨ B₀ = {1, 2} ∨ B₀ = {0, 2}) →
          τ.tubes = {{0, 1, 2}, B₀, {0}, {1}, {2}} := fun {B₀} hB₀τ hB₀c ↦ by
        have hc := OrderedTree.card_eq_of_isBinaryTubing hd τ.isBinaryTubing; rw [hnc] at hc
        have hc5 : ({{0, 1, 2}, B₀, {0}, {1}, {2}} : Finset (Finset ℕ)).card = 5 := by
          rcases hB₀c with rfl | rfl | rfl <;> decide
        refine (eq_of_subset_of_card_le (fun U hU ↦ ?_) (by omega)).symm
        simp only [mem_insert, mem_singleton] at hU
        rcases hU with rfl | rfl | rfl | rfl | rfl
        · exact hv ▸ τ.isBinaryTubing.vertexFinset_mem
        · exact hB₀τ
        · exact OrderedTree.singleton_mem_of_isBinaryTubing τ.isBinaryTubing (by rw [hv]; decide)
        · exact OrderedTree.singleton_mem_of_isBinaryTubing τ.isBinaryTubing (by rw [hv]; decide)
        · exact OrderedTree.singleton_mem_of_isBinaryTubing τ.isBinaryTubing (by rw [hv]; decide)
      rcases hcov hBc with rfl | rfl | rfl
      · exact Or.inl (OrderedTree.BinaryTubing.ext (hsub hA hB₁c))
      · exact Or.inr (OrderedTree.BinaryTubing.ext (hsub hA hB₂c))
      · exact absurd (τ.isBinaryTubing.isTube hA) hnot
    rcases show A₁.card = 2 ∨ A₂.card = 2 by omega with hc | hc
    · exact hstep hA₁ hc
    · exact hstep hA₂ hc
  refine ⟨by rw [← OrderedTree.card_planeBinaryTubings, huniv, card_pair hne], ?_⟩
  rw [huniv, sum_pair hne]; dsimp only [τ₁, τ₂]; rw [hw₁.2, hw₂.2]

/-- Example 3.4 / Figure 1 (`n = 1`): unique tree `node () []`, `1` binary tubing `{{0}}`,
upper-tube root count `0`, and $\phi^3$ coefficient `[x^1] γ = 1`. -/
theorem phi3_order1_count :
    (OrderedTree.planeTreesOfSize 1).card = 1 ∧
    Fintype.card (OrderedTree.node () []).indexPreOrder.BinaryTubing = 1 ∧
    ∑ u ∈ OrderedTree.planeTreesOfSize 1, ∑ τ ∈ u.planeBinaryTubings,
      compatibleLabelingCount phi3Alphabet u.indexPreOrder τ.tubes = 1 := by
  let t₁ := (OrderedTree.node () []).indexPreOrder
  have hv₁ : t₁.vertexFinset = {0} := by decide
  have hd₁ := OrderedTree.isDistinctLabels_indexPreOrder (OrderedTree.node () [])
  have htube : t₁.IsBinaryTubing {{0}} := by
    rw [OrderedTree.isBinaryTubing_def]
    refine ⟨by rw [OrderedTree.isLaminar_def]; decide, fun U hU ↦ ?_, by rw [hv₁]; simp,
      by decide⟩
    rw [mem_singleton.mp hU, ← hv₁]; exact OrderedTree.isTube_vertexFinset hd₁
  have huniv : (Finset.univ : Finset t₁.BinaryTubing) = {⟨{{0}}, htube⟩} := by
    ext τ; simp only [mem_univ, mem_singleton, true_iff]; ext1
    have hc := OrderedTree.card_eq_of_isBinaryTubing hd₁ τ.isBinaryTubing
    rw [show t₁.nodeCount = 1 from rfl] at hc
    exact (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (hv₁ ▸ τ.isBinaryTubing.vertexFinset_mem)) (by simp [hc])).symm
  have hcard1 : Fintype.card t₁.BinaryTubing = 1 := by rw [Fintype.card, huniv, card_singleton]
  have hcount : ∀ τ : t₁.BinaryTubing,
      compatibleLabelingCount phi3Alphabet t₁ τ.tubes = 1 := fun τ ↦ by
    rw [compatibleLabelingCount_eq_prod phi3Alphabet hd₁ τ.isBinaryTubing, hv₁, prod_singleton]
    have hsum := OrderedTree.sum_rootMultiplicity hd₁ τ.isBinaryTubing
    change ∑ v ∈ t₁.vertexFinset, t₁.rootMultiplicity τ.tubes v = 2 * t₁.nodeCount - 1 at hsum
    rw [hv₁, sum_singleton, show t₁.nodeCount = 1 from rfl] at hsum
    rw [hsum]; exact admissibleWordCount_phi3_eval.1
  rw [OrderedTree.planeTreesOfSize_one, card_singleton, sum_singleton]
  refine ⟨rfl, hcard1, ?_⟩; simp only [OrderedTree.planeBinaryTubings_def]
  rw [sum_congr rfl fun τ _ ↦ hcount τ, sum_const, card_univ, hcard1, nsmul_eq_mul, mul_one]; rfl

/-- Example 3.4 / Figure 1 (`n = 2`): unique tree `node () [node () []]`, `1` binary tubing
`{{0, 1}, {0}, {1}}`, upper-tube counts `(1, 0)`, and $\phi^3$ coefficient `[x^2] γ = 11`. -/
theorem phi3_order2_count :
    (OrderedTree.planeTreesOfSize 2).card = 1 ∧
    Fintype.card (OrderedTree.node () [OrderedTree.node () []]).indexPreOrder.BinaryTubing = 1 ∧
    ∑ u ∈ OrderedTree.planeTreesOfSize 2, ∑ τ ∈ u.planeBinaryTubings,
      compatibleLabelingCount phi3Alphabet u.indexPreOrder τ.tubes = 11 := by
  let u₂ := OrderedTree.node () [OrderedTree.node () []]; let t₂ := u₂.indexPreOrder
  have hv₂ : t₂.vertexFinset = {0, 1} := by decide
  have hd₂ := OrderedTree.isDistinctLabels_indexPreOrder u₂
  let τ₂_set : Finset (Finset ℕ) := {{0, 1}, {0}, {1}}
  have htube₂ : t₂.IsBinaryTubing τ₂_set := by
    rw [OrderedTree.isBinaryTubing_def]
    refine ⟨by rw [OrderedTree.isLaminar_def]; decide, fun U hU ↦ ?_, by rw [hv₂]; simp [τ₂_set],
      by decide⟩
    simp only [τ₂_set, mem_insert, mem_singleton] at hU
    rcases hU with rfl | rfl | rfl
    · exact hv₂ ▸ OrderedTree.isTube_vertexFinset hd₂
    · exact OrderedTree.isTube_singleton hd₂ (by rw [hv₂]; decide)
    · exact OrderedTree.isTube_singleton hd₂ (by rw [hv₂]; decide)
  have huniv : u₂.planeBinaryTubings = {⟨τ₂_set, htube₂⟩} := by
    ext τ; simp only [OrderedTree.planeBinaryTubings_def, mem_univ, mem_singleton, true_iff]; ext1
    have hc := OrderedTree.card_eq_of_isBinaryTubing hd₂ τ.isBinaryTubing
    have hsub : τ₂_set ⊆ τ.tubes := fun U hU ↦ by
      simp only [τ₂_set, mem_insert, mem_singleton] at hU
      rcases hU with rfl | rfl | rfl
      · exact hv₂ ▸ τ.isBinaryTubing.vertexFinset_mem
      · exact OrderedTree.singleton_mem_of_isBinaryTubing τ.isBinaryTubing (by rw [hv₂]; decide)
      · exact OrderedTree.singleton_mem_of_isBinaryTubing τ.isBinaryTubing (by rw [hv₂]; decide)
    have hc3 : τ₂_set.card = 3 := by decide
    rw [show t₂.nodeCount = 2 from rfl] at hc; exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hr01 : t₂.tubeRoot {0, 1} = 0 :=
    OrderedTree.tubeRoot_eq_label_of_label_mem hd₂ (htube₂.isTube (by decide)) (by decide)
  have hr0 := OrderedTree.tubeRoot_singleton hd₂ 0; have hr1 := OrderedTree.tubeRoot_singleton hd₂ 1
  have hrf0 : t₂.rootFiber τ₂_set 0 = {{0, 1}, {0}} := by
    ext U; rw [OrderedTree.mem_rootFiber_iff]; simp only [τ₂_set, mem_insert, mem_singleton]
    refine ⟨fun ⟨hU, hrt⟩ ↦ ?_, fun hU ↦ ?_⟩
    · rcases hU with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [hr1] at hrt; omega
    · rcases hU with rfl | rfl
      · exact ⟨Or.inl rfl, hr01⟩
      · exact ⟨Or.inr (Or.inl rfl), hr0⟩
  have hrf1 : t₂.rootFiber τ₂_set 1 = {{1}} := by
    ext U; rw [OrderedTree.mem_rootFiber_iff]; simp only [τ₂_set, mem_insert, mem_singleton]
    refine ⟨fun ⟨hU, hrt⟩ ↦ ?_, fun hU ↦ ⟨Or.inr (Or.inr hU), hU.symm ▸ hr1⟩⟩
    rcases hU with rfl | rfl | rfl <;> first | rfl | (rw [hr01] at hrt; omega) |
      (rw [hr0] at hrt; omega)
  have hcard : Fintype.card t₂.BinaryTubing = 1 := by
    rw [← OrderedTree.card_planeBinaryTubings, huniv, card_singleton]
  rw [OrderedTree.planeTreesOfSize_two, card_singleton, sum_singleton]
  refine ⟨rfl, hcard, ?_⟩
  rw [huniv, sum_singleton, compatibleLabelingCount_eq_prod phi3Alphabet hd₂ htube₂, hv₂,
    prod_pair (by decide), OrderedTree.rootMultiplicity_def, OrderedTree.rootMultiplicity_def,
    hrf0, hrf1, show ({{0, 1}, {0}} : Finset (Finset ℕ)).card = 2 by decide, card_singleton,
    admissibleWordCount_phi3_eval.2.1, admissibleWordCount_phi3_eval.1]; decide

/-- Example 3.4 / Figure 1 (`n = 3`): the `2` plane trees (`ladderTree 2` and `corollaTree 2`)
have `2 + 2 = 4` binary tubings with upper-tube root multiplicities `(2, 0, 0)` (three times,
`85` each) and `(1, 1, 0)` (once, `11^2 = 121`), giving total $\phi^3$ coefficient `376`. -/
theorem phi3_order3_count :
    (OrderedTree.planeTreesOfSize 3).card = 2 ∧
    (∑ u ∈ OrderedTree.planeTreesOfSize 3, u.planeBinaryTubings.card) = 4 ∧
    (∑ u ∈ OrderedTree.planeTreesOfSize 3, ∑ τ ∈ u.planeBinaryTubings,
      compatibleLabelingCount phi3Alphabet u.indexPreOrder τ.tubes) = 376 := by
  have hL : let uL := OrderedTree.ladderTree 2; let tL := uL.indexPreOrder
      Fintype.card tL.BinaryTubing = 2 ∧
      ∑ τ ∈ uL.planeBinaryTubings, compatibleLabelingCount phi3Alphabet tL τ.tubes = 85 + 121 := by
    intro uL tL
    have hvL : tL.vertexFinset = {0, 1, 2} := by decide
    have heL : tL.edgeFinset = {(1, 0), (2, 1)} := by decide
    have hdL := OrderedTree.isDistinctLabels_indexPreOrder uL
    have h01 := isTube_card2_of_edge hvL 0 1 (by decide) (by decide) (by decide)
      (by ext ⟨a, b⟩; rw [OrderedTree.mem_inducedEdgeFinset_iff, heL]; simp; omega)
    have h12 := isTube_card2_of_edge hvL 1 2 (by decide) (by decide) (by decide)
      (by ext ⟨a, b⟩; rw [OrderedTree.mem_inducedEdgeFinset_iff, heL]; simp; omega)
    have hnot02 : ¬ tL.IsTube {0, 2} := fun h ↦ by
      have hc := h.card_inducedEdgeFinset
      rw [show tL.inducedEdgeFinset {0, 2} = ∅ from by
        ext ⟨a, b⟩; rw [OrderedTree.mem_inducedEdgeFinset_iff, heL]; simp; omega] at hc
      simp at hc
    simpa using card3_two_tubings_sum uL {0, 1} {1, 2} {0, 2} hvL rfl
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) h01 h12 hnot02
      (fun h ↦ by rcases h with rfl | rfl | rfl <;> tauto)
      (OrderedTree.tubeRoot_eq_label_of_label_mem hdL h01 (by decide))
      ((OrderedTree.eq_tubeRoot_of_notMem_parent hdL h12 (by decide) fun p hp he ↦ by
        have hmem : (1, p) ∈ tL.edgeFinset := he
        rw [heL] at hmem; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem hp
        rcases hmem with ⟨_, rfl⟩ | ⟨h1, _⟩ <;> [simp at hp; omega]).symm)
      (Or.inl rfl) (Or.inr rfl)
      (OrderedTree.tubeRoot_eq_label_of_label_mem hdL
        (hvL ▸ OrderedTree.isTube_vertexFinset hdL) (by decide))
  have hC : let uC := OrderedTree.corollaTree 2; let tC := uC.indexPreOrder
      Fintype.card tC.BinaryTubing = 2 ∧
      ∑ τ ∈ uC.planeBinaryTubings, compatibleLabelingCount phi3Alphabet tC τ.tubes = 85 + 85 := by
    intro uC tC
    have hvC : tC.vertexFinset = {0, 1, 2} := by decide
    have heC : tC.edgeFinset = {(1, 0), (2, 0)} := by decide
    have hdC := OrderedTree.isDistinctLabels_indexPreOrder uC
    have h01 := isTube_card2_of_edge hvC 0 1 (by decide) (by decide) (by decide)
      (by ext ⟨a, b⟩; rw [OrderedTree.mem_inducedEdgeFinset_iff, heC]; simp; omega)
    have h02 := isTube_card2_of_edge hvC 0 2 (by decide) (by decide) (by decide)
      (by ext ⟨a, b⟩; rw [OrderedTree.mem_inducedEdgeFinset_iff, heC]; simp; omega)
    have hnot12 : ¬ tC.IsTube {1, 2} := fun h ↦ by
      have hc := h.card_inducedEdgeFinset
      rw [show tC.inducedEdgeFinset {1, 2} = ∅ from by
        ext ⟨a, b⟩; rw [OrderedTree.mem_inducedEdgeFinset_iff, heC]; simp; omega] at hc
      simp at hc
    simpa using card3_two_tubings_sum uC {0, 1} {0, 2} {1, 2} hvC rfl
      (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) h01 h02 hnot12
      (fun h ↦ by rcases h with rfl | rfl | rfl <;> tauto)
      (OrderedTree.tubeRoot_eq_label_of_label_mem hdC h01 (by decide))
      (OrderedTree.tubeRoot_eq_label_of_label_mem hdC h02 (by decide))
      (Or.inl rfl) (Or.inl rfl)
      (OrderedTree.tubeRoot_eq_label_of_label_mem hdC
        (hvC ▸ OrderedTree.isTube_vertexFinset hdC) (by decide))
  rw [OrderedTree.planeTreesOfSize_three, card_pair OrderedTree.ladderTree_two_ne_corollaTree_two,
    sum_pair OrderedTree.ladderTree_two_ne_corollaTree_two,
    sum_pair OrderedTree.ladderTree_two_ne_corollaTree_two,
    OrderedTree.card_planeBinaryTubings, OrderedTree.card_planeBinaryTubings,
    hL.1, hC.1, hL.2, hC.2]; decide

end Phi3ExampleAndFigure1

end Papers.arxiv_2408_15883
