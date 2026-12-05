module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Efrén Pérez Terrazas, Luis Fernando
   Tzec Poot, "A second note on homological systems", arXiv:2401.10069,
   https://arxiv.org/abs/2401.10069. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10069.BlockDirectSum
public import Papers.arxiv_2401_10069.Filtrations

import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Algebra.Category.ModuleCat.Ext.Extension
import TauCeti.Algebra.Module.Submodule.Quotient

/-!
# Ordered Extended $\Delta$-Filtrations and Uniqueness of Multiplicities

Formalization of Section 2 (order vectors, block direct-sum `Ext` commutation via
`Papers.«arxiv-2401.10069».BlockDirectSum`, reordering of slim filtrations, ordered
$\widetilde{\Delta}$-filtrations, morphism restriction, uniqueness of ordered filtrations, and
well-definedness/additivity of filtration multiplicities) of *A second note on homological systems*
(`arXiv:2401.10069v1`).

## Main declarations

* `Papers.«arxiv-2401.10069».SlimExtendedDeltaFiltration.orderVector`,
  `Papers.«arxiv-2401.10069».SlimExtendedDeltaFiltration.IsDescendingOrder`: order vector
  $h(\underline{F})$ and descending-order predicate with respect to a linear extension $r$.
* `Papers.«arxiv-2401.10069».SlimExtendedDeltaFiltration.exists_descending`: adjacent-swap
  reordering of any slim $\widetilde{\Delta}$-filtration into descending order preserving
  $\ell_\omega$.
* `Papers.«arxiv-2401.10069».OrderedExtendedDeltaFiltration`,
  `Papers.«arxiv-2401.10069».SlimExtendedDeltaFiltration.exists_ordered`: ordered
  $\widetilde{\Delta}$-filtrations and construction from slim filtrations.
* `Papers.«arxiv-2401.10069».OrderedExtendedDeltaFiltration.eq_zero_of_lt_first`,
  `Papers.«arxiv-2401.10069».OrderedExtendedDeltaFiltration.restricted_of_range_ne_bot`:
  restriction lemma for morphisms out of the bottom slice $W_{u_a}$.
* `Papers.«arxiv-2401.10069».IsExtendedDeltaFiltered.exists_ordered`,
  `Papers.«arxiv-2401.10069».OrderedExtendedDeltaFiltration.unique`: existence and uniqueness of
  ordered $\widetilde{\Delta}$-filtrations.
* `Papers.«arxiv-2401.10069».ExtendedDeltaFiltration.cardinality_eq`,
  `Papers.«arxiv-2401.10069».IsExtendedDeltaFiltered.cardinality`,
  `Papers.«arxiv-2401.10069».IsExtendedDeltaFiltered.cardinality_eq`,
  `Papers.«arxiv-2401.10069».IsExtendedDeltaFiltered.cardinality_of_shortExact`: invariance and
  exact-sequence additivity of $\ell_\omega(M)$.

## Source correspondence

* `main.tex` (`arXiv:2401.10069v1`):
  - Definition (order vector $h(\underline{F})$): `SlimExtendedDeltaFiltration.orderVector`,
    `SlimExtendedDeltaFiltration.IsDescendingOrder`.
  - Lemma `\ref{ejercicio_AH}`: `ext_doubleBlockDirectSum_addEquiv*`,
    `subsingleton_ext_blockDirectSum*`, `subsingleton_hom_blockDirectSum` (exported from
    `Papers.«arxiv-2401.10069».BlockDirectSum`).
  - Proposition `\ref{arrangement}`: `SlimExtendedDeltaFiltration.exists_descending`.
  - Definition `\ref{name_only_one}`: `OrderedExtendedDeltaFiltration`,
    `SlimExtendedDeltaFiltration.exists_ordered`.
  - Lemma `\ref{restricted}`: `OrderedExtendedDeltaFiltration.range_le_of_lt_classLabel`,
    `OrderedExtendedDeltaFiltration.eq_zero_of_lt_first`,
    `OrderedExtendedDeltaFiltration.restricted_of_range_ne_bot`.
  - Proposition `\ref{slices}`: `IsExtendedDeltaFiltered.exists_ordered`,
    `OrderedExtendedDeltaFiltration.unique`.
  - Corollary `\ref{well_defined}`: `ExtendedDeltaFiltration.cardinality_eq`,
    `IsExtendedDeltaFiltered.cardinality`, `IsExtendedDeltaFiltered.cardinality_eq`,
    `IsExtendedDeltaFiltered.cardinality_of_shortExact`.
-/

public section

namespace Papers.arxiv_2401_10069

open CategoryTheory CategoryTheory.Abelian DirectSum

universe u v w

section OrderVector

variable {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
variable (H : HomologicalSystem.{u, v, w} R Ω)

/-- The order vector `h(S)` of a slim `widetilde{Δ}`-filtration `S`, sending step `j` to the
antisymmetrization class `toAntisymmetrization (· ≤ ·) (S.label j)` in `Ω / ~`. -/
@[expose] def SlimExtendedDeltaFiltration.orderVector {M : Type v} [AddCommGroup M] [Module R M]
    (S : SlimExtendedDeltaFiltration H M) : Fin S.length → Antisymmetrization Ω (· ≤ ·) :=
  fun j ↦ toAntisymmetrization (· ≤ ·) (S.label j)

@[simp]
lemma SlimExtendedDeltaFiltration.orderVector_apply {M : Type v} [AddCommGroup M] [Module R M]
    (S : SlimExtendedDeltaFiltration H M) (j : Fin S.length) :
    S.orderVector H j = toAntisymmetrization (· ≤ ·) (S.label j) := rfl

/-- A slim `widetilde{Δ}`-filtration `S` has descending order vector with respect to `r` when
`i ≤ j` implies `r (S.orderVector H j) (S.orderVector H i)`. -/
@[expose] def SlimExtendedDeltaFiltration.IsDescendingOrder {M : Type v} [AddCommGroup M]
    [Module R M]
    (r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop)
    (S : SlimExtendedDeltaFiltration H M) : Prop :=
  ∀ i j : Fin S.length, i ≤ j → r (S.orderVector H j) (S.orderVector H i)

lemma SlimExtendedDeltaFiltration.isDescendingOrder_iff {M : Type v} [AddCommGroup M] [Module R M]
    (r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop)
    (S : SlimExtendedDeltaFiltration H M) :
    S.IsDescendingOrder H r ↔
      ∀ i j : Fin S.length, i ≤ j → r (S.orderVector H j) (S.orderVector H i) := Iff.rfl

private lemma isDescendingOrder_of_adjacent {M : Type v} [AddCommGroup M] [Module R M]
    {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (S : SlimExtendedDeltaFiltration H M)
    (hadj : ∀ (k : ℕ) (hk : k + 1 < S.length),
      r (S.orderVector H ⟨k + 1, hk⟩) (S.orderVector H ⟨k, by omega⟩)) :
    S.IsDescendingOrder H r := by
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction d generalizing j with
  | zero =>
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    exact hr_lin.refl _
  | succ d ih =>
    let j' : Fin S.length := ⟨(j : ℕ) - 1, by omega⟩
    have hj_eq : j = ⟨(j' : ℕ) + 1, by dsimp [j']; omega⟩ := Fin.ext (by dsimp [j']; omega)
    exact hr_lin.trans _ _ _ (hj_eq ▸ hadj j'.1 (by dsimp [j']; omega))
      (ih j' (Fin.le_def.mpr (by dsimp [j']; omega)) (by dsimp [j']; omega))

end OrderVector

section Arrangement

variable {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
variable (H : HomologicalSystem.{u, v, w} R Ω)

private lemma small_of_finite {α : Type*} [Finite α] : Small.{v} α := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  exact small_map e

private noncomputable def invSet {n : ℕ} {P : Type w} (r : P → P → Prop) (v : Fin n → P) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p ↦ p.1 < p.2 ∧ ¬ r (v p.2) (v p.1)

private noncomputable def invCount {M : Type v} [AddCommGroup M] [Module R M]
    (r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop)
    (S : SlimExtendedDeltaFiltration H M) : ℕ :=
  (invSet r (S.orderVector H)).card

private lemma invCount_swap_lt {n : ℕ} {P : Type w}
    (r : P → P → Prop) (hr_lin : IsLinearOrder P r) (v : Fin n → P)
    (k : ℕ) (hk : k + 1 < n) (hinv : ¬ r (v ⟨k + 1, hk⟩) (v ⟨k, by omega⟩)) :
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩
    (invSet r (v ∘ σ)).card < (invSet r v).card := by
  classical
  intro σ
  let k0 : Fin n := ⟨k, by omega⟩
  let k1 : Fin n := ⟨k + 1, hk⟩
  let f : Fin n × Fin n → Fin n × Fin n := fun p ↦ (σ p.1, σ p.2)
  have hf_inj : Function.Injective f := fun p q h ↦
    Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h))
  have hsub : (invSet r (v ∘ σ)).image f ⊂ invSet r v := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(k0, k1), ?_, fun hmem ↦ ?_⟩
      · rw [invSet, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [k0, k1]; omega), hinv⟩
      · rw [Finset.mem_image] at hmem
        obtain ⟨⟨i, j⟩, hij, hfeq⟩ := hmem
        have hi_eq : i = k1 := σ.injective
          ((congrArg Prod.fst hfeq).trans (Equiv.swap_apply_right k0 k1).symm)
        have hj_eq : j = k0 := σ.injective
          ((congrArg Prod.snd hfeq).trans (Equiv.swap_apply_left k0 k1).symm)
        rw [invSet, Finset.mem_filter] at hij
        have hlt := hij.2.1
        rw [hi_eq, hj_eq, Fin.lt_def] at hlt
        dsimp [k0, k1] at hlt; omega
    · intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := hq
      rw [invSet, Finset.mem_filter] at hij ⊢
      refine ⟨Finset.mem_univ _, ?_, hij.2.2⟩
      dsimp [f]
      have hne : (i, j) ≠ (k0, k1) := by
        rintro ⟨rfl, rfl⟩
        have hnot : ¬ r (v (σ k1)) (v (σ k0)) := hij.2.2
        rw [Equiv.swap_apply_right k0 k1, Equiv.swap_apply_left k0 k1] at hnot
        exact hnot ((hr_lin.total _ _).resolve_right hinv)
      have hij_lt : i.1 < j.1 := hij.2.1
      change (σ i).1 < (σ j).1
      dsimp [σ]
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs <;> simp_all [Fin.ext_iff, k0, k1] <;> omega
  simpa [Finset.card_image_of_injective _ hf_inj] using Finset.card_lt_card hsub

private lemma slim_cardinality_eq_sum {M : Type v} [AddCommGroup M] [Module R M]
    (S : SlimExtendedDeltaFiltration H M) (ω : Ω) :
    S.cardinality H ω = ∑ j : Fin S.length,
      (let _ := Classical.propDecidable;
        if S.label j = ω then Cardinal.mk (S.indexType j) else 0) :=
  rfl

private lemma exists_swapAdjacent {M : Type v} [AddCommGroup M] [Module R M]
    {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    (S : SlimExtendedDeltaFiltration H M) (k : ℕ) (hk : k + 1 < S.length)
    (hinv : ¬ r (S.orderVector H ⟨k + 1, hk⟩) (S.orderVector H ⟨k, by omega⟩)) :
    ∃ S' : SlimExtendedDeltaFiltration H M, S'.length = S.length ∧
      (∀ ω, S'.cardinality H ω = S.cardinality H ω) ∧ invCount H r S' < invCount H r S := by
  classical
  let k0 : Fin S.length := ⟨k, by omega⟩
  let k1 : Fin S.length := ⟨k + 1, hk⟩
  let K : Submodule R M := S.submod k0.castSucc
  let L : Submodule R M := S.submod k0.succ
  let N : Submodule R M := S.submod k1.succ
  have hL_eq : L = S.submod k1.castSucc := rfl
  have hle : r (toAntisymmetrization (· ≤ ·) (S.label k0))
      (toAntisymmetrization (· ≤ ·) (S.label k1)) :=
    (hr_lin.total _ _).resolve_right hinv
  have hExtΔ : Subsingleton
      (Ext.{v} (ModuleCat.of R (H.Δ (S.label k1))) (ModuleCat.of R (H.Δ (S.label k0))) 1) :=
    subsingleton_of_forall_eq 0 fun e ↦ H.ext_eq_zero_of_le hr_lin hr_ext hle e
  obtain ⟨e0⟩ := S.stepIso k0
  obtain ⟨e1⟩ := S.stepIso k1
  let e1' := (Submodule.subquotientEquivOfEq _ _ _ _ hL_eq rfl).trans e1
  have hExt := subsingleton_ext_one_of_equiv_finsupp e1' e0 hExtΔ
  obtain ⟨N', hKN', hN'N, ⟨eBot⟩, ⟨eTop⟩⟩ :=
    exists_submodule_swap_of_ext_eq_zero K L N (S.strictMono k0) (hL_eq ▸ S.strictMono k1) hExt
  let σ : Equiv.Perm (Fin S.length) := Equiv.swap k0 k1
  let newSub : Fin (S.length + 1) → Submodule R M := fun i ↦
    if (i : ℕ) = k + 1 then N' else S.submod i
  have hnew_at : ∀ i : Fin (S.length + 1), (i : ℕ) = k + 1 → newSub i = N' :=
    fun i hi ↦ ite_eq_left hi
  have hnew_ne : ∀ i : Fin (S.length + 1), (i : ℕ) ≠ k + 1 → newSub i = S.submod i :=
    fun i hi ↦ ite_eq_right hi
  let S' : SlimExtendedDeltaFiltration H M :=
    { length := S.length
      submod := newSub
      submod_zero := (hnew_ne 0 (by simp)).trans S.submod_zero
      submod_last := (hnew_ne (Fin.last S.length) (by simp; omega)).trans S.submod_last
      strictMono := fun j ↦ by
        by_cases hj0 : (j : ℕ) = k
        · rw [hnew_ne _ (by simp [hj0]), hnew_at _ (by simp [hj0])]
          exact (show S.submod j.castSucc = K by congr 1; ext; simp [k0, hj0]) ▸ hKN'
        · by_cases hj1 : (j : ℕ) = k + 1
          · rw [hnew_at _ (by simp [hj1]), hnew_ne _ (by simp [hj1])]
            exact (show S.submod j.succ = N by congr 1; ext; simp [k1, hj1]) ▸ hN'N
          · rw [hnew_ne _ (by simp; omega), hnew_ne _ (by simp; omega)]
            exact S.strictMono j
      label := fun j ↦ S.label (σ j)
      indexType := fun j ↦ S.indexType (σ j)
      stepIso := fun j ↦ by
        by_cases hj0 : j = k0
        · subst hj0
          rw [show σ k0 = k1 from Equiv.swap_apply_left k0 k1]
          exact ⟨(Submodule.subquotientEquivOfEq _ _ _ _
            (hnew_ne _ (by simp [k0])) (hnew_at _ (by simp [k0]))).trans (eBot.trans e1')⟩
        · by_cases hj1 : j = k1
          · subst hj1
            rw [show σ k1 = k0 from Equiv.swap_apply_right k0 k1]
            exact ⟨(Submodule.subquotientEquivOfEq _ _ _ _
              (hnew_at _ (by simp [k1])) (hnew_ne _ (by simp [k1]))).trans (eTop.trans e0)⟩
          · have h0 := hnew_ne j.castSucc fun h ↦ hj1 (Fin.ext (by simp at h; simp [k1, h]))
            have h1 := hnew_ne j.succ fun h ↦ hj0 (Fin.ext (by simp at h; simp [k0, h]))
            rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
            obtain ⟨φ⟩ := S.stepIso j
            exact ⟨(Submodule.subquotientEquivOfEq _ _ _ _ h0 h1).trans φ⟩ }
  refine ⟨S', rfl, fun ω ↦ ?_, invCount_swap_lt r hr_lin (S.orderVector H) k hk hinv⟩
  rw [slim_cardinality_eq_sum, slim_cardinality_eq_sum]
  dsimp only [S']
  exact Equiv.sum_comp σ fun j ↦
    (let _ := Classical.propDecidable; if S.label j = ω then Cardinal.mk (S.indexType j) else 0)

/-- Every slim `widetilde{Δ}`-filtration can be rearranged into descending order with respect to a
linear extension `r` of `≤`, preserving `length` and all cardinalities `ℓ_ω`. -/
theorem SlimExtendedDeltaFiltration.exists_descending {M : Type v} [AddCommGroup M] [Module R M]
    {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    (S : SlimExtendedDeltaFiltration H M) :
    ∃ S' : SlimExtendedDeltaFiltration H M, S'.length = S.length ∧
      (∀ ω : Ω, S'.cardinality H ω = S.cardinality H ω) ∧ S'.IsDescendingOrder H r := by
  have aux : ∀ (m : ℕ) (T : SlimExtendedDeltaFiltration H M), invCount H r T = m →
      ∃ T' : SlimExtendedDeltaFiltration H M, T'.length = T.length ∧
        (∀ ω : Ω, T'.cardinality H ω = T.cardinality H ω) ∧ T'.IsDescendingOrder H r := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro T hm
      by_cases hdesc : T.IsDescendingOrder H r
      · exact ⟨T, rfl, fun _ ↦ rfl, hdesc⟩
      · have hex : ∃ (k : ℕ) (hk : k + 1 < T.length),
            ¬ r (T.orderVector H ⟨k + 1, hk⟩) (T.orderVector H ⟨k, by omega⟩) := by
          by_contra! hall
          exact hdesc (isDescendingOrder_of_adjacent H hr_lin T hall)
        obtain ⟨k, hk, hinv⟩ := hex
        obtain ⟨T₁, hlen₁, hcard₁, hlt⟩ := exists_swapAdjacent H hr_lin hr_ext T k hk hinv
        rw [hm] at hlt
        obtain ⟨T', hlen', hcard', hdesc'⟩ := ih (invCount H r T₁) hlt T₁ rfl
        exact ⟨T', hlen'.trans hlen₁, fun ω ↦ (hcard' ω).trans (hcard₁ ω), hdesc'⟩
  exact aux (invCount H r S) S rfl

end Arrangement

section OrderedFiltration

variable {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
variable (H : HomologicalSystem.{u, v, w} R Ω)

/-- An ordered `widetilde{Δ}`-filtration of `M` with respect to a linear extension `r` of the
induced partial order on `Ω / ~`. The bottom slice `submod 1 / submod 0` carries the largest
antisymmetrization class `classLabel 0`, and classes strictly decrease along the filtration. -/
structure OrderedExtendedDeltaFiltration
    (r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop)
    (M : Type v) [AddCommGroup M] [Module R M] where
  /-- Number of ordered filtration steps `a`. -/
  length : ℕ
  /-- Chain of submodules `0 = submod 0 < submod 1 < ⋯ < submod length = M`. -/
  submod : Fin (length + 1) → Submodule R M
  /-- `submod 0 = ⊥`. -/
  submod_zero : submod 0 = ⊥
  /-- `submod (Fin.last length) = ⊤`. -/
  submod_last : submod (Fin.last length) = ⊤
  /-- Strictly increasing chain `submod k < submod (k + 1)`. -/
  strictMono : ∀ k : Fin length, submod k.castSucc < submod k.succ
  /-- Equivalence class in `Ω / ~` attached to each step, strictly decreasing in `r`. -/
  classLabel : Fin length → Antisymmetrization Ω (· ≤ ·)
  /-- Strictly decreasing class labels `classLabel j ≺ classLabel i` for `i < j`. -/
  strictAntiClass : ∀ ⦃i j : Fin length⦄,
    i < j → r (classLabel j) (classLabel i) ∧ classLabel i ≠ classLabel j
  /-- Nonempty finite subset of `Ω` appearing at step `k`. -/
  support : Fin length → Finset Ω
  /-- Each step support is nonempty. -/
  support_nonempty : ∀ k : Fin length, (support k).Nonempty
  /-- Every label in `support k` projects to `classLabel k`. -/
  support_class : ∀ k : Fin length, ∀ ω ∈ support k,
    toAntisymmetrization (· ≤ ·) ω = classLabel k
  /-- Multiplicity index types `I k ω : Type v`. -/
  indexType : Fin length → Ω → Type v
  /-- Every index type appearing in `support k` is nonempty. -/
  indexType_nonempty : ∀ k : Fin length, ∀ ω ∈ support k, Nonempty (indexType k ω)
  /-- Witness that each consecutive quotient is isomorphic to the block direct sum over
  `support k`. -/
  stepIso : ∀ k : Fin length,
    Nonempty
      ((↥(submod k.succ) ⧸ Submodule.comap (submod k.succ).subtype (submod k.castSucc)) ≃ₗ[R]
        let _ : DecidableEq Ω := Classical.decEq Ω
        ⨁ ω : support k, (indexType k ω →₀ H.Δ ω.1))

variable {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}

/-- View an `OrderedExtendedDeltaFiltration` as an `ExtendedDeltaFiltration`. -/
@[expose] noncomputable def OrderedExtendedDeltaFiltration.toExtended
    {M : Type v} [AddCommGroup M] [Module R M]
    (W : OrderedExtendedDeltaFiltration H r M) : ExtendedDeltaFiltration H M where
  length := W.length
  submod := W.submod
  submod_zero := W.submod_zero
  submod_last := W.submod_last
  strictMono := W.strictMono
  support := W.support
  indexType := W.indexType
  stepIso := W.stepIso

/-- The cardinality `ℓ_ω(W)` of factors isomorphic to `Δ ω` in an ordered filtration `W`. -/
@[expose] noncomputable def OrderedExtendedDeltaFiltration.cardinality
    {M : Type v} [AddCommGroup M] [Module R M]
    (W : OrderedExtendedDeltaFiltration H r M) (ω : Ω) : Cardinal.{v} :=
  (W.toExtended H).cardinality H ω

@[simp]
lemma OrderedExtendedDeltaFiltration.toExtended_cardinality
    {M : Type v} [AddCommGroup M] [Module R M]
    (W : OrderedExtendedDeltaFiltration H r M) (ω : Ω) :
    (W.toExtended H).cardinality H ω = W.cardinality H ω := rfl

private lemma OrderedExtendedDeltaFiltration.cardinality_eq_sum
    {M : Type v} [AddCommGroup M] [Module R M]
    (W : OrderedExtendedDeltaFiltration H r M) (ω : Ω) :
    W.cardinality H ω = ∑ k : Fin W.length,
      (let _ := Classical.propDecidable;
        if ω ∈ W.support k then Cardinal.mk (W.indexType k ω) else 0) := by
  classical
  change (∑ k : Fin (W.toExtended H).length,
      if ω ∈ (W.toExtended H).support k then
        Cardinal.mk ((W.toExtended H).indexType k ω) else 0) = _
  exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k ↦ by
    dsimp only [OrderedExtendedDeltaFiltration.toExtended]
    congr 1

omit [Small.{v} R] in
private lemma chain_monotone {M : Type v} [AddCommGroup M] [Module R M]
    {len : ℕ} {submod : Fin (len + 1) → Submodule R M}
    (hstrict : ∀ k : Fin len, submod k.castSucc < submod k.succ) : Monotone submod := by
  intro a b hab
  induction b using Fin.inductionOn with
  | zero =>
    have ha0 : a = 0 := le_bot_iff.mp hab
    subst ha0; exact le_rfl
  | succ b ihb =>
    rcases hab.lt_or_eq with hlt | rfl
    · exact (ihb (Fin.le_castSucc_iff.mpr hlt)).trans (hstrict b).le
    · exact le_rfl

lemma OrderedExtendedDeltaFiltration.monotone_submod {M : Type v} [AddCommGroup M] [Module R M]
    {H : HomologicalSystem.{u, v, w} R Ω} (W : OrderedExtendedDeltaFiltration H r M) :
    Monotone W.submod :=
  chain_monotone W.strictMono

lemma OrderedExtendedDeltaFiltration.length_pos {M : Type v} [AddCommGroup M] [Module R M]
    [Nontrivial M] {H : HomologicalSystem.{u, v, w} R Ω}
    (W : OrderedExtendedDeltaFiltration H r M) : 0 < W.length := by
  by_contra h
  have h0 : W.length = 0 := Nat.eq_zero_of_not_pos h
  have hbt : (⊥ : Submodule R M) = ⊤ := by
    rw [← W.submod_zero, ← W.submod_last]; congr 1; ext; simp [h0]
  exact bot_ne_top hbt

lemma OrderedExtendedDeltaFiltration.length_eq_zero_of_subsingleton
    {M : Type v} [AddCommGroup M] [Module R M] [Subsingleton M]
    {H : HomologicalSystem.{u, v, w} R Ω} (W : OrderedExtendedDeltaFiltration H r M) :
    W.length = 0 := by
  by_contra h
  exact (W.strictMono ⟨0, Nat.pos_of_ne_zero h⟩).ne (Subsingleton.elim _ _)

lemma OrderedExtendedDeltaFiltration.firstStep_equiv
    {M : Type v} [AddCommGroup M] [Module R M]
    {H : HomologicalSystem.{u, v, w} R Ω} (W : OrderedExtendedDeltaFiltration H r M)
    (hW : 0 < W.length) :
    Nonempty (↥(W.submod ⟨1, by omega⟩) ≃ₗ[R]
      let _ : DecidableEq Ω := Classical.decEq Ω
      ⨁ ω : W.support ⟨0, hW⟩, (W.indexType ⟨0, hW⟩ ω →₀ H.Δ ω.1)) := by
  obtain ⟨φ⟩ := W.stepIso ⟨0, hW⟩
  have hcomap : Submodule.comap (W.submod (⟨0, hW⟩ : Fin W.length).succ).subtype
      (W.submod (⟨0, hW⟩ : Fin W.length).castSucc) = ⊥ := by
    rw [show (⟨0, hW⟩ : Fin W.length).castSucc = 0 from rfl, W.submod_zero,
      Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨((Submodule.quotEquivOfEqBot _ rfl).symm.trans
    (Submodule.quotEquivOfEq _ _ hcomap).symm).trans φ⟩

/-- The trivial ordered `widetilde{Δ}`-filtration of a subsingleton module. -/
def OrderedExtendedDeltaFiltration.ofSubsingleton
    {M : Type v} [AddCommGroup M] [Module R M] [Subsingleton M] :
    OrderedExtendedDeltaFiltration H r M where
  length := 0
  submod _ := ⊥
  submod_zero := rfl
  submod_last := (Submodule.eq_bot_of_subsingleton (p := (⊤ : Submodule R M))).symm
  strictMono k := Fin.elim0 k
  classLabel k := Fin.elim0 k
  strictAntiClass k := Fin.elim0 k
  support k := Fin.elim0 k
  support_nonempty k := Fin.elim0 k
  support_class k := Fin.elim0 k
  indexType k := Fin.elim0 k
  indexType_nonempty k := Fin.elim0 k
  stepIso k := Fin.elim0 k

omit [Small.{v} R] in
private lemma quotStepMap_strictMono {M : Type v} [AddCommGroup M] [Module R M]
    {len : ℕ} (hlen : 0 < len) {submod : Fin (len + 1) → Submodule R M}
    (hstrict : ∀ k : Fin len, submod k.castSucc < submod k.succ)
    {K : Submodule R M} (hK : K = submod ⟨1, by omega⟩) (k : Fin (len - 1)) :
    (submod ⟨(k.castSucc : ℕ) + 1, by omega⟩).map K.mkQ <
      (submod ⟨(k.succ : ℕ) + 1, by omega⟩).map K.mkQ := by
  have hmono := chain_monotone hstrict
  have hle0 : LinearMap.ker K.mkQ ≤ submod ⟨(k.castSucc : ℕ) + 1, by omega⟩ := by
    rw [Submodule.ker_mkQ, hK]; exact hmono (Fin.le_def.mpr (by simp))
  have hle1 : LinearMap.ker K.mkQ ≤ submod ⟨(k.succ : ℕ) + 1, by omega⟩ := by
    rw [Submodule.ker_mkQ, hK]; exact hmono (Fin.le_def.mpr (by simp))
  have hlt : submod ⟨(k.castSucc : ℕ) + 1, by omega⟩ <
      submod ⟨(k.succ : ℕ) + 1, by omega⟩ := by
    have h := hstrict ⟨(k : ℕ) + 1, by omega⟩
    convert h using 2 <;> ext <;> simp [Fin.val_castSucc, Fin.val_succ]
  refine lt_of_le_of_ne (Submodule.map_mono hlt.le) fun heq ↦ hlt.ne ?_
  rw [← Submodule.comap_map_eq_self hle0, heq, Submodule.comap_map_eq_self hle1]

private noncomputable def quotStepMap_stepEquiv {M : Type v} [AddCommGroup M] [Module R M]
    {len : ℕ} (hlen : 0 < len) {submod : Fin (len + 1) → Submodule R M}
    (hstrict : ∀ k : Fin len, submod k.castSucc < submod k.succ)
    {K : Submodule R M} (hK : K = submod ⟨1, Nat.succ_lt_succ hlen⟩)
    (k : Fin (len - 1))
    (hk0 : (k.castSucc : ℕ) + 1 < len + 1 := by omega)
    (hk1 : (k.succ : ℕ) + 1 < len + 1 := by omega)
    (hk' : (k : ℕ) + 1 < len := by omega) :
    (↥((submod ⟨(k.succ : ℕ) + 1, hk1⟩).map K.mkQ) ⧸
        Submodule.comap ((submod ⟨(k.succ : ℕ) + 1, hk1⟩).map K.mkQ).subtype
          ((submod ⟨(k.castSucc : ℕ) + 1, hk0⟩).map K.mkQ)) ≃ₗ[R]
      ↥(submod (⟨(k : ℕ) + 1, hk'⟩ : Fin len).succ) ⧸
        Submodule.comap (submod (⟨(k : ℕ) + 1, hk'⟩ : Fin len).succ).subtype
          (submod (⟨(k : ℕ) + 1, hk'⟩ : Fin len).castSucc) := by
  have hmono := chain_monotone hstrict
  let k' : Fin len := ⟨(k : ℕ) + 1, hk'⟩
  have hle0 : LinearMap.ker K.mkQ ≤ submod k'.castSucc := by
    rw [Submodule.ker_mkQ, hK]; exact hmono (Fin.le_def.mpr (by simp [k']))
  have hle1 : LinearMap.ker K.mkQ ≤ submod k'.succ := by
    rw [Submodule.ker_mkQ, hK]; exact hmono (Fin.le_def.mpr (by simp [k']))
  let A := (submod ⟨(k.castSucc : ℕ) + 1, hk0⟩).map K.mkQ
  let B := (submod ⟨(k.succ : ℕ) + 1, hk1⟩).map K.mkQ
  have hA : A.comap K.mkQ = submod k'.castSucc := by
    have hEq : (⟨(k.castSucc : ℕ) + 1, hk0⟩ : Fin (len + 1)) = k'.castSucc := by
      ext; simp [k', Fin.val_castSucc]
    dsimp only [A]; rw [hEq]; exact Submodule.comap_map_eq_self hle0
  have hB : B.comap K.mkQ = submod k'.succ := by
    have hEq : (⟨(k.succ : ℕ) + 1, hk1⟩ : Fin (len + 1)) = k'.succ := by
      ext; simp [k', Fin.val_succ]
    dsimp only [B]; rw [hEq]; exact Submodule.comap_map_eq_self hle1
  exact (LinearMap.comapSubquotientEquivOfSurjective K.mkQ K.mkQ_surjective A B).symm.trans
    (Submodule.subquotientEquivOfEq _ _ _ _ hA hB)

/-- Drop the bottom slice `K = W.submod 1` from an ordered filtration `W` of `M`, yielding an
ordered filtration of `M ⧸ K` of length `W.length - 1`. -/
noncomputable def OrderedExtendedDeltaFiltration.quotStepZero
    {M : Type v} [AddCommGroup M] [Module R M]
    (W : OrderedExtendedDeltaFiltration H r M) (hW : 0 < W.length)
    (K : Submodule R M) (hK : K = W.submod ⟨1, by omega⟩) :
    OrderedExtendedDeltaFiltration H r (M ⧸ K) where
  length := W.length - 1
  submod k := (W.submod ⟨(k : ℕ) + 1, by omega⟩).map K.mkQ
  submod_zero := by
    have h1 : (⟨((0 : Fin (W.length - 1 + 1)) : ℕ) + 1, by omega⟩ : Fin (W.length + 1)) =
        ⟨1, by omega⟩ := rfl
    rw [h1, ← hK, eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.mem_bot R).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hx)
  submod_last := by
    have hlast : (⟨((Fin.last (W.length - 1) : Fin (W.length - 1 + 1)) : ℕ) + 1, by omega⟩ :
        Fin (W.length + 1)) = Fin.last W.length := by ext; simp; omega
    rw [hlast, W.submod_last, Submodule.map_top]; exact LinearMap.range_eq_top.mpr K.mkQ_surjective
  strictMono k := quotStepMap_strictMono hW W.strictMono hK k
  classLabel k := W.classLabel ⟨(k : ℕ) + 1, by omega⟩
  strictAntiClass i j hij := W.strictAntiClass (Fin.lt_def.mpr (by simp [Fin.lt_def.mp hij]))
  support k := W.support ⟨(k : ℕ) + 1, by omega⟩
  support_nonempty k := W.support_nonempty ⟨(k : ℕ) + 1, by omega⟩
  support_class k := W.support_class ⟨(k : ℕ) + 1, by omega⟩
  indexType k := W.indexType ⟨(k : ℕ) + 1, by omega⟩
  indexType_nonempty k := W.indexType_nonempty ⟨(k : ℕ) + 1, by omega⟩
  stepIso k :=
    let ⟨φ⟩ := W.stepIso ⟨(k : ℕ) + 1, by omega⟩
    ⟨(quotStepMap_stepEquiv hW W.strictMono hK k).trans φ⟩

private lemma slim_indexType_nonempty {M : Type v} [AddCommGroup M] [Module R M]
    (S : SlimExtendedDeltaFiltration H M) (j : Fin S.length) : Nonempty (S.indexType j) := by
  by_contra h
  have hemp : IsEmpty (S.indexType j) := not_nonempty_iff.mp h
  obtain ⟨φ⟩ := S.stepIso j
  have hsub : Subsingleton
      (↥(S.submod j.succ) ⧸ Submodule.comap (S.submod j.succ).subtype (S.submod j.castSucc)) :=
    subsingleton_of_forall_eq 0 fun q ↦ φ.injective (by ext a; exact hemp.elim a)
  exact (S.strictMono j).ne (eq_of_le_of_subsingleton_quot (S.strictMono j).le hsub)

private noncomputable def slimQuotStepZero {M : Type v} [AddCommGroup M] [Module R M]
    (S : SlimExtendedDeltaFiltration H M) (hS : 0 < S.length) :
    { S_Q : SlimExtendedDeltaFiltration H (M ⧸ S.submod ⟨1, by omega⟩) //
      S_Q.length = S.length - 1 ∧
      (∀ j : Fin S_Q.length, ∃ hj : (j : ℕ) + 1 < S.length,
        S_Q.label j = S.label ⟨j + 1, hj⟩) ∧
      (∀ ω : Ω, S.cardinality H ω =
        (let _ := Classical.propDecidable;
          if S.label ⟨0, hS⟩ = ω then Cardinal.mk (S.indexType ⟨0, hS⟩) else 0) +
          S_Q.cardinality H ω) } := by
  classical
  let K : Submodule R M := S.submod ⟨1, by omega⟩
  let S_Q : SlimExtendedDeltaFiltration H (M ⧸ K) :=
    { length := S.length - 1
      submod := fun j ↦ (S.submod ⟨(j : ℕ) + 1, by omega⟩).map K.mkQ
      submod_zero := by
        have h1 : (⟨((0 : Fin (S.length - 1 + 1)) : ℕ) + 1, by omega⟩ : Fin (S.length + 1)) =
            ⟨1, by omega⟩ := rfl
        rw [h1, eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩
        exact (Submodule.mem_bot R).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hx)
      submod_last := by
        have hlast : (⟨((Fin.last (S.length - 1) : Fin (S.length - 1 + 1)) : ℕ) + 1, by omega⟩ :
            Fin (S.length + 1)) = Fin.last S.length := by ext; simp; omega
        rw [hlast, S.submod_last, Submodule.map_top]
        exact LinearMap.range_eq_top.mpr K.mkQ_surjective
      strictMono := fun j ↦ quotStepMap_strictMono hS S.strictMono rfl j
      label := fun j ↦ S.label ⟨(j : ℕ) + 1, by omega⟩
      indexType := fun j ↦ S.indexType ⟨(j : ℕ) + 1, by omega⟩
      stepIso := fun j ↦
        let ⟨φ⟩ := S.stepIso ⟨(j : ℕ) + 1, by omega⟩
        ⟨(quotStepMap_stepEquiv hS S.strictMono rfl j).trans φ⟩ }
  refine ⟨S_Q, rfl, fun j ↦ ⟨?_, rfl⟩, fun ω ↦ ?_⟩
  · have hj : (j : ℕ) < S.length - 1 := j.isLt
    omega
  · have hlen : S.length = (S.length - 1) + 1 := (Nat.sub_add_cancel hS).symm
    rw [slim_cardinality_eq_sum, slim_cardinality_eq_sum]
    rw [← Equiv.sum_comp (Fin.castOrderIso hlen.symm).toEquiv, Fin.sum_univ_succ]
    congr 1

private lemma exists_ordered_of_descending (n : ℕ) :
    ∀ {M : Type v} [AddCommGroup M] [Module R M]
      {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop},
      IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r →
      (∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b) →
      ∀ (S : SlimExtendedDeltaFiltration H M), S.length = n → S.IsDescendingOrder H r →
      ∃ W : OrderedExtendedDeltaFiltration H r M,
        (∀ ω : Ω, W.cardinality H ω = S.cardinality H ω) ∧
        (∀ k : Fin W.length, ∃ j : Fin S.length, W.classLabel k = S.orderVector H j) := by
  classical
  induction n with
  | zero =>
    intro M _ _ r _hr_lin _hr_ext S hlen _
    have hbot : (⊥ : Submodule R M) = ⊤ := by
      rw [← S.submod_zero, ← S.submod_last]; congr 1; ext; simp [hlen]
    have : Subsingleton (⊤ : Submodule R M) := by rw [← hbot]; infer_instance
    have : Subsingleton M := (Submodule.topEquiv (R := R) (M := M)).symm.subsingleton
    refine ⟨OrderedExtendedDeltaFiltration.ofSubsingleton H, fun ω ↦ ?_, fun k ↦ Fin.elim0 k⟩
    rw [OrderedExtendedDeltaFiltration.cardinality_eq_sum, slim_cardinality_eq_sum]
    exact (Fintype.sum_eq_zero _ fun k ↦ (Nat.not_lt_zero k.1 k.isLt).elim).trans
      (Fintype.sum_eq_zero _ fun j ↦ (Nat.not_lt_zero j.1 (hlen ▸ j.isLt)).elim).symm
  | succ n ih =>
    intro M _ _ r hr_lin hr_ext S hlen hdesc
    have hSpos : 0 < S.length := by omega
    let K : Submodule R M := S.submod ⟨1, by omega⟩
    let g : M →ₗ[R] M ⧸ K := K.mkQ
    obtain ⟨S_Q, hSQ_len, hSQ_lbl, hSQ_card⟩ := slimQuotStepZero H S hSpos
    have hSQ_len' : S_Q.length = n := by omega
    have hSQ_desc : S_Q.IsDescendingOrder H r := fun i j hij ↦ by
      obtain ⟨hi, hli⟩ := hSQ_lbl i
      obtain ⟨hj, hlj⟩ := hSQ_lbl j
      have h := hdesc ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ (Fin.le_def.mpr (by simp [Fin.le_def.mp hij]))
      simpa [SlimExtendedDeltaFiltration.orderVector, hli, hlj] using h
    obtain ⟨W_Q, hWQ_card, hWQ_cls⟩ := ih hr_lin hr_ext S_Q hSQ_len' hSQ_desc
    obtain ⟨eK⟩ : Nonempty (↥K ≃ₗ[R] (S.indexType ⟨0, hSpos⟩ →₀ H.Δ (S.label ⟨0, hSpos⟩))) := by
      obtain ⟨φ⟩ := S.stepIso ⟨0, hSpos⟩
      have hcomap : Submodule.comap (S.submod (⟨0, hSpos⟩ : Fin S.length).succ).subtype
          (S.submod (⟨0, hSpos⟩ : Fin S.length).castSucc) = ⊥ := by
        rw [show (⟨0, hSpos⟩ : Fin S.length).castSucc = 0 from rfl, S.submod_zero,
          Submodule.comap_bot, Submodule.ker_subtype]
      exact ⟨((Submodule.quotEquivOfEqBot _ rfl).symm.trans
        (Submodule.quotEquivOfEq _ _ hcomap).symm).trans φ⟩
    have hbot_lt_K : ⊥ < K := by rw [← S.submod_zero]; exact S.strictMono ⟨0, hSpos⟩
    have hidx0 : Nonempty (S.indexType ⟨0, hSpos⟩) := slim_indexType_nonempty H S ⟨0, hSpos⟩
    by_cases hcase : W_Q.length = 0 ∨
        ∃ hpos : 0 < W_Q.length, W_Q.classLabel ⟨0, hpos⟩ ≠ S.orderVector H ⟨0, hSpos⟩
    · have hlt_head : ∀ hpos : 0 < W_Q.length,
          r (W_Q.classLabel ⟨0, hpos⟩) (S.orderVector H ⟨0, hSpos⟩) ∧
            S.orderVector H ⟨0, hSpos⟩ ≠ W_Q.classLabel ⟨0, hpos⟩ := by
        intro hpos
        obtain ⟨j, hj⟩ := hWQ_cls ⟨0, hpos⟩
        obtain ⟨hj_lt, hlj⟩ := hSQ_lbl j
        have hle : r (W_Q.classLabel ⟨0, hpos⟩) (S.orderVector H ⟨0, hSpos⟩) := by
          rw [hj]
          have hdesc0 := hdesc ⟨0, hSpos⟩ ⟨j + 1, hj_lt⟩ (Fin.le_def.mpr (by simp))
          simpa [SlimExtendedDeltaFiltration.orderVector, hlj] using hdesc0
        exact ⟨hle, Ne.symm (hcase.elim (fun h0 ↦ by omega) (fun ⟨_, hne⟩ ↦ hne))⟩
      let newSub : Fin (W_Q.length + 1 + 1) → Submodule R M :=
        Fin.cons (⊥ : Submodule R M) fun k ↦ (W_Q.submod k).comap g
      let newCls : Fin (W_Q.length + 1) → Antisymmetrization Ω (· ≤ ·) :=
        Fin.cons (S.orderVector H ⟨0, hSpos⟩) W_Q.classLabel
      let newSupp : Fin (W_Q.length + 1) → Finset Ω :=
        Fin.cons ({S.label ⟨0, hSpos⟩} : Finset Ω) W_Q.support
      let newIdx : Fin (W_Q.length + 1) → Ω → Type v :=
        Fin.cons (fun ω ↦ if ω = S.label ⟨0, hSpos⟩ then S.indexType ⟨0, hSpos⟩
          else PEmpty.{v + 1}) W_Q.indexType
      let W : OrderedExtendedDeltaFiltration H r M :=
        { length := W_Q.length + 1
          submod := newSub
          submod_zero := rfl
          submod_last := by
            change (W_Q.submod (Fin.last W_Q.length)).comap g = ⊤
            rw [W_Q.submod_last, Submodule.comap_top]
          strictMono := fun k ↦ by
            induction k using Fin.cases with
            | zero =>
              change ⊥ < (W_Q.submod 0).comap g
              rw [W_Q.submod_zero, Submodule.comap_bot, Submodule.ker_mkQ]; exact hbot_lt_K
            | succ k =>
              exact Submodule.comap_strictMono_of_surjective K.mkQ_surjective (W_Q.strictMono k)
          classLabel := newCls
          strictAntiClass := fun i j hij ↦ by
            induction j using Fin.cases with
            | zero => exact absurd hij (Fin.not_lt_zero i)
            | succ j =>
              induction i using Fin.cases with
              | zero =>
                have hpos0 : 0 < W_Q.length := j.pos
                obtain ⟨h0le, h0ne⟩ := hlt_head hpos0
                by_cases hj0 : (j : ℕ) = 0
                · rw [show j = ⟨0, hpos0⟩ from Fin.ext hj0]; exact ⟨h0le, h0ne⟩
                · obtain ⟨hjle, hjne⟩ := W_Q.strictAntiClass
                    (show (⟨0, hpos0⟩ : Fin W_Q.length) < j from
                      Fin.lt_def.mpr (Nat.pos_of_ne_zero hj0))
                  refine ⟨hr_lin.trans _ _ _ hjle h0le, fun heq ↦ ?_⟩
                  change S.orderVector H ⟨0, hSpos⟩ = W_Q.classLabel j at heq
                  exact hjne (hr_lin.antisymm _ _ (heq ▸ h0le) hjle)
              | succ i => exact W_Q.strictAntiClass (Fin.succ_lt_succ_iff.mp hij)
          support := newSupp
          support_nonempty := fun k ↦ by
            induction k using Fin.cases with
            | zero => exact ⟨S.label ⟨0, hSpos⟩, Finset.mem_singleton_self _⟩
            | succ k => exact W_Q.support_nonempty k
          support_class := fun k ↦ by
            induction k using Fin.cases with
            | zero =>
              intro ω hω
              change ω ∈ ({S.label ⟨0, hSpos⟩} : Finset Ω) at hω
              rw [Finset.mem_singleton] at hω; subst hω; rfl
            | succ k => exact W_Q.support_class k
          indexType := newIdx
          indexType_nonempty := fun k ↦ by
            induction k using Fin.cases with
            | zero =>
              intro ω hω
              change ω ∈ ({S.label ⟨0, hSpos⟩} : Finset Ω) at hω
              rw [Finset.mem_singleton] at hω; subst hω; simpa [newIdx] using hidx0
            | succ k => exact W_Q.indexType_nonempty k
          stepIso := fun k ↦ by
            induction k using Fin.cases with
            | zero =>
              have hbot0 : Submodule.comap (newSub 1).subtype (newSub 0) = ⊥ := by
                change Submodule.comap (newSub 1).subtype ⊥ = ⊥
                rw [Submodule.comap_bot, Submodule.ker_subtype]
              have hK1 : newSub 1 = K := by
                change (W_Q.submod 0).comap g = K
                rw [W_Q.submod_zero, Submodule.comap_bot, Submodule.ker_mkQ]
              have eQuot := (Submodule.quotEquivOfEq _ ⊥ hbot0).trans
                ((Submodule.quotEquivOfEqBot _ rfl).trans (LinearEquiv.ofEq _ _ hK1))
              let ω₀ : ({S.label ⟨0, hSpos⟩} : Finset Ω) :=
                ⟨S.label ⟨0, hSpos⟩, Finset.mem_singleton_self _⟩
              let E (ω : ({S.label ⟨0, hSpos⟩} : Finset Ω)) := newIdx 0 ω.1 →₀ H.Δ ω.1
              let castF : (S.indexType ⟨0, hSpos⟩ →₀ H.Δ (S.label ⟨0, hSpos⟩)) ≃ₗ[R] E ω₀ :=
                Finsupp.domLCongr (Equiv.cast (by simp [newIdx, ω₀]))
              let eqv : (S.indexType ⟨0, hSpos⟩ →₀ H.Δ (S.label ⟨0, hSpos⟩)) ≃ₗ[R]
                  ⨁ ω : ({S.label ⟨0, hSpos⟩} : Finset Ω), E ω :=
                { toFun := fun f ↦ DirectSum.lof R _ E ω₀ (castF f)
                  invFun := fun f ↦ castF.symm (DirectSum.component R _ E ω₀ f)
                  left_inv := fun f ↦ by simp
                  right_inv := fun f ↦ by
                    ext ω x
                    have hω : ω = ω₀ := Subtype.ext (Finset.mem_singleton.mp ω.2)
                    subst hω; simp only [DirectSum.lof_apply, LinearEquiv.apply_symm_apply]; rfl
                  map_add' := fun _ _ ↦ by simp
                  map_smul' := fun _ _ ↦ by simp }
              exact ⟨eQuot.trans (eK.trans eqv)⟩
            | succ k =>
              obtain ⟨φ⟩ := W_Q.stepIso k
              exact ⟨(LinearMap.comapSubquotientEquivOfSurjective g K.mkQ_surjective
                (W_Q.submod k.castSucc) (W_Q.submod k.succ)).trans φ⟩ }
      refine ⟨W, fun ω ↦ ?_, fun k ↦ ?_⟩
      · rw [hSQ_card, ← hWQ_card, W.cardinality_eq_sum, W_Q.cardinality_eq_sum]
        dsimp only [W]
        rw [Fin.sum_univ_succ]
        congr 1
        by_cases hω : S.label ⟨0, hSpos⟩ = ω
        · subst hω; simp [newSupp, newIdx]
        · simp [newSupp, hω, Ne.symm hω]
      · induction k using Fin.cases with
        | zero => exact ⟨⟨0, hSpos⟩, rfl⟩
        | succ k =>
          obtain ⟨j, hj⟩ := hWQ_cls k
          obtain ⟨hj_lt, hlj⟩ := hSQ_lbl j
          refine ⟨⟨j + 1, hj_lt⟩, ?_⟩
          change W_Q.classLabel k = _
          rw [hj]; simp [SlimExtendedDeltaFiltration.orderVector, hlj]
    · have hWQ_pos : 0 < W_Q.length := by
        by_contra h; exact hcase (Or.inl (Nat.eq_zero_of_not_pos h))
      have hcls0 : W_Q.classLabel ⟨0, hWQ_pos⟩ = S.orderVector H ⟨0, hSpos⟩ := by
        by_contra hne; exact hcase (Or.inr ⟨hWQ_pos, hne⟩)
      let N : Submodule R M := (W_Q.submod ⟨1, by omega⟩).comap g
      have hKN : K < N := by
        have h1 : K = (W_Q.submod 0).comap g := by
          rw [W_Q.submod_zero, Submodule.comap_bot, Submodule.ker_mkQ]
        rw [h1]
        exact Submodule.comap_strictMono_of_surjective
          K.mkQ_surjective (W_Q.strictMono ⟨0, hWQ_pos⟩)
      have hN_quot_equiv :
          (↥N ⧸ Submodule.comap N.subtype K) ≃ₗ[R] ↥(W_Q.submod ⟨1, by omega⟩) := by
        let qN : ↥N →ₗ[R] ↥(W_Q.submod ⟨1, by omega⟩) :=
          (g.comp N.subtype).codRestrict (W_Q.submod ⟨1, by omega⟩) fun x ↦ x.2
        have hqN_surj : Function.Surjective qN := by
          rintro ⟨q, hq⟩; obtain ⟨m, rfl⟩ := K.mkQ_surjective q; exact ⟨⟨m, hq⟩, Subtype.ext rfl⟩
        have hqN_ker : LinearMap.ker qN = Submodule.comap N.subtype K := by
          ext x; exact Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero K)
        exact (Submodule.quotEquivOfEq _ _ hqN_ker.symm).trans
          (LinearMap.quotKerEquivOfSurjective _ hqN_surj)
      obtain ⟨eWQ0⟩ := W_Q.firstStep_equiv hWQ_pos
      let eQuot := hN_quot_equiv.trans eWQ0
      have hExtΔ : ∀ ω ∈ W_Q.support ⟨0, hWQ_pos⟩, Subsingleton
          (Ext.{v} (ModuleCat.of R (H.Δ ω)) (ModuleCat.of R (H.Δ (S.label ⟨0, hSpos⟩))) 1) := by
        intro ω hω
        have hle : r (toAntisymmetrization (· ≤ ·) (S.label ⟨0, hSpos⟩))
            (toAntisymmetrization (· ≤ ·) ω) := by
          rw [W_Q.support_class ⟨0, hWQ_pos⟩ ω hω, hcls0]; exact hr_lin.refl _
        exact subsingleton_of_forall_eq 0 fun e ↦ H.ext_eq_zero_of_le hr_lin hr_ext hle e
      have hExt : Subsingleton
          (Ext.{v} (ModuleCat.of R (↥N ⧸ Submodule.comap N.subtype K)) (ModuleCat.of R ↥K) 1) := by
        have : Small.{v} (↥(W_Q.support ⟨0, hWQ_pos⟩)) := small_of_finite
        exact subsingleton_ext_one_of_equiv_blockDirectSum
          (fun ω : W_Q.support ⟨0, hWQ_pos⟩ ↦ W_Q.indexType ⟨0, hWQ_pos⟩ ω.1)
          (fun _ : PUnit.{1} ↦ S.indexType ⟨0, hSpos⟩)
          (fun ω : W_Q.support ⟨0, hWQ_pos⟩ ↦ H.Δ ω.1)
          (fun _ : PUnit.{1} ↦ H.Δ (S.label ⟨0, hSpos⟩))
          eQuot (eK.trans (DirectSum.lid R _ PUnit.{1}).symm) fun ω _ ↦ hExtΔ ω.1 ω.2
      let eK_in_N : ↥(Submodule.comap N.subtype K) ≃ₗ[R] ↥K := comapSubmoduleLEquiv hKN.le
      have hExtN : Subsingleton (Ext.{v} (ModuleCat.of R (↥N ⧸ Submodule.comap N.subtype K))
          (ModuleCat.of R (Submodule.comap N.subtype K)) 1) :=
        (TauCeti.extAddEquivOfIso (Iso.refl (ModuleCat.of R (↥N ⧸ Submodule.comap N.subtype K)))
          eK_in_N.toModuleIso 1).subsingleton_congr.mpr hExt
      obtain ⟨Mbar, hCompl⟩ := exists_isCompl_of_ext_eq_zero (Submodule.comap N.subtype K) hExtN
      let eN_prod := (Submodule.prodEquivOfIsCompl _ Mbar hCompl).symm.trans
        ((eK_in_N.trans eK).prodCongr
          ((Submodule.quotientEquivOfIsCompl _ Mbar hCompl).symm.trans eQuot))
      let s₀ : Finset Ω := insert (S.label ⟨0, hSpos⟩) (W_Q.support ⟨0, hWQ_pos⟩)
      let I₀ : Ω → Type v := fun ω ↦
        if ω = S.label ⟨0, hSpos⟩ then
          if S.label ⟨0, hSpos⟩ ∈ W_Q.support ⟨0, hWQ_pos⟩ then
            S.indexType ⟨0, hSpos⟩ ⊕ W_Q.indexType ⟨0, hWQ_pos⟩ (S.label ⟨0, hSpos⟩)
          else S.indexType ⟨0, hSpos⟩
        else W_Q.indexType ⟨0, hWQ_pos⟩ ω
      let eN_block := eN_prod.trans
        (blockDirectSumProdEquivInsert H.Δ (W_Q.support ⟨0, hWQ_pos⟩) (W_Q.indexType ⟨0, hWQ_pos⟩)
          (S.label ⟨0, hSpos⟩) (S.indexType ⟨0, hSpos⟩))
      let newSub : Fin (W_Q.length + 1) → Submodule R M := fun k ↦
        if k = 0 then ⊥ else (W_Q.submod k).comap g
      let newSupp : Fin W_Q.length → Finset Ω := fun k ↦
        if k = ⟨0, hWQ_pos⟩ then s₀ else W_Q.support k
      let newIdx : Fin W_Q.length → Ω → Type v := fun k ↦
        if k = ⟨0, hWQ_pos⟩ then I₀ else W_Q.indexType k
      let W : OrderedExtendedDeltaFiltration H r M :=
        { length := W_Q.length
          submod := newSub
          submod_zero := ite_eq_left rfl
          submod_last := by
            have hne : Fin.last W_Q.length ≠ 0 := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp only [newSub, hne, ↓reduceIte]; rw [W_Q.submod_last, Submodule.comap_top]
          strictMono := fun k ↦ by
            by_cases hk : (k : ℕ) = 0
            · have hk0 : k = ⟨0, hWQ_pos⟩ := Fin.ext hk; subst hk0
              have h0 : newSub (⟨0, hWQ_pos⟩ : Fin W_Q.length).castSucc = ⊥ := ite_eq_left rfl
              have h1 : newSub (⟨0, hWQ_pos⟩ : Fin W_Q.length).succ = N := by
                simp only [newSub, Fin.succ_ne_zero, ↓reduceIte]; rfl
              rw [h0, h1]; exact hbot_lt_K.trans hKN
            · have hne0 : k.castSucc ≠ 0 := fun h ↦ hk (congrArg Fin.val h)
              simp only [newSub, hne0, Fin.succ_ne_zero k, ↓reduceIte]
              exact Submodule.comap_strictMono_of_surjective K.mkQ_surjective (W_Q.strictMono k)
          classLabel := W_Q.classLabel
          strictAntiClass := W_Q.strictAntiClass
          support := newSupp
          support_nonempty := fun k ↦ by
            by_cases hk : k = ⟨0, hWQ_pos⟩
            · subst hk; simp [newSupp, s₀]
            · simp [newSupp, hk, W_Q.support_nonempty k]
          support_class := fun k ↦ by
            by_cases hk : k = ⟨0, hWQ_pos⟩
            · subst hk; intro ω hω
              simp only [newSupp, ↓reduceIte, s₀, Finset.mem_insert] at hω
              rcases hω with rfl | hω'
              · exact hcls0.symm
              · exact W_Q.support_class ⟨0, hWQ_pos⟩ ω hω'
            · dsimp only [newSupp]; rw [ite_eq_right hk]; exact W_Q.support_class k
          indexType := newIdx
          indexType_nonempty := fun k ↦ by
            by_cases hk : k = ⟨0, hWQ_pos⟩
            · subst hk; intro ω hω
              simp only [newSupp, ↓reduceIte, s₀, Finset.mem_insert] at hω
              simp only [newIdx, ↓reduceIte, I₀]
              split_ifs with heq hmem
              · exact ⟨Sum.inl hidx0.some⟩
              · exact hidx0
              · exact W_Q.indexType_nonempty ⟨0, hWQ_pos⟩ ω (hω.resolve_left heq)
            · dsimp only [newIdx, newSupp]
              rw [ite_eq_right hk, ite_eq_right hk]
              exact W_Q.indexType_nonempty k
          stepIso := fun k ↦ by
            by_cases hk : k = ⟨0, hWQ_pos⟩
            · have h0 : newSub k.castSucc = ⊥ := ite_eq_left (by rw [hk]; rfl)
              have h1 : newSub k.succ = N := by
                dsimp only [newSub]; rw [ite_eq_right (Fin.succ_ne_zero k), hk]; rfl
              have eQuotN := (Submodule.subquotientEquivOfEq _ _ ⊥ N h0 h1).trans
                ((Submodule.quotEquivOfEq _ ⊥
                    (by rw [Submodule.comap_bot, Submodule.ker_subtype])).trans
                  (Submodule.quotEquivOfEqBot _ rfl))
              exact ⟨eQuotN.trans (eN_block.trans
                (blockDirectSumOfEq H.Δ (s₁ := s₀) (s₂ := newSupp k)
                  (I₁ := I₀) (I₂ := newIdx k) (ite_eq_left hk).symm (ite_eq_left hk).symm))⟩
            · have hne0 : k.castSucc ≠ 0 :=
                fun h ↦ hk (Fin.ext (by simpa using congrArg Fin.val h))
              have h0 : newSub k.castSucc = (W_Q.submod k.castSucc).comap g := by
                simp [newSub, hne0]
              have h1 : newSub k.succ = (W_Q.submod k.succ).comap g := by
                simp [newSub, Fin.succ_ne_zero k]
              obtain ⟨φ⟩ := W_Q.stepIso k
              have eStep := (Submodule.subquotientEquivOfEq _ _ _ _ h0 h1).trans
                ((LinearMap.comapSubquotientEquivOfSurjective g K.mkQ_surjective
                  (W_Q.submod k.castSucc) (W_Q.submod k.succ)).trans φ)
              exact ⟨eStep.trans
                (blockDirectSumOfEq H.Δ (s₁ := W_Q.support k) (s₂ := newSupp k)
                  (I₁ := W_Q.indexType k) (I₂ := newIdx k)
                  (ite_eq_right hk).symm (ite_eq_right hk).symm)⟩ }
      refine ⟨W, fun ω ↦ ?_, fun k ↦ ?_⟩
      · have hWQ_len : W_Q.length = (W_Q.length - 1) + 1 := (Nat.sub_add_cancel hWQ_pos).symm
        let eCast : Fin ((W_Q.length - 1) + 1) ≃ Fin W_Q.length :=
          (Fin.castOrderIso hWQ_len.symm).toEquiv
        have hsum : ∀ (f : Fin W_Q.length → Cardinal.{v}),
            (∑ k : Fin W_Q.length, f k) = f ⟨0, hWQ_pos⟩ +
              ∑ k : Fin (W_Q.length - 1), f (eCast k.succ) := fun f ↦
          (Equiv.sum_comp eCast f).symm.trans (Fin.sum_univ_succ (fun i ↦ f (eCast i)))
        rw [hSQ_card, ← hWQ_card, W.cardinality_eq_sum, W_Q.cardinality_eq_sum]
        dsimp only [W]
        change (∑ k : Fin W_Q.length,
            (let _ := Classical.propDecidable;
              if ω ∈ newSupp k then Cardinal.mk (newIdx k ω) else 0)) =
          (let _ := Classical.propDecidable;
            if S.label ⟨0, hSpos⟩ = ω then Cardinal.mk (S.indexType ⟨0, hSpos⟩) else 0) +
          ∑ k : Fin W_Q.length,
            (let _ := Classical.propDecidable;
              if ω ∈ W_Q.support k then Cardinal.mk (W_Q.indexType k ω) else 0)
        rw [hsum _, hsum _]
        have htail :
            (∑ k : Fin (W_Q.length - 1),
              (let _ := Classical.propDecidable;
                if ω ∈ newSupp (eCast k.succ) then
                  Cardinal.mk (newIdx (eCast k.succ) ω) else 0)) =
            ∑ k : Fin (W_Q.length - 1),
              (let _ := Classical.propDecidable;
                if ω ∈ W_Q.support (eCast k.succ) then
                  Cardinal.mk (W_Q.indexType (eCast k.succ) ω) else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hne : eCast k.succ ≠ ⟨0, hWQ_pos⟩ := by
            intro h; have := congrArg Fin.val h; simp [eCast] at this
          simp [newSupp, newIdx, hne]
        rw [htail, ← add_assoc]
        congr 1
        simp only [newSupp, newIdx, ↓reduceIte, s₀, I₀]
        by_cases heq : S.label ⟨0, hSpos⟩ = ω
        · subst heq
          by_cases hmem : S.label ⟨0, hSpos⟩ ∈ W_Q.support ⟨0, hWQ_pos⟩
          · simp [hmem, Cardinal.mk_sum]
          · simp [hmem, add_zero]
        · have hmem_iff : ω ∈ insert (S.label ⟨0, hSpos⟩) (W_Q.support ⟨0, hWQ_pos⟩) ↔
              ω ∈ W_Q.support ⟨0, hWQ_pos⟩ := by simp [Ne.symm heq]
          simp [hmem_iff, heq, Ne.symm heq]
      · obtain ⟨j, hj⟩ := hWQ_cls k
        obtain ⟨hj_lt, hlj⟩ := hSQ_lbl j
        exact ⟨⟨j + 1, hj_lt⟩, by simpa [SlimExtendedDeltaFiltration.orderVector, hlj] using hj⟩

/-- Every slim `widetilde{Δ}`-filtration can be arranged and merged into an ordered
`widetilde{Δ}`-filtration preserving all cardinalities `ℓ_ω`. -/
theorem SlimExtendedDeltaFiltration.exists_ordered {M : Type v} [AddCommGroup M] [Module R M]
    {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    (S : SlimExtendedDeltaFiltration H M) :
    ∃ W : OrderedExtendedDeltaFiltration H r M,
      ∀ ω : Ω, W.cardinality H ω = S.cardinality H ω := by
  obtain ⟨S', _, hcard, hdesc⟩ := S.exists_descending H hr_lin hr_ext
  obtain ⟨W, hWcard, _⟩ := exists_ordered_of_descending H S'.length hr_lin hr_ext S' rfl hdesc
  exact ⟨W, fun ω ↦ (hWcard ω).trans (hcard ω)⟩

end OrderedFiltration

section RestrictedAndSlices

variable {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
variable (H : HomologicalSystem.{u, v, w} R Ω)
variable {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}

/-- Downward-induction form of the morphism restriction lemma: if every step of `W'` from `c`
upwards has class strictly below `W.classLabel 0`, then any `f : W.submod 1 →ₗ[R] N` has range
contained in `W'.submod c`. -/
theorem OrderedExtendedDeltaFiltration.range_le_of_lt_classLabel
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    (W : OrderedExtendedDeltaFiltration H r M) (hW : 0 < W.length)
    (W' : OrderedExtendedDeltaFiltration H r N)
    (f : W.submod ⟨1, by omega⟩ →ₗ[R] N) (c : Fin (W'.length + 1))
    (hc : ∀ k : Fin W'.length, (c : ℕ) ≤ (k : ℕ) →
      r (W'.classLabel k) (W.classLabel ⟨0, hW⟩) ∧
        W'.classLabel k ≠ W.classLabel ⟨0, hW⟩) :
    LinearMap.range f ≤ W'.submod c := by
  classical
  have aux : ∀ (m : ℕ) (c : Fin (W'.length + 1)), W'.length - (c : ℕ) = m →
      (∀ k : Fin W'.length, (c : ℕ) ≤ (k : ℕ) →
        r (W'.classLabel k) (W.classLabel ⟨0, hW⟩) ∧
          W'.classLabel k ≠ W.classLabel ⟨0, hW⟩) →
      LinearMap.range f ≤ W'.submod c := by
    intro m
    induction m with
    | zero =>
      intro c hcm _
      rw [show c = Fin.last W'.length from Fin.ext (by simp; omega), W'.submod_last]
      exact le_top
    | succ m ih =>
      intro c hcm hc_lt
      have hclt : (c : ℕ) < W'.length := by omega
      let k : Fin W'.length := ⟨c, hclt⟩
      have hIH : LinearMap.range f ≤ W'.submod k.succ :=
        ih k.succ (by simp [k]; omega) fun j hj ↦ hc_lt j (by simp [k] at hj; omega)
      let f' := f.codRestrict (W'.submod k.succ) fun x ↦ hIH ⟨x, rfl⟩
      let Q' := ↥(W'.submod k.succ) ⧸
        Submodule.comap (W'.submod k.succ).subtype (W'.submod k.castSucc)
      let q := (Submodule.comap (W'.submod k.succ).subtype (W'.submod k.castSucc)).mkQ
      obtain ⟨eW⟩ := W.firstStep_equiv hW
      obtain ⟨eW'⟩ := W'.stepIso k
      have hHomΔ : ∀ (ω₁ : W.support ⟨0, hW⟩) (ω₂ : W'.support k),
          Subsingleton (H.Δ ω₁.1 →ₗ[R] H.Δ ω₂.1) := fun ω₁ ω₂ ↦
        subsingleton_of_forall_eq 0 fun φ ↦ by
          obtain ⟨hle, hne⟩ := hc_lt k le_rfl
          have h1 := W.support_class ⟨0, hW⟩ ω₁.1 ω₁.2
          have h2 := W'.support_class k ω₂.1 ω₂.2
          refine H.hom_eq_zero_of_lt hr_ext ?_ φ
          rw [h1, h2]
          exact ⟨hle, fun hrev ↦ hne (hr_lin.antisymm _ _ hle hrev)⟩
      have hHomQ := subsingleton_hom_of_equiv_blockDirectSum
        (fun ω : W.support ⟨0, hW⟩ ↦ W.indexType ⟨0, hW⟩ ω.1)
        (fun ω' : W'.support k ↦ W'.indexType k ω'.1)
        (fun ω : W.support ⟨0, hW⟩ ↦ H.Δ ω.1)
        (fun ω' : W'.support k ↦ H.Δ ω'.1) eW eW' hHomΔ
      have hcomp0 : q.comp f' = 0 := @Subsingleton.elim _ hHomQ (q.comp f') 0
      rintro _ ⟨x, rfl⟩
      have hx_mem : f' x ∈ Submodule.comap (W'.submod k.succ).subtype (W'.submod k.castSucc) :=
        (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hcomp0 x)
      rw [show (c : Fin (W'.length + 1)) = k.castSucc from Fin.ext rfl]
      exact hx_mem
  exact aux (W'.length - (c : ℕ)) c rfl hc

/-- Vanishing part of the restriction lemma: if `W'.length = 0` or `u'_b ≺ u_a`, then every
morphism `f : W.submod 1 →ₗ[R] N` is zero. -/
theorem OrderedExtendedDeltaFiltration.eq_zero_of_lt_first
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    (W : OrderedExtendedDeltaFiltration H r M) (hW : 0 < W.length)
    (W' : OrderedExtendedDeltaFiltration H r N)
    (hlt : W'.length = 0 ∨ ∃ hW' : 0 < W'.length,
      r (W'.classLabel ⟨0, hW'⟩) (W.classLabel ⟨0, hW⟩) ∧
        W'.classLabel ⟨0, hW'⟩ ≠ W.classLabel ⟨0, hW⟩)
    (f : W.submod ⟨1, by omega⟩ →ₗ[R] N) : f = 0 := by
  have hle : LinearMap.range f ≤ W'.submod 0 := by
    refine W.range_le_of_lt_classLabel H hr_lin hr_ext hW W' f 0 fun k _ ↦ ?_
    rcases hlt with h0 | ⟨hW', h0le, h0ne⟩
    · exact (Nat.not_lt_zero k.1 (h0 ▸ k.isLt)).elim
    · by_cases hk : (k : ℕ) = 0
      · rw [show k = ⟨0, hW'⟩ from Fin.ext hk]; exact ⟨h0le, h0ne⟩
      · obtain ⟨hle_k, hne_k⟩ := W'.strictAntiClass
          (show (⟨0, hW'⟩ : Fin W'.length) < k from Fin.lt_def.mpr (Nat.pos_of_ne_zero hk))
        exact ⟨hr_lin.trans _ _ _ hle_k h0le,
          fun heq ↦ hne_k (hr_lin.antisymm _ _ (heq ▸ h0le) hle_k)⟩
  rw [W'.submod_zero, le_bot_iff, LinearMap.range_eq_bot] at hle
  exact hle

/-- Range-restriction part: if `f : W.submod 1 →ₗ[R] N` is nonzero, then there exists a largest
index `c : Fin W'.length` (corresponding to the first element `u'_c` in `{u'_1, …, u'_b}` with
`u_a ⪯ u'_c`) such that `LinearMap.range f ≤ W'.submod c.succ`. -/
theorem OrderedExtendedDeltaFiltration.restricted_of_range_ne_bot
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    (W : OrderedExtendedDeltaFiltration H r M) (hW : 0 < W.length)
    (W' : OrderedExtendedDeltaFiltration H r N)
    (f : W.submod ⟨1, by omega⟩ →ₗ[R] N) (hf : LinearMap.range f ≠ ⊥) :
    0 < W'.length ∧ ∃ c : Fin W'.length,
      r (W.classLabel ⟨0, hW⟩) (W'.classLabel c) ∧
      (∀ j : Fin W'.length, c < j →
        r (W'.classLabel j) (W.classLabel ⟨0, hW⟩) ∧
          W'.classLabel j ≠ W.classLabel ⟨0, hW⟩) ∧
      LinearMap.range f ≤ W'.submod c.succ := by
  classical
  have hW' : 0 < W'.length := by
    by_contra h0
    exact hf (LinearMap.range_eq_bot.mpr
      (W.eq_zero_of_lt_first H hr_lin hr_ext hW W' (Or.inl (Nat.eq_zero_of_not_pos h0)) f))
  let S : Finset (Fin W'.length) :=
    Finset.univ.filter fun k : Fin W'.length ↦ r (W.classLabel ⟨0, hW⟩) (W'.classLabel k)
  have h0_mem : ⟨0, hW'⟩ ∈ S := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hnot
    exact hf (LinearMap.range_eq_bot.mpr (W.eq_zero_of_lt_first H hr_lin hr_ext hW W'
      (Or.inr ⟨hW', (hr_lin.total _ _).resolve_left hnot,
        fun heq ↦ hnot (heq ▸ hr_lin.refl _)⟩) f))
  have hS_ne : S.Nonempty := ⟨⟨0, hW'⟩, h0_mem⟩
  let c : Fin W'.length := S.max' hS_ne
  have hc_mem : c ∈ S := Finset.max'_mem S hS_ne
  rw [Finset.mem_filter] at hc_mem
  have htail : ∀ j : Fin W'.length, c < j →
      r (W'.classLabel j) (W.classLabel ⟨0, hW⟩) ∧
        W'.classLabel j ≠ W.classLabel ⟨0, hW⟩ := fun j hcj ↦ by
    have hj_not : j ∉ S := fun hj_mem ↦ not_lt_of_ge (Finset.le_max' S j hj_mem) hcj
    rw [Finset.mem_filter] at hj_not
    have hnot : ¬ r (W.classLabel ⟨0, hW⟩) (W'.classLabel j) :=
      fun h ↦ hj_not ⟨Finset.mem_univ _, h⟩
    exact ⟨(hr_lin.total _ _).resolve_left hnot, fun heq ↦ hnot (heq ▸ hr_lin.refl _)⟩
  exact ⟨hW', c, hc_mem.2, htail,
    W.range_le_of_lt_classLabel H hr_lin hr_ext hW W' f c.succ fun k hk ↦
      htail k (Fin.lt_def.mpr (Nat.lt_of_succ_le hk))⟩

/-- Self-application of the restriction lemma: every linear map `W.submod 1 →ₗ[R] M` has range
contained in `W.submod 1`. -/
theorem OrderedExtendedDeltaFiltration.range_le_first_self
    {M : Type v} [AddCommGroup M] [Module R M]
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    (W : OrderedExtendedDeltaFiltration H r M) (hW : 0 < W.length)
    (f : W.submod ⟨1, by omega⟩ →ₗ[R] M) :
    LinearMap.range f ≤ W.submod ⟨1, by omega⟩ := by
  refine W.range_le_of_lt_classLabel H hr_lin hr_ext hW W f ⟨1, by omega⟩ fun k hk ↦ ?_
  obtain ⟨hle, hne⟩ := W.strictAntiClass
    (show (⟨0, hW⟩ : Fin W.length) < k from Fin.lt_def.mpr hk)
  exact ⟨hle, hne.symm⟩

/-- Every module in `widetilde{ℱ}(Δ)` admits an ordered `widetilde{Δ}`-filtration for any linear
extension `r` of `≤`. -/
theorem IsExtendedDeltaFiltered.exists_ordered
    {M : Type v} [AddCommGroup M] [Module R M]
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    (hM : IsExtendedDeltaFiltered H M) :
    Nonempty (OrderedExtendedDeltaFiltration H r M) := by
  obtain ⟨F⟩ := hM
  obtain ⟨S, _⟩ := F.exists_slim H
  obtain ⟨W, _⟩ := S.exists_ordered H hr_lin hr_ext
  exact ⟨W⟩

/-- Uniqueness of ordered `widetilde{Δ}`-filtrations: any two ordered filtrations of `M` for `r`
have the same length, identical class labels, and identical submodule chains. -/
theorem OrderedExtendedDeltaFiltration.unique
    {M : Type v} [AddCommGroup M] [Module R M]
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    (W₁ W₂ : OrderedExtendedDeltaFiltration H r M) :
    ∃ heq_len : W₁.length = W₂.length,
      (∀ k : Fin W₁.length, W₁.classLabel k = W₂.classLabel (Fin.cast heq_len k)) ∧
      (∀ k : Fin (W₁.length + 1),
        W₁.submod k = W₂.submod (Fin.cast (congrArg (· + 1) heq_len) k)) := by
  have aux : ∀ (n : ℕ) {N : Type v} [AddCommGroup N] [Module R N]
      (U₁ U₂ : OrderedExtendedDeltaFiltration H r N), U₁.length = n →
      ∃ heq_len : U₁.length = U₂.length,
        (∀ k : Fin U₁.length, U₁.classLabel k = U₂.classLabel (Fin.cast heq_len k)) ∧
        (∀ k : Fin (U₁.length + 1),
          U₁.submod k = U₂.submod (Fin.cast (congrArg (· + 1) heq_len) k)) := by
    intro n
    induction n with
    | zero =>
      intro N _ _ U₁ U₂ h1
      have hbot : (⊥ : Submodule R N) = ⊤ := by
        rw [← U₁.submod_zero, ← U₁.submod_last]; congr 1; ext; simp [h1]
      have : Subsingleton (⊤ : Submodule R N) := by rw [← hbot]; infer_instance
      have : Subsingleton N := (Submodule.topEquiv (R := R) (M := N)).symm.subsingleton
      have h2 : U₂.length = 0 := U₂.length_eq_zero_of_subsingleton
      refine ⟨h1.trans h2.symm, fun k ↦ (Nat.not_lt_zero k.1 (h1 ▸ k.isLt)).elim, fun k ↦ ?_⟩
      rw [show k = 0 from Fin.ext (by omega), U₁.submod_zero]
      exact U₂.submod_zero.symm.trans (congrArg U₂.submod (Fin.ext (by simp)))
    | succ n ih =>
      intro N _ _ U₁ U₂ h1
      have h1pos : 0 < U₁.length := by omega
      have hlt1 : ⊥ < U₁.submod ⟨1, Nat.succ_lt_succ h1pos⟩ := by
        rw [← U₁.submod_zero]; exact U₁.strictMono ⟨0, h1pos⟩
      have hnt1 : Nontrivial ↥(U₁.submod ⟨1, Nat.succ_lt_succ h1pos⟩) :=
        Submodule.nontrivial_iff_ne_bot.mpr hlt1.ne'
      have hnt : Nontrivial N := by
        obtain ⟨x, hx⟩ := exists_ne (0 : ↥(U₁.submod ⟨1, Nat.succ_lt_succ h1pos⟩))
        exact nontrivial_of_ne x.1 0 fun h0 ↦ hx (Subtype.ext h0)
      have h2pos : 0 < U₂.length := U₂.length_pos
      have hlt2 : ⊥ < U₂.submod ⟨1, by omega⟩ := by
        rw [← U₂.submod_zero]; exact U₂.strictMono ⟨0, h2pos⟩
      let ι₁ := (U₁.submod ⟨1, by omega⟩).subtype
      let ι₂ := (U₂.submod ⟨1, by omega⟩).subtype
      have hne1 : LinearMap.range ι₁ ≠ ⊥ := by rw [Submodule.range_subtype]; exact hlt1.ne'
      have hne2 : LinearMap.range ι₂ ≠ ⊥ := by rw [Submodule.range_subtype]; exact hlt2.ne'
      obtain ⟨_, c₂, hc₂, _, _⟩ :=
        U₁.restricted_of_range_ne_bot H hr_lin hr_ext h1pos U₂ ι₁ hne1
      obtain ⟨_, c₁, hc₁, _, _⟩ :=
        U₂.restricted_of_range_ne_bot H hr_lin hr_ext h2pos U₁ ι₂ hne2
      have hle12 : r (U₁.classLabel ⟨0, h1pos⟩) (U₂.classLabel ⟨0, h2pos⟩) := by
        by_cases hc : (c₂ : ℕ) = 0
        · exact (Fin.ext hc : c₂ = ⟨0, h2pos⟩) ▸ hc₂
        · exact hr_lin.trans _ _ _ hc₂ (U₂.strictAntiClass
            (show (⟨0, h2pos⟩ : Fin U₂.length) < c₂ from Fin.lt_def.mpr (Nat.pos_of_ne_zero hc))).1
      have hle21 : r (U₂.classLabel ⟨0, h2pos⟩) (U₁.classLabel ⟨0, h1pos⟩) := by
        by_cases hc : (c₁ : ℕ) = 0
        · exact (Fin.ext hc : c₁ = ⟨0, h1pos⟩) ▸ hc₁
        · exact hr_lin.trans _ _ _ hc₁ (U₁.strictAntiClass
            (show (⟨0, h1pos⟩ : Fin U₁.length) < c₁ from Fin.lt_def.mpr (Nat.pos_of_ne_zero hc))).1
      have hcls0 : U₁.classLabel ⟨0, h1pos⟩ = U₂.classLabel ⟨0, h2pos⟩ :=
        hr_lin.antisymm _ _ hle12 hle21
      have hsub12 : U₁.submod ⟨1, by omega⟩ ≤ U₂.submod ⟨1, by omega⟩ := by
        rw [← Submodule.range_subtype (U₁.submod ⟨1, by omega⟩)]
        refine U₁.range_le_of_lt_classLabel H hr_lin hr_ext h1pos U₂ ι₁ ⟨1, by omega⟩ fun k hk ↦ ?_
        obtain ⟨hle, hne⟩ := U₂.strictAntiClass
          (show (⟨0, h2pos⟩ : Fin U₂.length) < k from Fin.lt_def.mpr hk)
        rw [hcls0]; exact ⟨hle, hne.symm⟩
      have hsub21 : U₂.submod ⟨1, by omega⟩ ≤ U₁.submod ⟨1, by omega⟩ := by
        rw [← Submodule.range_subtype (U₂.submod ⟨1, by omega⟩)]
        refine U₂.range_le_of_lt_classLabel H hr_lin hr_ext h2pos U₁ ι₂ ⟨1, by omega⟩ fun k hk ↦ ?_
        obtain ⟨hle, hne⟩ := U₁.strictAntiClass
          (show (⟨0, h1pos⟩ : Fin U₁.length) < k from Fin.lt_def.mpr hk)
        rw [← hcls0]; exact ⟨hle, hne.symm⟩
      have hsub1 : U₁.submod ⟨1, by omega⟩ = U₂.submod ⟨1, by omega⟩ := le_antisymm hsub12 hsub21
      let K : Submodule R N := U₁.submod ⟨1, by omega⟩
      let U₁Q := U₁.quotStepZero H h1pos K rfl
      let U₂Q := U₂.quotStepZero H h2pos K hsub1
      obtain ⟨heqQ, hclsQ, hsubQ⟩ := ih U₁Q U₂Q (by change U₁.length - 1 = n; omega)
      have hlen1Q : U₁Q.length = U₁.length - 1 := rfl
      have hlen2Q : U₂Q.length = U₂.length - 1 := rfl
      have heq_len : U₁.length = U₂.length := by omega
      refine ⟨heq_len, fun k ↦ ?_, fun k ↦ ?_⟩
      · by_cases hk : (k : ℕ) = 0
        · rw [show k = ⟨0, h1pos⟩ from Fin.ext hk]
          exact hcls0.trans (congrArg U₂.classLabel (Fin.ext rfl))
        · let j : Fin U₁Q.length := ⟨(k : ℕ) - 1, by rw [hlen1Q]; omega⟩
          rw [show k = ⟨j + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega)]
          exact (hclsQ j).trans (congrArg U₂.classLabel (Fin.ext (by simp [j])))
      · by_cases hk : (k : ℕ) = 0
        · rw [show k = 0 from Fin.ext hk, U₁.submod_zero]
          exact U₂.submod_zero.symm.trans (congrArg U₂.submod (Fin.ext rfl))
        · let j : Fin (U₁Q.length + 1) := ⟨(k : ℕ) - 1, by rw [hlen1Q]; omega⟩
          have hmap := hsubQ j
          change (U₁.submod ⟨j + 1, by omega⟩).map K.mkQ =
            (U₂.submod ⟨(Fin.cast (congrArg (· + 1) heqQ) j : ℕ) + 1, by omega⟩).map K.mkQ at hmap
          have hle1 : LinearMap.ker K.mkQ ≤ U₁.submod ⟨j + 1, by omega⟩ := by
            rw [Submodule.ker_mkQ]; exact U₁.monotone_submod (Fin.le_def.mpr (by simp))
          have hle2 : LinearMap.ker K.mkQ ≤
              U₂.submod ⟨(Fin.cast (congrArg (· + 1) heqQ) j : ℕ) + 1, by omega⟩ := by
            rw [Submodule.ker_mkQ]
            change U₁.submod ⟨1, by omega⟩ ≤ _
            rw [hsub1]
            exact U₂.monotone_submod (Fin.le_def.mpr (by simp))
          have hcomap := congrArg (Submodule.comap K.mkQ) hmap
          rw [Submodule.comap_map_eq_self hle1, Submodule.comap_map_eq_self hle2] at hcomap
          rw [show k = ⟨j + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega)]
          exact hcomap.trans (congrArg U₂.submod (Fin.ext (by simp [j])))
  exact aux W₁.length W₁ W₂ rfl

end RestrictedAndSlices

section WellDefinedMultiplicity

variable {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
variable (H : HomologicalSystem.{u, v, w} R Ω)

/-- Any two ordered `widetilde{Δ}`-filtrations of `M` (for the same linear extension `r`) yield
identical multiplicities `ℓ_ω`. -/
theorem OrderedExtendedDeltaFiltration.cardinality_eq_of_ordered
    {M : Type v} [AddCommGroup M] [Module R M]
    {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    (W₁ W₂ : OrderedExtendedDeltaFiltration H r M) (ω : Ω) :
    W₁.cardinality H ω = W₂.cardinality H ω := by
  classical
  obtain ⟨heq_len, _, heq_sub⟩ := W₁.unique H hr_lin hr_ext W₂
  rw [W₁.cardinality_eq_sum, W₂.cardinality_eq_sum]
  refine Fintype.sum_equiv (Fin.castOrderIso heq_len).toEquiv _ _ fun k ↦ ?_
  let k' : Fin W₂.length := Fin.cast heq_len k
  have h0 : W₁.submod k.castSucc = W₂.submod k'.castSucc :=
    (heq_sub k.castSucc).trans (congrArg W₂.submod (Fin.ext rfl))
  have h1 : W₁.submod k.succ = W₂.submod k'.succ :=
    (heq_sub k.succ).trans (congrArg W₂.submod (Fin.ext rfl))
  obtain ⟨φ₁⟩ := W₁.stepIso k
  obtain ⟨φ₂⟩ := W₂.stepIso k'
  let e : (⨁ ω : ↥(W₁.support k), (W₁.indexType k ω.1 →₀ H.Δ ω.1)) ≃ₗ[R]
      ⨁ ω : ↥(W₂.support k'), (W₂.indexType k' ω.1 →₀ H.Δ ω.1) :=
    φ₁.symm.trans ((Submodule.subquotientEquivOfEq _ _ _ _ h0 h1).trans φ₂)
  exact azumaya_blockDirectSum_cardinal H.Δ H.localEnd (fun _ _ hne ↦ H.noniso_of_ne hne)
    (W₁.support k) (W₂.support k') (W₁.indexType k) (W₂.indexType k') e ω

/-- Any two `widetilde{Δ}`-filtrations `F₁` and `F₂` of `M` have the exact same multiplicities
`ℓ_ω(F₁) = ℓ_ω(F₂)` for every `ω : Ω`. -/
theorem ExtendedDeltaFiltration.cardinality_eq {M : Type v} [AddCommGroup M] [Module R M]
    (F₁ F₂ : ExtendedDeltaFiltration H M) (ω : Ω) :
    F₁.cardinality H ω = F₂.cardinality H ω := by
  obtain ⟨r, hr_lin, hr_ext⟩ := exists_linearOrder_extension (C := Ω)
  obtain ⟨S₁, hS₁⟩ := F₁.exists_slim H
  obtain ⟨S₂, hS₂⟩ := F₂.exists_slim H
  obtain ⟨W₁, hW₁⟩ := S₁.exists_ordered H hr_lin hr_ext
  obtain ⟨W₂, hW₂⟩ := S₂.exists_ordered H hr_lin hr_ext
  calc F₁.cardinality H ω = S₁.cardinality H ω := (hS₁ ω).symm
    _ = W₁.cardinality H ω := (hW₁ ω).symm
    _ = W₂.cardinality H ω := W₁.cardinality_eq_of_ordered H hr_lin hr_ext W₂ ω
    _ = S₂.cardinality H ω := hW₂ ω
    _ = F₂.cardinality H ω := hS₂ ω

/-- The well-defined multiplicity `ℓ_ω(M)` of `Δ ω` in an extended `Δ`-filtered module `M`. -/
@[expose] noncomputable def IsExtendedDeltaFiltered.cardinality
    {M : Type v} [AddCommGroup M] [Module R M]
    (hM : IsExtendedDeltaFiltered H M) (ω : Ω) : Cardinal.{v} :=
  hM.some.cardinality H ω

/-- The invariant multiplicity `IsExtendedDeltaFiltered.cardinality H hM ω` coincides with
`F.cardinality H ω` for every `widetilde{Δ}`-filtration `F` of `M`. -/
theorem IsExtendedDeltaFiltered.cardinality_eq {M : Type v} [AddCommGroup M] [Module R M]
    (hM : IsExtendedDeltaFiltered H M) (F : ExtendedDeltaFiltration H M) (ω : Ω) :
    IsExtendedDeltaFiltered.cardinality H hM ω = F.cardinality H ω :=
  ExtendedDeltaFiltration.cardinality_eq H hM.some F ω

/-- `IsExtendedDeltaFiltered.cardinality H hM ω` coincides with `S.cardinality H ω` for every
slim filtration `S`. -/
theorem IsExtendedDeltaFiltered.cardinality_eq_slim {M : Type v} [AddCommGroup M] [Module R M]
    (hM : IsExtendedDeltaFiltered H M) (S : SlimExtendedDeltaFiltration H M) (ω : Ω) :
    IsExtendedDeltaFiltered.cardinality H hM ω = S.cardinality H ω :=
  (IsExtendedDeltaFiltered.cardinality_eq H hM (S.toExtended H) ω).trans
    (S.toExtended_cardinality H ω)

/-- `IsExtendedDeltaFiltered.cardinality H hM ω` coincides with `W.cardinality H ω` for every
ordered filtration `W`. -/
theorem IsExtendedDeltaFiltered.cardinality_eq_ordered {M : Type v} [AddCommGroup M] [Module R M]
    {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}
    (hM : IsExtendedDeltaFiltered H M) (W : OrderedExtendedDeltaFiltration H r M) (ω : Ω) :
    IsExtendedDeltaFiltered.cardinality H hM ω = W.cardinality H ω :=
  IsExtendedDeltaFiltered.cardinality_eq H hM (W.toExtended H) ω

/-- A subsingleton module has multiplicity `0` for every `ω : Ω`. -/
@[simp]
theorem IsExtendedDeltaFiltered.cardinality_of_subsingleton {M : Type v} [AddCommGroup M]
    [Module R M] [Subsingleton M] (hM : IsExtendedDeltaFiltered H M) (ω : Ω) :
    IsExtendedDeltaFiltered.cardinality H hM ω = 0 := by
  rw [IsExtendedDeltaFiltered.cardinality_eq_slim H hM
    (slimExtendedDeltaFiltrationOfSubsingleton H M) ω, slim_cardinality_eq_sum]
  exact Fintype.sum_eq_zero _ fun j ↦ (Nat.not_lt_zero j.1 j.isLt).elim

/-- Filtration multiplicities are invariant under `R`-linear isomorphisms. -/
theorem IsExtendedDeltaFiltered.cardinality_of_linearEquiv {M N : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (hM : IsExtendedDeltaFiltered H M) (hN : IsExtendedDeltaFiltered H N) (ω : Ω) :
    IsExtendedDeltaFiltered.cardinality H hM ω = IsExtendedDeltaFiltered.cardinality H hN ω := by
  obtain ⟨F⟩ := id hM
  rw [IsExtendedDeltaFiltered.cardinality_eq H hM F ω,
    IsExtendedDeltaFiltered.cardinality_eq H hN (F.ofLinearEquiv H e) ω,
    F.ofLinearEquiv_cardinality H e ω]

/-- Additivity of filtration multiplicities along a short exact sequence `0 → L → M → N → 0` of
extended `Δ`-filtered modules. -/
theorem IsExtendedDeltaFiltered.cardinality_of_shortExact {L M N : Type v}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hL : IsExtendedDeltaFiltered H L) (hM : IsExtendedDeltaFiltered H M)
    (hN : IsExtendedDeltaFiltered H N) (ω : Ω) :
    IsExtendedDeltaFiltered.cardinality H hM ω =
      IsExtendedDeltaFiltered.cardinality H hL ω + IsExtendedDeltaFiltered.cardinality H hN ω := by
  obtain ⟨FL⟩ := id hL
  obtain ⟨FN⟩ := id hN
  rw [IsExtendedDeltaFiltered.cardinality_eq H hM (FL.ofShortExact H f g hf hg hfg FN) ω,
    FL.ofShortExact_cardinality H f g hf hg hfg FN ω,
    IsExtendedDeltaFiltered.cardinality_eq H hL FL ω,
    IsExtendedDeltaFiltered.cardinality_eq H hN FN ω]

end WellDefinedMultiplicity

end Papers.arxiv_2401_10069
