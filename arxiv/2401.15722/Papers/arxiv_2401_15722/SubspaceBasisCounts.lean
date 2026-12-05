module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Daniella Bar-Lev, Alberto
   Ravagnani, Eitan Yaakobi, "A Combinatorial Perspective on Random Access Efficiency for DNA
   Storage", arXiv:2401.15722, https://arxiv.org/abs/2401.15722, DOI:
   https://doi.org/10.1109/tit.2025.3623202. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15722.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobiusExt
import PaperLib.Order.MobiusInversion.SubsetInclusion
import Mathlib.Data.Finset.Interval
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Column-Space Counts and Subspace Standard-Basis Enumeration

Combinatorial subspace enumeration lemmas from Appendix  of Gruica, Bar-Lev,
Ravagnani, and Yaakobi (*A Combinatorial Perspective on Random Access Efficiency for DNA Storage*,
`arXiv:2401.15722`):

- Exact matrix column-space count `phiSpanCount` and `natCard_colSpan_eq_phiSpanCount`.
- Standard-basis coordinate span `stdBasisSpan` and standard-basis index set `stdBasisIndexSet`.
- Subspace enumeration counts `etaCount`, `etaCoordCount`, and `supContainCount` with explicit
  Gaussian/binomial formulas (`card_submodule_finrank_stdBasis_eq`,
  `card_submodule_finrank_stdBasis_mem_eq`, `card_submodule_le_mem_finrank_eq`) and coordinate
  independence of `etaCoordCount`.

## Main declarations

- `phiSpanCount`, `phiSpanCount_def`, `natCard_colSpan_eq_phiSpanCount`: matrix column-space
  enumeration count.
- `stdBasisSpan`, `stdBasisSpan_def`, `finrank_stdBasisSpan`, `stdBasisVec_mem_stdBasisSpan_iff`,
  `stdBasisSpan_le_iff`: span of a subset of standard basis vectors.
- `stdBasisIndexSet`, `stdBasisIndexSet_def`, `mem_stdBasisIndexSet_iff`: set of standard-basis
  indices contained in a subspace.
- `etaCount`, `etaCount_def`, `etaCoordCount`, `etaCoordCount_def`, `supContainCount`,
  `supContainCount_def`: subspace enumeration counts for standard-basis intersections and
  superspaces.
- `card_submodule_finrank_stdBasis_eq`, `etaCount_eq`,
  `card_submodule_finrank_stdBasis_mem_eq_single`, `card_submodule_finrank_stdBasis_mem_eq`,
  `card_submodule_finrank_stdBasis_mem_const`, `etaCoordCount_eq`, `etaCoordCount_const`,
  `card_submodule_le_mem_finrank_eq`, `supContainCount_eq`: explicit formulas for Lemmas
  , , and .

## Source correspondence

- `main.tex` (`arXiv:2401.15722`):
  - Claim  (L2216–2219, L2268–2283): `phiSpanCount`,
    `natCard_colSpan_eq_phiSpanCount`.
  - Lemmas , ,  (L2368–2439): `stdBasisIndexSet`,
    `etaCount`, `etaCoordCount`, `supContainCount`, `card_submodule_finrank_stdBasis_eq`,
    `card_submodule_finrank_stdBasis_mem_eq`, `card_submodule_le_mem_finrank_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15722

section SpanAndPhiCount

/-- Column-space matrix count `phi(l, t)` over `F_q`: the number of `rho × t` matrices whose
column span equals a fixed `l`-dimensional subspace. -/
def phiSpanCount (q l t : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (l + 1),
    qBinom (q : ℤ) l d * (-1 : ℤ) ^ (l - d) * (q : ℤ) ^ ((l - d).choose 2) *
      (q : ℤ) ^ (d * t)

/-- Definitional unfolding of `phiSpanCount`. -/
theorem phiSpanCount_def (q l t : ℕ) :
    phiSpanCount q l t =
      ∑ d ∈ Finset.range (l + 1),
        qBinom (q : ℤ) l d * (-1 : ℤ) ^ (l - d) * (q : ℤ) ^ ((l - d).choose 2) *
          (q : ℤ) ^ (d * t) := by
  rw [phiSpanCount]

private lemma spanCols_univ_eq_range_mulVecLin {F ρ ι : Type*} [CommSemiring F] [Fintype ι]
    (M : Matrix ρ ι F) :
    spanCols M Set.univ = LinearMap.range M.mulVecLin := by
  classical
  rw [spanCols_univ]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, by simp [Matrix.mulVec_single]⟩
  · rintro _ ⟨v, rfl⟩
    have hvec : M.mulVecLin v = ∑ j : ι, v j • M.col j := funext fun r ↦ by
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hvec]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- The number of `ρ × ι` matrices over a finite field `F` whose column span equals a given
subspace `U` is `phiSpanCount (Fintype.card F) (Module.finrank F U) (Fintype.card ι)`. -/
theorem natCard_colSpan_eq_phiSpanCount {F ρ ι : Type*} [Field F] [Fintype F]
    [Finite ρ] [Fintype ι] (U : Submodule F (ρ → F)) :
    (Nat.card { M : Matrix ρ ι F // spanCols M Set.univ = U } : ℤ) =
      phiSpanCount (Fintype.card F) (Module.finrank F U) (Fintype.card ι) := by
  let heq :
      { M : Matrix ρ ι F // spanCols M Set.univ = U } ≃
        { M : Matrix ρ ι F // LinearMap.range M.mulVecLin = U } :=
    ⟨fun M ↦ ⟨M.1, (spanCols_univ_eq_range_mulVecLin M.1).symm.trans M.2⟩,
     fun M ↦ ⟨M.1, (spanCols_univ_eq_range_mulVecLin M.1).trans M.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr heq, Matrix.natCard_colSpan_eq U, phiSpanCount_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [pow_add]
  ring

end SpanAndPhiCount

section StandardBasisSubspaces

private lemma natCard_subtype_fiber {α β : Type*} [Finite α] (P : α → Prop)
    (s : Finset β) (f : α → β) (hf : ∀ a, P a → f a ∈ s) :
    Nat.card { a : α // P a } = ∑ b ∈ s, Nat.card { a : α // P a ∧ f a = b } := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := f) fun a ha ↦
    hf a (Finset.mem_filter.mp ha).2]
  refine Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card (Finset.ext fun a ↦ ?_)
  simp [Finset.mem_filter]

private lemma linearIndependent_stdBasisVec (F : Type*) [Field F] (k : ℕ) :
    LinearIndependent F (stdBasisVec (Fin k) F) := by
  have hfun : stdBasisVec (Fin k) F = ⇑(Pi.basisFun F (Fin k)) := by
    ext t j
    rw [stdBasisVec_eq_single, Pi.basisFun_apply]
  rw [hfun]
  exact (Pi.basisFun F (Fin k)).linearIndependent

private lemma intCast_qBinom_eq_zqBinom (q n k : ℕ) :
    ((qBinom q n k : ℕ) : ℤ) = zqBinom (q : ℤ) n (k : ℤ) := by
  rw [zqBinom_ofNat]
  simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) q n k

/-- Subspace spanned by the standard basis vectors `stdBasisVec (Fin k) F t` for `t ∈ A`. -/
noncomputable def stdBasisSpan (F : Type*) [Semiring F] {k : ℕ} (A : Finset (Fin k)) :
    Submodule F (Fin k → F) :=
  Submodule.span F (stdBasisVec (Fin k) F '' (A : Set (Fin k)))

/-- Definitional unfolding of `stdBasisSpan`. -/
theorem stdBasisSpan_def (F : Type*) [Semiring F] {k : ℕ} (A : Finset (Fin k)) :
    stdBasisSpan F A = Submodule.span F (stdBasisVec (Fin k) F '' (A : Set (Fin k))) := by
  rw [stdBasisSpan]

/-- Dimension of `stdBasisSpan F A` equals `A.card`. -/
theorem finrank_stdBasisSpan (F : Type*) [Field F] {k : ℕ} (A : Finset (Fin k)) :
    Module.finrank F (stdBasisSpan F A) = A.card := by
  have hli : LinearIndependent F (fun a : A ↦ stdBasisVec (Fin k) F a.1) :=
    (linearIndependent_stdBasisVec F k).comp Subtype.val Subtype.val_injective
  have himg : (stdBasisVec (Fin k) F '' (A : Set (Fin k))) =
      Set.range (fun a : A ↦ stdBasisVec (Fin k) F a.1) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨a, ha, hv⟩ ↦ ⟨a, ha, hv⟩, fun ⟨a, ha, hv⟩ ↦ ⟨a, ha, hv⟩⟩
  rw [stdBasisSpan_def, himg, finrank_span_eq_card hli, Fintype.card_coe]

/-- A standard basis vector `e_i` lies in `stdBasisSpan F A` iff `i ∈ A`. -/
@[simp]
theorem stdBasisVec_mem_stdBasisSpan_iff (F : Type*) [Field F] {k : ℕ}
    (A : Finset (Fin k)) (i : Fin k) :
    stdBasisVec (Fin k) F i ∈ stdBasisSpan F A ↔ i ∈ A := by
  refine ⟨fun hi ↦ by_contra fun hiA ↦ ?_, fun hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩⟩
  exact ((linearIndependent_stdBasisVec F k).notMem_span_image
    (show i ∉ (A : Set (Fin k)) from hiA)) hi

/-- The finite set of standard-basis coordinate indices `t : Fin k` whose standard basis vector
`e_t` lies in `V`. -/
noncomputable def stdBasisIndexSet {F : Type*} [Semiring F] {k : ℕ}
    (V : Submodule F (Fin k → F)) : Finset (Fin k) :=
  @Finset.filter (Fin k) (fun t ↦ stdBasisVec (Fin k) F t ∈ V)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `stdBasisIndexSet`. -/
theorem stdBasisIndexSet_def {F : Type*} [Semiring F] {k : ℕ} (V : Submodule F (Fin k → F)) :
    stdBasisIndexSet V =
      @Finset.filter (Fin k) (fun t ↦ stdBasisVec (Fin k) F t ∈ V)
        (Classical.decPred _) Finset.univ := by
  rw [stdBasisIndexSet]

/-- Membership characterization of `stdBasisIndexSet`. -/
@[simp]
theorem mem_stdBasisIndexSet_iff {F : Type*} [Semiring F] {k : ℕ}
    {V : Submodule F (Fin k → F)} {t : Fin k} :
    t ∈ stdBasisIndexSet V ↔ stdBasisVec (Fin k) F t ∈ V := by
  classical
  rw [stdBasisIndexSet_def, Finset.filter_congr_decidable]
  simp

/-- Containment `stdBasisSpan F A ≤ V` holds iff `A ⊆ stdBasisIndexSet V`. -/
theorem stdBasisSpan_le_iff {F : Type*} [Semiring F] {k : ℕ} (A : Finset (Fin k))
    (V : Submodule F (Fin k → F)) :
    stdBasisSpan F A ≤ V ↔ A ⊆ stdBasisIndexSet V := by
  rw [stdBasisSpan_def, Submodule.span_le, Set.image_subset_iff]
  exact ⟨fun h t ht ↦ mem_stdBasisIndexSet_iff.mpr (h ht),
    fun h t ht ↦ mem_stdBasisIndexSet_iff.mp (h ht)⟩

end StandardBasisSubspaces

section SubspaceBasisCounts

/-- Number of `z`-dimensional subspaces `V ≤ F^k` with exactly `ω` standard-basis vectors
(`eta(z, ω)`). -/
noncomputable def etaCount (F : Type*) [Semiring F] (k z ω : ℕ) : ℕ :=
  Nat.card { V : Submodule F (Fin k → F) //
    Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω }

/-- Definitional unfolding of `etaCount`. -/
theorem etaCount_def (F : Type*) [Semiring F] (k z ω : ℕ) :
    etaCount F k z ω =
      Nat.card { V : Submodule F (Fin k → F) //
        Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω } := by
  rw [etaCount]

/-- Number of `z`-dimensional subspaces `V ≤ F^k` with `ω` standard-basis vectors containing
`e_i` (`eta_i(z, ω)`). -/
noncomputable def etaCoordCount (F : Type*) [Semiring F] {k : ℕ} (z ω : ℕ) (i : Fin k) : ℕ :=
  Nat.card { V : Submodule F (Fin k → F) //
    Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω ∧ stdBasisVec (Fin k) F i ∈ V }

/-- Definitional unfolding of `etaCoordCount`. -/
theorem etaCoordCount_def (F : Type*) [Semiring F] {k : ℕ} (z ω : ℕ) (i : Fin k) :
    etaCoordCount F z ω i =
      Nat.card { V : Submodule F (Fin k → F) //
        Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω ∧
          stdBasisVec (Fin k) F i ∈ V } := by
  rw [etaCoordCount]

/-- Number of `h`-dimensional subspaces `V ≤ F^k` containing `U` and `e_i` (`v_i(h, U)`). -/
noncomputable def supContainCount {F : Type*} [Semiring F] {k : ℕ} (h : ℕ)
    (U : Submodule F (Fin k → F)) (i : Fin k) : ℕ :=
  Nat.card { V : Submodule F (Fin k → F) //
    U ≤ V ∧ stdBasisVec (Fin k) F i ∈ V ∧ Module.finrank F V = h }

/-- Definitional unfolding of `supContainCount`. -/
theorem supContainCount_def {F : Type*} [Semiring F] {k : ℕ} (h : ℕ)
    (U : Submodule F (Fin k → F)) (i : Fin k) :
    supContainCount h U i =
      Nat.card { V : Submodule F (Fin k → F) //
        U ≤ V ∧ stdBasisVec (Fin k) F i ∈ V ∧ Module.finrank F V = h } := by
  rw [supContainCount]

/-- Lemma `\ref{lemm3}`: number of `h`-dimensional subspaces `V ≤ F^k` containing a subspace
`U` and the `i`-th standard basis vector `e_i`. -/
theorem card_submodule_le_mem_finrank_eq {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (h : ℕ) (U : Submodule F (Fin k → F)) (i : Fin k) :
    ((Nat.card { V : Submodule F (Fin k → F) //
        U ≤ V ∧ stdBasisVec (Fin k) F i ∈ V ∧ Module.finrank F V = h } : ℕ) : ℤ) =
      @ite ℤ (stdBasisVec (Fin k) F i ∈ U) (Classical.propDecidable _)
        (zqBinom (Fintype.card F : ℤ) (k - Module.finrank F U)
          ((h : ℤ) - Module.finrank F U))
        (zqBinom (Fintype.card F : ℤ) (k - Module.finrank F U - 1)
          ((h : ℤ) - Module.finrank F U - 1)) := by
  let z := Module.finrank F U
  by_cases hiU : stdBasisVec (Fin k) F i ∈ U
  · simp only [hiU, ↓reduceIte]
    rcases lt_or_ge h z with hlt | hle
    · have hempty :
          IsEmpty { V : Submodule F (Fin k → F) //
            U ≤ V ∧ stdBasisVec (Fin k) F i ∈ V ∧ Module.finrank F V = h } :=
        ⟨fun V ↦ absurd ((Submodule.finrank_mono V.2.1).trans_eq V.2.2.2) (not_le.mpr hlt)⟩
      rw [@Nat.card_of_isEmpty _ hempty, Nat.cast_zero, zqBinom_of_neg _ _ (by omega)]
    · let e :
          { V : Submodule F (Fin k → F) //
            U ≤ V ∧ stdBasisVec (Fin k) F i ∈ V ∧ Module.finrank F V = h } ≃
          { V : Submodule F (Fin k → F) //
            U ≤ V ∧ V ≤ ⊤ ∧ Module.finrank F V = Module.finrank F U + (h - z) } :=
        ⟨fun V ↦ ⟨V.1, V.2.1, le_top, by omega⟩,
         fun V ↦ ⟨V.1, V.2.1, V.2.1 hiU, by omega⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq le_top (h - z),
        finrank_top, Module.finrank_fin_fun, Nat.card_eq_fintype_card,
        intCast_qBinom_eq_zqBinom, show ((h - z : ℕ) : ℤ) = (h : ℤ) - z by omega]
  · simp only [hiU, ↓reduceIte]
    let U' : Submodule F (Fin k → F) := U ⊔ (F ∙ stdBasisVec (Fin k) F i)
    have hdimU' : Module.finrank F U' = z + 1 := Submodule.finrank_sup_span_singleton hiU
    have hiff : ∀ V : Submodule F (Fin k → F),
        (U ≤ V ∧ stdBasisVec (Fin k) F i ∈ V) ↔ U' ≤ V := fun V ↦ by
      simp only [U', sup_le_iff, Submodule.span_singleton_le_iff_mem]
    rcases lt_or_ge h (z + 1) with hlt | hle
    · have hempty :
          IsEmpty { V : Submodule F (Fin k → F) //
            U ≤ V ∧ stdBasisVec (Fin k) F i ∈ V ∧ Module.finrank F V = h } :=
        ⟨fun V ↦ by
          have hle' := Submodule.finrank_mono ((hiff V.1).mp ⟨V.2.1, V.2.2.1⟩)
          rw [hdimU', V.2.2.2] at hle'
          omega⟩
      rw [@Nat.card_of_isEmpty _ hempty, Nat.cast_zero, zqBinom_of_neg _ _ (by omega)]
    · let e :
          { V : Submodule F (Fin k → F) //
            U ≤ V ∧ stdBasisVec (Fin k) F i ∈ V ∧ Module.finrank F V = h } ≃
          { V : Submodule F (Fin k → F) //
            U' ≤ V ∧ V ≤ ⊤ ∧ Module.finrank F V = Module.finrank F U' + (h - (z + 1)) } :=
        ⟨fun V ↦ ⟨V.1, (hiff V.1).mp ⟨V.2.1, V.2.2.1⟩, le_top, by omega⟩,
         fun V ↦ ⟨V.1, ((hiff V.1).mpr V.2.1).1, ((hiff V.1).mpr V.2.1).2, by omega⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq le_top (h - (z + 1)),
        finrank_top, Module.finrank_fin_fun, Nat.card_eq_fintype_card, hdimU',
        intCast_qBinom_eq_zqBinom, show k - (z + 1) = k - z - 1 by omega,
        show ((h - (z + 1) : ℕ) : ℤ) = (h : ℤ) - z - 1 by omega]

/-- Evaluation of `supContainCount` matching Lemma `\ref{lemm3}`. -/
theorem supContainCount_eq {F : Type*} [Field F] [Fintype F] {k : ℕ} (h : ℕ)
    (U : Submodule F (Fin k → F)) (i : Fin k) :
    (supContainCount h U i : ℤ) =
      @ite ℤ (stdBasisVec (Fin k) F i ∈ U) (Classical.propDecidable _)
        (zqBinom (Fintype.card F : ℤ) (k - Module.finrank F U)
          ((h : ℤ) - Module.finrank F U))
        (zqBinom (Fintype.card F : ℤ) (k - Module.finrank F U - 1)
          ((h : ℤ) - Module.finrank F U - 1)) := by
  rw [supContainCount_def]
  exact card_submodule_le_mem_finrank_eq h U i

private lemma natCard_finrank_superset_stdBasis {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (z : ℕ) (R : Finset (Fin k)) :
    (Nat.card { V : Submodule F (Fin k → F) //
        Module.finrank F V = z ∧ R ⊆ stdBasisIndexSet V } : ℤ) =
      zqBinom (Fintype.card F : ℤ) (k - R.card) ((z : ℤ) - R.card) := by
  have hdim : Module.finrank F (stdBasisSpan F R) = R.card := finrank_stdBasisSpan F R
  rcases lt_or_ge z R.card with hlt | hle
  · have hempty :
        IsEmpty { V : Submodule F (Fin k → F) //
          Module.finrank F V = z ∧ R ⊆ stdBasisIndexSet V } :=
      ⟨fun V ↦ by
        have h1 := Submodule.finrank_mono ((stdBasisSpan_le_iff R V.1).mpr V.2.2)
        rw [hdim, V.2.1] at h1
        omega⟩
    rw [@Nat.card_of_isEmpty _ hempty, Nat.cast_zero, zqBinom_of_neg _ _ (by omega)]
  · let e :
        { V : Submodule F (Fin k → F) //
          Module.finrank F V = z ∧ R ⊆ stdBasisIndexSet V } ≃
        { V : Submodule F (Fin k → F) //
          stdBasisSpan F R ≤ V ∧ V ≤ ⊤ ∧
            Module.finrank F V = Module.finrank F (stdBasisSpan F R) + (z - R.card) } :=
      ⟨fun V ↦ ⟨V.1, (stdBasisSpan_le_iff R V.1).mpr V.2.2, le_top, by omega⟩,
       fun V ↦ ⟨V.1, by omega, (stdBasisSpan_le_iff R V.1).mp V.2.1⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq le_top (z - R.card),
      finrank_top, Module.finrank_fin_fun, Nat.card_eq_fintype_card, hdim,
      intCast_qBinom_eq_zqBinom, show ((z - R.card : ℕ) : ℤ) = (z : ℤ) - R.card by omega]

private lemma card_submodule_finrank_stdBasis_eq_of_finset {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (z : ℕ) (L : Finset (Fin k)) :
    (Nat.card { V : Submodule F (Fin k → F) //
        Module.finrank F V = z ∧ stdBasisIndexSet V = L } : ℤ) =
      ∑ r ∈ Finset.Icc L.card k,
        (-1 : ℤ) ^ (r - L.card) * ((k - L.card).choose (r - L.card) : ℤ) *
          zqBinom (Fintype.card F : ℤ) (k - r) ((z : ℤ) - r) := by
  classical
  have _ : Finite (Submodule F (Fin k → F)) := by
    have _ : Finite (Fin k → F) := Module.finite_of_finite F
    exact inferInstance
  let Φ : Finset (Fin k) → ℤ := fun X ↦
    (Nat.card { V : Submodule F (Fin k → F) //
      Module.finrank F V = z ∧ stdBasisIndexSet V = Xᶜ } : ℤ)
  let b : Finset (Fin k) → ℤ := fun R ↦
    (Nat.card { V : Submodule F (Fin k → F) //
      Module.finrank F V = z ∧ R ⊆ stdBasisIndexSet V } : ℤ)
  have hcum : ∀ X : Finset (Fin k), ∑ Y ∈ X.powerset, Φ Y = b (Xᶜ) := by
    intro X
    have hpart := natCard_subtype_fiber
      (fun V : Submodule F (Fin k → F) ↦ Module.finrank F V = z ∧ Xᶜ ⊆ stdBasisIndexSet V)
      X.powerset (fun V ↦ (stdBasisIndexSet V)ᶜ)
      (fun V hV ↦ Finset.mem_powerset.mpr (by
        intro t ht
        by_contra htX
        exact Finset.mem_compl.mp ht (hV.2 (Finset.mem_compl.mpr htX))))
    dsimp only [b]
    rw [hpart, Nat.cast_sum]
    refine Finset.sum_congr rfl fun Y hY ↦ congrArg (Nat.cast : ℕ → ℤ) ?_
    have hYXc : Xᶜ ⊆ Yᶜ := Finset.compl_subset_compl.mpr (Finset.mem_powerset.mp hY)
    let e :
        { V : Submodule F (Fin k → F) //
          (Module.finrank F V = z ∧ Xᶜ ⊆ stdBasisIndexSet V) ∧
            (stdBasisIndexSet V)ᶜ = Y } ≃
        { V : Submodule F (Fin k → F) // Module.finrank F V = z ∧ stdBasisIndexSet V = Yᶜ } :=
      ⟨fun V ↦ ⟨V.1, V.2.1.1, (compl_compl (stdBasisIndexSet V.1)).symm.trans
         (congrArg compl V.2.2)⟩,
       fun V ↦ ⟨V.1, ⟨V.2.1, by have h := V.2.2; rw [h]; exact hYXc⟩,
         (congrArg compl V.2.2).trans (compl_compl Y)⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact Nat.card_congr e.symm
  have hinv := Finset.sum_powerset_mobius_inversion (R := ℤ) Φ (Lᶜ)
  simp_rw [hcum, smul_eq_mul] at hinv
  have haL : Φ (Lᶜ) =
      (Nat.card { V : Submodule F (Fin k → F) //
        Module.finrank F V = z ∧ stdBasisIndexSet V = L } : ℤ) := by
    simp [Φ]
  rw [haL] at hinv
  rw [← hinv]
  have hbij :
      ∑ X ∈ (Lᶜ).powerset, (-1 : ℤ) ^ ((Lᶜ).card + X.card) * b (Xᶜ) =
        ∑ R ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun R ↦ L ⊆ R),
          (-1 : ℤ) ^ (R.card - L.card) * b R := by
    refine Finset.sum_bij (fun X _ ↦ Xᶜ)
      (fun X hX ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht ↦
        Finset.mem_compl.mpr fun htX ↦ Finset.mem_compl.mp (Finset.mem_powerset.mp hX htX) ht⟩)
      (fun _ _ _ _ h ↦ compl_inj_iff.mp h)
      (fun R hR ↦ ⟨Rᶜ, Finset.mem_powerset.mpr
        (Finset.compl_subset_compl.mpr (Finset.mem_filter.mp hR).2), compl_compl R⟩)
      (fun X hX ↦ ?_)
    have hLX : L ⊆ Xᶜ := fun t ht ↦
      Finset.mem_compl.mpr fun htX ↦ Finset.mem_compl.mp (Finset.mem_powerset.mp hX htX) ht
    have hLle : L.card ≤ (Xᶜ).card := Finset.card_le_card hLX
    have hXcle : (Xᶜ).card ≤ k := by simpa using Finset.card_le_univ (Xᶜ)
    have hLc : (Lᶜ).card = k - L.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hXc : X.card = k - (Xᶜ).card := by
      rw [← compl_compl X, Finset.card_compl, Fintype.card_fin, compl_compl]
    have hexp : (Lᶜ).card + X.card = 2 * (k - (Xᶜ).card) + ((Xᶜ).card - L.card) := by omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hbij, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc L.card k) (g := Finset.card)
    (fun R hR ↦ Finset.mem_Icc.mpr
      ⟨Finset.card_le_card (Finset.mem_filter.mp hR).2, by simpa using Finset.card_le_univ R⟩)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have hfilt :
      ((Finset.univ : Finset (Finset (Fin k))).filter (fun R ↦ L ⊆ R)).filter
          (fun R ↦ R.card = r) =
        ((Lᶜ).powersetCard (r - L.card)).image (fun T ↦ L ∪ T) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_left]
    refine ⟨fun ⟨hLR, hRr⟩ ↦ ⟨R \ L, ⟨disjoint_sdiff_self_right, by
      rw [Finset.card_sdiff_of_subset hLR, hRr]⟩, Finset.union_sdiff_of_subset hLR⟩,
      fun ⟨T, ⟨hdisj, hTr⟩, hR⟩ ↦ hR ▸ ⟨Finset.subset_union_left, by
        rw [Finset.card_union_of_disjoint hdisj, hTr]; omega⟩⟩
  have hinj : Set.InjOn (fun T : Finset (Fin k) ↦ L ∪ T)
      (((Lᶜ).powersetCard (r - L.card) : Finset (Finset (Fin k))) : Set (Finset (Fin k))) := by
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_left] at hA hB
    have h1 := congrArg (fun S : Finset (Fin k) ↦ S \ L) hAB
    simpa [Finset.union_sdiff_cancel_left hA.1, Finset.union_sdiff_cancel_left hB.1] using h1
  rw [hfilt, Finset.sum_image (fun A hA B hB hAB ↦ hinj hA hB hAB)]
  have hterm :
      ∀ T ∈ (Lᶜ).powersetCard (r - L.card),
        (-1 : ℤ) ^ ((L ∪ T).card - L.card) * b (L ∪ T) =
          (-1 : ℤ) ^ (r - L.card) * zqBinom (Fintype.card F : ℤ) (k - r) ((z : ℤ) - r) := by
    intro T hT
    rw [Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_left] at hT
    have hcard : (L ∪ T).card = r := by
      rw [Finset.card_union_of_disjoint hT.1, hT.2]; omega
    rw [hcard]
    congr 1
    dsimp only [b]
    rw [natCard_finrank_superset_stdBasis, hcard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Lemma `\ref{lemm1}`: number of `z`-dimensional subspaces `V ≤ F^k` containing `ω` standard
basis vectors. -/
theorem card_submodule_finrank_stdBasis_eq {F : Type*} [Field F] [Fintype F]
    (k z ω : ℕ) :
    ((Nat.card { V : Submodule F (Fin k → F) //
        Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω } : ℕ) : ℤ) =
      (k.choose ω : ℤ) *
        ∑ r ∈ Finset.Icc ω k,
          (-1 : ℤ) ^ (r - ω) * ((k - ω).choose (r - ω) : ℤ) *
            zqBinom (Fintype.card F : ℤ) (k - r) ((z : ℤ) - r) := by
  have _ : Finite (Submodule F (Fin k → F)) := by
    have _ : Finite (Fin k → F) := Module.finite_of_finite F
    exact inferInstance
  have hpart := natCard_subtype_fiber
    (fun V : Submodule F (Fin k → F) ↦
      Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω)
    ((Finset.univ : Finset (Fin k)).powersetCard ω) stdBasisIndexSet
    (fun _ hV ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hV.2⟩)
  rw [hpart, Nat.cast_sum]
  have hterm :
      ∀ L ∈ (Finset.univ : Finset (Fin k)).powersetCard ω,
        (Nat.card { V : Submodule F (Fin k → F) //
            (Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω) ∧
              stdBasisIndexSet V = L } : ℤ) =
          ∑ r ∈ Finset.Icc ω k,
            (-1 : ℤ) ^ (r - ω) * ((k - ω).choose (r - ω) : ℤ) *
              zqBinom (Fintype.card F : ℤ) (k - r) ((z : ℤ) - r) := by
    intro L hL
    have hLc : L.card = ω := (Finset.mem_powersetCard.mp hL).2
    let e :
        { V : Submodule F (Fin k → F) //
          (Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω) ∧
            stdBasisIndexSet V = L } ≃
        { V : Submodule F (Fin k → F) // Module.finrank F V = z ∧ stdBasisIndexSet V = L } :=
      ⟨fun V ↦ ⟨V.1, V.2.1.1, V.2.2⟩,
       fun V ↦ ⟨V.1, ⟨V.2.1, by rw [V.2.2, hLc]⟩, V.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, card_submodule_finrank_stdBasis_eq_of_finset z L, hLc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Evaluation of `etaCount` matching Lemma `\ref{lemm1}`. -/
theorem etaCount_eq {F : Type*} [Field F] [Fintype F] (k z ω : ℕ) :
    (etaCount F k z ω : ℤ) =
      (k.choose ω : ℤ) *
        ∑ r ∈ Finset.Icc ω k,
          (-1 : ℤ) ^ (r - ω) * ((k - ω).choose (r - ω) : ℤ) *
            zqBinom (Fintype.card F : ℤ) (k - r) ((z : ℤ) - r) := by
  rw [etaCount_def]
  exact card_submodule_finrank_stdBasis_eq k z ω

/-- Simplified single-sum form of Lemma `\ref{lemm2}`: number of `z`-dimensional subspaces
`V ≤ F^k` containing `ω` standard basis vectors including `e_i`. -/
theorem card_submodule_finrank_stdBasis_mem_eq_single {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (z ω : ℕ) (i : Fin k) :
    ((Nat.card { V : Submodule F (Fin k → F) //
        Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω ∧
          stdBasisVec (Fin k) F i ∈ V } : ℕ) : ℤ) =
      (zChoose (k - 1) ((ω : ℤ) - 1) : ℤ) *
        ∑ r ∈ Finset.Icc ω k,
          ((k - ω).choose (r - ω) : ℤ) *
            zqBinom (Fintype.card F : ℤ) (k - r) ((z : ℤ) - r) * (-1 : ℤ) ^ (r - ω) := by
  have _ : Finite (Submodule F (Fin k → F)) := by
    have _ : Finite (Fin k → F) := Module.finite_of_finite F
    exact inferInstance
  cases ω with
  | zero =>
    have hempty :
        IsEmpty { V : Submodule F (Fin k → F) //
          Module.finrank F V = z ∧ (stdBasisIndexSet V).card = 0 ∧
            stdBasisVec (Fin k) F i ∈ V } :=
      ⟨fun V ↦ by
        have hi : i ∈ stdBasisIndexSet V.1 := mem_stdBasisIndexSet_iff.mpr V.2.2.2
        have hpos : 0 < (stdBasisIndexSet V.1).card := Finset.card_pos.mpr ⟨i, hi⟩
        omega⟩
    rw [@Nat.card_of_isEmpty _ hempty, Nat.cast_zero, zChoose_of_neg _ (by omega),
      Nat.cast_zero, zero_mul]
  | succ ω =>
    have hpart := natCard_subtype_fiber
      (fun V : Submodule F (Fin k → F) ↦
        Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω + 1 ∧
          stdBasisVec (Fin k) F i ∈ V)
      (((Finset.univ : Finset (Fin k)).powersetCard (ω + 1)).filter (fun L ↦ i ∈ L))
      stdBasisIndexSet
      (fun _ hV ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hV.2.1⟩,
         mem_stdBasisIndexSet_iff.mpr hV.2.2⟩)
    have hcard_filt :
        (((Finset.univ : Finset (Fin k)).powersetCard (ω + 1)).filter (fun L ↦ i ∈ L)).card =
          (k - 1).choose ω := by
      have himg :
          ((Finset.univ.erase i).powersetCard ω).image (insert i) =
            ((Finset.univ : Finset (Fin k)).powersetCard (ω + 1)).filter (fun L ↦ i ∈ L) := by
        ext L
        simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_erase, true_and,
          Finset.mem_filter, Finset.subset_univ]
        refine ⟨fun ⟨T, ⟨hiT, hT⟩, hL⟩ ↦ hL ▸ ⟨by
          rw [Finset.card_insert_of_notMem hiT, hT], Finset.mem_insert_self i T⟩,
          fun ⟨hL, hiL⟩ ↦ ⟨L.erase i, ⟨Finset.notMem_erase i L, by
            rw [Finset.card_erase_of_mem hiL, hL, Nat.add_sub_cancel]⟩,
            Finset.insert_erase hiL⟩⟩
      have hinj : Set.InjOn (insert i)
          (((Finset.univ.erase i).powersetCard ω : Finset (Finset (Fin k))) :
            Set (Finset (Fin k))) := by
        intro A hA B hB hAB
        rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_erase] at hA hB
        have h1 := congrArg (fun S : Finset (Fin k) ↦ S.erase i) hAB
        simpa [Finset.erase_insert hA.1.2, Finset.erase_insert hB.1.2] using h1
      rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hterm :
        ∀ L ∈ ((Finset.univ : Finset (Fin k)).powersetCard (ω + 1)).filter (fun L ↦ i ∈ L),
          (Nat.card { V : Submodule F (Fin k → F) //
              (Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω + 1 ∧
                stdBasisVec (Fin k) F i ∈ V) ∧ stdBasisIndexSet V = L } : ℤ) =
            ∑ r ∈ Finset.Icc (ω + 1) k,
              ((k - (ω + 1)).choose (r - (ω + 1)) : ℤ) *
                zqBinom (Fintype.card F : ℤ) (k - r) ((z : ℤ) - r) *
                (-1 : ℤ) ^ (r - (ω + 1)) := by
      intro L hL
      have hLc : L.card = ω + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).2
      have hiL : i ∈ L := (Finset.mem_filter.mp hL).2
      let e :
          { V : Submodule F (Fin k → F) //
            (Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω + 1 ∧
              stdBasisVec (Fin k) F i ∈ V) ∧ stdBasisIndexSet V = L } ≃
          { V : Submodule F (Fin k → F) // Module.finrank F V = z ∧ stdBasisIndexSet V = L } :=
        ⟨fun V ↦ ⟨V.1, V.2.1.1, V.2.2⟩,
         fun V ↦ ⟨V.1, ⟨V.2.1, by rw [V.2.2, hLc],
           mem_stdBasisIndexSet_iff.mp (by rw [V.2.2]; exact hiL)⟩, V.2.2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr e, card_submodule_finrank_stdBasis_eq_of_finset z L, hLc]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hpart, Nat.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_const, hcard_filt,
      nsmul_eq_mul, show (((ω + 1 : ℕ) : ℤ) - 1) = (ω : ℤ) by omega, zChoose_ofNat]

/-- Lemma `\ref{lemm2}`: explicit three-sum formula for the number of `z`-dimensional subspaces
`V ≤ F^k` containing `ω` standard basis vectors including `e_i`. -/
theorem card_submodule_finrank_stdBasis_mem_eq {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (z ω : ℕ) (i : Fin k) :
    ((Nat.card { V : Submodule F (Fin k → F) //
        Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω ∧
          stdBasisVec (Fin k) F i ∈ V } : ℕ) : ℤ) =
      (zChoose (k - 1) ((ω : ℤ) - 1) : ℤ) *
        ∑ r ∈ Finset.Icc ω k,
          ((k - ω).choose (r - ω) : ℤ) *
            zqBinom (Fintype.card F : ℤ) (k - r) ((z : ℤ) - r) * (-1 : ℤ) ^ (r - ω) +
      ((k - 1).choose ω : ℤ) *
        ∑ r ∈ Finset.Icc (ω + 1) k,
          ((k - ω - 1).choose (r - ω - 1) : ℤ) *
            zqBinom (Fintype.card F : ℤ) (k - r) ((z : ℤ) - r) * (-1 : ℤ) ^ (r - ω) +
      ((k - 1).choose ω : ℤ) *
        ∑ r ∈ Finset.Icc ω (k - 1),
          ((k - 1 - ω).choose (r - ω) : ℤ) *
            zqBinom (Fintype.card F : ℤ) (k - r - 1) ((z : ℤ) - r - 1) * (-1 : ℤ) ^ (r - ω) := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt i.pos
  have hcancel :
      ∑ r ∈ Finset.Icc (ω + 1) k,
          ((k - ω - 1).choose (r - ω - 1) : ℤ) *
            zqBinom (Fintype.card F : ℤ) (k - r) ((z : ℤ) - r) * (-1 : ℤ) ^ (r - ω) =
        -∑ r ∈ Finset.Icc ω (k - 1),
          ((k - 1 - ω).choose (r - ω) : ℤ) *
            zqBinom (Fintype.card F : ℤ) (k - r - 1) ((z : ℤ) - r - 1) *
              (-1 : ℤ) ^ (r - ω) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
      (fun a ha b hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun r' hr' ↦ by
        rw [Finset.mem_Icc] at hr'
        exact ⟨r' + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel r' 1⟩)
      (fun r hr ↦ ?_)
    rw [Finset.mem_Icc] at hr
    have hpow : (-1 : ℤ) ^ (r - ω) = -(-1 : ℤ) ^ (r - 1 - ω) := by
      rw [show r - ω = (r - 1 - ω) + 1 by omega, pow_succ]
      ring
    rw [show k - ω - 1 = k - 1 - ω by omega, show r - ω - 1 = r - 1 - ω by omega,
      show k - r = k - (r - 1) - 1 by omega,
      show (z : ℤ) - r = (z : ℤ) - ↑(r - 1) - 1 by omega, hpow]
    ring
  rw [card_submodule_finrank_stdBasis_mem_eq_single, add_assoc, ← mul_add, hcancel,
    neg_add_cancel, mul_zero, add_zero]

/-- Coordinate independence of Lemma `\ref{lemm2}`: `etaCoordCount F z ω i` is independent
of `i : Fin k`. -/
theorem card_submodule_finrank_stdBasis_mem_const {F : Type*} [Field F] [Finite F]
    {k : ℕ} (z ω : ℕ) (i j : Fin k) :
    Nat.card { V : Submodule F (Fin k → F) //
        Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω ∧
          stdBasisVec (Fin k) F i ∈ V } =
      Nat.card { V : Submodule F (Fin k → F) //
        Module.finrank F V = z ∧ (stdBasisIndexSet V).card = ω ∧
          stdBasisVec (Fin k) F j ∈ V } := by
  cases nonempty_fintype F
  exact Nat.cast_injective
    ((card_submodule_finrank_stdBasis_mem_eq (F := F) z ω i).trans
      (card_submodule_finrank_stdBasis_mem_eq (F := F) z ω j).symm)

/-- Evaluation of `etaCoordCount` matching Lemma `\ref{lemm2}`. -/
theorem etaCoordCount_eq {F : Type*} [Field F] [Fintype F] {k : ℕ} (z ω : ℕ) (i : Fin k) :
    (etaCoordCount F z ω i : ℤ) =
      (zChoose (k - 1) ((ω : ℤ) - 1) : ℤ) *
        ∑ r ∈ Finset.Icc ω k,
          ((k - ω).choose (r - ω) : ℤ) *
            zqBinom (Fintype.card F : ℤ) (k - r) ((z : ℤ) - r) * (-1 : ℤ) ^ (r - ω) +
      ((k - 1).choose ω : ℤ) *
        ∑ r ∈ Finset.Icc (ω + 1) k,
          ((k - ω - 1).choose (r - ω - 1) : ℤ) *
            zqBinom (Fintype.card F : ℤ) (k - r) ((z : ℤ) - r) * (-1 : ℤ) ^ (r - ω) +
      ((k - 1).choose ω : ℤ) *
        ∑ r ∈ Finset.Icc ω (k - 1),
          ((k - 1 - ω).choose (r - ω) : ℤ) *
            zqBinom (Fintype.card F : ℤ) (k - r - 1) ((z : ℤ) - r - 1) * (-1 : ℤ) ^ (r - ω) := by
  rw [etaCoordCount_def]
  exact card_submodule_finrank_stdBasis_mem_eq z ω i

/-- Coordinate independence of `etaCoordCount`. -/
theorem etaCoordCount_const {F : Type*} [Field F] [Finite F] {k : ℕ} (z ω : ℕ)
    (i j : Fin k) :
    etaCoordCount F z ω i = etaCoordCount F z ω j := by
  rw [etaCoordCount_def, etaCoordCount_def]
  exact card_submodule_finrank_stdBasis_mem_const z ω i j

end SubspaceBasisCounts

end Papers.arxiv_2401_15722
