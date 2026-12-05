module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Dhar, "Classification of Certain
   Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy", arXiv:2406.17833,
   https://arxiv.org/abs/2406.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import PaperLib.Algebra.Lie.Generation
public import Papers.arxiv_2406_17833.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Regular Upper-Triangular Subalgebras, Star Support, and $\mathrm{SL}(n, \mathbb C)$-Conjugacy

This module builds the regular upper-triangular Lie subalgebra constructors (`mkRegularDiag`,
`mkStdRegular`, `IsStdRegular`), the star-matrix support (`starSupport`), the coordinate subspaces
$\mathbb C^n_k$ (`coordSubspace`, `rowCoordSubspace`), and the $\mathrm{SL}(n, \mathbb C)$-conjugacy
relation (`slConj`, `IsSLConjugate`, `signedPermSL`).

## Main declarations

* `mkRegularDiag`, `spanHSimple`, `mkStdRegular`, `IsStdRegular`: regular upper-triangular
  subalgebras of $\mathfrak{sl}(n, \mathbb C)$, with exact dimension formulas and uniqueness of
  generator sets.
* `starSupport`: the star-matrix support of a regular subalgebra.
* `coordSubspace`, `rowCoordSubspace`: column and row coordinate subspaces $\mathbb C^n_k$.
* `slConj`, `IsSLConjugate`: $\mathrm{SL}(n, \mathbb C)$-conjugacy on Lie subalgebras.
* `signedPermSL`, `slConj_signedPermSL_eMat`, `slConj_signedPermSL_hMat`,
  `slConj_signedPermSL_diag`, `isSLConjugate_of_signedPermSL`: signed permutation matrices in
  $\mathrm{SL}(n, \mathbb C)$ and their conjugation action on standard basis elements.

## Source correspondence

Corresponds to Section 1 (Definitions `def: regular subalgebra and star matrix` and $\mathbb C^n_i$)
and the $\mathrm{SL}(n, \mathbb C)$-conjugation setup of `arXiv:2406.17833`.

## Formalization notes

None in this module.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

private lemma sl_coe_sum' {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → sl (Fin n) ℂ) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Regular upper-triangular subalgebras -/

/-- Construct an upper-triangular regular subalgebra from a transitively closed set of strictly
upper-triangular pairs `SE` and an arbitrary diagonal subspace `D`. -/
def mkRegularDiag {n : ℕ} (SE : Finset (Fin n × Fin n)) (hclosed : IsTransClosed SE)
    (D : Submodule ℂ (sl (Fin n) ℂ)) : LieSubalgebra ℂ (sl (Fin n) ℂ) where
  carrier := {X | X ∈ upperSL n ∧ (∀ p ∈ upperPairs n, p ∉ SE → X.val p.1 p.2 = 0) ∧
    diagPart X ∈ D}
  add_mem' {X Y} hX hY := by
    refine ⟨(upperSL n).add_mem hX.1 hY.1, ?_, ?_⟩
    · intro p hp hpS
      simp [hX.2.1 p hp hpS, hY.2.1 p hp hpS]
    · rw [diagPart_add]; exact D.add_mem hX.2.2 hY.2.2
  zero_mem' := ⟨(upperSL n).zero_mem, fun _ _ _ ↦ by simp, by rw [diagPart_zero]; exact D.zero_mem⟩
  smul_mem' c {X} hX := by
    refine ⟨(upperSL n).smul_mem c hX.1, ?_, ?_⟩
    · intro p hp hpS
      simp [hX.2.1 p hp hpS]
    · rw [diagPart_smul]; exact D.smul_mem c hX.2.2
  lie_mem' {X Y} hX hY := by
    have hXu := mem_upperSL_iff.mp hX.1
    have hYu := mem_upperSL_iff.mp hY.1
    refine ⟨(upperSL n).lie_mem hX.1 hY.1, ?_, ?_⟩
    · intro ⟨i, j⟩ hij hnot
      rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k < i
      · rw [hXu i k hki, hYu i k hki]; ring
      · by_cases hjk : j < k
        · rw [hXu k j hjk, hYu k j hjk]; ring
        · have hik : i ≤ k := not_lt.mp hki
          have hkj : k ≤ j := not_lt.mp hjk
          rcases eq_or_lt_of_le hik with rfl | hik'
          · rw [hX.2.1 (i, j) hij hnot, hY.2.1 (i, j) hij hnot]; ring
          · rcases eq_or_lt_of_le hkj with hkj_eq | hkj'
            · subst hkj_eq
              rw [hX.2.1 (i, k) hij hnot, hY.2.1 (i, k) hij hnot]; ring
            · have hnotboth : (i, k) ∉ SE ∨ (k, j) ∉ SE := by
                by_contra hboth
                push Not at hboth
                have hc' : ∀ a b c : Fin n, (a, b) ∈ SE → (b, c) ∈ SE → (a, c) ∈ SE :=
                  (isTransClosed_def SE).mp hclosed
                exact hnot (hc' i k j hboth.1 hboth.2)
              rcases hnotboth with h1 | h2
              · rw [hX.2.1 (i, k) (mem_upperPairs_iff.mpr hik') h1,
                  hY.2.1 (i, k) (mem_upperPairs_iff.mpr hik') h1]; ring
              · rw [hX.2.1 (k, j) (mem_upperPairs_iff.mpr hkj') h2,
                  hY.2.1 (k, j) (mem_upperPairs_iff.mpr hkj') h2]; ring
    · have h0 : diagPart ⁅X, Y⁆ = 0 := by
        apply Subtype.ext; ext a b
        by_cases hab : a = b
        · subst hab
          simp only [val_diagPart_apply, ↓reduceIte, sl_bracket, Matrix.sub_apply,
            Matrix.mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hka : k < a
          · rw [hXu a k hka, hYu a k hka]; ring
          · by_cases hak : a < k
            · rw [hXu k a hak, hYu k a hak]; ring
            · have : k = a := le_antisymm (not_lt.mp hak) (not_lt.mp hka)
              subst this; ring
        · simp [hab]
      rw [h0]; exact D.zero_mem

@[simp]
lemma mem_mkRegularDiag_iff {n : ℕ} {SE : Finset (Fin n × Fin n)} {hclosed : IsTransClosed SE}
    {D : Submodule ℂ (sl (Fin n) ℂ)} {X : sl (Fin n) ℂ} :
    X ∈ mkRegularDiag SE hclosed D ↔
      X ∈ upperSL n ∧ (∀ p ∈ upperPairs n, p ∉ SE → X.val p.1 p.2 = 0) ∧ diagPart X ∈ D := by
  rfl

lemma mkRegularDiag_le_upperSL {n : ℕ} (SE : Finset (Fin n × Fin n)) (hclosed : IsTransClosed SE)
    (D : Submodule ℂ (sl (Fin n) ℂ)) :
    mkRegularDiag SE hclosed D ≤ upperSL n :=
  fun _ hX ↦ hX.1

lemma eMat_mem_mkRegularDiag_iff {n : ℕ} {SE : Finset (Fin n × Fin n)} {hclosed : IsTransClosed SE}
    {D : Submodule ℂ (sl (Fin n) ℂ)} {i j : Fin n} (hij : i < j) :
    eMat i j (ne_of_lt hij) ∈ mkRegularDiag SE hclosed D ↔ (i, j) ∈ SE := by
  constructor
  · intro hmem
    by_contra hnot
    have h0 := hmem.2.1 (i, j) (mem_upperPairs_iff.mpr hij) hnot
    simp at h0
  · intro hin
    refine ⟨strictlyUpperSL_le_upperSL n (eMat_mem_strictlyUpperSL hij), ?_, ?_⟩
    · intro ⟨a, b⟩ _ hnot
      simp only [val_eMat_apply]
      split_ifs with h
      · exact absurd (h.1 ▸ h.2 ▸ hin) hnot
      · rfl
    · rw [diagPart_eq_zero_of_mem_strictlyUpperSL (eMat_mem_strictlyUpperSL hij)]
      exact D.zero_mem

lemma diag_mem_mkRegularDiag_iff {n : ℕ} {SE : Finset (Fin n × Fin n)} {hclosed : IsTransClosed SE}
    {D : Submodule ℂ (sl (Fin n) ℂ)} {X : sl (Fin n) ℂ} (hX : X ∈ diagSL n) :
    X ∈ mkRegularDiag SE hclosed D ↔ X ∈ D := by
  rw [mem_mkRegularDiag_iff, diagPart_eq_self_of_mem_diagSL hX]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨diagSL_le_upperSL n hX, ?_, h⟩⟩
  intro p hp _
  exact mem_diagSL_iff.mp hX (ne_of_lt (mem_upperPairs_iff.mp hp))

/-- Coordinate equivalence splitting `mkRegularDiag` into its strictly upper part and diagonal
subspace `D`. -/
noncomputable def mkRegularDiagEquiv {n : ℕ} (SE : Finset (Fin n × Fin n))
    (hSE : SE ⊆ upperPairs n) (hclosed : IsTransClosed SE)
    (D : Submodule ℂ (sl (Fin n) ℂ)) (hD : D ≤ (diagSL n).toSubmodule) :
    mkRegularDiag SE hclosed D ≃ₗ[ℂ] ({p : Fin n × Fin n // p ∈ SE} → ℂ) × D where
  toFun X := (fun p ↦ X.1.val p.1.1 p.1.2, ⟨diagPart X.1, X.2.2.2⟩)
  map_add' X Y := by
    apply Prod.ext
    · ext p; simp
    · exact Subtype.ext (diagPart_add X.1 Y.1)
  map_smul' c X := by
    apply Prod.ext
    · ext p; simp
    · exact Subtype.ext (diagPart_smul c X.1)
  invFun fd :=
    ⟨(∑ p ∈ SE.attach,
        fd.1 p • eMat p.1.1 p.1.2 (ne_of_lt (mem_upperPairs_iff.mp (hSE p.2)))) + fd.2.1,
    by
      have h1 : (∑ p ∈ SE.attach,
          fd.1 p • eMat p.1.1 p.1.2 (ne_of_lt (mem_upperPairs_iff.mp (hSE p.2)))) ∈
          mkRegularDiag SE hclosed D :=
        Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
          ((eMat_mem_mkRegularDiag_iff (mem_upperPairs_iff.mp (hSE p.2))).mpr p.2)
      have h2 : fd.2.1 ∈ mkRegularDiag SE hclosed D :=
        (diag_mem_mkRegularDiag_iff (hD fd.2.2)).mpr fd.2.2
      exact (mkRegularDiag SE hclosed D).add_mem h1 h2⟩
  left_inv X := by
    apply Subtype.ext
    have hX := X.2
    have hsu : (∑ p ∈ SE.attach,
        X.1.val p.1.1 p.1.2 • eMat p.1.1 p.1.2 (ne_of_lt (mem_upperPairs_iff.mp (hSE p.2)))) =
        strictUpperPart X.1 := by
      rw [eq_sum_eMat_of_mem_strictlyUpperSL (strictUpperPart_mem_strictlyUpperSL hX.1)]
      apply Subtype.ext; ext a b
      rw [sl_coe_sum', sl_coe_sum', Matrix.sum_apply, Matrix.sum_apply]
      simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_eMat_apply]
      by_cases hab : (a, b) ∈ SE
      · have hab' : (a, b) ∈ upperPairs n := hSE hab
        have hne : a ≠ b := ne_of_lt (mem_upperPairs_iff.mp hab')
        have hval : (strictUpperPart X.1).val a b = X.1.val a b := by
          simp [strictUpperPart_def, hne]
        rw [Finset.sum_eq_single ⟨(a, b), hab⟩, Finset.sum_eq_single ⟨(a, b), hab'⟩]
        · simp [hval]
        · intro q _ hne'
          have : ¬(q.1.1 = a ∧ q.1.2 = b) := by
            rintro ⟨h1, h2⟩; exact hne' (Subtype.ext (Prod.ext h1 h2))
          simp [this]
        · intro h; exact absurd (Finset.mem_attach _ _) h
        · intro q _ hne'
          have : ¬(q.1.1 = a ∧ q.1.2 = b) := by
            rintro ⟨h1, h2⟩; exact hne' (Subtype.ext (Prod.ext h1 h2))
          simp [this]
        · intro h; exact absurd (Finset.mem_attach _ _) h
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · intro q _
          by_cases hq : q.1.1 = a ∧ q.1.2 = b
          · have hqeq : q.1 = (a, b) := Prod.ext hq.1 hq.2
            have hqnot : q.1 ∉ SE := hqeq ▸ hab
            have hne : q.1.1 ≠ q.1.2 := ne_of_lt (mem_upperPairs_iff.mp q.2)
            have hzero : (strictUpperPart X.1).val q.1.1 q.1.2 = 0 := by
              simp [strictUpperPart_def, hne, hX.2.1 q.1 q.2 hqnot]
            simp [hzero]
          · simp [hq]
        · intro q _
          have : ¬(q.1.1 = a ∧ q.1.2 = b) := by
            rintro ⟨h1, h2⟩; exact hab (by rw [← h1, ← h2]; exact q.2)
          simp [this]
    change (∑ p ∈ SE.attach,
      X.1.val p.1.1 p.1.2 • eMat p.1.1 p.1.2 (ne_of_lt (mem_upperPairs_iff.mp (hSE p.2)))) +
      diagPart X.1 = X.1
    rw [hsu, add_comm, diagPart_add_strictUpperPart]
  right_inv fd := by
    apply Prod.ext
    · ext p
      change ((∑ q ∈ SE.attach,
          fd.1 q • eMat q.1.1 q.1.2 (ne_of_lt (mem_upperPairs_iff.mp (hSE q.2)))) +
        fd.2.1).val p.1.1 p.1.2 = fd.1 p
      rw [AddSubmonoid.coe_add, Matrix.add_apply, sl_coe_sum', Matrix.sum_apply]
      have hne : p.1.1 ≠ p.1.2 := ne_of_lt (mem_upperPairs_iff.mp (hSE p.2))
      have hd0 : fd.2.1.val p.1.1 p.1.2 = 0 := mem_diagSL_iff.mp (hD fd.2.2) hne
      rw [hd0, add_zero]
      simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_eMat_apply]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hne'
        have : ¬(q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := by
          rintro ⟨h1, h2⟩; exact hne' (Subtype.ext (Prod.ext h1 h2))
        simp [this]
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · apply Subtype.ext
      change diagPart ((∑ q ∈ SE.attach,
          fd.1 q • eMat q.1.1 q.1.2 (ne_of_lt (mem_upperPairs_iff.mp (hSE q.2)))) +
        fd.2.1) = fd.2.1
      rw [diagPart_add]
      have hsu : (∑ q ∈ SE.attach,
          fd.1 q • eMat q.1.1 q.1.2 (ne_of_lt (mem_upperPairs_iff.mp (hSE q.2)))) ∈
          strictlyUpperSL n :=
        Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _
          (eMat_mem_strictlyUpperSL (mem_upperPairs_iff.mp (hSE q.2)))
      rw [diagPart_eq_zero_of_mem_strictlyUpperSL hsu, zero_add,
        diagPart_eq_self_of_mem_diagSL (hD fd.2.2)]

/-- Exact dimension of `mkRegularDiag SE hclosed D`. -/
theorem finrank_mkRegularDiag {n : ℕ} (SE : Finset (Fin n × Fin n)) (hSE : SE ⊆ upperPairs n)
    (hclosed : IsTransClosed SE) (D : Submodule ℂ (sl (Fin n) ℂ))
    (hD : D ≤ (diagSL n).toSubmodule) :
    Module.finrank ℂ (mkRegularDiag SE hclosed D) =
      SE.card + Module.finrank ℂ D := by
  rw [(mkRegularDiagEquiv SE hSE hclosed D hD).finrank_eq, Module.finrank_prod,
    Module.finrank_pi, Fintype.card_coe]

/-- The diagonal subspace spanned by `{hSimple i | i ∈ SH}`. -/
def spanHSimple {n : ℕ} (SH : Finset (Fin (n - 1))) : Submodule ℂ (sl (Fin n) ℂ) :=
  Submodule.span ℂ (hSimple '' (SH : Set (Fin (n - 1))))

lemma spanHSimple_le_diagSL {n : ℕ} (SH : Finset (Fin (n - 1))) :
    spanHSimple SH ≤ (diagSL n).toSubmodule := by
  rw [spanHSimple, Submodule.span_le]
  rintro _ ⟨i, _, rfl⟩
  exact hSimple_mem_diagSL i

lemma mem_spanHSimple_iff {n : ℕ} {SH : Finset (Fin (n - 1))} {X : sl (Fin n) ℂ} :
    X ∈ spanHSimple SH ↔ X ∈ diagSL n ∧ ∀ i : Fin (n - 1), i ∉ SH → corootCoord X i = 0 := by
  constructor
  · intro hX
    have hdiag : X ∈ diagSL n := spanHSimple_le_diagSL SH hX
    refine ⟨hdiag, fun i hi ↦ ?_⟩
    have hlin : ∀ Y ∈ spanHSimple SH, corootCoord Y i = 0 := by
      intro Y hY
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [corootCoord_add, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [corootCoord_smul, ha, mul_zero]) hY
      rintro _ ⟨k, hk, rfl⟩
      have hne : k ≠ i := fun heq ↦ hi (heq ▸ hk)
      simp [hne]
    exact hlin X hX
  · rintro ⟨hdiag, hzero⟩
    rw [eq_sum_corootCoord_hSimple hdiag]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ SH
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hzero i hi, zero_smul]; exact Submodule.zero_mem _

lemma finrank_spanHSimple {n : ℕ} (SH : Finset (Fin (n - 1))) :
    Module.finrank ℂ (spanHSimple SH) = SH.card := by
  have heq : spanHSimple SH ≃ₗ[ℂ] ({i : Fin (n - 1) // i ∈ SH} → ℂ) :=
    { toFun := fun X i ↦ corootCoord X.1 i.1
      map_add' := fun X Y ↦ by ext i; simp
      map_smul' := fun c X ↦ by ext i; simp
      invFun := fun f ↦ ⟨∑ i ∈ SH.attach, f i • hSimple i.1,
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i.1, i.2, rfl⟩)⟩
      left_inv := fun X ↦ by
        apply Subtype.ext
        have hX := mem_spanHSimple_iff.mp X.2
        change ∑ i ∈ SH.attach, corootCoord X.1 i.1 • hSimple i.1 = X.1
        calc ∑ i ∈ SH.attach, corootCoord X.1 i.1 • hSimple i.1
            = ∑ i ∈ SH, corootCoord X.1 i • hSimple i :=
              Finset.sum_attach SH (fun i ↦ corootCoord X.1 i • hSimple i)
          _ = ∑ i : Fin (n - 1), corootCoord X.1 i • hSimple i := by
              refine Finset.sum_subset (Finset.subset_univ SH) fun i _ hi ↦ ?_
              rw [hX.2 i hi, zero_smul]
          _ = X.1 := (eq_sum_corootCoord_hSimple hX.1).symm
      right_inv := fun f ↦ by
        ext ⟨k, hk⟩
        change corootCoord (∑ i ∈ SH.attach, f i • hSimple i.1) k = f ⟨k, hk⟩
        rw [corootCoord_sum, Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro i _ hne
          have : i.1 ≠ k := fun h ↦ hne (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_attach _ _) h }
  rw [heq.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- Construct a standard regular upper-triangular subalgebra spanned by `{E_{ij} | (i,j) ∈ SE}`
and `{H_i | i ∈ SH}`. -/
def mkStdRegular {n : ℕ} (SE : Finset (Fin n × Fin n)) (hclosed : IsTransClosed SE)
    (SH : Finset (Fin (n - 1))) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkRegularDiag SE hclosed (spanHSimple SH)

@[simp]
lemma mem_mkStdRegular_iff {n : ℕ} {SE : Finset (Fin n × Fin n)} {hclosed : IsTransClosed SE}
    {SH : Finset (Fin (n - 1))} {X : sl (Fin n) ℂ} :
    X ∈ mkStdRegular SE hclosed SH ↔
      X ∈ upperSL n ∧ (∀ p ∈ upperPairs n, p ∉ SE → X.val p.1 p.2 = 0) ∧
        ∀ i : Fin (n - 1), i ∉ SH → corootCoord X i = 0 := by
  simp only [mkStdRegular, mem_mkRegularDiag_iff, mem_spanHSimple_iff,
    diagPart_mem_diagSL, true_and, corootCoord_diagPart]

lemma eMat_mem_mkStdRegular_iff {n : ℕ} {SE : Finset (Fin n × Fin n)} {hclosed : IsTransClosed SE}
    {SH : Finset (Fin (n - 1))} {i j : Fin n} (hij : i < j) :
    eMat i j (ne_of_lt hij) ∈ mkStdRegular SE hclosed SH ↔ (i, j) ∈ SE :=
  eMat_mem_mkRegularDiag_iff hij

lemma hSimple_mem_mkStdRegular_iff {n : ℕ} {SE : Finset (Fin n × Fin n)}
    {hclosed : IsTransClosed SE} {SH : Finset (Fin (n - 1))} (i : Fin (n - 1)) :
    hSimple i ∈ mkStdRegular SE hclosed SH ↔ i ∈ SH := by
  rw [mem_mkStdRegular_iff]
  constructor
  · intro h
    by_contra hi
    have h0 := h.2.2 i hi
    simp at h0
  · intro hi
    refine ⟨diagSL_le_upperSL n (hSimple_mem_diagSL i), ?_, ?_⟩
    · intro p hp _
      exact mem_diagSL_iff.mp (hSimple_mem_diagSL i) (ne_of_lt (mem_upperPairs_iff.mp hp))
    · intro k hk
      have hne : i ≠ k := fun heq ↦ hk (heq ▸ hi)
      simp [hne]

/-- Dimension of `mkStdRegular SE hclosed SH` is `SE.card + SH.card` when `SE ⊆ upperPairs n`. -/
theorem finrank_mkStdRegular {n : ℕ} (SE : Finset (Fin n × Fin n)) (hSE : SE ⊆ upperPairs n)
    (hclosed : IsTransClosed SE) (SH : Finset (Fin (n - 1))) :
    Module.finrank ℂ (mkStdRegular SE hclosed SH) = SE.card + SH.card := by
  rw [mkStdRegular, finrank_mkRegularDiag SE hSE hclosed _ (spanHSimple_le_diagSL SH),
    finrank_spanHSimple]

/-- Two `mkStdRegular` subalgebras with `SE₁, SE₂ ⊆ upperPairs n` are equal iff their generator
sets `(SE, SH)` coincide. -/
theorem mkStdRegular_eq_iff {n : ℕ} {SE₁ SE₂ : Finset (Fin n × Fin n)}
    (hSE₁ : SE₁ ⊆ upperPairs n) (hSE₂ : SE₂ ⊆ upperPairs n)
    {hc₁ : IsTransClosed SE₁} {hc₂ : IsTransClosed SE₂}
    {SH₁ SH₂ : Finset (Fin (n - 1))} :
    mkStdRegular SE₁ hc₁ SH₁ = mkStdRegular SE₂ hc₂ SH₂ ↔ SE₁ = SE₂ ∧ SH₁ = SH₂ := by
  constructor
  · intro heq
    constructor
    · ext ⟨i, j⟩
      by_cases hij : i < j
      · rw [← eMat_mem_mkStdRegular_iff (hclosed := hc₁) (SH := SH₁) hij,
          ← eMat_mem_mkStdRegular_iff (hclosed := hc₂) (SH := SH₂) hij, heq]
      · have h1 : (i, j) ∉ SE₁ := fun h ↦ hij (mem_upperPairs_iff.mp (hSE₁ h))
        have h2 : (i, j) ∉ SE₂ := fun h ↦ hij (mem_upperPairs_iff.mp (hSE₂ h))
        simp [h1, h2]
    · ext i
      rw [← hSimple_mem_mkStdRegular_iff (SE := SE₁) (hclosed := hc₁),
        ← hSimple_mem_mkStdRegular_iff (SE := SE₂) (hclosed := hc₂), heq]
  · rintro ⟨rfl, rfl⟩; rfl

/-- The submodule of `mkStdRegular SE hclosed SH` equals the linear span of its `E` and `H`
generators. -/
theorem mkStdRegular_toSubmodule_eq_span {n : ℕ} (SE : Finset (Fin n × Fin n))
    (hSE : SE ⊆ upperPairs n) (hclosed : IsTransClosed SE) (SH : Finset (Fin (n - 1))) :
    (mkStdRegular SE hclosed SH).toSubmodule =
      Submodule.span ℂ
        ({X | ∃ (p : Fin n × Fin n) (hp : p ∈ SE),
          X = eMat p.1 p.2 (ne_of_lt (mem_upperPairs_iff.mp (hSE hp)))} ∪
          (hSimple '' (SH : Set (Fin (n - 1))))) := by
  apply le_antisymm
  · intro X hX
    have hX' : X ∈ mkStdRegular SE hclosed SH := hX
    rw [mem_mkStdRegular_iff] at hX'
    rw [eq_sum_eMat_add_sum_hSimple hX'.1]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun p _ ↦ ?_)
      (Submodule.sum_mem _ fun i _ ↦ ?_)
    · by_cases hp : p.1 ∈ SE
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨p.1, hp, rfl⟩))
      · rw [hX'.2.1 p.1 p.2 hp, zero_smul]; exact Submodule.zero_mem _
    · by_cases hi : i ∈ SH
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, hi, rfl⟩))
      · rw [hX'.2.2 i hi, zero_smul]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro X (⟨p, hp, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact (eMat_mem_mkStdRegular_iff (mem_upperPairs_iff.mp (hSE hp))).mpr hp
    · exact (hSimple_mem_mkStdRegular_iff i).mpr hi

/-- A Lie subalgebra `L` of $\mathfrak{sl}(n, \mathbb C)$ is a standard regular upper-triangular
subalgebra if it is spanned by a subset of $E \cup H$. -/
def IsStdRegular {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) : Prop :=
  ∃ (SE : Finset (Fin n × Fin n)) (_ : SE ⊆ upperPairs n) (hclosed : IsTransClosed SE)
    (SH : Finset (Fin (n - 1))), L = mkStdRegular SE hclosed SH

lemma isStdRegular_def {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    IsStdRegular L =
      ∃ (SE : Finset (Fin n × Fin n)) (_ : SE ⊆ upperPairs n) (hclosed : IsTransClosed SE)
        (SH : Finset (Fin (n - 1))), L = mkStdRegular SE hclosed SH := by rfl

/-- A span of a subset of $E \cup H$ forms a Lie subalgebra if and only if its nilpotent index
set `SE` is transitively closed. -/
theorem isStdRegular_iff_span {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    IsStdRegular L ↔
      ∃ (SE : Finset (Fin n × Fin n)) (hSE : SE ⊆ upperPairs n) (SH : Finset (Fin (n - 1))),
        L.toSubmodule = Submodule.span ℂ
          ({X | ∃ (p : Fin n × Fin n) (hp : p ∈ SE),
            X = eMat p.1 p.2 (ne_of_lt (mem_upperPairs_iff.mp (hSE hp)))} ∪
            (hSimple '' (SH : Set (Fin (n - 1))))) := by
  constructor
  · rintro ⟨SE, hSE, hc, SH, rfl⟩
    exact ⟨SE, hSE, SH, mkStdRegular_toSubmodule_eq_span SE hSE hc SH⟩
  · rintro ⟨SE, hSE, SH, hspan⟩
    have hzeroE : ∀ X ∈ L, ∀ p ∈ upperPairs n, p ∉ SE → X.val p.1 p.2 = 0 := by
      intro X hX p hp hnot
      have hX' : X ∈ L.toSubmodule := hX
      rw [hspan] at hX'
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb])
        (fun c a _ ha ↦ by simp [ha]) hX'
      rintro _ (⟨q, hq, rfl⟩ | ⟨i, _, rfl⟩)
      · simp only [val_eMat_apply]
        split_ifs with h
        · have hqp : q = p := Prod.ext h.1 h.2
          exact absurd (hqp ▸ hq) hnot
        · rfl
      · exact mem_diagSL_iff.mp (hSimple_mem_diagSL i) (ne_of_lt (mem_upperPairs_iff.mp hp))
    have hc : IsTransClosed SE := by
      rw [isTransClosed_def]
      intro i k j hik hkj
      have hlt1 : i < k := mem_upperPairs_iff.mp (hSE hik)
      have hlt2 : k < j := mem_upperPairs_iff.mp (hSE hkj)
      have hlt3 : i < j := lt_trans hlt1 hlt2
      have hmem1 : eMat i k (ne_of_lt hlt1) ∈ L := by
        change eMat i k (ne_of_lt hlt1) ∈ L.toSubmodule
        rw [hspan]; exact Submodule.subset_span (Or.inl ⟨(i, k), hik, rfl⟩)
      have hmem2 : eMat k j (ne_of_lt hlt2) ∈ L := by
        change eMat k j (ne_of_lt hlt2) ∈ L.toSubmodule
        rw [hspan]; exact Submodule.subset_span (Or.inl ⟨(k, j), hkj, rfl⟩)
      have hbr : eMat i j (ne_of_lt hlt3) ∈ L := by
        rw [← lie_eMat_eMat_of_eq (ne_of_lt hlt1) (ne_of_lt hlt2) (ne_of_lt hlt3)]
        exact L.lie_mem hmem1 hmem2
      by_contra hnot
      have h0 := hzeroE _ hbr (i, j) (mem_upperPairs_iff.mpr hlt3) hnot
      simp at h0
    refine ⟨SE, hSE, hc, SH, ?_⟩
    apply LieSubalgebra.toSubmodule_injective
    rw [hspan, mkStdRegular_toSubmodule_eq_span SE hSE hc SH]

/-- The star-matrix support of a Lie subalgebra `L`: the finite set of strictly upper-triangular
pairs `(i, j)` with `E_{ij} ∈ L` (Definition `def: regular subalgebra and star matrix`). -/
noncomputable def starSupport {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    Finset (Fin n × Fin n) := by
  classical
  exact (upperPairs n).filter fun p ↦
    if h : p.1 < p.2 then eMat p.1 p.2 (ne_of_lt h) ∈ L else False

lemma mem_starSupport_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} {p : Fin n × Fin n} :
    p ∈ starSupport L ↔ ∃ h : p.1 < p.2, eMat p.1 p.2 (ne_of_lt h) ∈ L := by
  classical
  simp only [starSupport, Finset.mem_filter, mem_upperPairs_iff]
  constructor
  · rintro ⟨h, hm⟩
    simp only [h, ↓reduceDIte] at hm
    exact ⟨h, hm⟩
  · rintro ⟨h, hm⟩
    exact ⟨h, by simp only [h, ↓reduceDIte]; exact hm⟩

lemma starSupport_subset_upperPairs {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    starSupport L ⊆ upperPairs n := by
  intro p hp
  exact mem_upperPairs_iff.mpr (mem_starSupport_iff.mp hp).1

lemma starSupport_mkRegularDiag {n : ℕ} (SE : Finset (Fin n × Fin n)) (hSE : SE ⊆ upperPairs n)
    (hclosed : IsTransClosed SE) (D : Submodule ℂ (sl (Fin n) ℂ)) :
    starSupport (mkRegularDiag SE hclosed D) = SE := by
  ext ⟨i, j⟩
  rw [mem_starSupport_iff]
  constructor
  · rintro ⟨hij, hmem⟩
    exact (eMat_mem_mkRegularDiag_iff hij).mp hmem
  · intro hin
    have hij : i < j := mem_upperPairs_iff.mp (hSE hin)
    exact ⟨hij, (eMat_mem_mkRegularDiag_iff hij).mpr hin⟩

lemma starSupport_mkStdRegular {n : ℕ} (SE : Finset (Fin n × Fin n)) (hSE : SE ⊆ upperPairs n)
    (hclosed : IsTransClosed SE) (SH : Finset (Fin (n - 1))) :
    starSupport (mkStdRegular SE hclosed SH) = SE :=
  starSupport_mkRegularDiag SE hSE hclosed _

/-! ### Coordinate subspaces $\mathbb C^n_k$ -/

/-- The coordinate subspace $\mathbb C^n_k \subseteq \mathbb C^n$ of column vectors supported on
the first `k` coordinates (0-indexed: entries with index `≥ k` vanish). -/
def coordSubspace (n k : ℕ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ j : Fin n, k ≤ j.val → v j = 0}
  add_mem' {u v} hu hv j hj := by simp [hu j hj, hv j hj]
  zero_mem' j _ := rfl
  smul_mem' c {v} hv j hj := by simp [hv j hj]

@[simp]
lemma mem_coordSubspace_iff {n k : ℕ} {v : Fin n → ℂ} :
    v ∈ coordSubspace n k ↔ ∀ j : Fin n, k ≤ j.val → v j = 0 := by rfl

/-- The complementary coordinate subspace of row vectors whose first `k` entries vanish. -/
def rowCoordSubspace (n k : ℕ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ j : Fin n, j.val < k → v j = 0}
  add_mem' {u v} hu hv j hj := by simp [hu j hj, hv j hj]
  zero_mem' j _ := rfl
  smul_mem' c {v} hv j hj := by simp [hv j hj]

@[simp]
lemma mem_rowCoordSubspace_iff {n k : ℕ} {v : Fin n → ℂ} :
    v ∈ rowCoordSubspace n k ↔ ∀ j : Fin n, j.val < k → v j = 0 := by rfl

/-- Dimension of `coordSubspace n k` is `min k n`. -/
theorem finrank_coordSubspace (n k : ℕ) :
    Module.finrank ℂ (coordSubspace n k) = min k n := by
  have heq : coordSubspace n k ≃ₗ[ℂ] ({j : Fin n // j.val < k} → ℂ) :=
    { toFun := fun v j ↦ v.1 j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun j ↦ if h : j.val < k then f ⟨j, h⟩ else 0, by
        intro j hj; simp [not_lt.mpr hj]⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; ext j
        by_cases hj : j.val < k
        · simp [hj]
        · simp [hj, v.2 j (not_lt.mp hj)]
      right_inv := fun f ↦ by ext ⟨j, hj⟩; simp [hj] }
  rw [heq.finrank_eq, Module.finrank_pi, Fintype.card_subtype]
  have hcard : (Finset.univ.filter fun j : Fin n ↦ j.val < k).card =
      (Finset.range (min k n)).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr (lt_min hj j.isLt)
    · intro a _ b _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨m, lt_of_lt_of_le hm (min_le_right k n)⟩, ?_, rfl⟩
      simp [lt_of_lt_of_le hm (min_le_left k n)]
  rw [hcard, Finset.card_range]

/-- Dimension of `rowCoordSubspace n k` is `n - k`. -/
theorem finrank_rowCoordSubspace (n k : ℕ) :
    Module.finrank ℂ (rowCoordSubspace n k) = n - k := by
  have heq : rowCoordSubspace n k ≃ₗ[ℂ] ({j : Fin n // k ≤ j.val} → ℂ) :=
    { toFun := fun v j ↦ v.1 j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun j ↦ if h : k ≤ j.val then f ⟨j, h⟩ else 0, by
        intro j hj; simp [not_le.mpr hj]⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; ext j
        by_cases hj : k ≤ j.val
        · simp [hj]
        · simp [hj, v.2 j (not_le.mp hj)]
      right_inv := fun f ↦ by ext ⟨j, hj⟩; simp [hj] }
  rw [heq.finrank_eq, Module.finrank_pi, Fintype.card_subtype]
  have hcard : (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val).card =
      (Finset.range (n - k)).card := by
    refine Finset.card_bij (fun j _ ↦ j.val - k) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨m + k, by omega⟩, ?_, ?_⟩
      · simp
      · dsimp; omega
  rw [hcard, Finset.card_range]

/-! ### $\mathrm{SL}(n, \mathbb C)$-conjugacy and signed permutation matrices -/

/-- Conjugation automorphism `X ↦ g X g⁻¹` of $\mathfrak{sl}(n, \mathbb C)$ by
`g ∈ SL(n, ℂ)`. -/
noncomputable def slConj {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    sl (Fin n) ℂ ≃ₗ⁅ℂ⁆ sl (Fin n) ℂ :=
  LieAlgebra.SpecialLinear.slConjLieEquiv g.toGL

private lemma matrix_inv_eq_sl_inv {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    (g : Matrix (Fin n) (Fin n) ℂ)⁻¹ =
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  have h1 : (g : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [g.2]; exact isUnit_one)
  have h2 : (g : Matrix (Fin n) (Fin n) ℂ) *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hunit : IsUnit (g : Matrix (Fin n) (Fin n) ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [g.2]; exact isUnit_one)
  exact hunit.mul_left_cancel (h1.trans h2.symm)

@[simp]
lemma val_slConj {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (X : sl (Fin n) ℂ) :
    (slConj g X).val =
      (g : Matrix (Fin n) (Fin n) ℂ) * X.val *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  have h := LieAlgebra.SpecialLinear.val_slConjLieEquiv g.toGL X
  rw [slConj, h]
  have hcoe : ((g.toGL : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (g : Matrix (Fin n) (Fin n) ℂ) := rfl
  rw [hcoe, matrix_inv_eq_sl_inv g]

@[simp]
lemma val_slConj_symm {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (X : sl (Fin n) ℂ) :
    ((slConj g).symm X).val =
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * X.val *
        (g : Matrix (Fin n) (Fin n) ℂ) := by
  have h := LieAlgebra.SpecialLinear.val_slConjLieEquiv_symm g.toGL X
  rw [slConj, h]
  have hcoe : ((g.toGL : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (g : Matrix (Fin n) (Fin n) ℂ) := rfl
  rw [hcoe, matrix_inv_eq_sl_inv g]

@[simp]
lemma slConj_one {n : ℕ} (X : sl (Fin n) ℂ) :
    slConj (1 : Matrix.SpecialLinearGroup (Fin n) ℂ) X = X := by
  apply Subtype.ext; simp

lemma slConj_mul {n : ℕ} (g h : Matrix.SpecialLinearGroup (Fin n) ℂ) (X : sl (Fin n) ℂ) :
    slConj (g * h) X = slConj g (slConj h X) := by
  apply Subtype.ext
  rw [val_slConj, val_slConj, val_slConj, mul_inv_rev,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp [Matrix.mul_assoc]

lemma slConj_inv {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (X : sl (Fin n) ℂ) :
    slConj g⁻¹ X = (slConj g).symm X := by
  apply Subtype.ext
  rw [val_slConj, val_slConj_symm, inv_inv]

/-- Two Lie subalgebras of $\mathfrak{sl}(n, \mathbb C)$ are $\mathrm{SL}(n, \mathbb C)$-conjugate
if some `g ∈ SL(n, ℂ)` conjugates one onto the other. -/
def IsSLConjugate {n : ℕ} (L M : LieSubalgebra ℂ (sl (Fin n) ℂ)) : Prop :=
  ∃ g : Matrix.SpecialLinearGroup (Fin n) ℂ, L.map (slConj g).toLieHom = M

lemma isSLConjugate_def {n : ℕ} (L M : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    IsSLConjugate L M =
      ∃ g : Matrix.SpecialLinearGroup (Fin n) ℂ, L.map (slConj g).toLieHom = M := by rfl

lemma IsSLConjugate.refl {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) : IsSLConjugate L L := by
  refine ⟨1, ?_⟩
  ext X
  simp [LieSubalgebra.mem_map]

lemma IsSLConjugate.symm {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) : IsSLConjugate M L := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g⁻¹, ?_⟩
  ext X
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
    have : slConj g⁻¹ (slConj g Y) = Y := by rw [← slConj_mul, inv_mul_cancel, slConj_one]
    simpa [this] using hY
  · intro hX
    refine ⟨slConj g X, ⟨X, hX, rfl⟩, ?_⟩
    rw [← slConj_mul, inv_mul_cancel, slConj_one]

lemma IsSLConjugate.trans {n : ℕ} {L M N : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h1 : IsSLConjugate L M) (h2 : IsSLConjugate M N) : IsSLConjugate L N := by
  obtain ⟨g₁, rfl⟩ := h1
  obtain ⟨g₂, rfl⟩ := h2
  refine ⟨g₂ * g₁, ?_⟩
  ext X
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨slConj g₁ Y, ⟨Y, hY, rfl⟩, (slConj_mul g₂ g₁ Y).symm⟩
  · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
    exact ⟨Y, hY, slConj_mul g₂ g₁ Y⟩

/-- Conjugate subalgebras have the same dimension. -/
theorem IsSLConjugate.finrank_eq {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) : Module.finrank ℂ L = Module.finrank ℂ M := by
  obtain ⟨g, rfl⟩ := h
  exact (LieEquiv.lieSubalgebraMap L (slConj g)).toLinearEquiv.finrank_eq

/-- Diagonal sign vector `±1` adjusting a permutation matrix to $\mathrm{SL}(n, \mathbb C)$. -/
def permSignDiag {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℂ :=
  if i.val = 0 then (Equiv.Perm.sign σ : ℂ) else 1

lemma permSignDiag_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permSignDiag σ i * permSignDiag σ i = 1 := by
  simp only [permSignDiag]
  split_ifs
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · ring

lemma permSignDiag_ne_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permSignDiag σ i ≠ 0 := by
  intro h
  have h1 := permSignDiag_mul_self σ i
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- A signed permutation matrix in $\mathrm{SL}(n, \mathbb C)$ whose conjugation sends
$E_{ij} \mapsto \pm E_{\sigma(i), \sigma(j)}$ and $H_{pq} \mapsto H_{\sigma(p), \sigma(q)}$. -/
def signedPermSL {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.SpecialLinearGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal (permSignDiag σ) * (σ⁻¹).permMatrix ℂ, by
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation, map_inv,
      Int.units_inv_eq_self]
    cases n with
    | zero =>
      have hσ : σ = 1 := Subsingleton.elim _ _
      simp [hσ]
    | succ m =>
      have hprod : (∏ i : Fin (m + 1), permSignDiag σ i) = (Equiv.Perm.sign σ : ℂ) := by
        rw [Finset.prod_eq_single (0 : Fin (m + 1))]
        · simp [permSignDiag]
        · intro i _ hi
          have h0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [permSignDiag, h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hprod]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]⟩

private lemma val_signedPermSL_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (((signedPermSL σ)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      σ.permMatrix ℂ * Matrix.diagonal (permSignDiag σ) := by
  have hmul : (signedPermSL σ : Matrix (Fin n) (Fin n) ℂ) *
      (σ.permMatrix ℂ * Matrix.diagonal (permSignDiag σ)) = 1 := by
    change Matrix.diagonal (permSignDiag σ) * (σ⁻¹).permMatrix ℂ *
      (σ.permMatrix ℂ * Matrix.diagonal (permSignDiag σ)) = 1
    calc Matrix.diagonal (permSignDiag σ) * (σ⁻¹).permMatrix ℂ *
          (σ.permMatrix ℂ * Matrix.diagonal (permSignDiag σ))
        = Matrix.diagonal (permSignDiag σ) *
          ((σ⁻¹).permMatrix ℂ * σ.permMatrix ℂ) * Matrix.diagonal (permSignDiag σ) := by
          simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (permSignDiag σ) * Matrix.diagonal (permSignDiag σ) := by
          rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one, Matrix.mul_one]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [permSignDiag_mul_self]
          · simp [hij]
  have h1 : (signedPermSL σ : Matrix (Fin n) (Fin n) ℂ) *
      (((signedPermSL σ)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hunit : IsUnit (signedPermSL σ : Matrix (Fin n) (Fin n) ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [(signedPermSL σ).2]; exact isUnit_one)
  exact hunit.mul_left_cancel (h1.trans hmul.symm)

private lemma signedPermSL_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (signedPermSL σ : Matrix (Fin n) (Fin n) ℂ) a b =
      if σ b = a then permSignDiag σ a else 0 := by
  change (Matrix.diagonal (permSignDiag σ) * (σ⁻¹).permMatrix ℂ) a b = _
  rw [Matrix.diagonal_mul]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, mul_ite, mul_one, mul_zero]
  have hiff : ((Equiv.symm σ) a = b) ↔ (σ b = a) := by
    constructor
    · intro h; rw [← h, σ.apply_symm_apply]
    · intro h; rw [← h, σ.symm_apply_apply]
  by_cases h : σ b = a
  · simp [h, hiff.mpr h]
  · have h' : (Equiv.symm σ) a ≠ b := fun heq ↦ h (hiff.mp heq)
    simp [h, h']

private lemma signedPermSL_inv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (((signedPermSL σ)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) a b =
      if σ a = b then permSignDiag σ b else 0 := by
  rw [val_signedPermSL_inv, Matrix.mul_diagonal]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, ite_mul, one_mul, zero_mul]

/-- Entrywise formula for conjugation by `signedPermSL σ`. -/
theorem val_slConj_signedPermSL_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : sl (Fin n) ℂ)
    (a b : Fin n) :
    (slConj (signedPermSL σ) X).val a b =
      permSignDiag σ a * X.val (σ.symm a) (σ.symm b) * permSignDiag σ b := by
  rw [val_slConj, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, signedPermSL_apply, signedPermSL_inv_apply]
  have hinner : ∀ k : Fin n,
      (∑ x : Fin n, (if σ x = a then permSignDiag σ a else 0) * X.val x k) =
        permSignDiag σ a * X.val (σ.symm a) k := by
    intro k
    rw [Finset.sum_eq_single (σ.symm a)]
    · simp
    · intro x _ hx
      have hne : σ x ≠ a := fun h ↦ hx (by rw [← h, σ.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_eq_single (σ.symm b)]
  · simp
  · intro k _ hk
    have hne : σ k ≠ b := fun h ↦ hk (by rw [← h, σ.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conjugation by `signedPermSL σ` sends `E_{ij}` to a nonzero (`±1`) scalar multiple of
`E_{σ i, σ j}`. -/
theorem slConj_signedPermSL_eMat {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    ∃ c : ℂ, c ≠ 0 ∧ slConj (signedPermSL σ) (eMat i j hij) =
      c • eMat (σ i) (σ j) (σ.injective.ne hij) := by
  refine ⟨permSignDiag σ (σ i) * permSignDiag σ (σ j),
    mul_ne_zero (permSignDiag_ne_zero σ _) (permSignDiag_ne_zero σ _), ?_⟩
  apply Subtype.ext; ext a b
  rw [val_slConj_signedPermSL_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
    val_eMat_apply, val_eMat_apply]
  by_cases ha : σ i = a
  · subst ha
    by_cases hb : σ j = b
    · subst hb
      simp only [σ.symm_apply_apply, and_self, ↓reduceIte]; ring
    · have hb' : j ≠ σ.symm b := fun h ↦ hb (by rw [h, σ.apply_symm_apply])
      simp only [σ.symm_apply_apply, hb, hb', and_false, ↓reduceIte]; ring
  · have ha' : i ≠ σ.symm a := fun h ↦ ha (by rw [h, σ.apply_symm_apply])
    simp only [ha, ha', false_and, ↓reduceIte]; ring

/-- Conjugation by `signedPermSL σ` sends `H_{pq}` to `H_{σ p, σ q}`. -/
theorem slConj_signedPermSL_hMat {n : ℕ} (σ : Equiv.Perm (Fin n)) (p q : Fin n) :
    slConj (signedPermSL σ) (hMat p q) = hMat (σ p) (σ q) := by
  apply Subtype.ext; ext a b
  rw [val_slConj_signedPermSL_apply, val_hMat_apply, val_hMat_apply]
  by_cases hab : a = b
  · subst hab
    have hite : ∀ r : Fin n,
        (if r = σ.symm a ∧ r = σ.symm a then (1 : ℂ) else 0) =
          if σ r = a ∧ σ r = a then 1 else 0 := by
      intro r
      by_cases hr : σ r = a
      · subst hr; simp
      · have hr' : r ≠ σ.symm a := fun h ↦ hr (by rw [h, σ.apply_symm_apply])
        simp [hr, hr']
    rw [hite p, hite q]
    calc permSignDiag σ a *
          ((if σ p = a ∧ σ p = a then (1 : ℂ) else 0) -
            (if σ q = a ∧ σ q = a then 1 else 0)) * permSignDiag σ a
        = (permSignDiag σ a * permSignDiag σ a) *
          ((if σ p = a ∧ σ p = a then (1 : ℂ) else 0) -
            (if σ q = a ∧ σ q = a then 1 else 0)) := by ring
      _ = _ := by rw [permSignDiag_mul_self, one_mul]
  · have hne : σ.symm a ≠ σ.symm b := fun h ↦ hab (σ.symm.injective h)
    have h1 : ¬(p = σ.symm a ∧ p = σ.symm b) := fun h ↦ hne (h.1.symm.trans h.2)
    have h2 : ¬(q = σ.symm a ∧ q = σ.symm b) := fun h ↦ hne (h.1.symm.trans h.2)
    have h3 : ¬(σ p = a ∧ σ p = b) := fun h ↦ hab (h.1.symm.trans h.2)
    have h4 : ¬(σ q = a ∧ σ q = b) := fun h ↦ hab (h.1.symm.trans h.2)
    simp [h1, h2, h3, h4]

/-- Conjugation by `signedPermSL σ` permutes the diagonal entries of any diagonal matrix. -/
theorem slConj_signedPermSL_diag {n : ℕ} (σ : Equiv.Perm (Fin n)) {X : sl (Fin n) ℂ}
    (hX : X ∈ diagSL n) :
    (slConj (signedPermSL σ) X).val = Matrix.diagonal (fun i ↦ X.val (σ.symm i) (σ.symm i)) := by
  ext a b
  rw [val_slConj_signedPermSL_apply]
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq]
    calc permSignDiag σ a * X.val (σ.symm a) (σ.symm a) * permSignDiag σ a
        = (permSignDiag σ a * permSignDiag σ a) * X.val (σ.symm a) (σ.symm a) := by ring
      _ = X.val (σ.symm a) (σ.symm a) := by rw [permSignDiag_mul_self, one_mul]
  · simp only [Matrix.diagonal_apply_ne _ hab]
    have hne : σ.symm a ≠ σ.symm b := fun h ↦ hab (σ.symm.injective h)
    rw [mem_diagSL_iff.mp hX hne]; ring

/-- General criterion: if `signedPermSL σ` maps `L` into `M` and its inverse maps `M` into `L`,
then `L` and `M` are $\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem isSLConjugate_of_signedPermSL {n : ℕ} (σ : Equiv.Perm (Fin n))
    {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hLM : ∀ X ∈ L, slConj (signedPermSL σ) X ∈ M)
    (hML : ∀ Y ∈ M, slConj (signedPermSL σ)⁻¹ Y ∈ L) :
    IsSLConjugate L M := by
  refine ⟨signedPermSL σ, ?_⟩
  ext Y
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact hLM X hX
  · intro hY
    refine ⟨slConj (signedPermSL σ)⁻¹ Y, hML Y hY, ?_⟩
    rw [← slConj_mul, mul_inv_cancel, slConj_one]

end

end Papers.arxiv_2406_17833
