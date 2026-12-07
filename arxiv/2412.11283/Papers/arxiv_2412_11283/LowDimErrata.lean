module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v2,
   https://arxiv.org/abs/2412.11283v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.VolumeInvariants
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.FiniteType
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import PaperLib.Geometry.Convex.Homothetic
import PaperLib.RingTheory.Jacobian.AlgebraicIndependenceExt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Low-Dimensional, Antipode, and Unital-Subring Errata Counterexamples
(`README.md#formalization-notes` §§7–11)

Genuine-carrier counterexamples documenting mathematical errata §§7–11 of Felix Lotter and
Rosa Preiß, *Cyclic polytopes through the lens of iterated integrals* (`arXiv:2412.11283v2`,
Le Matematiche 80(1), 2025, 365–385):

## Main declarations

- `antipode_formula_typo`: refutation of `L559`'s `(-1)^(d+1)` antipode exponent typo.
- `thm_abundant_invariants_low_dim_false`: failure of `thm:abundant invariants` (`L152–154`,
  `L631–634`) at `d = 0` and `d = 1`.
- `invWordsFull_contains_one`: `invWordsFull d = ⊥ = ℝ · 1 ≠ {0}` (`L720–722`).
- `thm_cyclaut_zero_false`, `thm_cyclaut_one_false`: failure of `thm:cyclaut` (`L381–394`) for
  `d = 0, n ≥ 2` (`CombAut {0} = 1`) and `d = 1, n ≥ 4` (`|CombAut P| ≤ 2 ≠ 4 = |ℤ₂ × ℤ₂|`).
- `prop_convex_autos_even_zero_false`: failure of `prop:convex autos even` (iv) (`L431–437`) for
  `d = 0, n ≥ 4` (`posMatStab 0 n = ⊤ ≅ S_n ≇ D_n`).

## Source correspondence

Tests claims from `lotter-preiss.tex` lines 152–154, 381–394,
431–437, 559, 631–634, and 720–722, matching `README.md#formalization-notes` §§7–11.

## Formalization Notes

Each theorem proves a genuine counterexample on canonical carriers corresponding to
`README.md#formalization-notes` §§7–11.
-/

public section

namespace Papers.arxiv_2412_11283

open scoped BigOperators DirectSum Convex
open TauCeti (ShuffleTensorWords TensorWords)

private abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev STW (d : ℕ) := ShuffleTensorWords ℝ (StrongDual ℝ (Pt d))

/-! ### 1. Antipode sign typo (`L559`), `d = 0, 1` abundance (`L631`), `S_n` unit (`L720`) -/

section RemainingErrata

/-- **Erratum 7 (`L559`)**: the antipode maps a length-`1` word `shuffleWord 3 ![0]` to
`-shuffleWord 3 ![0]`, refuting the paper's `(-1)^(d+1) • w'` formula when `d = 3`. -/
theorem antipode_formula_typo :
    TauCeti.ShuffleTensorWords.antipode ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
        (shuffleWord 3 ![0]) = -shuffleWord 3 ![0] ∧
    TauCeti.ShuffleTensorWords.antipode ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
        (shuffleWord 3 ![0]) ≠
      (-1 : ℝ) ^ (3 + 1) • shuffleWord 3 ![0] := by
  have hanti : TauCeti.ShuffleTensorWords.antipode ℝ _ (shuffleWord 3 ![0]) =
      -shuffleWord 3 ![0] := by
    apply ShuffleTensorWords.ext
    rw [ShuffleTensorWords.ofShuffle_antipode, ofShuffle_shuffleWord, tensorWord_def,
      ShuffleTensorWords.ofShuffle_neg, ofShuffle_shuffleWord, tensorWord_def,
      TensorWords.antipode_of, PiTensorProduct.reindex_tprod,
      show (-1 : ℝ) ^ 1 = -1 by norm_num, neg_one_smul]
    congr 1; exact TensorWords.of_tprod_congr ℝ _ fun i ↦ by rw [Fin.eq_zero i]; rfl
  have hne : shuffleWord 3 ![0] ≠ 0 := fun h0 ↦ by
    have hcomp := congrArg (fun x : STW 3 ↦
      (wordBasis 3 1).repr (TensorWords.component ℝ _ 1 x.ofShuffle) ![0]) h0
    rw [ofShuffle_shuffleWord, tensorWord_def, ← wordBasis_apply 3 1 ![0],
      TensorWords.component_of, Module.Basis.repr_self, Finsupp.single_eq_same,
      ShuffleTensorWords.ofShuffle_zero, map_zero, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at hcomp
    norm_num at hcomp
  refine ⟨hanti, fun heq ↦ ?_⟩
  rw [hanti, show (-1 : ℝ) ^ (3 + 1) = 1 by norm_num, one_smul] at heq
  have h2 : (2 : ℝ) • shuffleWord 3 ![0] = 0 := by
    calc (2 : ℝ) • shuffleWord 3 ![0] = shuffleWord 3 ![0] + shuffleWord 3 ![0] := two_smul _ _
      _ = -shuffleWord 3 ![0] + shuffleWord 3 ![0] := by nth_rw 1 [← heq]
      _ = 0 := neg_add_cancel _
  exact hne ((smul_eq_zero.mp h2).resolve_left (by norm_num))

private lemma stw_zero_algEquiv_real : Nonempty (STW 0 ≃ₐ[ℝ] ℝ) := by
  let φ : STW 0 →ₐ[ℝ] ℝ :=
    { toFun := fun w ↦ TauCeti.TensorWords.counit ℝ _ w.ofShuffle
      map_one' := by rw [ShuffleTensorWords.ofShuffle_one, TensorWords.counit_one]
      map_mul' := fun _ _ ↦ by rw [ShuffleTensorWords.ofShuffle_mul, TensorWords.counit_shuffleMul]
      map_zero' := by rw [ShuffleTensorWords.ofShuffle_zero, map_zero]
      map_add' := fun _ _ ↦ by rw [ShuffleTensorWords.ofShuffle_add, map_add]
      commutes' := fun r ↦ by
        simp [Algebra.algebraMap_eq_smul_one, TensorWords.counit_one] }
  refine ⟨AlgEquiv.ofBijective φ ⟨fun a b hab ↦ ShuffleTensorWords.ext
      (PathSignature.eq_of_forall_polygonalSignature_eq fun m x ↦ ?_), fun r ↦ ⟨r • 1, ?_⟩⟩⟩
  · have hx : x = (fun _ : Fin 1 ↦ (0 : Pt 0)) ∘ fun _ : Fin (m + 1) ↦ (0 : Fin 1) :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hx]
    simp_rw [polygonalSignature_comp_monotone_surjective m 0 (fun _ ↦ (0 : Pt 0))
        (fun _ ↦ (0 : Fin 1)) (fun _ _ _ ↦ le_rfl) (fun j ↦ ⟨0, (Fin.eq_zero j).symm⟩),
      PathSignature.polygonalSignature_zero_dim]
    exact hab
  · simp [φ, ShuffleTensorWords.ofShuffle_one, TensorWords.counit_one]

/-- **Erratum 8 (`thm:abundant invariants`, L152–154, L631–634 at `d = 0, 1`)**: for `d = 0` and
`d = 1`, `Inv^d = ⊤` is finitely generated over `ℝ` (`≅ ℝ` and `≅ ℝ[X]`, respectively) and
contains no infinite algebraically independent subset (`I(PL^1_3) = ⊥`). -/
theorem thm_abundant_invariants_low_dim_false :
    (invWordsAll 0 = ⊤ ∧
      Algebra.FiniteType ℝ (invWordsAll 0) ∧
      ¬ ∃ U : Set (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 0)))),
        U ⊆ (invWordsAll 0 : Set _) ∧ U.Infinite ∧
        AlgebraicIndependent ℝ ((↑) : U →
          TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 0))))) ∧
    (invWordsAll 1 = ⊤ ∧
      plIdeal 1 3 = ⊥ ∧
      Algebra.FiniteType ℝ (invWordsAll 1) ∧
      ¬ ∃ U : Set (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 1)))),
        U ⊆ (invWordsAll 1 : Set _) ∧ U.Infinite ∧
        AlgebraicIndependent ℝ ((↑) : U →
          TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 1))))) := by
  have h0_top : invWordsAll 0 = ⊤ := eq_top_iff.mpr fun w _ ↦
    (mem_invWordsAll_iff 0 w).mpr fun n hn ↦ by
      rw [mem_invWords_iff (by omega : 1 ≤ n)]; intro σ _ x
      congr 1; funext j; exact Subsingleton.elim _ _
  have h1_top : invWordsAll 1 = ⊤ := eq_top_iff.mpr fun w _ ↦
    (mem_invWordsAll_iff 1 w).mpr fun n hn ↦ by
      rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
      · rw [posMatStab_one_eq_bot 2, invWords_bot]; trivial
      · rw [posMatStab_one_eq_bot 3, invWords_bot]; trivial
      · have hgeq : invWordsGeq 1 = ⊤ := by
          rw [prop_inv_geq3_odd (by decide : Odd 1),
            ite_eq_right (by decide : ¬ Even ((1 + 1) / 2))]
        exact (mem_invWordsGeq_iff 1 w).mp (hgeq ▸ trivial) n hn4
  obtain ⟨e0⟩ := stw_zero_algEquiv_real
  have h0_ft : Algebra.FiniteType ℝ (invWordsAll 0) :=
    Algebra.FiniteType.equiv (inferInstance : Algebra.FiniteType ℝ ℝ)
      (e0.symm.trans (Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ h0_top.symm)))
  have h1_ft : Algebra.FiniteType ℝ (invWordsAll 1) :=
    Algebra.FiniteType.equiv (inferInstance : Algebra.FiniteType ℝ (Polynomial ℝ))
      (stwOneAlgEquivPolynomial.symm.trans
        (Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ h1_top.symm)))
  have h0_no : ¬ ∃ U : Set (STW 0), U ⊆ (invWordsAll 0 : Set _) ∧ U.Infinite ∧
      AlgebraicIndependent ℝ ((↑) : U → STW 0) := by
    rintro ⟨U, hU_sub, hU_inf, hU_ind⟩; let emb : ℕ ↪ U := hU_inf.natEmbedding
    exact Subalgebra.not_finiteType_of_algebraicIndependent (invWordsAll 0)
      (fun n ↦ hU_sub (emb n).2) (hU_ind.comp emb emb.injective) h0_ft
  have h1_no : ¬ ∃ U : Set (STW 1), U ⊆ (invWordsAll 1 : Set _) ∧ U.Infinite ∧
      AlgebraicIndependent ℝ ((↑) : U → STW 1) := by
    rintro ⟨U, hU_sub, hU_inf, hU_ind⟩; let emb : ℕ ↪ U := hU_inf.natEmbedding
    exact Subalgebra.not_finiteType_of_algebraicIndependent (invWordsAll 1)
      (fun n ↦ hU_sub (emb n).2) (hU_ind.comp emb emb.injective) h1_ft
  exact ⟨⟨h0_top, h0_ft, h0_no⟩, ⟨h1_top, plIdeal_one_eq_bot (by decide), h1_ft, h1_no⟩⟩

/-- **Erratum 9 (`L720–722`)**: for every `d`, `invWordsFull d = ⊥` is the `1`-dimensional
subalgebra `ℝ · 1 ≠ {0}`, not `{0}` (only its reduced/counit-zero part vanishes). -/
theorem invWordsFull_contains_one (d : ℕ) :
    (1 : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) ∈
        invWordsFull d ∧
      (1 : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) ≠ 0 ∧
      invWordsFull d = ⊥ := by
  have hne : (1 : STW d) ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun x : STW d ↦ TauCeti.TensorWords.counit ℝ _ x.ofShuffle) h0
    rw [ShuffleTensorWords.ofShuffle_one, TensorWords.counit_one,
      ShuffleTensorWords.ofShuffle_zero, map_zero] at h
    exact one_ne_zero h
  exact ⟨(invWordsFull d).one_mem, hne, invWords_full_perm_eq_bot d⟩

end RemainingErrata

/-! ### 2. Low-dim failures of `thm:cyclaut` & `prop:convex autos even`
(`README.md#formalization-notes` §§10–11) -/

section LowDimStabilizerAndPolytopeErrata

/-- **Erratum 10a (`thm:cyclaut`, L381–394 at `d = 0, n ≥ 2`)**: the positive moment-curve
configuration `x i := momentCurve 0 i` spans `{0}` with trivial `CombAut P` (`Subsingleton`),
contradicting the table entries `S_1 ≀ ℤ₂` (`n = 2`) and `D_n` (`n ≥ 3`). -/
theorem thm_cyclaut_zero_false {n : ℕ} (hn : 2 ≤ n) :
    let x : Fin n → EuclideanSpace ℝ (Fin 0) :=
      fun i ↦ EuclideanSpace.momentCurve 0 (i.1 : ℝ)
    let P := convexHull ℝ (Set.range x)
    IsPositiveMatrix x ∧
      Subsingleton (CombAut P) ∧
      (n = 2 → IsEmpty
        (CombAut P ≃* TauCeti.WreathProduct (Equiv.Perm (Fin (n / 2))) (Fin 2))) ∧
      (3 ≤ n → IsEmpty (CombAut P ≃* DihedralGroup n)) := by
  intro x P
  have hx : IsPositiveMatrix x :=
    isPositiveMatrix_iff.mpr (isPositive_momentCurve fun _ _ h ↦ Nat.cast_lt.mpr h)
  have hsub : Subsingleton (CombAut P) := subsingleton_iff.mpr fun φ₁ φ₂ ↦ by
    have hfix (φ : CombAut P) (F : {F : Set (Pt 0) // Convex.IsFace P F}) : φ F = F := by
      rcases Set.eq_empty_or_nonempty F.1 with hF | ⟨y, hy⟩
      · have hbot : F ≤ φ.symm ⟨∅, Convex.isFace_empty P⟩ := by
          change F.1 ⊆ (φ.symm ⟨∅, Convex.isFace_empty P⟩).1
          rw [hF]; exact Set.empty_subset _
        have hφbot : φ F ≤ ⟨∅, Convex.isFace_empty P⟩ := φ.le_symm_apply.mp hbot
        have hφbot' : (φ F).1 ⊆ ∅ := hφbot
        exact Subtype.ext (by rw [Set.subset_empty_iff.mp hφbot', hF])
      · have hFu : F.1 = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦
          (Subsingleton.elim z y).symm ▸ hy
        have hPu : P = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦
          (Subsingleton.elim z (x ⟨0, by omega⟩)).symm ▸ subset_convexHull ℝ _ ⟨⟨0, by omega⟩, rfl⟩
        have htop : φ.symm ⟨P, Convex.isFace_self P⟩ ≤ F := fun z _ ↦ hFu ▸ Set.mem_univ z
        have hφtop : ⟨P, Convex.isFace_self P⟩ ≤ φ F := φ.symm_apply_le.mp htop
        have hφtop' : P ⊆ (φ F).1 := hφtop
        exact Subtype.ext
          ((Set.Subset.antisymm (φ F).2.subset hφtop').trans hPu |>.trans hFu.symm)
    exact RelIso.ext fun F ↦ (hfix φ₁ F).trans (hfix φ₂ F).symm
  refine ⟨hx, hsub, ?_, ?_⟩
  · rintro rfl
    refine ⟨fun e ↦ ?_⟩
    let w₀ : TauCeti.WreathProduct (Equiv.Perm (Fin (2 / 2))) (Fin 2) := ⟨1, Equiv.swap 0 1⟩
    have hne : w₀ ≠ 1 := fun h ↦ by
      have hr := congrArg (fun w : TauCeti.WreathProduct (Equiv.Perm (Fin 1)) (Fin 2) ↦
        w.right 0) h
      simp [w₀] at hr
    exact hne (e.symm.injective (Subsingleton.elim (e.symm w₀) (e.symm 1)))
  · intro _
    refine ⟨fun e ↦ ?_⟩
    have hne : (DihedralGroup.sr 0 : DihedralGroup n) ≠ 1 := by
      rw [DihedralGroup.one_def]
      exact fun h ↦ by cases h
    exact hne (e.symm.injective (Subsingleton.elim (e.symm (DihedralGroup.sr 0)) (e.symm 1)))

/-- **Erratum 10b (`thm:cyclaut`, L381–394 at `d = 1, n ≥ 4`)**: the `n`-point `1`-dimensional
moment-curve configuration spans the closed interval `[x_0, x_{n-1}]` (`1`-simplex with `2`
vertices), so `|CombAut P| ≤ 2 ≠ 4 = |ℤ₂ × ℤ₂|`. -/
theorem thm_cyclaut_one_false {n : ℕ} (hn : 4 ≤ n) :
    let x : Fin n → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ EuclideanSpace.momentCurve 1 (i.1 : ℝ)
    let P := convexHull ℝ (Set.range x)
    IsPositiveMatrix x ∧
      Nat.card (CombAut P) ≤ 2 ∧
      IsEmpty (CombAut P ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  intro x P
  have hx : IsPositiveMatrix x :=
    isPositiveMatrix_iff.mpr (isPositive_momentCurve fun _ _ h ↦ Nat.cast_lt.mpr h)
  let emb : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono ![⟨0, by omega⟩, ⟨n - 1, by omega⟩]
    (fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def]
      omega)
  let y : Fin 2 → Pt 1 := x ∘ emb
  have hy : IsPositiveMatrix y := isPositiveMatrix_iff.mpr fun f ↦ by
    simpa [y, Function.comp_assoc] using isPositiveMatrix_iff.mp hx (f.trans emb)
  have hPeq : P = convexHull ℝ (Set.range y) := by
    refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_mono (Set.range_comp_subset_range emb x))
    rintro _ ⟨i, rfl⟩
    let t : ℝ := (i.1 : ℝ) / ((n - 1 : ℕ) : ℝ)
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (Nat.cast_le.mpr (by have := i.isLt; omega))
    have he0 : emb 0 = ⟨0, by omega⟩ := rfl
    have he1 : emb 1 = ⟨n - 1, by omega⟩ := rfl
    have hline : AffineMap.lineMap (y 0) (y 1) t = x i := by
      ext j
      obtain rfl : j = 0 := Fin.eq_zero j
      have hy0 : y 0 0 = 0 := by simp [y, he0, x]
      have hy1 : y 1 0 = ((n - 1 : ℕ) : ℝ) := by simp [y, he1, x]
      have hxi : x i 0 = (i.1 : ℝ) := by simp [x]
      rw [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, hy0, hy1, hxi]
      dsimp only [t]
      have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := hpos.ne'
      field_simp
      ring
    rw [← hline]
    exact (convex_convexHull ℝ (Set.range y)).lineMap_mem
      (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨1, rfl⟩) ⟨ht0, ht1⟩
  let s : Affine.Simplex ℝ (Pt 1) 1 :=
    ⟨y, (Affine.Simplex.det_borderedVertexMatrix_ne_zero_iff y).mp
      (isPositiveMatrix_iff.mp hy (RelEmbedding.refl (· ≤ ·))).ne'⟩
  have hx_ext : Set.range y ⊆ (convexHull ℝ (Set.range y)).extremePoints ℝ := by
    rw [← s.closedSimplex_def, PaperLib.Convex.extremePoints_closedSimplex]
  have hy_sign : HasConstMinorSign y := hasConstMinorSign_iff.mpr (Or.inl hy)
  have hdim : Convex.affineDim (convexHull ℝ (Set.range y)) = 1 :=
    affineDim_convexHull_of_hasConstMinorSign (d := 1) (n := 2) le_rfl hy_sign
  have hinj : Function.Injective y :=
    (inGeneralPosition_of_hasConstMinorSign (d := 1) (n := 2) le_rfl hy_sign).injective
      (by omega)
  let e := combAutEquivCyclicPolytopeAut (d := 1) (n := 2) le_rfl hdim hinj hx_ext hy_sign
  have hcard_le : Nat.card (CombAut P) ≤ 2 := by
    rw [show CombAut P = CombAut (convexHull ℝ (Set.range y)) from by rw [hPeq],
      Nat.card_congr e.toEquiv]
    calc Nat.card (cyclicPolytopeAut 1 2)
        ≤ Nat.card (Equiv.Perm (Fin 2)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
      _ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  refine ⟨hx, hcard_le, ⟨fun e' ↦ ?_⟩⟩
  have hcard_eq : Nat.card (CombAut P) = 4 := by
    rw [Nat.card_congr e'.toEquiv, Nat.card_prod,
      Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2),
      Nat.card_eq_fintype_card, ZMod.card]
  omega

private lemma two_mul_lt_factorial {n : ℕ} (hn : 4 ≤ n) : 2 * n < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.factorial_succ]
    nlinarith

/-- **Erratum 11 (`prop:convex autos even` (iv), L431–437 at `d = 0, n ≥ 4`)**: `d = 0` satisfies
`Even 0` and `Even (0 / 2)`, yet `posMatStab 0 n = ⊤` has order `n! > 2n = |DihedralGroup n|`. -/
theorem prop_convex_autos_even_zero_false {n : ℕ} (hn : 4 ≤ n) :
    Even 0 ∧ Even (0 / 2) ∧
      posMatStab 0 n = ⊤ ∧
      IsEmpty (posMatStab 0 n ≃* DihedralGroup n) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨Even.zero, Even.zero, posMatStab_zero_eq_top n, ⟨fun e ↦ ?_⟩⟩
  have h1 : Nat.card (posMatStab 0 n) = n.factorial := by
    rw [posMatStab_zero_eq_top n, Nat.card_congr Subgroup.topEquiv.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have h2 : Nat.card (DihedralGroup n) = 2 * n := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have heq := Nat.card_congr e.toEquiv
  rw [h1, h2] at heq
  exact (two_mul_lt_factorial hn).ne' heq

end LowDimStabilizerAndPolytopeErrata

end Papers.arxiv_2412_11283
