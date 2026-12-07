module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kreuzer, Florian Walsh, "Computing
   the unit group of a commutative finite $\mathbb{Z}$-algebra", arXiv:2405.07002,
   https://arxiv.org/abs/2405.07002v3, DOI: https://doi.org/10.46298/jgcc.2024.16.1.13875.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2405_07002.ExponentLattice

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.GroupTheory.Finiteness

/-!
# Computing the Isomorphism Type of the Unit Group (`arXiv:2405.07002`, Section 5)

Formalizes the unit-group structure theorem via rectangular integer Smith normal form from
Section 5 (Corollary `\label{corollary:type}`) of Martin Kreuzer and Florian Walsh, *Computing
the unit group of a commutative finite $\mathbb{Z}$-algebra* (`arXiv:2405.07002`): given finite
unit generators $g_1, \dots, g_k$ of $R^\times$ and relation generators
$v_1, \dots, v_m \in \mathbb{Z}^k$ for `exponentLattice g`, a rectangular Smith normal form
$U A V = \mathrm{rectDiagonal}(m, k, d)$ with $r$ positive diagonal entries
$d_1 \mid \cdots \mid d_r$ determines $R^\times$ up to isomorphism, its torsion-free rank
$k - r$, and its canonical invariant-factor chain `smithInvariantFactors d`.

## Main declarations

* `Papers.«arxiv-2405.07002».exponentHom`, `exponentHom_apply`, `exponentHom_ker`,
  `exponentHom_toIntLinearMap_ker`, `exponentHom_surjective_iff`: the exponent homomorphism
  $\mathbb{Z}^k \to_+ \mathrm{Additive}\,R^\times$ with kernel `exponentLattice g`.
* `Papers.«arxiv-2405.07002».smithInvariantFactors`, `smithInvariantFactors_def`,
  `mem_smithInvariantFactors_iff`, `smithInvariantFactors_zero`,
  `isInvariantFactorChain_smithInvariantFactors`: canonical invariant-factor chain retaining
  Smith diagonal entries with $|d_i| > 1$.
* `Papers.«arxiv-2405.07002».quotient_rowSpan_smithNormalForm_equiv`:
  $(\mathbb{Z}^k / \mathrm{rowSpan}(A)) \simeq_{\mathbb{Z}}
  \mathbb{Z}^{k - r} \times \prod_{i=1}^r \mathbb{Z} / |d_i|\mathbb{Z}$.
* `Papers.«arxiv-2405.07002».unitGroup_mulEquiv_of_smithNormalForm`: multiplicative group
  isomorphisms of $R^\times$ with raw Smith factors and with `smithInvariantFactors d`.
* `Papers.«arxiv-2405.07002».unitGroup_rank_and_invariantFactors_of_smithNormalForm`: proves
  `Module.finrank ℤ (Additive Rˣ ⧸ Submodule.torsion ℤ (Additive Rˣ)) = k - r` and identifies
  both `AddCommGroup.invariantFactors (Submodule.torsion ℤ (Additive Rˣ))` and
  `CommGroup.invariantFactors (CommGroup.torsion Rˣ)` with `smithInvariantFactors d`.
* `Papers.«arxiv-2405.07002».exists_unitGroup_smithNormalForm_presentation`: existence of a
  complete rectangular Smith normal form presentation whenever `[Group.FG Rˣ]`.

## Source correspondence

* `unit_group_paper.tex`, Section 5 (`arXiv:2405.07002`):
  * Corollary (`\label{corollary:type}`, lines 1139–1152): `exponentHom`, `smithInvariantFactors`,
    `quotient_rowSpan_smithNormalForm_equiv`, `unitGroup_mulEquiv_of_smithNormalForm`,
    `unitGroup_rank_and_invariantFactors_of_smithNormalForm`,
    `exists_unitGroup_smithNormalForm_presentation`.

## Formalization notes

* In Corollary `\label{corollary:type}` (lines 1139–1152 of `arXiv:2405.07002`), Step 4 takes the
  rank of $R^\times$ to be the number of zero diagonal entries of the $m \times k$ Smith normal
  form $S$, which equals $\min(m, k) - r$ where $r$ is the number of nonzero diagonal entries.
  When $m < k$, the torsion-free rank of $R^\times \cong \mathbb{Z}^k / \mathrm{rowSpan}(A)$ is
  $k - r$ rather than $\min(m, k) - r$ (e.g. $R = \mathbb{Z}[x]/\langle x^2 \rangle$,
  $g = (-1, 1 + x)$, $k = 2, m = 1, S = [2 \; 0]$ has $0$ zero diagonal entries but rank $1$).
  Dropping diagonal entries equal to $1$ yields the unique canonical invariant-factor chain
  $1 < k_1 \mid \cdots \mid k_u$.
-/

public section

namespace Papers.arxiv_2405_07002

/-! ### Exponent homomorphism and relation to `exponentLattice` -/

section ExponentHom

variable {R : Type*} [CommRing R]

/-- The **exponent homomorphism** `(Fin k → ℤ) →+ Additive Rˣ` associated to `g : Fin k → Rˣ`,
sending an exponent vector `a` to `Additive.ofMul (∏ i, g i ^ a i)`. -/
def exponentHom {k : ℕ} (g : Fin k → Rˣ) : (Fin k → ℤ) →+ Additive Rˣ where
  toFun a := Additive.ofMul (∏ i, g i ^ a i)
  map_zero' := by simp
  map_add' a b := by
    rw [← ofMul_mul]
    congr 1
    simp_rw [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- Evaluation formula for `exponentHom`. -/
@[simp]
theorem exponentHom_apply {k : ℕ} (g : Fin k → Rˣ) (a : Fin k → ℤ) :
    exponentHom g a = Additive.ofMul (∏ i, g i ^ a i) := by rfl

/-- The kernel of `exponentHom g` as an additive subgroup coincides with `exponentLattice g`. -/
theorem exponentHom_ker {k : ℕ} (g : Fin k → Rˣ) :
    (exponentHom g).ker = (exponentLattice g).toAddSubgroup := by
  ext a
  simp only [AddMonoidHom.mem_ker, exponentHom_apply, Submodule.mem_toAddSubgroup,
    mem_exponentLattice_iff]
  exact ⟨fun h ↦ Additive.ofMul.injective h, fun h ↦ congrArg Additive.ofMul h⟩

/-- The kernel of `(exponentHom g).toIntLinearMap` as a `ℤ`-submodule is `exponentLattice g`. -/
theorem exponentHom_toIntLinearMap_ker {k : ℕ} (g : Fin k → Rˣ) :
    LinearMap.ker (exponentHom g).toIntLinearMap = exponentLattice g := by
  ext a
  change exponentHom g a = 0 ↔ a ∈ exponentLattice g
  rw [← AddMonoidHom.mem_ker, exponentHom_ker, Submodule.mem_toAddSubgroup]

/-- `exponentHom g` is surjective if and only if the tuple `g` generates `Rˣ`. -/
theorem exponentHom_surjective_iff {k : ℕ} (g : Fin k → Rˣ) :
    Function.Surjective (exponentHom g) ↔ Subgroup.closure (Set.range g) = ⊤ := by
  constructor
  · intro hsurj
    refine eq_top_iff.mpr fun u _ ↦ ?_
    obtain ⟨a, ha⟩ := hsurj (Additive.ofMul u)
    rw [← Additive.ofMul.injective ha]
    exact Subgroup.prod_mem _ fun i _ ↦
      Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) (a i)
  · intro hgen x
    have hx : Additive.toMul x ∈ Subgroup.closure (Set.range g) := hgen ▸ Subgroup.mem_top _
    suffices h : ∀ u ∈ Subgroup.closure (Set.range g), ∃ a, exponentHom g a = Additive.ofMul u by
      simpa using h (Additive.toMul x) hx
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem _ hy =>
      rcases hy with ⟨i, rfl⟩
      refine ⟨Pi.single i (1 : ℤ), congrArg Additive.ofMul ?_⟩
      rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp
    | one => exact ⟨0, map_zero (exponentHom g)⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, ha₁⟩; rcases ih₂ with ⟨a₂, ha₂⟩
      exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, ← ofMul_mul]⟩
    | inv _ _ ih =>
      rcases ih with ⟨a, ha⟩
      exact ⟨-a, by rw [map_neg, ha, ← ofMul_inv]⟩

end ExponentHom

/-! ### Invariant-factor chain extracted from Smith diagonal entries -/

section SmithInvariantFactors

/-- The canonical list of invariant factors extracted from Smith normal form diagonal entries
`d : Fin r → ℤ`: take absolute values `|d i|` and retain those strictly greater than `1`. -/
def smithInvariantFactors {r : ℕ} (d : Fin r → ℤ) : List ℕ :=
  (List.ofFn fun i : Fin r ↦ (d i).natAbs).filter (fun n ↦ decide (1 < n))

/-- Definitional unfolding of `smithInvariantFactors`. -/
theorem smithInvariantFactors_def {r : ℕ} (d : Fin r → ℤ) :
    smithInvariantFactors d =
      (List.ofFn fun i : Fin r ↦ (d i).natAbs).filter (fun n ↦ decide (1 < n)) := by rfl

/-- Membership characterization for `smithInvariantFactors`. -/
@[simp]
theorem mem_smithInvariantFactors_iff {r : ℕ} {d : Fin r → ℤ} {n : ℕ} :
    n ∈ smithInvariantFactors d ↔ 1 < n ∧ ∃ i : Fin r, (d i).natAbs = n := by
  simp only [smithInvariantFactors, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
  exact and_comm

/-- For `r = 0`, `smithInvariantFactors` is the empty list. -/
@[simp]
theorem smithInvariantFactors_zero (d : Fin 0 → ℤ) : smithInvariantFactors d = [] := by rfl

/-- Filtering a divisibility chain `d : Fin r → ℤ` to entries with `1 < |d i|` yields an
invariant-factor chain in the sense of `AddCommGroup.IsInvariantFactorChain`. -/
theorem isInvariantFactorChain_smithInvariantFactors {r : ℕ} {d : Fin r → ℤ}
    (hd_dvd : ∀ i j : Fin r, i ≤ j → d i ∣ d j) :
    AddCommGroup.IsInvariantFactorChain (smithInvariantFactors d) := by
  rw [AddCommGroup.isInvariantFactorChain_iff]
  refine ⟨fun x hx ↦ (mem_smithInvariantFactors_iff.mp hx).1, ?_⟩
  have : IsTrans ℕ (· ∣ ·) := ⟨fun _ _ _ ↦ Nat.dvd_trans⟩
  rw [List.isChain_iff_pairwise]
  refine List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_)
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  exact Int.natAbs_dvd_natAbs.mpr (hd_dvd ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_le_mk.mpr (Nat.le_of_lt hij)))

end SmithInvariantFactors

/-! ### Quotient of `ℤ^k` by a matrix row span via rectangular Smith normal form -/

section QuotientSmithNormalForm

private lemma rowSpan_mul_le {m k : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin m) (Fin k) ℤ) :
    Submodule.span ℤ (Set.range (M * B).row) ≤ Submodule.span ℤ (Set.range B.row) := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hrow : (M * B).row i = ∑ t : Fin m, M i t • B.row t := by
    ext j; simp [Matrix.row_apply, Matrix.mul_apply, Finset.sum_apply]
  rw [hrow]
  exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

private lemma rowSpan_unit_mul {m k : ℕ} (U : GL (Fin m) ℤ) (B : Matrix (Fin m) (Fin k) ℤ) :
    Submodule.span ℤ (Set.range ((U : Matrix (Fin m) (Fin m) ℤ) * B).row) =
      Submodule.span ℤ (Set.range B.row) := by
  refine le_antisymm (rowSpan_mul_le _ _) ?_
  simpa [Matrix.mul_assoc] using
    rowSpan_mul_le (↑U⁻¹ : Matrix (Fin m) (Fin m) ℤ) ((U : Matrix (Fin m) (Fin m) ℤ) * B)

private def vecMulUnitLinearEquiv {k : ℕ} (V : GL (Fin k) ℤ) : (Fin k → ℤ) ≃ₗ[ℤ] (Fin k → ℤ) where
  toFun x := Matrix.vecMul x (V : Matrix (Fin k) (Fin k) ℤ)
  invFun y := Matrix.vecMul y (↑V⁻¹ : Matrix (Fin k) (Fin k) ℤ)
  map_add' x y := Matrix.add_vecMul _ x y
  map_smul' c x := Matrix.smul_vecMul c x _
  left_inv x := by simp [Matrix.vecMul_vecMul]
  right_inv y := by simp [Matrix.vecMul_vecMul]

private lemma map_rowSpan_vecMulUnit {m k : ℕ} (B : Matrix (Fin m) (Fin k) ℤ) (V : GL (Fin k) ℤ) :
    Submodule.map (vecMulUnitLinearEquiv V).toLinearMap (Submodule.span ℤ (Set.range B.row)) =
      Submodule.span ℤ (Set.range (B * (V : Matrix (Fin k) (Fin k) ℤ)).row) := by
  rw [Submodule.map_span, ← Set.range_comp]; rfl

private def rectDiagonalQuotientMap {k r : ℕ} (hrk : r ≤ k) (d : Fin r → ℤ) :
    (Fin k → ℤ) →ₗ[ℤ] (Fin (k - r) → ℤ) × ∀ i : Fin r, ZMod (d i).natAbs where
  toFun x :=
    (fun j : Fin (k - r) ↦ x ⟨r + j.1, by omega⟩,
      fun i : Fin r ↦ (x ⟨i.1, lt_of_lt_of_le i.isLt hrk⟩ : ZMod (d i).natAbs))
  map_add' _ _ := by ext j <;> simp
  map_smul' _ _ := by ext j <;> simp [zsmul_eq_mul]

private lemma rectDiagonalQuotientMap_surjective {k r : ℕ} (hrk : r ≤ k) (d : Fin r → ℤ) :
    Function.Surjective (rectDiagonalQuotientMap hrk d) := by
  rintro ⟨y, z⟩
  choose c hc using fun i : Fin r ↦ ZMod.intCast_surjective (z i)
  refine ⟨fun t : Fin k ↦ if ht : (t : ℕ) < r then c ⟨t, ht⟩ else y ⟨t - r, by omega⟩, ?_⟩
  ext j
  · change (if ht : r + j.1 < r then c ⟨r + j.1, ht⟩ else y ⟨r + j.1 - r, _⟩) = y j
    rw [dite_eq_right (by omega)]
    exact congrArg y (Fin.ext (by dsimp; omega))
  · change ((if ht : (j : ℕ) < r then c ⟨j, ht⟩ else y ⟨j - r, _⟩ : ℤ) : ZMod (d j).natAbs) = z j
    rw [dite_eq_left j.isLt]; exact hc j

private lemma rectDiagonalQuotientMap_ker {m k r : ℕ} (hrm : r ≤ m) (hrk : r ≤ k)
    (d : Fin r → ℤ) :
    LinearMap.ker (rectDiagonalQuotientMap hrk d) =
      Submodule.span ℤ (Set.range (Matrix.rectDiagonal m k d).row) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hfree : ∀ j : Fin (k - r), x ⟨r + j.1, by omega⟩ = 0 :=
      fun j ↦ congrFun (congrArg Prod.fst hx) j
    have htor : ∀ i : Fin r, d i ∣ x ⟨i.1, lt_of_lt_of_le i.isLt hrk⟩ := fun i ↦
      Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (congrFun (congrArg Prod.snd hx) i))
    choose q hq using htor
    have hdecomp : x = ∑ i : Fin r, q i • (Matrix.rectDiagonal m k d).row
        ⟨i.1, lt_of_lt_of_le i.isLt hrm⟩ := by
      ext t; rw [Finset.sum_apply]
      by_cases ht : (t : ℕ) < r
      · rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin r)]
        · simp only [Pi.smul_apply, Matrix.row_apply, smul_eq_mul]
          rw [Matrix.rectDiagonal_apply_same m k d ⟨t, lt_of_lt_of_le ht hrm⟩ t rfl ht, mul_comm]
          exact hq ⟨t, ht⟩
        · intro i _ hit
          have hne : ((⟨i.1, lt_of_lt_of_le i.isLt hrm⟩ : Fin m) : ℕ) ≠ (t : ℕ) :=
            fun heq ↦ hit (Fin.ext heq)
          simp only [Pi.smul_apply, Matrix.row_apply, Matrix.rectDiagonal_apply_ne m k d hne,
            smul_zero]
        · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
      · symm; rw [Finset.sum_eq_zero]
        · rw [show t = ⟨r + (t.1 - r), by omega⟩ from Fin.ext (by dsimp; omega)]
          exact (hfree ⟨t.1 - r, by omega⟩).symm
        · intro i _
          have hne : ((⟨i.1, lt_of_lt_of_le i.isLt hrm⟩ : Fin m) : ℕ) ≠ (t : ℕ) := by dsimp; omega
          simp only [Pi.smul_apply, Matrix.row_apply, Matrix.rectDiagonal_apply_ne m k d hne,
            smul_zero]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1, lt_of_lt_of_le i.isLt hrm⟩, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext j
    · change Matrix.rectDiagonal m k d l ⟨r + j.1, by omega⟩ = 0
      by_cases hl : (l : ℕ) < r
      · exact Matrix.rectDiagonal_apply_ne m k d (i := l) (j := ⟨r + j.1, by omega⟩) (by
          dsimp; omega)
      · exact Matrix.rectDiagonal_apply_of_ge m k d (Nat.le_of_not_lt hl)
    · change ((Matrix.rectDiagonal m k d l ⟨j.1, lt_of_lt_of_le j.isLt hrk⟩ : ℤ) :
          ZMod (d j).natAbs) = 0
      by_cases hlj : (l : ℕ) = (j : ℕ)
      · rw [Matrix.rectDiagonal_apply_same m k d l ⟨j.1, lt_of_lt_of_le j.isLt hrk⟩ hlj
          (hlj ▸ j.isLt), show (⟨l, hlj ▸ j.isLt⟩ : Fin r) = j from Fin.ext hlj,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.natAbs_dvd.mpr dvd_rfl
      · rw [Matrix.rectDiagonal_apply_ne m k d (i := l) (j := ⟨j.1, lt_of_lt_of_le j.isLt hrk⟩) hlj,
          Int.cast_zero]

/-- **Quotient of `ℤ^k` by a matrix row span via rectangular Smith normal form.**
Given `U * A * V = Matrix.rectDiagonal m k d` with `r ≤ m` and `r ≤ k`, the quotient of
`Fin k → ℤ` by the row span of `A` is `ℤ`-linearly isomorphic to
`(Fin (k - r) → ℤ) × ∀ i : Fin r, ZMod (d i).natAbs`. -/
theorem quotient_rowSpan_smithNormalForm_equiv {m k r : ℕ} (hrm : r ≤ m) (hrk : r ≤ k)
    (A : Matrix (Fin m) (Fin k) ℤ) (U : GL (Fin m) ℤ) (V : GL (Fin k) ℤ) (d : Fin r → ℤ)
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * A * (V : Matrix (Fin k) (Fin k) ℤ) =
      Matrix.rectDiagonal m k d) :
    Nonempty (((Fin k → ℤ) ⧸ Submodule.span ℤ (Set.range A.row)) ≃ₗ[ℤ]
      (Fin (k - r) → ℤ) × ∀ i : Fin r, ZMod (d i).natAbs) := by
  let L := Submodule.span ℤ (Set.range A.row)
  let D := Submodule.span ℤ (Set.range (Matrix.rectDiagonal m k d).row)
  have hmap : Submodule.map (vecMulUnitLinearEquiv V).toLinearMap L = D := by
    dsimp only [L, D]; rw [← rowSpan_unit_mul U A, map_rowSpan_vecMulUnit, hSNF]
  exact ⟨(Submodule.Quotient.equiv L D (vecMulUnitLinearEquiv V) hmap).trans
    ((Submodule.quotEquivOfEq D _ (rectDiagonalQuotientMap_ker hrm hrk d).symm).trans
      ((rectDiagonalQuotientMap hrk d).quotKerEquivOfSurjective
        (rectDiagonalQuotientMap_surjective hrk d)))⟩

end QuotientSmithNormalForm

/-! ### Unit-group isomorphism type, torsion-free rank, and invariant factors -/

section UnitGroupStructure

private lemma nonempty_piZMod_equiv_smithInvariantFactors {r : ℕ} {d : Fin r → ℤ}
    (hd_pos : ∀ i : Fin r, 0 < d i) :
    Nonempty ((∀ i : Fin r, ZMod (d i).natAbs) ≃ₗ[ℤ]
      ∀ i : Fin (smithInvariantFactors d).length, ZMod (smithInvariantFactors d)[i]) := by
  let idx := {i : Fin r // 1 < (d i).natAbs}
  let e₁ : (∀ i : Fin r, ZMod (d i).natAbs) ≃ₗ[ℤ] (∀ i : idx, ZMod (d i.1).natAbs) :=
    { toFun := fun f i ↦ f i.1
      invFun := fun g i ↦ if h : 1 < (d i).natAbs then g ⟨i, h⟩ else 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ by
        ext i; by_cases h : 1 < (d i).natAbs
        · simp [h]
        · have hpos : 0 < (d i).natAbs := Int.natAbs_pos.mpr (hd_pos i).ne'
          have h1 : (d i).natAbs = 1 := by omega
          have : Subsingleton (ZMod (d i).natAbs) := h1 ▸ inferInstance
          exact Subsingleton.elim _ _
      right_inv := fun g ↦ by ext ⟨i, hi⟩; simp [hi] }
  let l : List (Fin r) := (List.finRange r).filter (fun i ↦ decide (1 < (d i).natAbs))
  have hl_map : smithInvariantFactors d = l.map (fun i ↦ (d i).natAbs) := by
    rw [smithInvariantFactors, List.ofFn_eq_map, List.filter_map]; rfl
  have hl_mem : ∀ i : Fin r, i ∈ l ↔ 1 < (d i).natAbs := fun i ↦ by simp [l]
  have hlen : l.length = (smithInvariantFactors d).length := by rw [hl_map, List.length_map]
  let f : Fin (smithInvariantFactors d).length → idx :=
    fun j ↦ ⟨l[j.cast hlen.symm], (hl_mem _).mp (List.getElem_mem _)⟩
  let τ : Fin (smithInvariantFactors d).length ≃ idx := Equiv.ofBijective f
    ⟨fun j₁ j₂ h ↦ Fin.ext (((List.nodup_finRange r).filter _).getElem_inj_iff.mp
        (congrArg Subtype.val h)),
      fun ⟨i, hi⟩ ↦ by
        obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp ((hl_mem i).mpr hi)
        exact ⟨⟨n, lt_of_lt_of_eq hn hlen⟩, rfl⟩⟩
  have hget : ∀ j : Fin (smithInvariantFactors d).length,
      (d (τ j).1).natAbs = (smithInvariantFactors d)[j] := fun j ↦ by
    change (d l[j.cast hlen.symm]).natAbs = (smithInvariantFactors d)[j.1]
    simp only [hl_map, List.getElem_map, Fin.getElem_fin, Fin.val_cast]
  exact ⟨e₁.trans ((LinearEquiv.piCongrLeft ℤ (fun i : idx ↦ ZMod (d i.1).natAbs) τ).symm.trans
    (LinearEquiv.piCongrRight fun j ↦
      (ZMod.ringEquivCongr (hget j)).toAddEquiv.toIntLinearEquiv))⟩

private def toMultiplicativeProdPiEquiv {G A ι : Type*} {B : ι → Type*}
    [Group G] [AddGroup A] [∀ i, AddGroup (B i)] (e : Additive G ≃+ A × ∀ i, B i) :
    G ≃* Multiplicative A × ∀ i, Multiplicative (B i) :=
  (AddEquiv.toMultiplicativeRight e).trans
    ((MulEquiv.prodMultiplicative A (∀ i, B i)).trans
      ((MulEquiv.refl (Multiplicative A)).prodCongr (MulEquiv.piMultiplicative B)))

private lemma additive_unitGroup_linearEquiv_of_smithNormalForm {R : Type*} [CommRing R]
    {k m r : ℕ} {g : Fin k → Rˣ} (hgen : Subgroup.closure (Set.range g) = ⊤)
    {v : Fin m → Fin k → ℤ} (hv : Submodule.span ℤ (Set.range v) = exponentLattice g)
    (hrm : r ≤ m) (hrk : r ≤ k) {U : GL (Fin m) ℤ} {V : GL (Fin k) ℤ} {d : Fin r → ℤ}
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * Matrix.of v * (V : Matrix (Fin k) (Fin k) ℤ) =
      Matrix.rectDiagonal m k d) :
    Nonempty (Additive Rˣ ≃ₗ[ℤ] (Fin (k - r) → ℤ) × ∀ i : Fin r, ZMod (d i).natAbs) := by
  let eQuot : ((Fin k → ℤ) ⧸ exponentLattice g) ≃ₗ[ℤ] Additive Rˣ :=
    (Submodule.quotEquivOfEq _ _ (exponentHom_toIntLinearMap_ker g).symm).trans
      ((exponentHom g).toIntLinearMap.quotKerEquivOfSurjective
        ((exponentHom_surjective_iff g).mpr hgen))
  have hrow : Submodule.span ℤ (Set.range (Matrix.of v).row) = exponentLattice g := hv
  obtain ⟨eSNF⟩ := quotient_rowSpan_smithNormalForm_equiv hrm hrk (Matrix.of v) U V d hSNF
  exact ⟨eQuot.symm.trans ((Submodule.quotEquivOfEq _ _ hrow.symm).trans eSNF)⟩

private lemma mem_torsion_fin_int_prod_iff {s : ℕ} {T : Type*} [AddCommGroup T] [Finite T]
    (p : (Fin s → ℤ) × T) :
    p ∈ Submodule.torsion ℤ ((Fin s → ℤ) × T) ↔ p.1 = 0 := by
  constructor
  · rintro ⟨⟨c, hc⟩, hcp⟩; ext j
    have hj : c * p.1 j = 0 := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun (congrArg Prod.fst hcp) j
    exact (mul_eq_zero.mp hj).resolve_left (nonZeroDivisors.ne_zero hc)
  · intro hp1
    have hord : 0 < addOrderOf p.2 := (isOfFinAddOrder_of_finite p.2).addOrderOf_pos
    exact ⟨⟨(addOrderOf p.2 : ℤ), mem_nonZeroDivisors_of_ne_zero (by omega)⟩,
      Prod.ext (by simp [hp1]) (by simp [natCast_zsmul])⟩

private lemma map_torsion_linearEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃ₗ[ℤ] N) :
    Submodule.map e.toLinearMap (Submodule.torsion ℤ M) = Submodule.torsion ℤ N := by
  ext y
  refine ⟨fun ⟨x, ⟨c, hx⟩, hxy⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hy⟩ ↦ ⟨e.symm y, ⟨c, ?_⟩, e.apply_symm_apply y⟩⟩
  · change (c : ℤ) • y = 0; rw [← hxy, ← map_smul, show (c : ℤ) • x = 0 from hx, map_zero]
  · change (c : ℤ) • e.symm y = 0; rw [← map_smul, show (c : ℤ) • y = 0 from hy, map_zero]

private def commGroupTorsionAdditiveEquiv (G : Type*) [CommGroup G] :
    Additive (CommGroup.torsion G) ≃+ Submodule.torsion ℤ (Additive G) where
  toFun x := ⟨Additive.ofMul (Additive.toMul x).1, by
    rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int, AddCommGroup.mem_torsion]
    exact isOfFinAddOrder_ofMul_iff.mpr ((CommGroup.mem_torsion _).mp (Additive.toMul x).2)⟩
  invFun y := Additive.ofMul ⟨Additive.toMul y.1, by
    rw [CommGroup.mem_torsion]
    have hy : y.1 ∈ AddCommGroup.torsion (Additive G) := by rw [← Submodule.torsion_int]; exact y.2
    exact isOfFinAddOrder_ofMul_iff.mp ((AddCommGroup.mem_torsion _).mp hy)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **Unit-group multiplicative isomorphism via rectangular Smith normal form.**
Given generators `g : Fin k → Rˣ`, relation generators `v` spanning `exponentLattice g`, and a
rectangular Smith normal form `U * Matrix.of v * V = Matrix.rectDiagonal m k d` with `r ≤ m`,
`r ≤ k`, `0 < d i`, and `d i ∣ d j` for `i ≤ j`, `Rˣ` is multiplicatively isomorphic both to the
full Smith product and, after dropping `1`s, to the canonical invariant-factor product indexed by
`smithInvariantFactors d`. -/
theorem unitGroup_mulEquiv_of_smithNormalForm {R : Type*} [CommRing R] {k m r : ℕ}
    {g : Fin k → Rˣ} (hgen : Subgroup.closure (Set.range g) = ⊤)
    {v : Fin m → Fin k → ℤ} (hv : Submodule.span ℤ (Set.range v) = exponentLattice g)
    (hrm : r ≤ m) (hrk : r ≤ k) {U : GL (Fin m) ℤ} {V : GL (Fin k) ℤ} {d : Fin r → ℤ}
    (hd_pos : ∀ i : Fin r, 0 < d i) (hd_dvd : ∀ i j : Fin r, i ≤ j → d i ∣ d j)
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * Matrix.of v * (V : Matrix (Fin k) (Fin k) ℤ) =
      Matrix.rectDiagonal m k d) :
    Nonempty (Rˣ ≃* Multiplicative (Fin (k - r) → ℤ) ×
        ∀ i : Fin r, Multiplicative (ZMod (d i).natAbs)) ∧
      AddCommGroup.IsInvariantFactorChain (smithInvariantFactors d) ∧
      Nonempty (Rˣ ≃* Multiplicative (Fin (k - r) → ℤ) ×
        ∀ i : Fin (smithInvariantFactors d).length,
          Multiplicative (ZMod (smithInvariantFactors d)[i])) := by
  obtain ⟨eRaw⟩ := additive_unitGroup_linearEquiv_of_smithNormalForm hgen hv hrm hrk hSNF
  obtain ⟨ePi⟩ := nonempty_piZMod_equiv_smithInvariantFactors hd_pos
  exact ⟨⟨toMultiplicativeProdPiEquiv eRaw.toAddEquiv⟩,
    isInvariantFactorChain_smithInvariantFactors hd_dvd,
    ⟨toMultiplicativeProdPiEquiv
      (eRaw.trans ((LinearEquiv.refl ℤ (Fin (k - r) → ℤ)).prodCongr ePi)).toAddEquiv⟩⟩

/-- **Repaired Corollary `\label{corollary:type}`: rank and canonical invariant factors of `Rˣ`
from a rectangular Smith normal form.**
Computes the torsion-free rank `k - r` (repaired from `min m k - r` when `m < k`), finiteness of
torsion, and canonical additive and multiplicative invariant-factor chains `smithInvariantFactors d`
for `Rˣ`. -/
theorem unitGroup_rank_and_invariantFactors_of_smithNormalForm {R : Type*} [CommRing R] {k m r : ℕ}
    {g : Fin k → Rˣ} (hgen : Subgroup.closure (Set.range g) = ⊤)
    {v : Fin m → Fin k → ℤ} (hv : Submodule.span ℤ (Set.range v) = exponentLattice g)
    (hrm : r ≤ m) (hrk : r ≤ k) {U : GL (Fin m) ℤ} {V : GL (Fin k) ℤ} {d : Fin r → ℤ}
    (hd_pos : ∀ i : Fin r, 0 < d i) (hd_dvd : ∀ i j : Fin r, i ≤ j → d i ∣ d j)
    (hSNF : (U : Matrix (Fin m) (Fin m) ℤ) * Matrix.of v * (V : Matrix (Fin k) (Fin k) ℤ) =
      Matrix.rectDiagonal m k d) :
    Module.finrank ℤ (Additive Rˣ ⧸ Submodule.torsion ℤ (Additive Rˣ)) = k - r ∧
      (∃ hfin : Finite (Submodule.torsion ℤ (Additive Rˣ)),
        @AddCommGroup.invariantFactors (Submodule.torsion ℤ (Additive Rˣ)) _ hfin =
          smithInvariantFactors d) ∧
      (∃ hfin : Finite (CommGroup.torsion Rˣ),
        @CommGroup.invariantFactors (CommGroup.torsion Rˣ) _ hfin =
          smithInvariantFactors d) := by
  let invFacs := smithInvariantFactors d
  have hchain : AddCommGroup.IsInvariantFactorChain invFacs :=
    isInvariantFactorChain_smithInvariantFactors hd_dvd
  obtain ⟨eRaw⟩ := additive_unitGroup_linearEquiv_of_smithNormalForm hgen hv hrm hrk hSNF
  obtain ⟨ePi⟩ := nonempty_piZMod_equiv_smithInvariantFactors hd_pos
  let F := Fin (k - r) → ℤ; let T := ∀ i : Fin invFacs.length, ZMod invFacs[i]
  let e : Additive Rˣ ≃ₗ[ℤ] F × T := eRaw.trans ((LinearEquiv.refl ℤ F).prodCongr ePi)
  have : ∀ i : Fin invFacs.length, NeZero invFacs[i] :=
    fun i ↦ ⟨(hchain.pos (List.getElem_mem i.isLt)).ne'⟩
  have : Finite T := inferInstance
  have hmap := map_torsion_linearEquiv e
  have hker_fst : LinearMap.ker (LinearMap.fst ℤ F T) = Submodule.torsion ℤ (F × T) := by
    ext p; rw [LinearMap.mem_ker, LinearMap.fst_apply, mem_torsion_fin_int_prod_iff]
  let eQuot : (Additive Rˣ ⧸ Submodule.torsion ℤ (Additive Rˣ)) ≃ₗ[ℤ] F :=
    (Submodule.Quotient.equiv _ _ e hmap).trans ((Submodule.quotEquivOfEq _ _ hker_fst.symm).trans
      ((LinearMap.fst ℤ F T).quotKerEquivOfSurjective fun x ↦ ⟨(x, 0), rfl⟩))
  have hrank : Module.finrank ℤ (Additive Rˣ ⧸ Submodule.torsion ℤ (Additive Rˣ)) = k - r := by
    rw [LinearEquiv.finrank_eq eQuot, Module.finrank_fin_fun]
  let eTor : Submodule.torsion ℤ (Additive Rˣ) ≃ₗ[ℤ] T :=
    ((e.submoduleMap (Submodule.torsion ℤ (Additive Rˣ))).trans (LinearEquiv.ofEq _ _ hmap)).trans
      { toFun := fun p ↦ p.1.2
        invFun := fun t ↦ ⟨(0, t), (mem_torsion_fin_int_prod_iff (0, t)).mpr rfl⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext
          (Prod.ext ((mem_torsion_fin_int_prod_iff p).mp hp).symm rfl)
        right_inv := fun _ ↦ rfl }
  have hfinAdd : Finite (Submodule.torsion ℤ (Additive Rˣ)) := Finite.of_equiv T eTor.symm.toEquiv
  have hinvAdd :
      @AddCommGroup.invariantFactors (Submodule.torsion ℤ (Additive Rˣ)) _ hfinAdd = invFacs :=
    (@AddCommGroup.invariantFactors_eq_iff (Submodule.torsion ℤ (Additive Rˣ)) _ hfinAdd
      invFacs).mpr ⟨hchain, ⟨eTor.toAddEquiv⟩⟩
  let eMul := commGroupTorsionAdditiveEquiv Rˣ
  have hfinMul : Finite (CommGroup.torsion Rˣ) :=
    Finite.of_equiv (Submodule.torsion ℤ (Additive Rˣ)) (eMul.symm.toEquiv.trans Additive.toMul)
  have hfinMulAdd : Finite (Additive (CommGroup.torsion Rˣ)) :=
    Finite.of_equiv (CommGroup.torsion Rˣ) Additive.ofMul
  have hinvMul : @CommGroup.invariantFactors (CommGroup.torsion Rˣ) _ hfinMul = invFacs := by
    rw [CommGroup.invariantFactors_def]
    simpa [hinvAdd] using @AddCommGroup.invariantFactors_congr _ _ _ _ hfinMulAdd hfinAdd eMul
  exact ⟨hrank, ⟨hfinAdd, hinvAdd⟩, ⟨hfinMul, hinvMul⟩⟩

/-- **Existence of a rectangular Smith normal form presentation for any finitely generated unit
group.** For any commutative ring `R` with `[Group.FG Rˣ]`, there exist finite unit generators
`g : Fin k → Rˣ`, finite relation generators `v : Fin m → Fin k → ℤ` of `exponentLattice g`, and
a rectangular Smith normal form `U * Matrix.of v * V = Matrix.rectDiagonal m k d` computing the
isomorphism type, torsion-free rank `k - r`, and canonical invariant factors
`smithInvariantFactors d` of `Rˣ`. -/
theorem exists_unitGroup_smithNormalForm_presentation (R : Type*) [CommRing R] [Group.FG Rˣ] :
    ∃ (k m r : ℕ) (_ : r ≤ m) (_ : r ≤ k) (g : Fin k → Rˣ)
      (v : Fin m → Fin k → ℤ) (U : GL (Fin m) ℤ) (V : GL (Fin k) ℤ) (d : Fin r → ℤ),
      Subgroup.closure (Set.range g) = ⊤ ∧
      Submodule.span ℤ (Set.range v) = exponentLattice g ∧
      (∀ i : Fin r, 0 < d i) ∧
      (∀ i j : Fin r, i ≤ j → d i ∣ d j) ∧
      (U : Matrix (Fin m) (Fin m) ℤ) * Matrix.of v * (V : Matrix (Fin k) (Fin k) ℤ) =
        Matrix.rectDiagonal m k d ∧
      AddCommGroup.IsInvariantFactorChain (smithInvariantFactors d) ∧
      Nonempty (Rˣ ≃* Multiplicative (Fin (k - r) → ℤ) ×
        ∀ i : Fin (smithInvariantFactors d).length,
          Multiplicative (ZMod (smithInvariantFactors d)[i])) ∧
      Module.finrank ℤ (Additive Rˣ ⧸ Submodule.torsion ℤ (Additive Rˣ)) = k - r ∧
      (∃ hfin : Finite (Submodule.torsion ℤ (Additive Rˣ)),
        @AddCommGroup.invariantFactors (Submodule.torsion ℤ (Additive Rˣ)) _ hfin =
          smithInvariantFactors d) ∧
      (∃ hfin : Finite (CommGroup.torsion Rˣ),
        @CommGroup.invariantFactors (CommGroup.torsion Rˣ) _ hfin =
          smithInvariantFactors d) := by
  obtain ⟨k, g, hgen⟩ := Group.fg_iff_exists_fin_generating_family.mp ‹Group.FG Rˣ›
  obtain ⟨m, v, hv⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian (exponentLattice g))
  obtain ⟨r, hrm, hrk, U, V, d, hd_pos, hd_dvd, hSNF⟩ :=
    Matrix.exists_rect_smith_normal_form (Matrix.of v)
  obtain ⟨_, hchain, hmul⟩ :=
    unitGroup_mulEquiv_of_smithNormalForm hgen hv hrm hrk hd_pos hd_dvd hSNF
  obtain ⟨hrank, hinvAdd, hinvMul⟩ :=
    unitGroup_rank_and_invariantFactors_of_smithNormalForm hgen hv hrm hrk hd_pos hd_dvd hSNF
  exact ⟨k, m, r, hrm, hrk, g, v, U, V, d, hgen, hv, hd_pos, hd_dvd, hSNF,
    hchain, hmul, hrank, hinvAdd, hinvMul⟩

end UnitGroupStructure

end Papers.arxiv_2405_07002
