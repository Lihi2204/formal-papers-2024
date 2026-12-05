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

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Random Access Coverage Depth in DNA Storage

This module establishes the foundational mathematical objects and non-unfolding APIs for the
formalization of Gruica, Bar-Lev, Ravagnani, and Yaakobi (*A Combinatorial Perspective on Random
Access Efficiency for DNA Storage*, `arXiv:2401.15722`):

- Extended integer-indexed binomial and Gaussian $q$-binomial coefficients (`zChoose`, `zqBinom`)
  returning $0$ on negative lower indices to match combinatorial conventions without truncated
  natural-number subtraction.
- Column-span recovery sets, minimal recovery sets, and counting functions (`spanCols`,
  `IsRecoverySet`, `IsMinimalRecoverySet`, `minimalRecoverySets`, `alphaSubspace`, `alpha`,
  `alphaTilde`, `alphaSubset`, `betaVec`, `beta`, `betaTilde`).
- The discrete i.i.d. uniform sequence probability space `(ℕ → ι)` with its canonical product
  measure `iidUniformMeasure`, `ℕ∞`-valued stopping times `recoveryTimeSubspace`, `recoveryTime`,
  `tau`, `tauTilde`, `tauSubset`, and their `ℝ`-valued expectations `expRecoveryTimeSubspace`,
  `expRecoveryTime`, `expTau`, `expTauTilde`, `expTauSubset`.
- Code-level recovery balance (`IsRecoveryBalanced`), minimax random-access depth `TMax`,
  `minTMax`, `asympTMax`, systematic generator matrices `IsSystematicOn` / `IsSystematic`, and
  identity-concatenated generator matrices `extendIdentity`.

## Main declarations

- `zChoose`, `zqBinom`: integer-indexed binomial and $q$-binomial coefficients.
- `stdBasisVec`, `spanCols`, `IsRecoverySet`, `IsMinimalRecoverySet`, `minimalRecoverySets`:
  standard basis vectors, column spans, and minimal recovery set infrastructure.
- `alphaSubspace`, `alpha`, `alphaTilde`, `alphaSubset`, `betaVec`, `beta`, `betaTilde`:
  combinatorial recovery-set counts.
- `sampleMeasSpace`, `iidUniformMeasure`, `probEvent`: i.i.d. uniform sampling probability space.
- `recoveryTimeSubspace`, `recoveryTime`, `tau`, `tauTilde`, `tauSubset`: random-access stopping
  times taking values in `ℕ∞`.
- `expRecoveryTimeSubspace`, `expRecoveryTime`, `expTau`, `expTauTilde`, `expTauSubset`:
  expectations in `ℝ`.
- `canonicalGeneratorMatrix`, `IsRecoveryBalanced`, `TMax`, `minTMax`, `asympTMax`,
  `IsSystematicOn`, `IsSystematic`, `extendIdentity`.

## Source correspondence

- `main.tex` (`arXiv:2401.15722`):
  - Section , Problem : `iidUniformMeasure`, `tau`, `expTau`,
    `TMax`, `minTMax`, `asympTMax`.
  - Section : `IsRecoverySet`, `minimalRecoverySets`, `alpha`, `alphaSubset`,
    `beta`, `tauSubset`.
  - Section , Definition : `tauTilde`, `expTauTilde`,
    `IsRecoveryBalanced`.
  - Section , Lemma : `alphaTilde`, `betaTilde`.
  - Section , Notation : `extendIdentity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15722

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section ExtendedBinomial

/-- Integer-indexed binomial coefficient `binom(n, k)` returning `0` when `k < 0` or `n < k`. -/
def zChoose (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then n.choose k.toNat else 0

theorem zChoose_def (n : ℕ) (k : ℤ) :
    zChoose n k = if 0 ≤ k then n.choose k.toNat else 0 := by
  rw [zChoose]

@[simp]
theorem zChoose_ofNat (n k : ℕ) : zChoose n k = n.choose k := by
  simp [zChoose_def]

@[simp]
theorem zChoose_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) : zChoose n k = 0 := by
  rw [zChoose_def, ite_eq_right_iff]
  intro hle
  exfalso
  omega

theorem zChoose_eq_zero_of_lt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : zChoose n k = 0 := by
  rw [zChoose_def]
  split_ifs with h
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

/-- Integer-indexed Gaussian $q$-binomial coefficient returning `0` when `k < 0` or `n < k`. -/
def zqBinom {R : Type*} [Semiring R] (q : R) (n : ℕ) (k : ℤ) : R :=
  if 0 ≤ k then qBinom q n k.toNat else 0

theorem zqBinom_def {R : Type*} [Semiring R] (q : R) (n : ℕ) (k : ℤ) :
    zqBinom q n k = if 0 ≤ k then qBinom q n k.toNat else 0 := by
  rw [zqBinom]

@[simp]
theorem zqBinom_ofNat {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    zqBinom q n k = qBinom q n k := by
  simp [zqBinom_def]

@[simp]
theorem zqBinom_of_neg {R : Type*} [Semiring R] (q : R) (n : ℕ) {k : ℤ} (hk : k < 0) :
    zqBinom q n k = 0 := by
  rw [zqBinom_def, ite_eq_right_iff]
  intro hle
  exfalso
  omega

theorem zqBinom_eq_zero_of_lt {R : Type*} [Semiring R] (q : R) {n : ℕ} {k : ℤ}
    (hk : (n : ℤ) < k) : zqBinom q n k = 0 := by
  rw [zqBinom_def]
  split_ifs with h
  · exact qBinom_eq_zero_of_lt q (by omega)
  · rfl

theorem map_zqBinom {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (q : R) (n : ℕ)
    (k : ℤ) : f (zqBinom q n k) = zqBinom (f q) n k := by
  rw [zqBinom_def, zqBinom_def]
  split_ifs
  · exact RingHom.map_qBinom f q n k.toNat
  · exact map_zero f

end ExtendedBinomial

section StandardBasisAndSpan

/-- The $i$-th standard basis vector in `κ → F`. -/
noncomputable def stdBasisVec (κ F : Type*) [Zero F] [One F] (i : κ) : κ → F :=
  fun j ↦ @ite F (j = i) (Classical.propDecidable _) 1 0

theorem stdBasisVec_def (κ F : Type*) [Zero F] [One F] (i : κ) :
    stdBasisVec κ F i = fun j ↦ @ite F (j = i) (Classical.propDecidable _) 1 0 := by
  ext j
  rw [stdBasisVec]

@[simp]
theorem stdBasisVec_apply_self (κ F : Type*) [Zero F] [One F] (i : κ) :
    stdBasisVec κ F i i = 1 := by
  simp [stdBasisVec_def]

@[simp]
theorem stdBasisVec_apply_of_ne (κ F : Type*) [Zero F] [One F] {i j : κ} (h : j ≠ i) :
    stdBasisVec κ F i j = 0 := by
  simp [stdBasisVec_def, h]

theorem stdBasisVec_eq_single (κ F : Type*) [Zero F] [One F] [DecidableEq κ] (i : κ) :
    stdBasisVec κ F i = Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · simp [h]
  · simp [h]

theorem stdBasisVec_ne_zero (κ F : Type*) [Zero F] [One F] [NeZero (1 : F)] (i : κ) :
    stdBasisVec κ F i ≠ 0 := by
  intro h
  have h1 := congrFun h i
  rw [stdBasisVec_apply_self, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- Subspace spanned by the columns of `G : Matrix κ ι F` indexed by `S : Set ι`. -/
def spanCols {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (S : Set ι) :
    Submodule F (κ → F) :=
  Submodule.span F (G.col '' S)

theorem spanCols_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (S : Set ι) :
    spanCols G S = Submodule.span F (G.col '' S) := by
  rw [spanCols]

@[simp]
theorem spanCols_empty {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) :
    spanCols G ∅ = ⊥ := by
  simp [spanCols_def]

theorem spanCols_univ {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) :
    spanCols G Set.univ = Submodule.span F (Set.range G.col) := by
  simp [spanCols_def]

@[simp]
theorem spanCols_singleton {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (j : ι) :
    spanCols G {j} = F ∙ G.col j := by
  simp [spanCols_def]

theorem spanCols_insert {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (j : ι) (S : Set ι) :
    spanCols G (insert j S) = (F ∙ G.col j) ⊔ spanCols G S := by
  simp [spanCols_def, Set.image_insert_eq, Submodule.span_insert]

theorem spanCols_mono {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) {S T : Set ι}
    (hST : S ⊆ T) : spanCols G S ≤ spanCols G T :=
  Submodule.span_mono (Set.image_mono hST)

theorem col_mem_spanCols {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) {S : Set ι} {j : ι}
    (hj : j ∈ S) : G.col j ∈ spanCols G S := by
  rw [spanCols_def]
  exact Submodule.subset_span ⟨j, hj, rfl⟩

theorem mem_spanCols_iff {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (S : Set ι)
    (v : κ → F) :
    v ∈ spanCols G S ↔
      ∃ l ∈ Finsupp.supported F F S, Finsupp.linearCombination F G.col l = v := by
  rw [spanCols_def, Finsupp.mem_span_image_iff_linearCombination]

theorem mem_spanCols_finset_iff {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (S : Finset ι)
    (v : κ → F) :
    v ∈ spanCols G (S : Set ι) ↔ ∃ c : ι → F, v = ∑ j ∈ S, c j • G.col j := by
  classical
  have himg : G.col '' (S : Set ι) = Set.range fun j : S ↦ G.col j.1 := by
    ext w
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
  rw [spanCols_def, himg, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0, ?_⟩
    symm
    rw [← Finset.sum_attach S (fun j ↦ (if hj : j ∈ S then c ⟨j, hj⟩ else 0) • G.col j),
      ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.2]
  · rintro ⟨c, rfl⟩
    refine ⟨fun j : S ↦ c j.1, ?_⟩
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach S (fun j ↦ c j • G.col j)

theorem spanCols_submatrix_equiv {F κ ι ι' : Type*} [Semiring F] (G : Matrix κ ι F)
    (e : ι' ≃ ι) (S : Set ι') :
    spanCols (G.submatrix id e) S = spanCols G (e '' S) := by
  rw [spanCols_def, spanCols_def]
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨e j, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, rfl⟩

theorem spanCols_mul_left {F κ κ' ι : Type*} [CommSemiring F] [Fintype κ]
    (P : Matrix κ' κ F) (G : Matrix κ ι F) (S : Set ι) :
    spanCols (P * G) S = (spanCols G S).map P.mulVecLin := by
  rw [spanCols_def, spanCols_def, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨G.col j, ⟨j, hj, rfl⟩, ?_⟩
    ext r
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨j, hj, ?_⟩
    ext r
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]

theorem spanCols_range_equiv {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) {r : ℕ}
    (f : Fin r → ι) :
    spanCols G (Set.range f) = Submodule.span F (Set.range fun m ↦ G.col (f m)) := by
  rw [spanCols_def, ← Set.range_comp]
  rfl

theorem finrank_spanCols_univ {F κ ι : Type*} [Field F] [Fintype κ] [Finite ι]
    (G : Matrix κ ι F) :
    Module.finrank F (spanCols G Set.univ) = Module.finrank F G.generatedBy := by
  cases nonempty_fintype ι
  rw [spanCols_univ, Matrix.finrank_generatedBy, Matrix.rank_eq_finrank_span_cols]

end StandardBasisAndSpan

section RecoverySetsAndCounts

/-- `S` is a recovery set for `v` with respect to `G` if `v` lies in the column span of `S`. -/
def IsRecoverySet {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (v : κ → F) (S : Set ι) :
    Prop :=
  v ∈ spanCols G S

theorem isRecoverySet_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (v : κ → F)
    (S : Set ι) :
    IsRecoverySet G v S ↔ v ∈ spanCols G S := by
  rw [IsRecoverySet]

@[simp]
theorem isRecoverySet_iff {F κ ι : Type*} [Semiring F] {G : Matrix κ ι F} {v : κ → F}
    {S : Set ι} :
    IsRecoverySet G v S ↔ v ∈ spanCols G S :=
  isRecoverySet_def G v S

theorem isRecoverySet_mono {F κ ι : Type*} [Semiring F] {G : Matrix κ ι F} {v : κ → F}
    {S T : Set ι} (hST : S ⊆ T) (hS : IsRecoverySet G v S) : IsRecoverySet G v T :=
  spanCols_mono G hST (isRecoverySet_iff.mp hS)

theorem isRecoverySet_col_self {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) {S : Set ι}
    {j : ι} (hj : j ∈ S) :
    IsRecoverySet G (G.col j) S :=
  col_mem_spanCols G hj

/-- `S` is a minimal recovery set for `v` if `S` recovers `v` and no proper subset does. -/
def IsMinimalRecoverySet {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (v : κ → F)
    (S : Set ι) : Prop :=
  IsRecoverySet G v S ∧ ∀ ⦃T : Set ι⦄, T ⊂ S → ¬ IsRecoverySet G v T

theorem isMinimalRecoverySet_iff {F κ ι : Type*} [Semiring F] {G : Matrix κ ι F} {v : κ → F}
    {S : Set ι} :
    IsMinimalRecoverySet G v S ↔
      IsRecoverySet G v S ∧ ∀ ⦃T : Set ι⦄, T ⊂ S → ¬ IsRecoverySet G v T := by
  rw [IsMinimalRecoverySet]

/-- Collection of all minimal recovery sets for `v` with respect to `G`. -/
def minimalRecoverySets {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (v : κ → F) :
    Set (Set ι) :=
  {S : Set ι | IsMinimalRecoverySet G v S}

theorem minimalRecoverySets_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (v : κ → F) :
    minimalRecoverySets G v = {S : Set ι | IsMinimalRecoverySet G v S} := by
  rw [minimalRecoverySets]

@[simp]
theorem mem_minimalRecoverySets_iff {F κ ι : Type*} [Semiring F] {G : Matrix κ ι F}
    {v : κ → F} {S : Set ι} :
    S ∈ minimalRecoverySets G v ↔ IsMinimalRecoverySet G v S :=
  Iff.rfl

theorem empty_notMem_minimalRecoverySets_of_ne_zero {F κ ι : Type*} [Semiring F]
    {G : Matrix κ ι F} {v : κ → F} (hv : v ≠ 0) :
    ∅ ∉ minimalRecoverySets G v := by
  rintro ⟨hrec, -⟩
  simp only [isRecoverySet_iff, spanCols_empty, Submodule.mem_bot] at hrec
  exact hv hrec

theorem exists_minimalRecoverySet_subset {F κ ι : Type*} [Semiring F] [Finite ι]
    {G : Matrix κ ι F} {v : κ → F} {S : Set ι} (hS : IsRecoverySet G v S) :
    ∃ R ∈ minimalRecoverySets G v, R ⊆ S := by
  classical
  cases nonempty_fintype ι
  have hex : ∀ m, ∀ T : Finset ι, T.card ≤ m → IsRecoverySet G v (T : Set ι) →
      ∃ R : Finset ι, R ⊆ T ∧ IsMinimalRecoverySet G v (R : Set ι) := by
    intro m
    induction m with
    | zero =>
      intro T hT hrec
      obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
      refine ⟨∅, Finset.Subset.rfl, hrec, ?_⟩
      intro U hU
      rw [Finset.coe_empty] at hU
      exact False.elim (hU.2 (Set.empty_subset U))
    | succ m ih =>
      intro T hT hrec
      by_cases hmin : ∀ U ⊂ T, ¬ IsRecoverySet G v (U : Set ι)
      · refine ⟨T, Finset.Subset.rfl, hrec, ?_⟩
        intro U hUT hUrec
        have hUfin : U.Finite := Set.Finite.subset T.finite_toSet hUT.1
        have hUsub : hUfin.toFinset ⊂ T := by
          rw [← Finset.coe_ssubset, Set.Finite.coe_toFinset]
          exact hUT
        apply hmin hUfin.toFinset hUsub
        rwa [Set.Finite.coe_toFinset]
      · push Not at hmin
        obtain ⟨U, hUT, hUrec⟩ := hmin
        have hcard : U.card ≤ m := Nat.le_of_lt_succ ((Finset.card_lt_card hUT).trans_le hT)
        obtain ⟨R, hRU, hRmin⟩ := ih U hcard hUrec
        exact ⟨R, hRU.trans hUT.1, hRmin⟩
  have hS' : IsRecoverySet G v ((S.toFinset : Finset ι) : Set ι) := by
    simpa only [Set.coe_toFinset] using hS
  obtain ⟨R, hRS, hRmin⟩ := hex S.toFinset.card S.toFinset le_rfl hS'
  exact ⟨R, hRmin, by simpa only [Finset.coe_subset, Set.subset_toFinset] using hRS⟩

theorem isRecoverySet_iff_exists_minimalRecoverySet {F κ ι : Type*} [Semiring F] [Finite ι]
    {G : Matrix κ ι F} {v : κ → F} {S : Set ι} :
    IsRecoverySet G v S ↔ ∃ R ∈ minimalRecoverySets G v, R ⊆ S :=
  ⟨exists_minimalRecoverySet_subset, fun ⟨_, hR, hRS⟩ ↦ isRecoverySet_mono hRS hR.1⟩

theorem nonempty_minimalRecoverySets_iff {F κ ι : Type*} [Semiring F] [Finite ι]
    {G : Matrix κ ι F} {v : κ → F} :
    (minimalRecoverySets G v).Nonempty ↔ v ∈ spanCols G Set.univ := by
  constructor
  · rintro ⟨R, hR⟩
    exact isRecoverySet_mono (Set.subset_univ R) hR.1
  · intro hv
    obtain ⟨R, hR, -⟩ := exists_minimalRecoverySet_subset (S := Set.univ) hv
    exact ⟨R, hR⟩

/-- Number of `s`-element column subsets of `G` whose span contains the target subspace `W`. -/
noncomputable def alphaSubspace {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F)
    (W : Submodule F (κ → F)) (s : ℕ) : ℕ :=
  Nat.card {S : Set ι // S.ncard = s ∧ W ≤ spanCols G S}

theorem alphaSubspace_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F)
    (W : Submodule F (κ → F)) (s : ℕ) :
    alphaSubspace G W s = Nat.card {S : Set ι // S.ncard = s ∧ W ≤ spanCols G S} := by
  rw [alphaSubspace]

theorem alphaSubspace_eq_card_finset {F κ ι : Type*} [Semiring F] [Fintype ι]
    (G : Matrix κ ι F) (W : Submodule F (κ → F)) (s : ℕ)
    [DecidablePred fun S : Finset ι ↦ W ≤ spanCols G (S : Set ι)] :
    alphaSubspace G W s =
      ((Finset.univ.powersetCard s).filter
        fun S : Finset ι ↦ W ≤ spanCols G (S : Set ι)).card := by
  classical
  rw [alphaSubspace_def]
  let e : {S : Set ι // S.ncard = s ∧ W ≤ spanCols G S} ≃
      {S : Finset ι // S ∈ (Finset.univ.powersetCard s).filter
        fun T : Finset ι ↦ W ≤ spanCols G (T : Set ι)} :=
    { toFun := fun ⟨S, hs, hW⟩ ↦
        ⟨S.toFinset, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            simpa only [Set.ncard_eq_toFinset_card'] using hs⟩, by
            simpa only [Set.coe_toFinset] using hW⟩⟩
      invFun := fun ⟨T, hT⟩ ↦
        ⟨(T : Set ι), by
          have hp := (Finset.mem_filter.mp hT).1
          simpa only [Set.ncard_coe_finset] using (Finset.mem_powersetCard.mp hp).2,
          (Finset.mem_filter.mp hT).2⟩
      left_inv := fun ⟨S, _⟩ ↦ by ext x; simp
      right_inv := fun ⟨T, _⟩ ↦ by ext x; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.filter_congr_decidable]

/-- `alpha G i s` is the number of `s`-element column subsets of `G` recovering `e_i`. -/
noncomputable def alpha {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (i : κ) (s : ℕ) : ℕ :=
  alphaSubspace G (F ∙ stdBasisVec κ F i) s

theorem alpha_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (i : κ) (s : ℕ) :
    alpha G i s = alphaSubspace G (F ∙ stdBasisVec κ F i) s := by
  rw [alpha]

theorem alpha_eq_card_finset {F κ ι : Type*} [Semiring F] [Fintype ι]
    (G : Matrix κ ι F) (i : κ) (s : ℕ)
    [DecidablePred fun S : Finset ι ↦ stdBasisVec κ F i ∈ spanCols G (S : Set ι)] :
    alpha G i s =
      ((Finset.univ.powersetCard s).filter
        fun S : Finset ι ↦ stdBasisVec κ F i ∈ spanCols G (S : Set ι)).card := by
  classical
  rw [alpha_def, @alphaSubspace_eq_card_finset _ _ _ _ _ _ _ _ (Classical.decPred _)]
  rw [Finset.filter_congr_decidable]
  congr 1
  ext S
  simp [Submodule.span_singleton_le_iff_mem]

@[simp]
theorem alpha_zero {F κ ι : Type*} [Semiring F] [Nontrivial F] [Finite ι]
    (G : Matrix κ ι F) (i : κ) :
    alpha G i 0 = 0 := by
  rw [alpha_def, alphaSubspace_def, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨S, hcard, hle⟩ ↦ ?_⟩
  have hS : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hcard
  rw [hS, spanCols_empty, Submodule.span_singleton_le_iff_mem, Submodule.mem_bot] at hle
  exact stdBasisVec_ne_zero κ F i hle

/-- `alphaTilde G j s` is the number of `s`-element column subsets of `G` recovering column
`j`. -/
noncomputable def alphaTilde {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (j : ι)
    (s : ℕ) : ℕ :=
  alphaSubspace G (F ∙ G.col j) s

theorem alphaTilde_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (j : ι) (s : ℕ) :
    alphaTilde G j s = alphaSubspace G (F ∙ G.col j) s := by
  rw [alphaTilde]

theorem alphaTilde_eq_card_finset {F κ ι : Type*} [Semiring F] [Fintype ι]
    (G : Matrix κ ι F) (j : ι) (s : ℕ)
    [DecidablePred fun S : Finset ι ↦ G.col j ∈ spanCols G (S : Set ι)] :
    alphaTilde G j s =
      ((Finset.univ.powersetCard s).filter
        fun S : Finset ι ↦ G.col j ∈ spanCols G (S : Set ι)).card := by
  classical
  rw [alphaTilde_def, @alphaSubspace_eq_card_finset _ _ _ _ _ _ _ _ (Classical.decPred _)]
  rw [Finset.filter_congr_decidable]
  congr 1
  ext S
  simp [Submodule.span_singleton_le_iff_mem]

/-- `alphaSubset G I s` is the number of `s`-element column subsets of `G` recovering all
basis vectors indexed by `I`. -/
noncomputable def alphaSubset {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (I : Set κ)
    (s : ℕ) : ℕ :=
  alphaSubspace G (Submodule.span F (stdBasisVec κ F '' I)) s

theorem alphaSubset_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (I : Set κ) (s : ℕ) :
    alphaSubset G I s = alphaSubspace G (Submodule.span F (stdBasisVec κ F '' I)) s := by
  rw [alphaSubset]

theorem alphaSubset_singleton {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (i : κ) (s : ℕ) :
    alphaSubset G {i} s = alpha G i s := by
  rw [alphaSubset_def, alpha_def, Set.image_singleton]

/-- Number of `s`-element collections of minimal recovery sets for `v` whose union has size
`l`. -/
noncomputable def betaVec {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (v : κ → F)
    (s l : ℕ) : ℕ :=
  Nat.card {S : Set (Set ι) // S ⊆ minimalRecoverySets G v ∧ S.ncard = s ∧ (⋃₀ S).ncard = l}

theorem betaVec_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (v : κ → F) (s l : ℕ) :
    betaVec G v s l =
      Nat.card {S : Set (Set ι) //
        S ⊆ minimalRecoverySets G v ∧ S.ncard = s ∧ (⋃₀ S).ncard = l} := by
  rw [betaVec]

/-- `beta G i s l` counts `s`-element collections of minimal recovery sets for `e_i` with
union of cardinality `l`. -/
noncomputable def beta {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (i : κ) (s l : ℕ) : ℕ :=
  betaVec G (stdBasisVec κ F i) s l

theorem beta_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (i : κ) (s l : ℕ) :
    beta G i s l = betaVec G (stdBasisVec κ F i) s l := by
  rw [beta]

/-- `betaTilde G j s l` counts `s`-element collections of minimal recovery sets for `G.col j`
with union of cardinality `l`. -/
noncomputable def betaTilde {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (j : ι)
    (s l : ℕ) : ℕ :=
  betaVec G (G.col j) s l

theorem betaTilde_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (j : ι) (s l : ℕ) :
    betaTilde G j s l = betaVec G (G.col j) s l := by
  rw [betaTilde]

end RecoverySetsAndCounts

section ReindexingInvariance

theorem alphaSubspace_submatrix_equiv {F κ ι ι' : Type*} [Semiring F] (G : Matrix κ ι F)
    (e : ι' ≃ ι) (W : Submodule F (κ → F)) (s : ℕ) :
    alphaSubspace (G.submatrix id e) W s = alphaSubspace G W s := by
  rw [alphaSubspace_def, alphaSubspace_def]
  let φ : {S : Set ι' // S.ncard = s ∧ W ≤ spanCols (G.submatrix id e) S} ≃
      {T : Set ι // T.ncard = s ∧ W ≤ spanCols G T} :=
    { toFun := fun ⟨S, hs, hW⟩ ↦
        ⟨e '' S, by rwa [Set.ncard_image_of_injective S e.injective], by
          rwa [← spanCols_submatrix_equiv G e S]⟩
      invFun := fun ⟨T, ht, hW⟩ ↦
        ⟨e ⁻¹' T, by
          rw [← Equiv.image_symm_eq_preimage, Set.ncard_image_of_injective T e.symm.injective]
          exact ht, by
          rw [spanCols_submatrix_equiv G e (e ⁻¹' T), e.image_preimage]
          exact hW⟩
      left_inv := fun ⟨S, _⟩ ↦ by ext x; simp
      right_inv := fun ⟨T, _⟩ ↦ by ext x; simp }
  exact Nat.card_congr φ

theorem alpha_submatrix_equiv {F κ ι ι' : Type*} [Semiring F] (G : Matrix κ ι F)
    (e : ι' ≃ ι) (i : κ) (s : ℕ) :
    alpha (G.submatrix id e) i s = alpha G i s := by
  rw [alpha_def, alpha_def, alphaSubspace_submatrix_equiv]

theorem alphaTilde_submatrix_equiv {F κ ι ι' : Type*} [Semiring F] (G : Matrix κ ι F)
    (e : ι' ≃ ι) (j : ι') (s : ℕ) :
    alphaTilde (G.submatrix id e) j s = alphaTilde G (e j) s := by
  rw [alphaTilde_def, alphaTilde_def, alphaSubspace_submatrix_equiv]
  rfl

theorem betaVec_submatrix_equiv {F κ ι ι' : Type*} [Semiring F] (G : Matrix κ ι F)
    (e : ι' ≃ ι) (v : κ → F) (s l : ℕ) :
    betaVec (G.submatrix id e) v s l = betaVec G v s l := by
  rw [betaVec_def, betaVec_def]
  have himg : ∀ S : Set ι', IsMinimalRecoverySet (G.submatrix id e) v S ↔
      IsMinimalRecoverySet G v (e '' S) := by
    intro S
    rw [isMinimalRecoverySet_iff, isMinimalRecoverySet_iff, isRecoverySet_iff,
      isRecoverySet_iff, spanCols_submatrix_equiv]
    constructor
    · rintro ⟨hrec, hmin⟩
      refine ⟨hrec, fun T hT hTrec ↦ ?_⟩
      have h1 : e ⁻¹' T ⊆ e ⁻¹' (e '' S) := Set.preimage_mono hT.1
      rw [e.preimage_image] at h1
      have hsub : e.symm '' T ⊂ S := by
        rw [Equiv.image_symm_eq_preimage]
        refine ⟨h1, fun hle ↦ hT.2 ?_⟩
        have h2 := Set.image_mono (f := e) hle
        rw [e.image_preimage] at h2
        exact h2
      apply hmin hsub
      rw [isRecoverySet_iff, spanCols_submatrix_equiv, Equiv.image_symm_eq_preimage,
        e.image_preimage]
      exact hTrec
    · rintro ⟨hrec, hmin⟩
      refine ⟨hrec, fun T hT hTrec ↦ ?_⟩
      have hsub : e '' T ⊂ e '' S := by
        refine ⟨Set.image_mono hT.1, fun hle ↦ hT.2 ?_⟩
        intro x hx
        have hmem : e x ∈ e '' T := hle ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hmem
        exact e.injective hyx ▸ hy
      apply hmin hsub
      rw [isRecoverySet_iff, ← spanCols_submatrix_equiv]
      exact hTrec
  let equivSet : Set ι' ≃ Set ι :=
    { toFun := fun S ↦ e '' S
      invFun := fun T ↦ e ⁻¹' T
      left_inv := fun S ↦ e.preimage_image S
      right_inv := fun T ↦ e.image_preimage T }
  let φ : {𝒮 : Set (Set ι') //
        𝒮 ⊆ minimalRecoverySets (G.submatrix id e) v ∧ 𝒮.ncard = s ∧ (⋃₀ 𝒮).ncard = l} ≃
      {𝒯 : Set (Set ι) // 𝒯 ⊆ minimalRecoverySets G v ∧ 𝒯.ncard = s ∧ (⋃₀ 𝒯).ncard = l} :=
    { toFun := fun ⟨𝒮, hsub, hcard, hunion⟩ ↦
        ⟨equivSet '' 𝒮, by
          rintro _ ⟨S, hS, rfl⟩
          exact (himg S).mp (hsub hS), by
          rwa [Set.ncard_image_of_injective 𝒮 equivSet.injective], by
          have hu : ⋃₀ (equivSet '' 𝒮) = e '' (⋃₀ 𝒮) := by
            ext x
            simp [equivSet]
          rw [hu, Set.ncard_image_of_injective _ e.injective]
          exact hunion⟩
      invFun := fun ⟨𝒯, hsub, hcard, hunion⟩ ↦
        ⟨equivSet ⁻¹' 𝒯, by
          intro S hS
          exact (himg S).mpr (hsub hS), by
          rw [← Equiv.image_symm_eq_preimage,
            Set.ncard_image_of_injective _ equivSet.symm.injective]
          exact hcard, by
          have hu : e '' (⋃₀ (equivSet ⁻¹' 𝒯)) = ⋃₀ 𝒯 := by
            ext x
            simp only [Set.mem_image, Set.mem_sUnion, Set.mem_preimage]
            constructor
            · rintro ⟨y, ⟨S, hS, hy⟩, rfl⟩
              exact ⟨e '' S, hS, Set.mem_image_of_mem e hy⟩
            · intro ⟨T, hT, hx⟩
              refine ⟨e.symm x, ⟨e ⁻¹' T, ?_, by simp [hx]⟩, e.apply_symm_apply x⟩
              change e '' (e ⁻¹' T) ∈ 𝒯
              rwa [e.image_preimage]
          rw [← Set.ncard_image_of_injective (⋃₀ (equivSet ⁻¹' 𝒯)) e.injective, hu]
          exact hunion⟩
      left_inv := fun ⟨𝒮, _⟩ ↦ Subtype.ext (equivSet.preimage_image 𝒮)
      right_inv := fun ⟨𝒯, _⟩ ↦ Subtype.ext (equivSet.image_preimage 𝒯) }
  exact Nat.card_congr φ

end ReindexingInvariance

section ProbabilitySpaceAndExpectation

/-- Canonical product measurable space on infinite sampling sequences `ℕ → ι` equipped with
the discrete σ-algebra `⊤` on each coordinate. -/
@[instance_reducible]
def sampleMeasSpace (ι : Type*) : MeasurableSpace (ℕ → ι) :=
  @MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤)

/-- I.i.d. uniform product probability measure on `ℕ → ι`. -/
noncomputable def iidUniformMeasure (ι : Type*) [Finite ι] [Nonempty ι] :
    @Measure (ℕ → ι) (sampleMeasSpace ι) :=
  let m : ∀ _ : ℕ, MeasurableSpace ι := fun _ ↦ ⊤
  let μ : ∀ _ : ℕ, @Measure ι ⊤ := fun _ ↦ @ProbabilityTheory.uniformOn ι ⊤ Set.univ
  have hprob : ∀ i : ℕ, @IsProbabilityMeasure ι (m i) (μ i) :=
    fun _ ↦ @ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ ι ⊤ _ _
  (@MeasureTheory.piContent ℕ (fun _ ↦ ι) m μ hprob).measure
    (@MeasureTheory.isSetSemiring_measurableCylinders ℕ (fun _ ↦ ι) m)
    (@MeasureTheory.generateFrom_measurableCylinders ℕ (fun _ ↦ ι) m).ge
    (@MeasureTheory.isSigmaSubadditive_piContent ℕ (fun _ ↦ ι) m μ hprob)

private lemma iidUniformMeasure_eq_infinitePi (ι : Type*) [Finite ι] [Nonempty ι] :
    iidUniformMeasure ι =
      @MeasureTheory.Measure.infinitePi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤)
        (fun _ ↦ @ProbabilityTheory.uniformOn ι ⊤ Set.univ) := by
  let m : ∀ _ : ℕ, MeasurableSpace ι := fun _ ↦ ⊤
  let μ : ∀ _ : ℕ, @Measure ι ⊤ := fun _ ↦ @ProbabilityTheory.uniformOn ι ⊤ Set.univ
  have hprob : ∀ i : ℕ, @IsProbabilityMeasure ι (m i) (μ i) :=
    fun _ ↦ @ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ ι ⊤ _ _
  rw [iidUniformMeasure, @MeasureTheory.Measure.infinitePi, dite_eq_left hprob]

private lemma isProbabilityMeasure_iidUniformMeasure (ι : Type*) [Finite ι] [Nonempty ι] :
    @IsProbabilityMeasure (ℕ → ι) (sampleMeasSpace ι) (iidUniformMeasure ι) := by
  let m : ∀ _ : ℕ, MeasurableSpace ι := fun _ ↦ ⊤
  let μ₀ : @Measure ι ⊤ := @ProbabilityTheory.uniformOn ι ⊤ Set.univ
  have hprob : ∀ i : ℕ, @IsProbabilityMeasure ι (m i) μ₀ :=
    fun _ ↦ @ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ ι ⊤ _ _
  refine @IsProbabilityMeasure.mk _ (sampleMeasSpace ι) (iidUniformMeasure ι) ?_
  have hmap := @MeasureTheory.Measure.infinitePi_map_restrict ℕ (fun _ ↦ ι) m
    (fun _ ↦ μ₀) hprob ∅
  have hpre : (Set.univ : Set (ℕ → ι)) =
      (∅ : Finset ℕ).restrict ⁻¹' (Set.univ : Set ((∅ : Finset ℕ) → ι)) := rfl
  have heval : iidUniformMeasure ι Set.univ =
      (@Measure.pi (∅ : Finset ℕ) (fun _ ↦ ι) inferInstance (fun _ ↦ ⊤) fun _ ↦ μ₀) Set.univ := by
    rw [hpre, iidUniformMeasure_eq_infinitePi ι]
    rw [← @Measure.map_apply _ _ (sampleMeasSpace ι) _ _ (∅ : Finset ℕ).restrict
      (@Finset.measurable_restrict ℕ (fun _ ↦ ι) m ∅) Set.univ MeasurableSet.univ, hmap]
  rw [heval]
  exact @measure_univ _ _ _
    (@Measure.pi.instIsProbabilityMeasure (∅ : Finset ℕ) (fun _ ↦ ι) inferInstance (fun _ ↦ ⊤)
      (fun _ ↦ μ₀) (fun i ↦ hprob i.1))

/-- Real-valued probability of an event `E : Set (ℕ → ι)` under `iidUniformMeasure ι`. -/
noncomputable def probEvent (ι : Type*) [Finite ι] [Nonempty ι] (E : Set (ℕ → ι)) : ℝ :=
  @Measure.real (ℕ → ι) (sampleMeasSpace ι) (iidUniformMeasure ι) E

theorem probEvent_def (ι : Type*) [Finite ι] [Nonempty ι] (E : Set (ℕ → ι)) :
    probEvent ι E = @Measure.real (ℕ → ι) (sampleMeasSpace ι) (iidUniformMeasure ι) E := by
  rw [probEvent]

theorem probEvent_nonneg {ι : Type*} [Finite ι] [Nonempty ι] (E : Set (ℕ → ι)) :
    0 ≤ probEvent ι E := by
  rw [probEvent_def]
  exact @MeasureTheory.measureReal_nonneg _ (sampleMeasSpace ι) (iidUniformMeasure ι) E

theorem probEvent_le_one {ι : Type*} [Finite ι] [Nonempty ι] (E : Set (ℕ → ι)) :
    probEvent ι E ≤ 1 := by
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  have _ : IsProbabilityMeasure (iidUniformMeasure ι) := isProbabilityMeasure_iidUniformMeasure ι
  rw [probEvent_def]
  exact measureReal_le_one

@[simp]
theorem probEvent_empty (ι : Type*) [Finite ι] [Nonempty ι] :
    probEvent ι ∅ = 0 := by
  rw [probEvent_def]
  exact @MeasureTheory.measureReal_empty _ (sampleMeasSpace ι) (iidUniformMeasure ι)

@[simp]
theorem probEvent_univ (ι : Type*) [Finite ι] [Nonempty ι] :
    probEvent ι Set.univ = 1 := by
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  have _ : IsProbabilityMeasure (iidUniformMeasure ι) := isProbabilityMeasure_iidUniformMeasure ι
  rw [probEvent_def, Measure.real, measure_univ, ENNReal.toReal_one]

theorem probEvent_mono {ι : Type*} [Finite ι] [Nonempty ι] {E F : Set (ℕ → ι)} (hEF : E ⊆ F) :
    probEvent ι E ≤ probEvent ι F := by
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  have _ : IsProbabilityMeasure (iidUniformMeasure ι) := isProbabilityMeasure_iidUniformMeasure ι
  rw [probEvent_def, probEvent_def]
  exact measureReal_mono hEF

theorem probEvent_iUnion_fintype_le {ι β : Type*} [Finite ι] [Nonempty ι] [Fintype β]
    (E : β → Set (ℕ → ι)) :
    probEvent ι (⋃ b, E b) ≤ ∑ b, probEvent ι (E b) := by
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  have _ : IsProbabilityMeasure (iidUniformMeasure ι) := isProbabilityMeasure_iidUniformMeasure ι
  simp only [probEvent_def]
  exact measureReal_iUnion_fintype_le E

theorem measurableSet_prefix_event {ι : Type*} [Finite ι] (r : ℕ) (P : (Fin r → ι) → Prop) :
    @MeasurableSet (ℕ → ι) (sampleMeasSpace ι) {ω | P (fun m : Fin r ↦ ω m.1)} := by
  let m : ∀ _ : ℕ, MeasurableSpace ι := fun _ ↦ ⊤
  let I : Finset ℕ := Finset.range r
  let E₀ : Set (I → ι) := {g | P (fun m : Fin r ↦ g ⟨m.1, Finset.mem_range.mpr m.2⟩)}
  have hpre : {ω : ℕ → ι | P (fun m : Fin r ↦ ω m.1)} = I.restrict ⁻¹' E₀ := rfl
  rw [hpre]
  refine @Finset.measurable_restrict ℕ (fun _ ↦ ι) m I E₀ ?_
  have hfinite : E₀.Finite := Set.toFinite E₀
  have hunion : E₀ = ⋃ g ∈ E₀, ({g} : Set (I → ι)) := by
    ext g; simp
  rw [hunion]
  refine @MeasurableSet.biUnion _ _ (@MeasurableSpace.pi I (fun _ ↦ ι) (fun _ ↦ ⊤)) _ _
    hfinite.countable fun g _ ↦ ?_
  have hpi : ({g} : Set (I → ι)) = Set.univ.pi (fun i : I ↦ {g i}) := by
    ext h; simp [funext_iff]
  rw [hpi]
  exact @MeasurableSet.univ_pi I (fun _ ↦ ι) (fun _ ↦ ⊤) _ _ fun _ ↦ trivial

theorem iidUniformMeasure_prefix_event {ι : Type*} [Finite ι] [Nonempty ι]
    (r : ℕ) (P : (Fin r → ι) → Prop) :
    iidUniformMeasure ι {ω | P (fun m : Fin r ↦ ω m.1)} =
      (Nat.card {f : Fin r → ι // P f} : ℝ≥0∞) / (Nat.card ι : ℝ≥0∞) ^ r := by
  classical
  cases nonempty_fintype ι
  let m : ∀ _ : ℕ, MeasurableSpace ι := fun _ ↦ ⊤
  let μ₀ : @Measure ι ⊤ := @ProbabilityTheory.uniformOn ι ⊤ Set.univ
  have hprob : ∀ i : ℕ, IsProbabilityMeasure μ₀ :=
    fun _ ↦ @ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ ι ⊤ _ _
  let I : Finset ℕ := Finset.range r
  let E₀ : Set (I → ι) := {g | P (fun m : Fin r ↦ g ⟨m.1, Finset.mem_range.mpr m.2⟩)}
  have hpre : {ω : ℕ → ι | P (fun m : Fin r ↦ ω m.1)} = I.restrict ⁻¹' E₀ := rfl
  have hE₀ : @MeasurableSet (I → ι) (@MeasurableSpace.pi I (fun _ ↦ ι) (fun _ ↦ ⊤)) E₀ := by
    have hfinite : E₀.Finite := Set.toFinite E₀
    have hunion : E₀ = ⋃ g ∈ E₀, ({g} : Set (I → ι)) := by ext g; simp
    rw [hunion]
    refine @MeasurableSet.biUnion _ _ (@MeasurableSpace.pi I (fun _ ↦ ι) (fun _ ↦ ⊤)) _ _
      hfinite.countable fun g _ ↦ ?_
    have hpi : ({g} : Set (I → ι)) = Set.univ.pi (fun i : I ↦ {g i}) := by
      ext h; simp [funext_iff]
    rw [hpi]
    exact @MeasurableSet.univ_pi I (fun _ ↦ ι) (fun _ ↦ ⊤) _ _ fun _ ↦ trivial
  have hmap := @MeasureTheory.Measure.infinitePi_map_restrict ℕ (fun _ ↦ ι) m
    (fun _ ↦ μ₀) hprob I
  have heval : iidUniformMeasure ι (I.restrict ⁻¹' E₀) =
      (@Measure.pi I (fun _ ↦ ι) inferInstance (fun _ ↦ ⊤) fun _ ↦ μ₀) E₀ := by
    rw [iidUniformMeasure_eq_infinitePi ι]
    rw [← @Measure.map_apply _ _ (sampleMeasSpace ι) _ _ I.restrict
      (@Finset.measurable_restrict ℕ (fun _ ↦ ι) m I) E₀ hE₀, hmap]
  rw [hpre, heval]
  let S₀ : Finset (I → ι) := Finset.univ.filter (· ∈ E₀)
  have hS₀ : (S₀ : Set (I → ι)) = E₀ := by ext g; simp [S₀]
  have hunion : E₀ = ⋃ g ∈ S₀, ({g} : Set (I → ι)) := by
    rw [← hS₀]
    ext g
    simp
  have hdisj : (S₀ : Set (I → ι)).PairwiseDisjoint (fun g : I → ι ↦ ({g} : Set (I → ι))) := by
    intro g₁ _ g₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  have hsing_meas : ∀ g : I → ι,
      @MeasurableSet (I → ι) (@MeasurableSpace.pi I (fun _ ↦ ι) (fun _ ↦ ⊤))
        ({g} : Set (I → ι)) := by
    intro g
    have hpi : ({g} : Set (I → ι)) = Set.univ.pi (fun i : I ↦ {g i}) := by
      ext h; simp [funext_iff]
    rw [hpi]
    exact @MeasurableSet.univ_pi I (fun _ ↦ ι) (fun _ ↦ ⊤) _ _ fun _ ↦ trivial
  rw [hunion, @measure_biUnion_finset _ _ (@MeasurableSpace.pi I (fun _ ↦ ι) (fun _ ↦ ⊤))
    _ S₀ _ hdisj (fun g _ ↦ hsing_meas g)]
  have hsing_val : ∀ g : I → ι,
      (@Measure.pi I (fun _ ↦ ι) inferInstance (fun _ ↦ ⊤) fun _ ↦ μ₀) {g} =
        (Fintype.card ι : ℝ≥0∞)⁻¹ ^ r := by
    intro g
    have hpi : ({g} : Set (I → ι)) = Set.univ.pi (fun i : I ↦ {g i}) := by
      ext h; simp [funext_iff]
    rw [hpi, @Measure.pi_pi I (fun _ ↦ ι) inferInstance (fun _ ↦ ⊤) (fun _ ↦ μ₀) _
      (fun i : I ↦ {g i})]
    have hsingle : ∀ i : I, μ₀ {g i} = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
      intro i
      rw [show μ₀ = @ProbabilityTheory.uniformOn ι ⊤ Set.univ from rfl,
        @ProbabilityTheory.uniformOn_univ ι ⊤ _]
      have hms : @MeasurableSet ι ⊤ ({g i} : Set ι) := trivial
      simp only [@Measure.count_apply ι ⊤ _ hms, Set.encard_singleton, ENat.toENNReal_one,
        one_div]
    simp only [Finset.prod_congr rfl (fun i _ ↦ hsingle i), Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, Finset.card_range, I]
  rw [Finset.sum_congr rfl fun g _ ↦ hsing_val g, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
    ← ENNReal.inv_pow, show Fintype.card ι = Nat.card ι from Nat.card_eq_fintype_card.symm]
  congr 1
  have hcard : S₀.card = Nat.card {f : Fin r → ι // P f} := by
    let eI : Fin r ≃ I :=
      { toFun := fun m ↦ ⟨m.1, Finset.mem_range.mpr m.2⟩
        invFun := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let φ : {g : I → ι // g ∈ S₀} ≃ {f : Fin r → ι // P f} :=
      { toFun := fun ⟨g, hg⟩ ↦ ⟨fun m ↦ g (eI m), by
          simpa [S₀, E₀, eI] using hg⟩
        invFun := fun ⟨f, hf⟩ ↦ ⟨fun i ↦ f (eI.symm i), by
          simpa [S₀, E₀, eI] using hf⟩
        left_inv := fun ⟨g, _⟩ ↦ by ext i; simp
        right_inv := fun ⟨f, _⟩ ↦ by ext m; simp }
    rw [← Fintype.card_coe S₀, Fintype.card_congr φ, Nat.card_eq_fintype_card]
  exact congrArg Nat.cast hcard

theorem probEvent_eq_card_div_pow {ι : Type*} [Finite ι] [Nonempty ι]
    (r : ℕ) (P : (Fin r → ι) → Prop) :
    probEvent ι {ω | P (fun m : Fin r ↦ ω m.1)} =
      (Nat.card {f : Fin r → ι // P f} : ℝ) / (Nat.card ι : ℝ) ^ r := by
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  rw [probEvent_def, Measure.real, iidUniformMeasure_prefix_event, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast]

theorem probEvent_prefix_complement_le {ι : Type*} [Finite ι] [Nonempty ι] (r : ℕ) (j : ι) :
    probEvent ι {ω : ℕ → ι | ∀ m < r, ω m ≠ j} =
      (((Nat.card ι : ℝ) - 1) / (Nat.card ι : ℝ)) ^ r := by
  classical
  cases nonempty_fintype ι
  have heq : {ω : ℕ → ι | ∀ m < r, ω m ≠ j} =
      {ω : ℕ → ι | (fun m : Fin r ↦ ω m.1) ∈ {f : Fin r → ι | ∀ m : Fin r, f m ≠ j}} := by
    ext ω
    simp [Fin.forall_iff]
  rw [heq]
  change probEvent ι {ω : ℕ → ι | ∀ m : Fin r, ω m.1 ≠ j} = _
  rw [probEvent_eq_card_div_pow r (fun f ↦ ∀ m : Fin r, f m ≠ j)]
  let φ : {f : Fin r → ι // ∀ m : Fin r, f m ≠ j} ≃ (Fin r → {x : ι // x ≠ j}) :=
    { toFun := fun ⟨f, hf⟩ m ↦ ⟨f m, hf m⟩
      invFun := fun g ↦ ⟨fun m ↦ (g m).1, fun m ↦ (g m).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr φ, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    show Fintype.card {x : ι // x = j} = 1 from Fintype.card_unique]
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  rw [Nat.cast_pow, Nat.cast_sub h1, Nat.cast_one, Nat.card_eq_fintype_card, div_pow]

theorem iidUniformMeasure_prefix_miss_eq {ι : Type*} [Finite ι] [Nonempty ι] (r : ℕ) (j : ι) :
    iidUniformMeasure ι {ω : ℕ → ι | ∀ m < r, ω m ≠ j} =
      (((Nat.card ι : ℝ≥0∞) - 1) / (Nat.card ι : ℝ≥0∞)) ^ r := by
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  have _ : IsProbabilityMeasure (iidUniformMeasure ι) := isProbabilityMeasure_iidUniformMeasure ι
  have hne : iidUniformMeasure ι {ω : ℕ → ι | ∀ m < r, ω m ≠ j} ≠ ⊤ := measure_ne_top _ _
  have hr : probEvent ι {ω : ℕ → ι | ∀ m < r, ω m ≠ j} =
      (((Nat.card ι : ℝ) - 1) / (Nat.card ι : ℝ)) ^ r :=
    probEvent_prefix_complement_le r j
  rw [probEvent_def, Measure.real] at hr
  have hpos : 1 ≤ Nat.card ι := Nat.card_pos
  have h1r : (1 : ℝ) ≤ Nat.card ι := by exact_mod_cast hpos
  have hrhs : ENNReal.ofReal ((((Nat.card ι : ℝ) - 1) / (Nat.card ι : ℝ)) ^ r) =
      (((Nat.card ι : ℝ≥0∞) - 1) / (Nat.card ι : ℝ≥0∞)) ^ r := by
    rw [ENNReal.ofReal_pow (div_nonneg (sub_nonneg.mpr h1r) (Nat.cast_nonneg _)),
      ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.card_pos (α := ι)),
      ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [← hrhs, ← hr, ENNReal.ofReal_toReal hne]

/-- Stopping time (in `ℕ∞`) until the drawn columns of `G` contain the subspace `W` in their span.
Notice `r = 0` is allowed (`ω '' Set.Iio 0 = ∅`), so trivial subspaces `W = ⊥` have stopping
time `0`. -/
noncomputable def recoveryTimeSubspace {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F)
    (W : Submodule F (κ → F)) (ω : ℕ → ι) : ℕ∞ :=
  sInf ((↑) '' {r : ℕ | W ≤ spanCols G (ω '' Set.Iio r)})

theorem recoveryTimeSubspace_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F)
    (W : Submodule F (κ → F)) (ω : ℕ → ι) :
    recoveryTimeSubspace G W ω = sInf ((↑) '' {r : ℕ | W ≤ spanCols G (ω '' Set.Iio r)}) := by
  rw [recoveryTimeSubspace]

theorem recoveryTimeSubspace_le_coe_iff {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F)
    (W : Submodule F (κ → F)) (ω : ℕ → ι) (r : ℕ) :
    recoveryTimeSubspace G W ω ≤ (r : ℕ∞) ↔ W ≤ spanCols G (ω '' Set.Iio r) := by
  rw [recoveryTimeSubspace_def]
  constructor
  · intro h
    by_cases hemp : {k : ℕ | W ≤ spanCols G (ω '' Set.Iio k)}.Nonempty
    · have hmem : sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | W ≤ spanCols G (ω '' Set.Iio k)}) ∈
          (Nat.cast : ℕ → ℕ∞) '' {k : ℕ | W ≤ spanCols G (ω '' Set.Iio k)} :=
        csInf_mem (hemp.image _)
      obtain ⟨k, hk, hkeq⟩ := hmem
      have hkr : k ≤ r := by
        rw [← hkeq] at h
        exact Nat.cast_le.mp h
      exact le_trans hk (spanCols_mono G (Set.image_mono (Set.Iio_subset_Iio hkr)))
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at h
  · intro hr
    exact sInf_le ⟨r, hr, rfl⟩

theorem succ_le_recoveryTimeSubspace_iff {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F)
    (W : Submodule F (κ → F)) (ω : ℕ → ι) (r : ℕ) :
    ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G W ω ↔ ¬ W ≤ spanCols G (ω '' Set.Iio r) := by
  rw [← recoveryTimeSubspace_le_coe_iff G W ω r, not_le]
  cases h : recoveryTimeSubspace G W ω with
  | top => simp
  | coe m =>
    rw [Nat.cast_le, Nat.cast_lt]
    omega

theorem succ_le_recoveryTimeSubspace_eq_prefix_event {F κ ι : Type*} [Semiring F]
    (G : Matrix κ ι F) (W : Submodule F (κ → F)) (r : ℕ) :
    {ω : ℕ → ι | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G W ω} =
      {ω : ℕ → ι | ¬ W ≤ spanCols G (Set.range fun m : Fin r ↦ ω m.1)} := by
  ext ω
  rw [Set.mem_ofPred_eq, succ_le_recoveryTimeSubspace_iff, Set.mem_ofPred_eq]
  have himg : ω '' Set.Iio r = Set.range fun m : Fin r ↦ ω m.1 := by
    ext j
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
    exact ⟨fun ⟨m, hm, hmj⟩ ↦ ⟨⟨m, hm⟩, hmj⟩, fun ⟨m, hmj⟩ ↦ ⟨m.1, m.2, hmj⟩⟩
  rw [himg]

/-- Stopping time until `v` is in the span of drawn columns of `G`. -/
noncomputable def recoveryTime {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (v : κ → F)
    (ω : ℕ → ι) : ℕ∞ :=
  recoveryTimeSubspace G (F ∙ v) ω

theorem recoveryTime_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (v : κ → F)
    (ω : ℕ → ι) :
    recoveryTime G v ω = recoveryTimeSubspace G (F ∙ v) ω := by
  rw [recoveryTime]

theorem succ_le_recoveryTime_iff {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (v : κ → F)
    (ω : ℕ → ι) (r : ℕ) :
    ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTime G v ω ↔ ¬ IsRecoverySet G v (ω '' Set.Iio r) := by
  rw [recoveryTime_def, succ_le_recoveryTimeSubspace_iff, Submodule.span_singleton_le_iff_mem,
    isRecoverySet_iff]

/-- Random variable `τ_i(G)`: minimum number of draws until `e_i` is in the column span. -/
noncomputable def tau {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (i : κ)
    (ω : ℕ → ι) : ℕ∞ :=
  recoveryTime G (stdBasisVec κ F i) ω

theorem tau_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (i : κ) (ω : ℕ → ι) :
    tau G i ω = recoveryTime G (stdBasisVec κ F i) ω := by
  rw [tau]

/-- Random variable `τ̃_j(G)`: minimum number of draws until column `g_j` is in the column
span. -/
noncomputable def tauTilde {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (j : ι)
    (ω : ℕ → ι) : ℕ∞ :=
  recoveryTime G (G.col j) ω

theorem tauTilde_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (j : ι) (ω : ℕ → ι) :
    tauTilde G j ω = recoveryTime G (G.col j) ω := by
  rw [tauTilde]

/-- Random variable `τ_I(G)`: minimum number of draws until `{e_i | i ∈ I}` is in the column
span. -/
noncomputable def tauSubset {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (I : Set κ)
    (ω : ℕ → ι) : ℕ∞ :=
  recoveryTimeSubspace G (Submodule.span F (stdBasisVec κ F '' I)) ω

theorem tauSubset_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (I : Set κ)
    (ω : ℕ → ι) :
    tauSubset G I ω = recoveryTimeSubspace G (Submodule.span F (stdBasisVec κ F '' I)) ω := by
  rw [tauSubset]

private lemma lintegral_enat_eq_tsum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℕ∞) (hT : ∀ r : ℕ, MeasurableSet {ω : Ω | ((r + 1 : ℕ) : ℕ∞) ≤ T ω}) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ = ∑' r : ℕ, μ {ω : Ω | ((r + 1 : ℕ) : ℕ∞) ≤ T ω} := by
  have hpoint : ∀ ω : Ω, (T ω : ℝ≥0∞) =
      ∑' r : ℕ, ({ω' : Ω | ((r + 1 : ℕ) : ℕ∞) ≤ T ω'}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    intro ω
    cases h : T ω with
    | top =>
      have htop : ∀ r : ℕ, ((r + 1 : ℕ) : ℕ∞) ≤ (⊤ : ℕ∞) := fun _ ↦ le_top
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, htop, ↓reduceIte, ENat.toENNReal_top]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero |>.symm
    | coe k =>
      have hk : ∀ r : ℕ, ((r + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) ↔ r ∈ Finset.range k := by
        intro r
        rw [Nat.cast_le, Finset.mem_range]
        omega
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, hk]
      rw [tsum_eq_sum (s := Finset.range k)]
      · simp [Finset.filter_true_of_mem fun x hx ↦ Finset.mem_range.mp hx]
      · intro r hr
        exact ite_eq_right hr
  calc
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ
        = ∫⁻ ω, ∑' r : ℕ,
            ({ω' : Ω | ((r + 1 : ℕ) : ℕ∞) ≤ T ω'}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := by
          refine lintegral_congr fun ω ↦ hpoint ω
    _ = ∑' r : ℕ, ∫⁻ ω,
            ({ω' : Ω | ((r + 1 : ℕ) : ℕ∞) ≤ T ω'}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := by
          refine lintegral_tsum fun r ↦ ?_
          exact (measurable_const.indicator (hT r)).aemeasurable
    _ = ∑' r : ℕ, μ {ω : Ω | ((r + 1 : ℕ) : ℕ∞) ≤ T ω} := by
          refine tsum_congr fun r ↦ ?_
          exact lintegral_indicator_one (hT r)

/-- Expected number of draws `E[τ_W(G)]` needed to span `W` (in `ℝ`). -/
noncomputable def expRecoveryTimeSubspace {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (W : Submodule F (κ → F)) : ℝ :=
  ENNReal.toReal (@lintegral (ℕ → ι) (sampleMeasSpace ι) (iidUniformMeasure ι)
    fun ω ↦ (recoveryTimeSubspace G W ω : ℝ≥0∞))

theorem expRecoveryTimeSubspace_def {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (W : Submodule F (κ → F)) :
    expRecoveryTimeSubspace G W =
      ENNReal.toReal (@lintegral (ℕ → ι) (sampleMeasSpace ι) (iidUniformMeasure ι)
        fun ω ↦ (recoveryTimeSubspace G W ω : ℝ≥0∞)) := by
  rw [expRecoveryTimeSubspace]

theorem probEvent_succ_le_recoveryTimeSubspace_le {F κ ι : Type*} [Semiring F] [Finite ι]
    [Nonempty ι] {G : Matrix κ ι F} {W : Submodule F (κ → F)}
    (hW : W ≤ spanCols G Set.univ) (r : ℕ) :
    probEvent ι {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G W ω} ≤
      (Nat.card ι : ℝ) * (((Nat.card ι : ℝ) - 1) / (Nat.card ι : ℝ)) ^ r := by
  classical
  cases nonempty_fintype ι
  have hsub : {ω : ℕ → ι | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G W ω} ⊆
      ⋃ j : ι, {ω : ℕ → ι | ∀ m < r, ω m ≠ j} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, succ_le_recoveryTimeSubspace_iff] at hω
    by_contra hmem
    rw [Set.mem_iUnion, not_exists] at hmem
    simp only [Set.mem_ofPred_eq] at hmem
    push Not at hmem
    have huniv : ω '' Set.Iio r = Set.univ := by
      ext j
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_univ, iff_true]
      exact hmem j
    apply hω
    rwa [huniv]
  calc
    probEvent ι {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G W ω}
        ≤ probEvent ι (⋃ j : ι, {ω : ℕ → ι | ∀ m < r, ω m ≠ j}) := probEvent_mono hsub
    _ ≤ ∑ j : ι, probEvent ι {ω : ℕ → ι | ∀ m < r, ω m ≠ j} := probEvent_iUnion_fintype_le _
    _ = (Nat.card ι : ℝ) * (((Nat.card ι : ℝ) - 1) / (Nat.card ι : ℝ)) ^ r := by
          simp only [probEvent_prefix_complement_le, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, Nat.card_eq_fintype_card]

theorem summable_probEvent_succ_le_recoveryTimeSubspace {F κ ι : Type*} [Semiring F] [Finite ι]
    [Nonempty ι] {G : Matrix κ ι F} {W : Submodule F (κ → F)}
    (hW : W ≤ spanCols G Set.univ) :
    Summable fun r : ℕ ↦ probEvent ι {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G W ω} := by
  have hn : (1 : ℝ) ≤ Nat.card ι := by exact_mod_cast Nat.card_pos (α := ι)
  have hq_nonneg : 0 ≤ ((Nat.card ι : ℝ) - 1) / (Nat.card ι : ℝ) := by
    apply div_nonneg <;> linarith
  have hq_lt_one : ((Nat.card ι : ℝ) - 1) / (Nat.card ι : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hgeom : Summable fun r : ℕ ↦
      (Nat.card ι : ℝ) * (((Nat.card ι : ℝ) - 1) / (Nat.card ι : ℝ)) ^ r :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left _
  exact Summable.of_nonneg_of_le (fun _ ↦ probEvent_nonneg _)
    (fun r ↦ probEvent_succ_le_recoveryTimeSubspace_le hW r) hgeom

theorem expRecoveryTimeSubspace_eq_tsum {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    {G : Matrix κ ι F} {W : Submodule F (κ → F)} (hW : W ≤ spanCols G Set.univ) :
    expRecoveryTimeSubspace G W =
      ∑' r : ℕ, probEvent ι {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G W ω} := by
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  have _ : IsProbabilityMeasure (iidUniformMeasure ι) := isProbabilityMeasure_iidUniformMeasure ι
  have hmeas : ∀ r : ℕ,
      MeasurableSet {ω : ℕ → ι | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G W ω} := by
    intro r
    rw [succ_le_recoveryTimeSubspace_eq_prefix_event]
    exact measurableSet_prefix_event r (fun f ↦ ¬ W ≤ spanCols G (Set.range f))
  rw [expRecoveryTimeSubspace_def]
  rw [lintegral_enat_eq_tsum (iidUniformMeasure ι) (recoveryTimeSubspace G W) hmeas]
  have hfin : ∀ r : ℕ,
      iidUniformMeasure ι {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G W ω} ≠ ⊤ :=
    fun _ ↦ measure_ne_top _ _
  have hsum := summable_probEvent_succ_le_recoveryTimeSubspace hW
  have hcast : ∀ r : ℕ,
      iidUniformMeasure ι {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G W ω} =
        ENNReal.ofReal (probEvent ι {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G W ω}) := by
    intro r
    rw [probEvent_def, Measure.real, ENNReal.ofReal_toReal (hfin r)]
  simp_rw [hcast]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ probEvent_nonneg _) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ probEvent_nonneg _)]

theorem expRecoveryTimeSubspace_nonneg {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (W : Submodule F (κ → F)) :
    0 ≤ expRecoveryTimeSubspace G W := by
  rw [expRecoveryTimeSubspace_def]
  exact ENNReal.toReal_nonneg

/-- Expected stopping time `E[τ_v(G)]`. -/
noncomputable def expRecoveryTime {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (v : κ → F) : ℝ :=
  expRecoveryTimeSubspace G (F ∙ v)

theorem expRecoveryTime_def {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (v : κ → F) :
    expRecoveryTime G v = expRecoveryTimeSubspace G (F ∙ v) := by
  rw [expRecoveryTime]

/-- Expected random access coverage depth `E[τ_i(G)]` for the `i`-th information strand. -/
noncomputable def expTau {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (i : κ) : ℝ :=
  expRecoveryTime G (stdBasisVec κ F i)

theorem expTau_def {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (i : κ) :
    expTau G i = expRecoveryTime G (stdBasisVec κ F i) := by
  rw [expTau]

/-- Expected recovery depth `E[τ̃_j(G)]` for the `j`-th encoded strand. -/
noncomputable def expTauTilde {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (j : ι) : ℝ :=
  expRecoveryTime G (G.col j)

theorem expTauTilde_def {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (j : ι) :
    expTauTilde G j = expRecoveryTime G (G.col j) := by
  rw [expTauTilde]

/-- Expected recovery depth `E[τ_I(G)]` for a subset `I` of information strands. -/
noncomputable def expTauSubset {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (I : Set κ) : ℝ :=
  expRecoveryTimeSubspace G (Submodule.span F (stdBasisVec κ F '' I))

theorem expTauSubset_def {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (I : Set κ) :
    expTauSubset G I = expRecoveryTimeSubspace G (Submodule.span F (stdBasisVec κ F '' I)) := by
  rw [expTauSubset]

theorem expTauSubset_singleton {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (i : κ) :
    expTauSubset G {i} = expTau G i := by
  rw [expTauSubset_def, expTau_def, expRecoveryTime_def, Set.image_singleton]

theorem expRecoveryTimeSubspace_eq_tsum_of_submatrix_equiv {F κ ι ι' : Type*} [Semiring F]
    [Finite ι] [Nonempty ι] [Finite ι'] [Nonempty ι']
    (G : Matrix κ ι F) (e : ι' ≃ ι) {W : Submodule F (κ → F)} (hW : W ≤ spanCols G Set.univ) :
    expRecoveryTimeSubspace (G.submatrix id e) W = expRecoveryTimeSubspace G W := by
  have huniv : e '' Set.univ = Set.univ := Set.image_univ.trans e.surjective.range_eq
  have hW' : W ≤ spanCols (G.submatrix id e) Set.univ := by
    rwa [spanCols_submatrix_equiv, huniv]
  rw [expRecoveryTimeSubspace_eq_tsum hW', expRecoveryTimeSubspace_eq_tsum hW]
  refine tsum_congr fun r ↦ ?_
  rw [succ_le_recoveryTimeSubspace_eq_prefix_event, succ_le_recoveryTimeSubspace_eq_prefix_event]
  rw [probEvent_eq_card_div_pow r
      (fun f : Fin r → ι' ↦ ¬ W ≤ spanCols (G.submatrix id e) (Set.range f)),
    probEvent_eq_card_div_pow r (fun g : Fin r → ι ↦ ¬ W ≤ spanCols G (Set.range g)),
    Nat.card_congr e]
  congr 1
  let φ : {f : Fin r → ι' // ¬ W ≤ spanCols (G.submatrix id e) (Set.range f)} ≃
      {g : Fin r → ι // ¬ W ≤ spanCols G (Set.range g)} :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨fun m ↦ e (f m), by
        intro hle
        apply hf
        rw [spanCols_submatrix_equiv, ← Set.range_comp]
        exact hle⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨fun m ↦ e.symm (g m), by
        intro hle
        apply hg
        rw [spanCols_submatrix_equiv, ← Set.range_comp] at hle
        simpa [Function.comp_def] using hle⟩
      left_inv := fun ⟨f, _⟩ ↦ by ext m; simp
      right_inv := fun ⟨g, _⟩ ↦ by ext m; simp }
  rw [Nat.card_congr φ]

theorem expTau_submatrix_equiv {F κ ι ι' : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    [Finite ι'] [Nonempty ι'] (G : Matrix κ ι F) (e : ι' ≃ ι) {i : κ}
    (hi : stdBasisVec κ F i ∈ spanCols G Set.univ) :
    expTau (G.submatrix id e) i = expTau G i := by
  rw [expTau_def, expTau_def, expRecoveryTime_def, expRecoveryTime_def]
  exact expRecoveryTimeSubspace_eq_tsum_of_submatrix_equiv G e
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hi)

theorem expTauTilde_submatrix_equiv {F κ ι ι' : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    [Finite ι'] [Nonempty ι'] (G : Matrix κ ι F) (e : ι' ≃ ι) (j : ι') :
    expTauTilde (G.submatrix id e) j = expTauTilde G (e j) := by
  rw [expTauTilde_def, expTauTilde_def, expRecoveryTime_def, expRecoveryTime_def]
  exact expRecoveryTimeSubspace_eq_tsum_of_submatrix_equiv G e
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (col_mem_spanCols G (Set.mem_univ (e j))))

end ProbabilitySpaceAndExpectation

section CodeLevelInvariants

/-- Canonical full-row-rank generator matrix for a finite-length linear code `C`. -/
noncomputable def canonicalGeneratorMatrix {F ι : Type*} [Field F] [Finite ι]
    (C : TauCeti.LinearCode F ι) : Matrix (Fin (Module.finrank F C)) ι F :=
  (TauCeti.LinearCode.exists_isGeneratorMatrix C).choose

theorem canonicalGeneratorMatrix_isGeneratorMatrix {F ι : Type*} [Field F] [Finite ι]
    (C : TauCeti.LinearCode F ι) :
    C.IsGeneratorMatrix (canonicalGeneratorMatrix C) :=
  (TauCeti.LinearCode.exists_isGeneratorMatrix C).choose_spec.1

theorem canonicalGeneratorMatrix_linearIndependent {F ι : Type*} [Field F] [Finite ι]
    (C : TauCeti.LinearCode F ι) :
    LinearIndependent F (canonicalGeneratorMatrix C).row :=
  (TauCeti.LinearCode.exists_isGeneratorMatrix C).choose_spec.2

/-- A linear code `C` is recovery balanced if all coordinates have the same expected
encoded-strand recovery time `E[τ̃_j(G)]`. -/
def IsRecoveryBalanced {F ι : Type*} [Field F] [Finite ι] [Nonempty ι]
    (C : TauCeti.LinearCode F ι) : Prop :=
  ∀ i j : ι, expTauTilde (canonicalGeneratorMatrix C) i =
    expTauTilde (canonicalGeneratorMatrix C) j

theorem isRecoveryBalanced_def {F ι : Type*} [Field F] [Finite ι] [Nonempty ι]
    (C : TauCeti.LinearCode F ι) :
    IsRecoveryBalanced C ↔
      ∀ i j : ι, expTauTilde (canonicalGeneratorMatrix C) i =
        expTauTilde (canonicalGeneratorMatrix C) j := by
  rw [IsRecoveryBalanced]

/-- Maximum expected random access coverage depth `T_max(G) = max_i E[τ_i(G)]`. -/
noncomputable def TMax {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) : ℝ :=
  sSup (Set.range (expTau G))

theorem TMax_def {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) :
    TMax G = sSup (Set.range (expTau G)) := by
  rw [TMax]

theorem expTau_le_TMax {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι] [Finite κ]
    (G : Matrix κ ι F) (i : κ) :
    expTau G i ≤ TMax G := by
  rw [TMax_def]
  exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) (Set.mem_range_self i)

theorem TMax_le_iff {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι] [Finite κ]
    [Nonempty κ] {G : Matrix κ ι F} {c : ℝ} :
    TMax G ≤ c ↔ ∀ i : κ, expTau G i ≤ c := by
  rw [TMax_def]
  constructor
  · intro h i
    exact (le_csSup (Set.Finite.bddAbove (Set.finite_range _)) (Set.mem_range_self i)).trans h
  · intro h
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact h i

theorem exists_expTau_eq_TMax {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι] [Finite κ]
    [Nonempty κ] (G : Matrix κ ι F) :
    ∃ i : κ, expTau G i = TMax G := by
  classical
  cases nonempty_fintype κ
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (expTau G) Finset.univ_nonempty
  refine ⟨i, le_antisymm (expTau_le_TMax G i) ?_⟩
  rw [TMax_le_iff]
  intro j
  exact hi j (Finset.mem_univ j)

theorem TMax_eq_of_const {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι] [Finite κ]
    [Nonempty κ] {G : Matrix κ ι F} {c : ℝ} (h : ∀ i : κ, expTau G i = c) :
    TMax G = c := by
  obtain ⟨i, hi⟩ := exists_expTau_eq_TMax G
  rw [← hi, h i]

theorem TMax_submatrix_equiv {F κ ι ι' : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    [Finite ι'] [Nonempty ι'] (G : Matrix κ ι F) (e : ι' ≃ ι)
    (hspan : ∀ i : κ, stdBasisVec κ F i ∈ spanCols G Set.univ) :
    TMax (G.submatrix id e) = TMax G := by
  rw [TMax_def, TMax_def]
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor <;> rintro ⟨i, rfl⟩
  · exact ⟨i, (expTau_submatrix_equiv G e (hspan i)).symm⟩
  · exact ⟨i, expTau_submatrix_equiv G e (hspan i)⟩

/-- Minimum `T_max(G)` over all rank-`k` matrices `G ∈ F^{k × n}`, returning `0` if `n = 0` or
`k = 0` or `n < k`. -/
noncomputable def minTMax (F : Type*) [Field F] (n k : ℕ) : ℝ :=
  if hn : 0 < n then
    if _ : 0 < k then
      have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      sInf ((fun G : {G : Matrix (Fin k) (Fin n) F // G.rank = k} ↦ TMax G.1) '' Set.univ)
    else 0
  else 0

theorem minTMax_def (F : Type*) [Field F] (n k : ℕ) :
    minTMax F n k =
      if hn : 0 < n then
        if _ : 0 < k then
          have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          sInf ((fun G : {G : Matrix (Fin k) (Fin n) F // G.rank = k} ↦ TMax G.1) '' Set.univ)
        else 0
      else 0 := by
  rw [minTMax]

theorem minTMax_le_of_rank_eq {F : Type*} [Field F] {n k : ℕ} [NeZero n] [NeZero k]
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) :
    minTMax F n k ≤ TMax G := by
  have hn : 0 < n := NeZero.pos n
  have hk : 0 < k := NeZero.pos k
  rw [minTMax_def, dite_eq_left hn, dite_eq_left hk]
  refine csInf_le ?_ ⟨⟨G, hG⟩, Set.mem_univ _, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨M, -, rfl⟩
  exact (expRecoveryTimeSubspace_nonneg _ _).trans (expTau_le_TMax M.1 ⟨0, hk⟩)

/-- Asymptotic random access coverage depth `T_q(k) = liminf_{n → ∞} T_q(n, k)`. -/
noncomputable def asympTMax (F : Type*) [Field F] (k : ℕ) : ℝ :=
  Filter.liminf (fun n ↦ minTMax F n k) Filter.atTop

theorem asympTMax_def (F : Type*) [Field F] (k : ℕ) :
    asympTMax F k = Filter.liminf (fun n ↦ minTMax F n k) Filter.atTop := by
  rw [asympTMax]

/-- `G` is systematic on the columns indexed by `e : κ ↪ ι` if `G.submatrix id e = 1`. -/
def IsSystematicOn {F κ ι : Type*} [Zero F] [One F] (G : Matrix κ ι F) (e : κ ↪ ι) : Prop :=
  ∀ i j : κ, G i (e j) = @ite F (i = j) (Classical.propDecidable _) 1 0

theorem isSystematicOn_def {F κ ι : Type*} [Zero F] [One F] (G : Matrix κ ι F) (e : κ ↪ ι) :
    IsSystematicOn G e ↔
      ∀ i j : κ, G i (e j) = @ite F (i = j) (Classical.propDecidable _) 1 0 := by
  rw [IsSystematicOn]

theorem isSystematicOn_iff_submatrix_eq_one {F κ ι : Type*} [Zero F] [One F] [DecidableEq κ]
    (G : Matrix κ ι F) (e : κ ↪ ι) :
    IsSystematicOn G e ↔ G.submatrix id e = 1 := by
  rw [isSystematicOn_def]
  constructor
  · intro h
    ext i j
    rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply, h i j]
    split_ifs <;> rfl
  · intro h i j
    have hij := congrFun (congrFun h i) j
    rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hij
    rw [hij]
    split_ifs <;> rfl

theorem col_eq_stdBasisVec_of_isSystematicOn {F κ ι : Type*} [Zero F] [One F]
    {G : Matrix κ ι F} {e : κ ↪ ι} (hG : IsSystematicOn G e) (j : κ) :
    G.col (e j) = stdBasisVec κ F j := by
  ext i
  rw [Matrix.col_apply, (isSystematicOn_def G e).mp hG i j, stdBasisVec_def]

theorem tau_eq_tauTilde_of_isSystematicOn {F κ ι : Type*} [Semiring F]
    {G : Matrix κ ι F} {e : κ ↪ ι} (hG : IsSystematicOn G e) (j : κ) :
    tau G j = tauTilde G (e j) := by
  ext ω
  rw [tau_def, tauTilde_def, col_eq_stdBasisVec_of_isSystematicOn hG j]

theorem expTau_eq_expTauTilde_of_isSystematicOn {F κ ι : Type*} [Semiring F] [Finite ι]
    [Nonempty ι] {G : Matrix κ ι F} {e : κ ↪ ι} (hG : IsSystematicOn G e) (j : κ) :
    expTau G j = expTauTilde G (e j) := by
  rw [expTau_def, expTauTilde_def, col_eq_stdBasisVec_of_isSystematicOn hG j]

/-- Standard systematic generator matrix `(I_k | R)` on `Fin k` and `Fin n` (`k ≤ n`). -/
def IsSystematic {F : Type*} [Zero F] [One F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) : Prop :=
  ∃ hkn : k ≤ n, IsSystematicOn G ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩

theorem isSystematic_def {F : Type*} [Zero F] [One F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) :
    IsSystematic G ↔
      ∃ hkn : k ≤ n, IsSystematicOn G ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩ := by
  rw [IsSystematic]

theorem IsSystematic.le {F : Type*} [Zero F] [One F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G) : k ≤ n :=
  ((isSystematic_def G).mp hG).choose

theorem IsSystematic.isSystematicOn {F : Type*} [Zero F] [One F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G) :
    IsSystematicOn G ⟨Fin.castLE hG.le, Fin.castLE_injective hG.le⟩ :=
  ((isSystematic_def G).mp hG).choose_spec

theorem expTau_eq_expTauTilde_of_isSystematic {F : Type*} [Semiring F] {k n : ℕ} [NeZero n]
    {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G) (j : Fin k) :
    expTau G j = expTauTilde G ⟨j.val, lt_of_lt_of_le j.isLt hG.le⟩ :=
  expTau_eq_expTauTilde_of_isSystematicOn hG.isSystematicOn j

/-- Appending `x - 1` extra copies of the `κ × κ` identity matrix to a block matrix `G = (I | R)`
over `κ ⊕ τ`, yielding `x` identity blocks and one redundancy block `R`. -/
noncomputable def extendIdentity {F κ τ : Type*} [Zero F] [One F] (G : Matrix κ (κ ⊕ τ) F)
    (x : ℕ) : Matrix κ ((Fin x × κ) ⊕ τ) F :=
  fun r c ↦ Sum.elim (fun p : Fin x × κ ↦ stdBasisVec κ F p.2 r) (fun t ↦ G r (.inr t)) c

theorem extendIdentity_def {F κ τ : Type*} [Zero F] [One F] (G : Matrix κ (κ ⊕ τ) F) (x : ℕ) :
    extendIdentity G x = fun r c ↦
      Sum.elim (fun p : Fin x × κ ↦ stdBasisVec κ F p.2 r) (fun t ↦ G r (.inr t)) c := by
  ext r c
  rw [extendIdentity]

@[simp]
theorem extendIdentity_col_inl {F κ τ : Type*} [Zero F] [One F] (G : Matrix κ (κ ⊕ τ) F)
    (x : ℕ) (a : Fin x) (j : κ) :
    (extendIdentity G x).col (.inl (a, j)) = stdBasisVec κ F j := by
  ext r
  rw [Matrix.col_apply, extendIdentity_def]
  simp

@[simp]
theorem extendIdentity_col_inr {F κ τ : Type*} [Zero F] [One F] (G : Matrix κ (κ ⊕ τ) F)
    (x : ℕ) (t : τ) :
    (extendIdentity G x).col (.inr t) = G.col (.inr t) := by
  ext r
  rw [Matrix.col_apply, extendIdentity_def]
  rfl

end CodeLevelInvariants

end Papers.arxiv_2401_15722
