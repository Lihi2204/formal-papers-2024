module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "A Lie group corresponding
   to the free Lie algebra and its universality", arXiv:2411.11184,
   https://arxiv.org/abs/2411.11184. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.WordSeries.Calculus
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import TauCeti.LinearAlgebra.FreeAlgebra
public import TauCeti.RingTheory.WordSeries.Basic
public import TauCeti.RingTheory.WordSeries.Filtration

/-!
# Free Associative Algebras and Formal Associative Series

This module formalizes the foundational objects of §1.1 of Yury A. Neretin, *A Lie group
corresponding to the free Lie algebra and its universality* (`arXiv:2411.11184`): the free
associative algebra $\mathrm{Afr}_n$, its $\mathbb{Z}_+$-grading and augmentation ideal
${}^+\mathrm{Afr}_n$, and its formal series completion $\overline{\mathrm{Afr}}_n$ equipped with
the Fréchet/Polish topology of coefficientwise convergence.

## Main declarations

- `Papers.arxiv_2411_11184.Word`, `Papers.arxiv_2411_11184.wordLength`,
  `Papers.arxiv_2411_11184.wordReverse`, `Papers.arxiv_2411_11184.finiteWordsOfLength`:
  words on `Fin n`, word length, reversal, and finite length shells.
- `Papers.arxiv_2411_11184.Afr`, `Papers.arxiv_2411_11184.omegaAfr`,
  `Papers.arxiv_2411_11184.monomialAfr`, `Papers.arxiv_2411_11184.AfrHomog`,
  `Papers.arxiv_2411_11184.isInternal_AfrHomog`, `Papers.arxiv_2411_11184.AfrPos`:
  the real free associative algebra $\mathrm{Afr}_n$, its internal $\mathbb{Z}_+$-grading,
  and its augmentation ideal ${}^+\mathrm{Afr}_n$.
- `Papers.arxiv_2411_11184.AfrComplete`, `Papers.arxiv_2411_11184.coeff`,
  `Papers.arxiv_2411_11184.ofCoeff`, `Papers.arxiv_2411_11184.homeomorphPi`,
  `Papers.arxiv_2411_11184.seminormWord`, `Papers.arxiv_2411_11184.withSeminorms_seminormWord`,
  `Papers.arxiv_2411_11184.afrToComplete`, `Papers.arxiv_2411_11184.homogPart`,
  `Papers.arxiv_2411_11184.hasSum_homogPart`, `Papers.arxiv_2411_11184.AfrCompletePos`:
  the formal series algebra $\overline{\mathrm{Afr}}_n$, its word-coefficient Fréchet/Polish
  topology, homogeneous projections, and augmentation ideal ${}^+\overline{\mathrm{Afr}}_n$.

## Source correspondence

- §1.1 (Free associative algebras, `arXiv:2411.11184`, `main.tex:341-403`): `Word`, `wordLength`,
  `Afr`, `AfrHomog`, `isInternal_AfrHomog`, `AfrPos`, `AfrComplete`, `withSeminorms_seminormWord`,
  `afrToComplete`, `homogPart`, `hasSum_homogPart`, `AfrCompletePos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2411_11184

/-! ### Words on $n$ letters -/

/-- Words in $\{0, \dots, n - 1\}$, representing words in $\omega_1, \dots, \omega_n$. -/
abbrev Word (n : ℕ) : Type := FreeMonoid (Fin n)

@[instance_reducible]
private def decidableEqWord (n : ℕ) : DecidableEq (Word n) :=
  fun α β ↦ decidable_of_iff (α.toList = β.toList) FreeMonoid.ext_iff.symm

attribute [local instance] decidableEqWord

/-- Length $|\alpha|$ of a word $\alpha \in \mathcal{A}$. -/
def wordLength {n : ℕ} (α : Word n) : ℕ := α.toList.length

theorem wordLength_def {n : ℕ} (α : Word n) : wordLength α = α.toList.length := by rfl

@[simp]
theorem wordLength_one (n : ℕ) : wordLength (1 : Word n) = 0 := by rfl

@[simp]
theorem wordLength_of {n : ℕ} (j : Fin n) : wordLength (FreeMonoid.of j) = 1 := by rfl

@[simp]
theorem wordLength_mul {n : ℕ} (α β : Word n) :
    wordLength (α * β) = wordLength α + wordLength β := by
  simp [wordLength, FreeMonoid.toList_mul]

@[simp]
theorem wordLength_eq_zero {n : ℕ} {α : Word n} : wordLength α = 0 ↔ α = 1 :=
  ⟨fun h ↦ FreeMonoid.ext (List.length_eq_zero_iff.mp h), fun h ↦ by simp [h]⟩

/-- Reversal of a word $\alpha_1 \dots \alpha_k \mapsto \alpha_k \dots \alpha_1$. -/
def wordReverse {n : ℕ} (α : Word n) : Word n := FreeMonoid.ofList α.toList.reverse

@[simp]
theorem toList_wordReverse {n : ℕ} (α : Word n) :
    (wordReverse α).toList = α.toList.reverse :=
  FreeMonoid.toList_ofList _

@[simp]
theorem wordReverse_one (n : ℕ) : wordReverse (1 : Word n) = 1 := by rfl

@[simp]
theorem wordReverse_of {n : ℕ} (j : Fin n) :
    wordReverse (FreeMonoid.of j) = FreeMonoid.of j := by rfl

@[simp]
theorem wordReverse_mul {n : ℕ} (α β : Word n) :
    wordReverse (α * β) = wordReverse β * wordReverse α := by
  apply FreeMonoid.ext
  simp [wordReverse, FreeMonoid.toList_mul]

@[simp]
theorem wordReverse_wordReverse {n : ℕ} (α : Word n) :
    wordReverse (wordReverse α) = α := by
  apply FreeMonoid.ext
  simp [wordReverse]

@[simp]
theorem wordLength_wordReverse {n : ℕ} (α : Word n) :
    wordLength (wordReverse α) = wordLength α := by
  simp [wordLength]

/-- The finite set of all words of exact length $j$ in $n$ letters. -/
def finiteWordsOfLength (n j : ℕ) : Finset (Word n) :=
  TauCeti.WordSeries.wordsOfLength j

@[simp]
theorem mem_finiteWordsOfLength {n j : ℕ} {α : Word n} :
    α ∈ finiteWordsOfLength n j ↔ wordLength α = j :=
  TauCeti.WordSeries.mem_wordsOfLength

/-! ### The free associative algebra $\mathrm{Afr}_n$ and its grading -/

/-- The real free associative algebra $\mathrm{Afr}_n$ on $n$ generators. -/
abbrev Afr (n : ℕ) : Type := FreeAlgebra ℝ (Fin n)

/-- The $j$-th canonical generator $\omega_j \in \mathrm{Afr}_n$. -/
def omegaAfr (n : ℕ) (j : Fin n) : Afr n := FreeAlgebra.ι ℝ j

/-- The word monomial $\omega^\alpha \in \mathrm{Afr}_n$ associated to $\alpha \in \mathcal{A}$. -/
def monomialAfr {n : ℕ} (α : Word n) : Afr n :=
  FreeAlgebra.basisFreeMonoid ℝ (Fin n) α

theorem monomialAfr_def {n : ℕ} (α : Word n) :
    monomialAfr α = FreeAlgebra.basisFreeMonoid ℝ (Fin n) α := by rfl

theorem omegaAfr_def (n : ℕ) (j : Fin n) :
    omegaAfr n j = FreeAlgebra.ι ℝ j := by rfl

@[simp]
theorem monomialAfr_one (n : ℕ) : monomialAfr (1 : Word n) = 1 := by
  simp [monomialAfr]

@[simp]
theorem monomialAfr_of {n : ℕ} (j : Fin n) :
    monomialAfr (FreeMonoid.of j) = omegaAfr n j := by
  simp [monomialAfr, omegaAfr]

@[simp]
theorem monomialAfr_mul {n : ℕ} (α β : Word n) :
    monomialAfr (α * β) = monomialAfr α * monomialAfr β := by
  simp [monomialAfr, FreeMonoid.toList_mul]

/-- The $j$-th homogeneous subspace $\mathrm{Afr}_n^{[j]}$ spanned by monomials of length $j$. -/
def AfrHomog (n j : ℕ) : Submodule ℝ (Afr n) :=
  Submodule.span ℝ (monomialAfr '' {α : Word n | wordLength α = j})

theorem monomialAfr_mem_AfrHomog {n : ℕ} (α : Word n) :
    monomialAfr α ∈ AfrHomog n (wordLength α) :=
  Submodule.subset_span ⟨α, rfl, rfl⟩

@[simp]
theorem omegaAfr_mem_AfrHomog_one (n : ℕ) (j : Fin n) :
    omegaAfr n j ∈ AfrHomog n 1 := by
  simpa using monomialAfr_mem_AfrHomog (FreeMonoid.of j)

instance instGradedOneAfrHomog (n : ℕ) : SetLike.GradedOne (AfrHomog n) where
  one_mem := by
    simpa only [monomialAfr_one, wordLength_one] using monomialAfr_mem_AfrHomog (1 : Word n)

instance instGradedMulAfrHomog (n : ℕ) : SetLike.GradedMul (AfrHomog n) where
  mul_mem i j x y hx hy := by
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (AfrHomog n (i + j)) _ _ (LinearMap.mul ℝ (Afr n)) ?_ x y hx hy
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
    have hα' : wordLength α = i := hα
    have hβ' : wordLength β = j := hβ
    simpa only [LinearMap.mul_apply', ← monomialAfr_mul, wordLength_mul, hα', hβ'] using
      monomialAfr_mem_AfrHomog (α * β)

instance instGradedMonoidAfrHomog (n : ℕ) : SetLike.GradedMonoid (AfrHomog n) where

/-- Word-coefficient functional on $\mathrm{Afr}_n$ in the word basis. -/
def coeffAfr {n : ℕ} (α : Word n) : Afr n →ₗ[ℝ] ℝ :=
  (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).coord α

theorem coeffAfr_apply {n : ℕ} (α : Word n) (x : Afr n) :
    coeffAfr α x = (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).repr x α := by rfl

@[simp]
theorem coeffAfr_monomialAfr_self {n : ℕ} (α : Word n) :
    coeffAfr α (monomialAfr α) = 1 := by
  classical
  simpa [coeffAfr, monomialAfr] using
    (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).repr_self_apply α α

theorem coeffAfr_monomialAfr_of_ne {n : ℕ} {α β : Word n} (h : α ≠ β) :
    coeffAfr α (monomialAfr β) = 0 := by
  classical
  simpa [coeffAfr, monomialAfr, Ne.symm h] using
    (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).repr_self_apply β α

theorem coeffAfr_monomialAfr_eq_ite {n : ℕ} [DecidableEq (Word n)] (α β : Word n) :
    coeffAfr α (monomialAfr β) = if α = β then 1 else 0 := by
  split_ifs with h
  · subst h
    exact coeffAfr_monomialAfr_self α
  · exact coeffAfr_monomialAfr_of_ne h

theorem coeffAfr_eq_zero_of_mem_AfrHomog {n j : ℕ} {x : Afr n} (hx : x ∈ AfrHomog n j)
    {α : Word n} (hα : wordLength α ≠ j) : coeffAfr α x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, hβ, rfl⟩ := hy
    exact coeffAfr_monomialAfr_of_ne fun h ↦ hα (h ▸ hβ)
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [hy]

/-- The homogeneous subspaces $\mathrm{Afr}_n^{[j]}$ are linearly independent. -/
theorem iSupIndep_AfrHomog (n : ℕ) : iSupIndep (AfrHomog n) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum j hj
  apply (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).ext_elem
  intro α
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, ← coeffAfr_apply]
  by_cases hα : wordLength α = j
  · have h0 := congrArg (coeffAfr α) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single j] at h0
    · exact h0
    · intro k hk hkj
      exact coeffAfr_eq_zero_of_mem_AfrHomog (hv k hk) (hα ▸ Ne.symm hkj)
    · intro hnot
      exact (hnot hj).elim
  · exact coeffAfr_eq_zero_of_mem_AfrHomog (hv j hj) hα

/-- The homogeneous subspaces $\mathrm{Afr}_n^{[j]}$ span $\mathrm{Afr}_n$. -/
theorem iSup_AfrHomog_eq_top (n : ℕ) : (⨆ j : ℕ, AfrHomog n j) = ⊤ := by
  rw [eq_top_iff, ← (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  exact le_iSup (AfrHomog n) (wordLength α) (monomialAfr_mem_AfrHomog α)

/-- Internal direct-sum decomposition
$\mathrm{Afr}_n = \bigoplus_{j \ge 0} \mathrm{Afr}_n^{[j]}$. -/
theorem isInternal_AfrHomog (n : ℕ) : DirectSum.IsInternal (AfrHomog n) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_AfrHomog n) (iSup_AfrHomog_eq_top n)

/-- Homogeneous projection $x \mapsto x^{[j]}$ on $\mathrm{Afr}_n$. -/
def homogPartAfr (n j : ℕ) : Afr n →ₗ[ℝ] Afr n :=
  { toFun := fun x ↦ ∑ α ∈ finiteWordsOfLength n j, coeffAfr α x • monomialAfr α
    map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x ↦ by simp [mul_smul, Finset.smul_sum] }

theorem coeffAfr_homogPartAfr {n j : ℕ} (α : Word n) (x : Afr n) :
    coeffAfr α (homogPartAfr n j x) = if wordLength α = j then coeffAfr α x else 0 := by
  simp only [homogPartAfr, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    coeffAfr_monomialAfr_eq_ite, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hα
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      exact ite_eq_right (Ne.symm hβα)
    · intro hnot
      exact (hnot (mem_finiteWordsOfLength.mpr hα)).elim
  · refine Finset.sum_eq_zero fun β hβ ↦ ite_eq_right ?_
    rintro rfl
    exact hα (mem_finiteWordsOfLength.mp hβ)

theorem homogPartAfr_mem_AfrHomog (n j : ℕ) (x : Afr n) :
    homogPartAfr n j x ∈ AfrHomog n j := by
  refine Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _ ?_
  rw [← mem_finiteWordsOfLength.mp hα]
  exact monomialAfr_mem_AfrHomog α

theorem mem_AfrHomog_iff_homogPartAfr_eq {n j : ℕ} (x : Afr n) :
    x ∈ AfrHomog n j ↔ homogPartAfr n j x = x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ homogPartAfr_mem_AfrHomog n j x⟩
  apply (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).ext_elem
  intro α
  simp only [← coeffAfr_apply, coeffAfr_homogPartAfr]
  split_ifs with hα
  · rfl
  · exact (coeffAfr_eq_zero_of_mem_AfrHomog hx hα).symm

/-- Constant-term homomorphism $\mathrm{Afr}_n \to \mathbb{R}$ sending $\omega_j \mapsto 0$. -/
def constantTermAfr (n : ℕ) : Afr n →ₐ[ℝ] ℝ :=
  FreeAlgebra.lift ℝ 0

@[simp]
theorem constantTermAfr_omegaAfr (n : ℕ) (j : Fin n) :
    constantTermAfr n (omegaAfr n j) = 0 := by
  simp [constantTermAfr, omegaAfr]

theorem constantTermAfr_monomialAfr {n : ℕ} (α : Word n) :
    constantTermAfr n (monomialAfr α) = coeffAfr 1 (monomialAfr α) := by
  rw [coeffAfr_monomialAfr_eq_ite]
  induction α using FreeMonoid.recOn with
  | ofList l =>
    induction l with
    | nil => simp [FreeMonoid.ofList_nil]
    | cons a l _ =>
      have hne : FreeMonoid.ofList (a :: l) ≠ 1 := fun h ↦ by
        have := congrArg FreeMonoid.toList h
        simp at this
      rw [ite_eq_right hne.symm, FreeMonoid.ofList_cons, monomialAfr_mul, map_mul, monomialAfr_of,
        constantTermAfr_omegaAfr, zero_mul]

theorem constantTermAfr_eq_coeffAfr_one {n : ℕ} (x : Afr n) :
    constantTermAfr n x = coeffAfr 1 x := by
  have hlin : (constantTermAfr n).toLinearMap = coeffAfr 1 :=
    (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).ext fun α ↦ constantTermAfr_monomialAfr α
  exact DFunLike.congr_fun hlin x

/-- Augmentation ideal ${}^+\mathrm{Afr}_n$ of elements with zero constant term. -/
def AfrPos (n : ℕ) : Ideal (Afr n) :=
  RingHom.ker (constantTermAfr n).toRingHom

@[simp]
theorem mem_AfrPos {n : ℕ} {x : Afr n} :
    x ∈ AfrPos n ↔ coeffAfr 1 x = 0 := by
  rw [AfrPos, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    constantTermAfr_eq_coeffAfr_one]

/-- The augmentation ideal is the internal direct sum of all positive homogeneous components. -/
theorem AfrPos_eq_iSup_pos (n : ℕ) :
    (AfrPos n).restrictScalars ℝ = ⨆ j : ℕ+, AfrHomog n j := by
  let b := FreeAlgebra.basisFreeMonoid ℝ (Fin n)
  apply le_antisymm
  · intro x hx
    rw [Submodule.restrictScalars_mem, mem_AfrPos] at hx
    have hsum : ((b.repr x).sum fun α c ↦ c • b α) = x := by
      simpa only [Finsupp.linearCombination_apply] using b.linearCombination_repr x
    rw [← hsum, Finsupp.sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    by_cases hα : α = 1
    · subst hα
      have h0 : b.repr x 1 = 0 := hx
      rw [h0, zero_smul]
      exact zero_mem _
    · have hpos : 0 < wordLength α := Nat.pos_of_ne_zero (mt wordLength_eq_zero.mp hα)
      exact Submodule.smul_mem _ _
        (le_iSup (fun j : ℕ+ ↦ AfrHomog n j) ⟨wordLength α, hpos⟩ (monomialAfr_mem_AfrHomog α))
  · refine iSup_le fun j x hx ↦ ?_
    rw [Submodule.restrictScalars_mem, mem_AfrPos]
    exact coeffAfr_eq_zero_of_mem_AfrHomog hx (by simpa using j.ne_zero.symm)

/-! ### Formal series algebra $\overline{\mathrm{Afr}}_n$ and its Fréchet/Polish topology -/

/-- The algebra $\overline{\mathrm{Afr}}_n$ of formal associative series in
$\omega_1, \dots, \omega_n$. -/
def AfrComplete (n : ℕ) : Type := TauCeti.WordSeries (Fin n) ℝ

/-- Conversion to the underlying `TauCeti.WordSeries`. -/
def AfrComplete.toWordSeries {n : ℕ} (x : AfrComplete n) : TauCeti.WordSeries (Fin n) ℝ := x

/-- Conversion from `TauCeti.WordSeries`. -/
def AfrComplete.ofWordSeries {n : ℕ} (x : TauCeti.WordSeries (Fin n) ℝ) : AfrComplete n := x

@[simp]
theorem AfrComplete.toWordSeries_ofWordSeries {n : ℕ} (x : TauCeti.WordSeries (Fin n) ℝ) :
    (AfrComplete.ofWordSeries x).toWordSeries = x := by rfl

@[simp]
theorem AfrComplete.ofWordSeries_toWordSeries {n : ℕ} (x : AfrComplete n) :
    AfrComplete.ofWordSeries x.toWordSeries = x := by rfl

instance instRingAfrComplete (n : ℕ) : Ring (AfrComplete n) :=
  inferInstanceAs (Ring (TauCeti.WordSeries (Fin n) ℝ))

instance instAlgebraAfrComplete (n : ℕ) : Algebra ℝ (AfrComplete n) :=
  inferInstanceAs (Algebra ℝ (TauCeti.WordSeries (Fin n) ℝ))

instance instNontrivialAfrComplete (n : ℕ) : Nontrivial (AfrComplete n) :=
  inferInstanceAs (Nontrivial (TauCeti.WordSeries (Fin n) ℝ))

instance instLieRingAfrComplete (n : ℕ) : LieRing (AfrComplete n) :=
  LieRing.ofAssociativeRing

instance instLieAlgebraAfrComplete (n : ℕ) : LieAlgebra ℝ (AfrComplete n) :=
  LieAlgebra.ofAssociativeAlgebra

theorem AfrComplete.lie_def {n : ℕ} (x y : AfrComplete n) : ⁅x, y⁆ = x * y - y * x := by rfl

/-- Coefficient $c_\alpha$ of $\omega^\alpha$ in a series $x \in \overline{\mathrm{Afr}}_n$. -/
def coeff {n : ℕ} (α : Word n) : AfrComplete n →ₗ[ℝ] ℝ where
  toFun x := TauCeti.WordSeries.coeff α x.toWordSeries
  map_add' x y := TauCeti.WordSeries.coeff_add α x.toWordSeries y.toWordSeries
  map_smul' r x := TauCeti.WordSeries.coeff_smul α r x.toWordSeries

theorem coeff_eq_wordSeries_coeff {n : ℕ} (α : Word n) (x : AfrComplete n) :
    coeff α x = TauCeti.WordSeries.coeff α x.toWordSeries := by rfl

/-- Linear isomorphism identifying $\overline{\mathrm{Afr}}_n$ with its coefficient space
$\mathcal{A} \to \mathbb{R}$. -/
def ofCoeff (n : ℕ) : (Word n → ℝ) ≃ₗ[ℝ] AfrComplete n where
  toFun f := AfrComplete.ofWordSeries (TauCeti.WordSeries.mk f)
  invFun x α := coeff α x
  left_inv f := funext fun α ↦ TauCeti.WordSeries.coeff_mk f α
  right_inv x := TauCeti.WordSeries.mk_coeff x.toWordSeries
  map_add' f g := TauCeti.WordSeries.ext fun α ↦ by
    change TauCeti.WordSeries.coeff α (TauCeti.WordSeries.mk (f + g)) =
      TauCeti.WordSeries.coeff α (TauCeti.WordSeries.mk f + TauCeti.WordSeries.mk g)
    simp
  map_smul' r f := TauCeti.WordSeries.ext fun α ↦ by
    change TauCeti.WordSeries.coeff α (TauCeti.WordSeries.mk (r • f)) =
      TauCeti.WordSeries.coeff α (r • TauCeti.WordSeries.mk f)
    simp

@[simp]
theorem coeff_ofCoeff {n : ℕ} (f : Word n → ℝ) (α : Word n) :
    coeff α (ofCoeff n f) = f α := by
  change TauCeti.WordSeries.coeff α (TauCeti.WordSeries.mk f) = f α
  exact TauCeti.WordSeries.coeff_mk f α

@[simp]
theorem ofCoeff_symm_apply {n : ℕ} (x : AfrComplete n) (α : Word n) :
    (ofCoeff n).symm x α = coeff α x := by rfl

@[ext]
theorem AfrComplete.ext {n : ℕ} {x y : AfrComplete n} (h : ∀ α, coeff α x = coeff α y) :
    x = y :=
  TauCeti.WordSeries.ext fun α ↦ h α

@[simp]
theorem coeff_zero {n : ℕ} (α : Word n) : coeff α (0 : AfrComplete n) = 0 :=
  map_zero (coeff α)

@[simp]
theorem coeff_add {n : ℕ} (α : Word n) (x y : AfrComplete n) :
    coeff α (x + y) = coeff α x + coeff α y :=
  map_add (coeff α) x y

@[simp]
theorem coeff_neg {n : ℕ} (α : Word n) (x : AfrComplete n) :
    coeff α (-x) = -coeff α x :=
  map_neg (coeff α) x

@[simp]
theorem coeff_sub {n : ℕ} (α : Word n) (x y : AfrComplete n) :
    coeff α (x - y) = coeff α x - coeff α y :=
  map_sub (coeff α) x y

theorem coeff_smul {n : ℕ} (α : Word n) (r : ℝ) (x : AfrComplete n) :
    coeff α (r • x) = r * coeff α x := by
  simp

theorem coeff_one_eq_ite {n : ℕ} [DecidableEq (Word n)] (α : Word n) :
    coeff α (1 : AfrComplete n) = if α = 1 then 1 else 0 := by
  classical
  have h := TauCeti.WordSeries.coeff_one (R := ℝ) α
  change TauCeti.WordSeries.coeff α (1 : TauCeti.WordSeries (Fin n) ℝ) = _
  rw [h]
  split_ifs <;> rfl

@[simp]
theorem coeff_one_one (n : ℕ) : coeff (1 : Word n) (1 : AfrComplete n) = 1 := by
  rw [coeff_one_eq_ite, ite_eq_left rfl]

theorem coeff_one_of_ne {n : ℕ} {α : Word n} (hα : α ≠ 1) :
    coeff α (1 : AfrComplete n) = 0 := by
  rw [coeff_one_eq_ite, ite_eq_right hα]

theorem coeff_algebraMap_eq_ite {n : ℕ} [DecidableEq (Word n)] (α : Word n) (r : ℝ) :
    coeff α (algebraMap ℝ (AfrComplete n) r) = if α = 1 then r else 0 := by
  classical
  have h := TauCeti.WordSeries.coeff_algebraMap α r
  change TauCeti.WordSeries.coeff α (algebraMap ℝ (TauCeti.WordSeries (Fin n) ℝ) r) = _
  rw [h]
  split_ifs <;> rfl

theorem coeff_mul {n : ℕ} (α : Word n) (x y : AfrComplete n) :
    coeff α (x * y) = ∑ p ∈ Finset.mulAntidiagonal α, coeff p.1 x * coeff p.2 y :=
  TauCeti.WordSeries.coeff_mul α x.toWordSeries y.toWordSeries

/-- Series $c \omega^\alpha \in \overline{\mathrm{Afr}}_n$ supported on a single word $\alpha$. -/
def monomial {n : ℕ} (α : Word n) (c : ℝ) : AfrComplete n :=
  AfrComplete.ofWordSeries (TauCeti.WordSeries.monomial α c)

theorem coeff_monomial_eq_ite {n : ℕ} [DecidableEq (Word n)] (α β : Word n) (c : ℝ) :
    coeff α (monomial β c) = if α = β then c else 0 := by
  classical
  have h := TauCeti.WordSeries.coeff_monomial α β c
  change TauCeti.WordSeries.coeff α (TauCeti.WordSeries.monomial β c) = _
  rw [h]
  split_ifs <;> rfl

@[simp]
theorem coeff_monomial_self {n : ℕ} (α : Word n) (c : ℝ) :
    coeff α (monomial α c) = c := by
  rw [coeff_monomial_eq_ite, ite_eq_left rfl]

theorem coeff_monomial_of_ne {n : ℕ} {α β : Word n} (h : α ≠ β) (c : ℝ) :
    coeff α (monomial β c) = 0 := by
  rw [coeff_monomial_eq_ite, ite_eq_right h]

@[simp]
theorem monomial_mul_monomial {n : ℕ} (α β : Word n) (c d : ℝ) :
    monomial α c * monomial β d = monomial (α * β) (c * d) :=
  TauCeti.WordSeries.monomial_mul_monomial α β c d

/-- The $j$-th canonical generator $\omega_j \in \overline{\mathrm{Afr}}_n$. -/
def omega (n : ℕ) (j : Fin n) : AfrComplete n :=
  AfrComplete.ofWordSeries (TauCeti.WordSeries.X j)

theorem coeff_omega_eq_ite {n : ℕ} [DecidableEq (Word n)] (α : Word n) (j : Fin n) :
    coeff α (omega n j) = if α = FreeMonoid.of j then 1 else 0 := by
  classical
  have h := TauCeti.WordSeries.coeff_X (R := ℝ) α j
  change TauCeti.WordSeries.coeff α (TauCeti.WordSeries.X j) = _
  rw [h]
  split_ifs <;> rfl

@[simp]
theorem coeff_omega_self {n : ℕ} (j : Fin n) :
    coeff (FreeMonoid.of j) (omega n j) = 1 := by
  rw [coeff_omega_eq_ite, ite_eq_left rfl]

theorem coeff_omega_of_ne {n : ℕ} {α : Word n} {j : Fin n} (h : α ≠ FreeMonoid.of j) :
    coeff α (omega n j) = 0 := by
  rw [coeff_omega_eq_ite, ite_eq_right h]

/-- Constant-term $\mathbb{R}$-algebra homomorphism $\overline{\mathrm{Afr}}_n \to \mathbb{R}$. -/
def constantTerm (n : ℕ) : AfrComplete n →ₐ[ℝ] ℝ where
  toRingHom := TauCeti.WordSeries.constantCoeff
  commutes' := TauCeti.WordSeries.constantCoeff_C

@[simp]
theorem constantTerm_apply {n : ℕ} (x : AfrComplete n) :
    constantTerm n x = coeff 1 x :=
  TauCeti.WordSeries.constantCoeff_apply x.toWordSeries

/-- Uniform structure of coefficientwise convergence on
$\overline{\mathrm{Afr}}_n \cong \mathbb{R}^{\mathcal{A}}$. -/
instance instUniformSpaceAfrComplete (n : ℕ) : UniformSpace (AfrComplete n) :=
  UniformSpace.comap (ofCoeff n).symm inferInstance

/-- Homeomorphism identifying $\overline{\mathrm{Afr}}_n$ with the product space
$\mathcal{A} \to \mathbb{R}$. -/
def homeomorphPi (n : ℕ) : AfrComplete n ≃ₜ (Word n → ℝ) :=
  (ofCoeff n).symm.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

@[simp]
theorem homeomorphPi_apply {n : ℕ} (x : AfrComplete n) (α : Word n) :
    homeomorphPi n x α = coeff α x := by rfl

@[simp]
theorem homeomorphPi_symm_apply {n : ℕ} (f : Word n → ℝ) :
    (homeomorphPi n).symm f = ofCoeff n f := by rfl

instance instT2SpaceAfrComplete (n : ℕ) : T2Space (AfrComplete n) :=
  (homeomorphPi n).symm.t2Space

instance instPolishSpaceAfrComplete (n : ℕ) : PolishSpace (AfrComplete n) :=
  (homeomorphPi n).isClosedEmbedding.polishSpace

instance instIsTopologicalAddGroupAfrComplete (n : ℕ) : IsTopologicalAddGroup (AfrComplete n) :=
  isTopologicalAddGroup_induced (ofCoeff n).symm.toLinearMap

instance instContinuousSMulAfrComplete (n : ℕ) : ContinuousSMul ℝ (AfrComplete n) :=
  continuousSMul_induced (ofCoeff n).symm.toLinearMap

instance instCompleteSpaceAfrComplete (n : ℕ) : CompleteSpace (AfrComplete n) := by
  have hemb : IsUniformEmbedding (ofCoeff n).symm.toEquiv := ⟨⟨rfl⟩, (ofCoeff n).symm.injective⟩
  exact (completeSpace_congr hemb).mpr inferInstance

@[continuity, fun_prop]
theorem continuous_coeff {n : ℕ} (α : Word n) :
    Continuous (coeff α : AfrComplete n → ℝ) := by
  change Continuous ((fun p : Word n → ℝ ↦ p α) ∘ homeomorphPi n)
  exact (continuous_apply α).comp (homeomorphPi n).continuous

theorem continuous_iff_forall_coeff {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X → AfrComplete n} :
    Continuous f ↔ ∀ α : Word n, Continuous (fun x ↦ coeff α (f x)) := by
  rw [(homeomorphPi n).isInducing.continuous_iff, continuous_pi_iff]
  rfl

/-- Convergence in $\overline{\mathrm{Afr}}_n$ is coefficientwise convergence for every word
$\alpha$. -/
theorem tendsto_iff_forall_coeff {ι : Type*} {l : Filter ι} {n : ℕ}
    {seq : ι → AfrComplete n} {x : AfrComplete n} :
    Filter.Tendsto seq l (𝓝 x) ↔
      ∀ α : Word n, Filter.Tendsto (fun i ↦ coeff α (seq i)) l (𝓝 (coeff α x)) := by
  rw [(homeomorphPi n).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

instance instContinuousMulAfrComplete (n : ℕ) : ContinuousMul (AfrComplete n) where
  continuous_mul := by
    rw [continuous_iff_forall_coeff]
    intro α
    simp_rw [coeff_mul]
    fun_prop

instance instIsTopologicalRingAfrComplete (n : ℕ) : IsTopologicalRing (AfrComplete n) where

/-- Coordinate seminorms $\|x\|_{(\alpha)} = |c_\alpha|$ defining the Fréchet topology of
$\overline{\mathrm{Afr}}_n$. -/
def seminormWord (n : ℕ) : SeminormFamily ℝ (AfrComplete n) (Word n) :=
  fun α ↦ (normSeminorm ℝ ℝ).comp (coeff α)

@[simp]
theorem seminormWord_apply {n : ℕ} (α : Word n) (x : AfrComplete n) :
    seminormWord n α x = |coeff α x| := by rfl

/-- The topology of $\overline{\mathrm{Afr}}_n$ is generated by the countable family of seminorms
$\|x\|_{(\alpha)}$. -/
theorem withSeminorms_seminormWord (n : ℕ) : WithSeminorms (seminormWord n) := by
  have hpi : WithSeminorms
      (SeminormFamily.sigma fun α : Word n ↦
        SeminormFamily.comp (fun _ : Unit ↦ normSeminorm ℝ ℝ)
          (LinearMap.proj (R := ℝ) (φ := fun _ : Word n ↦ ℝ) α)) :=
    withSeminorms_pi fun _ ↦ norm_withSeminorms ℝ ℝ
  have hind : WithSeminorms
      ((SeminormFamily.sigma fun α : Word n ↦
          SeminormFamily.comp (fun _ : Unit ↦ normSeminorm ℝ ℝ)
            (LinearMap.proj (R := ℝ) (φ := fun _ : Word n ↦ ℝ) α)).comp
        (ofCoeff n).symm.toLinearMap) :=
    (homeomorphPi n).isInducing.withSeminorms hpi
  let e : Word n ≃ ((_ : Word n) × Unit) := (Equiv.sigmaUnique (Word n) fun _ ↦ Unit).symm
  exact hind.congr_equiv e

/-- Canonical $\mathbb{R}$-algebra embedding $\mathrm{Afr}_n \hookrightarrow
\overline{\mathrm{Afr}}_n$. -/
def afrToComplete (n : ℕ) : Afr n →ₐ[ℝ] AfrComplete n :=
  FreeAlgebra.lift ℝ (omega n)

@[simp]
theorem afrToComplete_omegaAfr (n : ℕ) (j : Fin n) :
    afrToComplete n (omegaAfr n j) = omega n j := by
  simp [afrToComplete, omegaAfr]

@[simp]
theorem afrToComplete_monomialAfr {n : ℕ} (α : Word n) :
    afrToComplete n (monomialAfr α) = monomial α 1 := by
  induction α using FreeMonoid.recOn with
  | ofList l =>
    induction l with
    | nil =>
      rw [FreeMonoid.ofList_nil, monomialAfr_one, map_one]
      ext β
      rw [coeff_one_eq_ite, coeff_monomial_eq_ite]
    | cons a l ih =>
      rw [FreeMonoid.ofList_cons, monomialAfr_mul, map_mul, monomialAfr_of,
        afrToComplete_omegaAfr, ih]
      ext β
      rw [show omega n a = monomial (FreeMonoid.of a) 1 by
        ext γ; rw [coeff_omega_eq_ite, coeff_monomial_eq_ite],
        monomial_mul_monomial, one_mul]

@[simp]
theorem coeff_afrToComplete {n : ℕ} (α : Word n) (x : Afr n) :
    coeff α (afrToComplete n x) = coeffAfr α x := by
  have hlin : (coeff α).comp (afrToComplete n).toLinearMap = coeffAfr α := by
    refine (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).ext fun β ↦ ?_
    change coeff α (afrToComplete n (monomialAfr β)) = coeffAfr α (monomialAfr β)
    rw [afrToComplete_monomialAfr, coeff_monomial_eq_ite, coeffAfr_monomialAfr_eq_ite]
  exact DFunLike.congr_fun hlin x

/-- The canonical algebra map $\mathrm{Afr}_n \to \overline{\mathrm{Afr}}_n$ is injective. -/
theorem afrToComplete_injective (n : ℕ) : Function.Injective (afrToComplete n) := by
  intro x y hxy
  apply (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).ext_elem
  intro α
  simpa only [← coeffAfr_apply, ← coeff_afrToComplete] using congrArg (coeff α) hxy

/-- Homogeneous component $x^{[j]} \in \overline{\mathrm{Afr}}_n$ supported on words of
length $j$. -/
def homogPart {n : ℕ} (j : ℕ) : AfrComplete n →ₗ[ℝ] AfrComplete n where
  toFun x := ofCoeff n fun α ↦ if wordLength α = j then coeff α x else 0
  map_add' x y := by ext α; simp [ite_add_zero]
  map_smul' r x := by ext α; simp [mul_ite]

theorem coeff_homogPart {n : ℕ} (j : ℕ) (α : Word n) (x : AfrComplete n) :
    coeff α (homogPart j x) = if wordLength α = j then coeff α x else 0 := by
  simp only [homogPart, LinearMap.coe_mk, AddHom.coe_mk, coeff_ofCoeff]

@[simp]
theorem coeff_homogPart_of_eq {n j : ℕ} {α : Word n} (h : wordLength α = j) (x : AfrComplete n) :
    coeff α (homogPart j x) = coeff α x := by
  rw [coeff_homogPart, ite_eq_left h]

theorem coeff_homogPart_of_ne {n j : ℕ} {α : Word n} (h : wordLength α ≠ j) (x : AfrComplete n) :
    coeff α (homogPart j x) = 0 := by
  rw [coeff_homogPart, ite_eq_right h]

@[continuity, fun_prop]
theorem continuous_homogPart {n : ℕ} (j : ℕ) :
    Continuous (homogPart j : AfrComplete n → AfrComplete n) := by
  rw [continuous_iff_forall_coeff]
  intro α
  simp_rw [coeff_homogPart]
  by_cases h : wordLength α = j <;> simp [h, continuous_coeff, continuous_const]

theorem homogPart_eq_afrToComplete_sum {n : ℕ} (j : ℕ) (x : AfrComplete n) :
    homogPart j x =
      afrToComplete n (∑ α ∈ finiteWordsOfLength n j, coeff α x • monomialAfr α) := by
  ext β
  rw [coeff_homogPart, coeff_afrToComplete, map_sum]
  simp only [map_smul, smul_eq_mul, coeffAfr_monomialAfr_eq_ite, mul_ite, mul_one, mul_zero]
  split_ifs with hβ
  · rw [Finset.sum_eq_single β]
    · simp
    · intro α _ hαβ
      exact ite_eq_right (Ne.symm hαβ)
    · intro hnot
      exact (hnot (mem_finiteWordsOfLength.mpr hβ)).elim
  · symm
    refine Finset.sum_eq_zero fun α hα ↦ ite_eq_right ?_
    rintro rfl
    exact hβ (mem_finiteWordsOfLength.mp hα)

theorem homogPart_afrToComplete {n : ℕ} (j : ℕ) (x : Afr n) :
    homogPart j (afrToComplete n x) = afrToComplete n (homogPartAfr n j x) := by
  ext α
  rw [coeff_homogPart, coeff_afrToComplete, coeff_afrToComplete, coeffAfr_homogPartAfr]

/-- Every formal series is the topological sum of its homogeneous components
$x = \sum_{j=0}^\infty x^{[j]}$. -/
theorem hasSum_homogPart {n : ℕ} (x : AfrComplete n) :
    HasSum (fun j : ℕ ↦ homogPart j x) x := by
  rw [HasSum, tendsto_iff_forall_coeff]
  intro α
  have hsingle : (fun j : ℕ ↦ coeff α (homogPart j x)) =
      fun j ↦ if j = wordLength α then coeff α x else 0 := by
    funext j
    rw [coeff_homogPart]
    by_cases h : j = wordLength α <;> simp [h, eq_comm]
  have hs : HasSum (fun j : ℕ ↦ coeff α (homogPart j x)) (coeff α x) := by
    rw [hsingle]
    exact hasSum_ite_eq (wordLength α) (coeff α x)
  rw [HasSum] at hs
  simpa only [map_sum] using hs

/-- Coefficientwise eventually-zero criterion for `HasSum` in $\overline{\mathrm{Afr}}_n$. -/
theorem hasSum_of_coeff_eventually_const {n : ℕ} (f : ℕ → AfrComplete n) (x : AfrComplete n)
    (h : ∀ α : Word n, ∃ N : ℕ, (∀ m ≥ N, coeff α (f m) = 0) ∧
      ∑ m ∈ Finset.range N, coeff α (f m) = coeff α x) :
    HasSum f x := by
  rw [HasSum, tendsto_iff_forall_coeff]
  intro α
  obtain ⟨N, hzero, hsum⟩ := h α
  rw [← hsum]
  have hsum' : HasSum (fun m ↦ coeff α (f m)) (∑ m ∈ Finset.range N, coeff α (f m)) :=
    hasSum_sum_of_ne_finset_zero fun m hm ↦ hzero m (by
      rw [Finset.mem_range, not_lt] at hm; exact hm)
  rw [HasSum] at hsum'
  simpa only [map_sum] using hsum'

/-- Cauchy product of homogeneous components:
$(xy)^{[j]} = \sum_{p + q = j} x^{[p]} y^{[q]}$. -/
theorem homogPart_mul {n : ℕ} (j : ℕ) (x y : AfrComplete n) :
    homogPart j (x * y) =
      ∑ pq ∈ Finset.antidiagonal j, homogPart pq.1 x * homogPart pq.2 y := by
  ext α
  rw [coeff_homogPart, map_sum]
  simp_rw [coeff_mul]
  by_cases hα : wordLength α = j
  · rw [ite_eq_left hα, Finset.sum_comm]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have hlen : wordLength uv.1 + wordLength uv.2 = j := by
      rw [← hα, ← wordLength_mul, Finset.mem_mulAntidiagonal.mp huv]
    rw [Finset.sum_eq_single (wordLength uv.1, wordLength uv.2)]
    · rw [coeff_homogPart_of_eq rfl, coeff_homogPart_of_eq rfl]
    · intro pq _ hpq
      by_cases h1 : wordLength uv.1 = pq.1
      · have h2 : wordLength uv.2 ≠ pq.2 := fun h2 ↦ hpq (Prod.ext h1.symm h2.symm)
        rw [coeff_homogPart_of_ne h2, mul_zero]
      · rw [coeff_homogPart_of_ne h1, zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_antidiagonal.mpr hlen)).elim
  · rw [ite_eq_right hα]
    symm
    refine Finset.sum_eq_zero fun pq hpq ↦ Finset.sum_eq_zero fun uv huv ↦ ?_
    have hlen : wordLength uv.1 + wordLength uv.2 = wordLength α := by
      rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp huv]
    have hpq' := Finset.mem_antidiagonal.mp hpq
    by_cases h1 : wordLength uv.1 = pq.1
    · have h2 : wordLength uv.2 ≠ pq.2 := by omega
      rw [coeff_homogPart_of_ne h2, mul_zero]
    · rw [coeff_homogPart_of_ne h1, zero_mul]

/-- Augmentation ideal ${}^+\overline{\mathrm{Afr}}_n$ of formal series with zero constant term. -/
def AfrCompletePos (n : ℕ) : Ideal (AfrComplete n) :=
  RingHom.ker (constantTerm n).toRingHom

@[simp]
theorem mem_AfrCompletePos {n : ℕ} {x : AfrComplete n} :
    x ∈ AfrCompletePos n ↔ coeff 1 x = 0 := by
  change (constantTerm n) x = 0 ↔ coeff 1 x = 0
  rw [constantTerm_apply]

private theorem constantCoeff_toWordSeries_eq_zero {n : ℕ} {x : AfrComplete n}
    (hx : x ∈ AfrCompletePos n) :
    TauCeti.WordSeries.constantCoeff x.toWordSeries = 0 := by
  rw [TauCeti.WordSeries.constantCoeff_apply]
  exact mem_AfrCompletePos.mp hx

/-- Powers of a series in ${}^+\overline{\mathrm{Afr}}_n$ vanish on words shorter than the
exponent. -/
theorem coeff_pow_eq_zero_of_wordLength_lt {n : ℕ} {x : AfrComplete n}
    (hx : x ∈ AfrCompletePos n) {α : Word n} {m : ℕ} (hα : wordLength α < m) :
    coeff α (x ^ m) = 0 :=
  TauCeti.WordSeries.coeff_pow_eq_zero_of_length_lt (constantCoeff_toWordSeries_eq_zero hx) hα

end Papers.arxiv_2411_11184
