module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Papers.arxiv_2411_04247.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Non-Decomposable Indefinite Inner Product Spaces

Formalization of the non-decomposability criterion and its two canonical
counterexamples from Bagarello–Kużel, *"On Positive Vectors in Indefinite Inner Product Spaces"*
(`arXiv:2411.04247v1`, Section 3.1): Savage's left-finite sequence space and the $\mathcal{PT}$
polynomial / $L^2(0, a)$ space on $[-a, a]$.

## Main declarations

- `uf4`: if `H` decomposes as a direct sum `L₁ ⊕ L₂` of two non-isomorphic neutral subspaces,
  then `H` admits no fundamental decomposition (`IsEmpty (FundamentalDecomp B)`).
- `savageSpace`, `savageForm`, `savageForm_isSymm`, `savageForm_isIndefinite`,
  `savageForm_isNondegenerate`, `savageSubNonneg`, `savageSubNeg`, `savageForm_nondecomposable`:
  Savage's sequence space of two-sided complex sequences finite from the left, its Hermitian
  indefinite non-degenerate form, complementary neutral subspaces isomorphic to `ℕ → ℂ` and
  `ℕ →₀ ℂ`, and non-decomposability.
- `polyLeftSub`, `l2RightSub`, `polyL2Space`, `ptIntervalForm`, `ptIntervalForm_isSymm`,
  `ptIntervalForm_isIndefinite`, `ptIntervalForm_isNondegenerate`,
  `ptIntervalForm_nondecomposable`: the $[-a, a]$ space of polynomials on $(-a, 0)$ and
  $L^2(0, a)$ functions on $(0, a)$ under the $\mathcal{PT}$ inner product, and its
  non-decomposability.

## Source correspondence

From `main.tex` (`arXiv:2411.04247v1`, Section 3.1):
- Savage's sequence space example: `main.tex:780-784`.
- Non-decomposability criterion: `main.tex:786-788`.
- Polynomial / $L^2(0, a)$ $\mathcal{PT}$-space example on $[-a, a]$: `main.tex:789-795`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2411_04247

section NondecomposabilityCriterion

private lemma inj_proj_comp_posProj {H : Type*} [AddCommGroup H] [Module ℂ H]
    {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} (D : FundamentalDecomp B)
    {L₁ L₂ : Submodule ℂ H} (hcompl : IsCompl L₁ L₂)
    (hn₁ : IsNeutralSubspace B L₁) :
    Function.Injective
      ((L₂.projectionOnto L₁ hcompl.symm).comp (D.posProj.comp L₁.subtype)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  simp only [LinearMap.comp_apply, Submodule.subtype_apply,
    Submodule.projectionOnto_apply_eq_zero_iff hcompl.symm] at hx
  have hneu := isNeutralSubspace_iff.mp hn₁
  have hpos0 : D.posProj x.1 = 0 := by
    by_contra hne
    have hlt := (isPositiveSubspace_iff.mp D.pos_pos) _ (D.posProj_mem x.1) hne
    have hz := hneu _ hx
    simp [hz] at hlt
  have hnegmem : x.1 ∈ D.negSub := by
    have hsum := D.posProj_add_negProj x.1
    rw [hpos0, zero_add] at hsum
    rw [← hsum]
    exact D.negProj_mem x.1
  have hx0 : x.1 = 0 := by
    by_contra hne
    have hlt := (isNegativeSubspace_iff.mp D.neg_neg) _ hnegmem hne
    have hz := hneu _ x.2
    simp [hz] at hlt
  exact Subtype.ext hx0

/-- If a sesquilinear space `(H, B)` decomposes as a direct sum `L₁ ⊕ L₂` of two non-isomorphic
neutral subspaces, then `(H, B)` admits no fundamental decomposition (this holds without assuming
Hermitian symmetry of `B`, generalizing `main.tex:786-788`). -/
theorem uf4 {H : Type*} [AddCommGroup H] [Module ℂ H]
    {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ}
    {L₁ L₂ : Submodule ℂ H} (hcompl : IsCompl L₁ L₂)
    (hn₁ : IsNeutralSubspace B L₁) (hn₂ : IsNeutralSubspace B L₂)
    (hne : IsEmpty (L₁ ≃ₗ[ℂ] L₂)) :
    IsEmpty (FundamentalDecomp B) := by
  refine ⟨fun D ↦ ?_⟩
  have hle₁ : Module.rank ℂ L₁ ≤ Module.rank ℂ L₂ :=
    LinearMap.rank_le_of_injective _ (inj_proj_comp_posProj D hcompl hn₁)
  have hle₂ : Module.rank ℂ L₂ ≤ Module.rank ℂ L₁ :=
    LinearMap.rank_le_of_injective _ (inj_proj_comp_posProj D hcompl.symm hn₂)
  exact hne.false (LinearEquiv.ofRankEq L₁ L₂ (le_antisymm hle₁ hle₂))

end NondecomposabilityCriterion

section SavageSpace

/-- Subspace of two-sided complex sequences `f : ℤ → ℂ` that are finite from the left, i.e.,
`f i = 0` for all `i ≤ i₀` for some index `i₀ : ℤ`. -/
def savageSpace : Submodule ℂ (ℤ → ℂ) where
  carrier := {f | ∃ i₀ : ℤ, ∀ i ≤ i₀, f i = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨i₁, h₁⟩ ⟨i₂, h₂⟩
    refine ⟨min i₁ i₂, fun i hi ↦ ?_⟩
    simp only [Pi.add_apply, h₁ i (le_trans hi (min_le_left _ _)),
      h₂ i (le_trans hi (min_le_right _ _)), add_zero]
  smul_mem' := by
    rintro c f ⟨i₀, h₀⟩
    refine ⟨i₀, fun i hi ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, h₀ i hi, mul_zero]

@[simp]
theorem mem_savageSpace_iff {f : ℤ → ℂ} :
    f ∈ savageSpace ↔ ∃ i₀ : ℤ, ∀ i ≤ i₀, f i = 0 := by
  rw [savageSpace]
  rfl

private lemma savageTerm_finite_support (f g : savageSpace) :
    ∃ s : Finset ℤ, ∀ i ∉ s, starRingEnd ℂ (f.1 i) * g.1 (-i - 1) = 0 := by
  rcases mem_savageSpace_iff.mp f.2 with ⟨i₁, h₁⟩
  rcases mem_savageSpace_iff.mp g.2 with ⟨i₂, h₂⟩
  refine ⟨Finset.Icc (i₁ + 1) (-i₂ - 2), fun i hi ↦ ?_⟩
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with hi | hi
  · rw [h₁ i (by omega), map_zero, zero_mul]
  · rw [h₂ (-i - 1) (by omega), mul_zero]

private lemma savageTerm_summable (f g : savageSpace) :
    Summable (fun i : ℤ ↦ starRingEnd ℂ (f.1 i) * g.1 (-i - 1)) := by
  obtain ⟨s, hs⟩ := savageTerm_finite_support f g
  exact summable_of_ne_finset_zero hs

/-- Indefinite Hermitian sesquilinear form on `savageSpace`, given by
`[f, g] = ∑' i : ℤ, starRingEnd ℂ (f i) * g (-i - 1)`. -/
def savageForm : savageSpace →ₗ⋆[ℂ] savageSpace →ₗ[ℂ] ℂ where
  toFun f :=
    { toFun := fun g ↦ ∑' i : ℤ, starRingEnd ℂ (f.1 i) * g.1 (-i - 1)
      map_add' := fun g₁ g₂ ↦ by
        have hsum : (fun i : ℤ ↦ starRingEnd ℂ (f.1 i) * (g₁ + g₂).1 (-i - 1)) =
            (fun i : ℤ ↦ starRingEnd ℂ (f.1 i) * g₁.1 (-i - 1) +
              starRingEnd ℂ (f.1 i) * g₂.1 (-i - 1)) := by
          ext i
          change starRingEnd ℂ (f.1 i) * (g₁.1 (-i - 1) + g₂.1 (-i - 1)) = _
          ring
        rw [hsum, (savageTerm_summable f g₁).tsum_add (savageTerm_summable f g₂)]
      map_smul' := fun c g ↦ by
        have hsum : (fun i : ℤ ↦ starRingEnd ℂ (f.1 i) * (c • g).1 (-i - 1)) =
            (fun i : ℤ ↦ c * (starRingEnd ℂ (f.1 i) * g.1 (-i - 1))) := by
          ext i
          change starRingEnd ℂ (f.1 i) * (c * g.1 (-i - 1)) = _
          ring
        rw [hsum, tsum_mul_left, RingHom.id_apply, smul_eq_mul] }
  map_add' f₁ f₂ := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have hsum : (fun i : ℤ ↦ starRingEnd ℂ ((f₁ + f₂).1 i) * g.1 (-i - 1)) =
        (fun i : ℤ ↦ starRingEnd ℂ (f₁.1 i) * g.1 (-i - 1) +
          starRingEnd ℂ (f₂.1 i) * g.1 (-i - 1)) := by
      ext i
      change starRingEnd ℂ (f₁.1 i + f₂.1 i) * g.1 (-i - 1) = _
      rw [map_add, add_mul]
    rw [hsum, (savageTerm_summable f₁ g).tsum_add (savageTerm_summable f₂ g)]
  map_smul' c f := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
    have hsum : (fun i : ℤ ↦ starRingEnd ℂ ((c • f).1 i) * g.1 (-i - 1)) =
        (fun i : ℤ ↦ starRingEnd ℂ c * (starRingEnd ℂ (f.1 i) * g.1 (-i - 1))) := by
      ext i
      change starRingEnd ℂ (c * f.1 i) * g.1 (-i - 1) = _
      rw [map_mul]
      ring
    rw [hsum, tsum_mul_left]

@[simp]
theorem savageForm_apply (f g : savageSpace) :
    savageForm f g = ∑' i : ℤ, starRingEnd ℂ (f.1 i) * g.1 (-i - 1) := by
  rw [savageForm]
  rfl

/-- The sesquilinear form `savageForm` on `savageSpace` is Hermitian symmetric. -/
theorem savageForm_isSymm : savageForm.IsSymm := by
  refine ⟨fun f g ↦ ?_⟩
  simp only [savageForm_apply]
  obtain ⟨s, hs⟩ := savageTerm_finite_support f g
  have heq : (∑' i : ℤ, starRingEnd ℂ (f.1 i) * g.1 (-i - 1)) =
      ∑ i ∈ s, starRingEnd ℂ (f.1 i) * g.1 (-i - 1) := tsum_eq_sum hs
  have hconj : starRingEnd ℂ (∑' i : ℤ, starRingEnd ℂ (f.1 i) * g.1 (-i - 1)) =
      ∑' i : ℤ, f.1 i * starRingEnd ℂ (g.1 (-i - 1)) := by
    have hs' : ∀ i ∉ s, f.1 i * starRingEnd ℂ (g.1 (-i - 1)) = 0 := by
      intro i hi
      have h0 := congrArg (starRingEnd ℂ) (hs i hi)
      simpa using h0
    rw [heq, map_sum, tsum_eq_sum hs']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [map_mul]
  rw [hconj]
  let e : ℤ ≃ ℤ :=
    { toFun := fun i ↦ -i - 1
      invFun := fun i ↦ -i - 1
      left_inv := fun i ↦ by dsimp only; omega
      right_inv := fun i ↦ by dsimp only; omega }
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun i ↦ ?_
  have he : e i = -i - 1 := rfl
  rw [he]
  have hi : -(-i - 1) - 1 = i := by omega
  rw [hi, mul_comm]

/-- The sesquilinear form `savageForm` is indefinite. -/
theorem savageForm_isIndefinite : IsIndefiniteForm savageForm := by
  rw [isIndefiniteForm_iff]
  let f₀ : savageSpace :=
    ⟨fun i ↦ if i = 0 ∨ i = -1 then (1 : ℂ) else 0,
      mem_savageSpace_iff.mpr ⟨-2, fun i hi ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)⟩⟩
  let g₀ : savageSpace :=
    ⟨fun i ↦ if i = 0 then (1 : ℂ) else if i = -1 then (-1 : ℂ) else 0,
      mem_savageSpace_iff.mpr ⟨-2, fun i hi ↦ by
        split_ifs <;> first | rfl | omega⟩⟩
  refine ⟨⟨f₀, ?_⟩, ⟨g₀, ?_⟩⟩
  · rw [mem_posVecSet_iff, savageForm_apply]
    have hsum : (∑' i : ℤ, starRingEnd ℂ (f₀.1 i) * f₀.1 (-i - 1)) =
        ∑ i ∈ ({0, -1} : Finset ℤ), starRingEnd ℂ (f₀.1 i) * f₀.1 (-i - 1) := by
      refine tsum_eq_sum fun i hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [f₀, hi.1, hi.2]
    rw [hsum]
    norm_num [f₀]
  · rw [mem_negVecSet_iff, savageForm_apply]
    have hsum : (∑' i : ℤ, starRingEnd ℂ (g₀.1 i) * g₀.1 (-i - 1)) =
        ∑ i ∈ ({0, -1} : Finset ℤ), starRingEnd ℂ (g₀.1 i) * g₀.1 (-i - 1) := by
      refine tsum_eq_sum fun i hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [g₀, hi.1, hi.2]
    rw [hsum]
    norm_num [g₀]

/-- The sesquilinear form `savageForm` is non-degenerate on `savageSpace`. -/
theorem savageForm_isNondegenerate : IsNondegenerateForm savageForm := by
  rw [isNondegenerateForm_def]
  intro f hf
  ext k
  let δ : savageSpace :=
    ⟨fun i ↦ if i = -k - 1 then (1 : ℂ) else 0,
      mem_savageSpace_iff.mpr ⟨-k - 2, fun i hi ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)⟩⟩
  have hfk := hf δ
  rw [savageForm_apply] at hfk
  have hsum : (∑' i : ℤ, starRingEnd ℂ (f.1 i) * δ.1 (-i - 1)) =
      ∑ i ∈ ({k} : Finset ℤ), starRingEnd ℂ (f.1 i) * δ.1 (-i - 1) := by
    refine tsum_eq_sum fun i hi ↦ ?_
    simp only [Finset.mem_singleton] at hi
    have hne : -i - 1 ≠ -k - 1 := by omega
    simp [δ, hne]
  rw [hsum, Finset.sum_singleton] at hfk
  simp only [δ, ite_true, mul_one] at hfk
  exact (map_eq_zero (starRingEnd ℂ)).mp hfk

/-- Complementary neutral subspace `L₁` of `savageSpace` consisting of sequences supported on
nonnegative indices `i ≥ 0`. -/
def savageSubNonneg : Submodule ℂ savageSpace where
  carrier := {f | ∀ i < 0, f.1 i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hf hg i hi ↦ by simp [hf i hi, hg i hi]
  smul_mem' := fun c f hf i hi ↦ by simp [hf i hi]

/-- Complementary neutral subspace `L₂` of `savageSpace` consisting of sequences supported on
negative indices `i < 0`. -/
def savageSubNeg : Submodule ℂ savageSpace where
  carrier := {f | ∀ i ≥ 0, f.1 i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hf hg i hi ↦ by simp [hf i hi, hg i hi]
  smul_mem' := fun c f hf i hi ↦ by simp [hf i hi]

@[simp]
theorem mem_savageSubNonneg_iff {f : savageSpace} :
    f ∈ savageSubNonneg ↔ ∀ i < 0, f.1 i = 0 := by
  rw [savageSubNonneg]
  rfl

@[simp]
theorem mem_savageSubNeg_iff {f : savageSpace} :
    f ∈ savageSubNeg ↔ ∀ i ≥ 0, f.1 i = 0 := by
  rw [savageSubNeg]
  rfl

/-- `savageSubNonneg` and `savageSubNeg` form a direct-sum complement in `savageSpace`. -/
theorem savageSub_isCompl : IsCompl savageSubNonneg savageSubNeg := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro f ⟨hf1, hf2⟩
    simp only [SetLike.mem_coe, mem_savageSubNonneg_iff] at hf1
    simp only [SetLike.mem_coe, mem_savageSubNeg_iff] at hf2
    ext i
    by_cases hi : i < 0
    · exact hf1 i hi
    · exact hf2 i (not_lt.mp hi)
  · rw [codisjoint_iff, eq_top_iff]
    intro f _
    let f₁ : savageSpace :=
      ⟨fun i ↦ if 0 ≤ i then f.1 i else 0,
        mem_savageSpace_iff.mpr ⟨-1, fun i hi ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)⟩⟩
    let f₂ : savageSpace :=
      ⟨fun i ↦ if i < 0 then f.1 i else 0,
        mem_savageSpace_iff.mpr <| by
          rcases mem_savageSpace_iff.mp f.2 with ⟨i₀, hi₀⟩
          refine ⟨i₀, fun i hi ↦ ?_⟩
          by_cases hlt : i < 0
          · simp [hlt, hi₀ i hi]
          · simp [hlt]⟩
    have hf₁ : f₁ ∈ savageSubNonneg :=
      mem_savageSubNonneg_iff.mpr fun i hi ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)
    have hf₂ : f₂ ∈ savageSubNeg :=
      mem_savageSubNeg_iff.mpr fun i hi ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)
    have hsum : f₁ + f₂ = f := by
      ext i
      change (if 0 ≤ i then f.1 i else 0) + (if i < 0 then f.1 i else 0) = f.1 i
      split_ifs with h1 h2
      · exact False.elim (by omega)
      · exact add_zero _
      · exact zero_add _
      · exact False.elim (by omega)
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hf₁) (Submodule.mem_sup_right hf₂)

/-- `savageSubNonneg` is neutral with respect to `savageForm`. -/
theorem savageSubNonneg_isNeutral : IsNeutralSubspace savageForm savageSubNonneg := by
  rw [isNeutralSubspace_iff]
  intro f hf
  rw [mem_savageSubNonneg_iff] at hf
  rw [savageForm_apply]
  have hzero : ∀ i : ℤ, starRingEnd ℂ (f.1 i) * f.1 (-i - 1) = 0 := by
    intro i
    by_cases hi : i < 0
    · simp [hf i hi]
    · simp [hf (-i - 1) (by omega)]
  rw [tsum_congr hzero, tsum_zero]

/-- `savageSubNeg` is neutral with respect to `savageForm`. -/
theorem savageSubNeg_isNeutral : IsNeutralSubspace savageForm savageSubNeg := by
  rw [isNeutralSubspace_iff]
  intro f hf
  rw [mem_savageSubNeg_iff] at hf
  rw [savageForm_apply]
  have hzero : ∀ i : ℤ, starRingEnd ℂ (f.1 i) * f.1 (-i - 1) = 0 := by
    intro i
    by_cases hi : 0 ≤ i
    · simp [hf i hi]
    · simp [hf (-i - 1) (by omega)]
  rw [tsum_congr hzero, tsum_zero]

/-- Linear equivalence `savageSubNonneg ≃ₗ[ℂ] (ℕ → ℂ)` given by restricting to nonnegative
indices. -/
def savageSubNonnegEquiv : savageSubNonneg ≃ₗ[ℂ] (ℕ → ℂ) where
  toFun f n := f.1.1 (n : ℤ)
  invFun g :=
    ⟨⟨fun i ↦ if 0 ≤ i then g i.toNat else 0,
        mem_savageSpace_iff.mpr ⟨-1, fun i hi ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)⟩⟩,
      mem_savageSubNonneg_iff.mpr fun i hi ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext i
    dsimp only
    split_ifs with hi
    · rw [Int.toNat_of_nonneg hi]
    · exact ((mem_savageSubNonneg_iff.mp f.2) i (not_le.mp hi)).symm
  right_inv g := by
    ext n
    simp

@[simp]
theorem savageSubNonnegEquiv_apply (f : savageSubNonneg) (n : ℕ) :
    savageSubNonnegEquiv f n = f.1.1 (n : ℤ) := by
  rw [savageSubNonnegEquiv]
  rfl

/-- Linear equivalence `savageSubNeg ≃ₗ[ℂ] (ℕ →₀ ℂ)` sending `f` to `n ↦ f (-1 - n)`. -/
def savageSubNegEquiv : savageSubNeg ≃ₗ[ℂ] (ℕ →₀ ℂ) where
  toFun f :=
    let h := mem_savageSpace_iff.mp f.1.2
    Finsupp.onFinset (Finset.range (-h.choose).toNat)
      (fun n ↦ f.1.1 (-1 - (n : ℤ)))
      (fun n hn ↦ by
        by_contra hnot
        rw [Finset.mem_range, not_lt] at hnot
        have hi : (-1 - (n : ℤ)) ≤ h.choose := by omega
        exact hn (h.choose_spec _ hi))
  invFun g :=
    ⟨⟨fun i ↦ if i < 0 then g (-1 - i).toNat else 0,
        mem_savageSpace_iff.mpr <| by
          refine ⟨-(((g.support.sup id : ℕ) : ℤ) + 2), fun i hi ↦ ?_⟩
          split_ifs with hneg
          · have hnot : (-1 - i).toNat ∉ g.support := by
              intro hmem
              have hle : (-1 - i).toNat ≤ g.support.sup id := Finset.le_sup (f := id) hmem
              omega
            exact Finsupp.notMem_support_iff.mp hnot
          · rfl⟩,
      mem_savageSubNeg_iff.mpr fun i hi ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)⟩
  map_add' f₁ f₂ := by
    ext n
    simp [Finsupp.onFinset_apply]
  map_smul' c f := by
    ext n
    simp [Finsupp.onFinset_apply]
  left_inv f := by
    ext i
    simp only [Finsupp.onFinset_apply]
    split_ifs with hi
    · have hnn : 0 ≤ -1 - i := by omega
      have harg : -1 - (-1 - i) = i := by omega
      rw [Int.toNat_of_nonneg hnn, harg]
    · exact ((mem_savageSubNeg_iff.mp f.2) i (not_lt.mp hi)).symm
  right_inv g := by
    ext n
    simp only [Finsupp.onFinset_apply]
    have hlt : -1 - (n : ℤ) < 0 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
    congr 1
    omega

@[simp]
theorem savageSubNegEquiv_apply (f : savageSubNeg) (n : ℕ) :
    savageSubNegEquiv f n = f.1.1 (-1 - (n : ℤ)) := by
  rw [savageSubNegEquiv]
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply]

private lemma linearIndependent_real_pow :
    LinearIndependent ℂ (fun r : ℝ ↦ (fun n : ℕ ↦ (r : ℂ) ^ n)) := by
  rw [linearIndependent_iff']
  intro s c hsum r₀ hr₀
  have hpoly : ∀ P : Polynomial ℂ, ∑ r ∈ s, c r * P.eval (r : ℂ) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hP, hQ, add_zero]
    | monomial n a =>
      have hn : ∑ r ∈ s, c r * (r : ℂ) ^ n = 0 := by
        have := congrFun hsum n
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      calc ∑ r ∈ s, c r * (Polynomial.monomial n a).eval (r : ℂ)
          = ∑ r ∈ s, a * (c r * (r : ℂ) ^ n) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Polynomial.eval_monomial]
            ring
        _ = a * ∑ r ∈ s, c r * (r : ℂ) ^ n := by rw [← Finset.mul_sum]
        _ = 0 := by rw [hn, mul_zero]
  let P : Polynomial ℂ := ∏ r ∈ s.erase r₀, (Polynomial.X - Polynomial.C (r : ℂ))
  have hP := hpoly P
  have hrest : ∑ r ∈ s.erase r₀, c r * P.eval (r : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hPr : P.eval (r : ℂ) = 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_eq_zero hr (sub_self _)
    rw [hPr, mul_zero]
  rw [← Finset.add_sum_erase s _ hr₀, hrest, add_zero] at hP
  have hne : P.eval (r₀ : ℂ) ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_ne_zero_iff]
    intro r hr
    rw [Finset.mem_erase] at hr
    exact sub_ne_zero.mpr (Complex.ofReal_injective.ne hr.1.symm)
  exact (mul_eq_zero.mp hP).resolve_right hne

/-- `savageSubNonneg` and `savageSubNeg` have unequal `ℂ`-linear ranks (`𝔠 > ℵ₀`) and are
therefore not linearly isomorphic. -/
theorem savageSub_not_equiv : IsEmpty (savageSubNonneg ≃ₗ[ℂ] savageSubNeg) := by
  refine ⟨fun e ↦ ?_⟩
  let e' : (ℕ → ℂ) ≃ₗ[ℂ] (ℕ →₀ ℂ) :=
    savageSubNonnegEquiv.symm.trans (e.trans savageSubNegEquiv)
  have hrank : Module.rank ℂ (ℕ → ℂ) = Module.rank ℂ (ℕ →₀ ℂ) := e'.rank_eq
  have hle : Cardinal.continuum ≤ Module.rank ℂ (ℕ → ℂ) := by
    rw [← Cardinal.mk_real]
    exact linearIndependent_real_pow.cardinal_le_rank
  have hfin : Module.rank ℂ (ℕ →₀ ℂ) = Cardinal.aleph0 := by
    rw [rank_finsupp_self, Cardinal.lift_id, Cardinal.mk_nat]
  have hlt : Cardinal.aleph0 < Cardinal.continuum := Cardinal.aleph0_lt_continuum
  exact (hlt.trans_le (hle.trans (hrank.trans hfin).le)).false

/-- Savage's sequence space admits no fundamental decomposition. -/
theorem savageForm_nondecomposable : IsEmpty (FundamentalDecomp savageForm) :=
  uf4 savageSub_isCompl savageSubNonneg_isNeutral
    savageSubNeg_isNeutral savageSub_not_equiv

end SavageSpace

section PTIntervalSpace

open MeasureTheory

private lemma negMeasurePreserving (a : ℝ) :
    MeasurePreserving Neg.neg (volume.restrict (Set.Ioo (-a) a))
      (volume.restrict (Set.Ioo (-a) a)) := by
  have hpre : (Neg.neg ⁻¹' Set.Ioo (-a) a : Set ℝ) = Set.Ioo (-a) a := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hmap : Measure.map Neg.neg (volume : Measure ℝ) = volume := by
    have hmul : (Neg.neg : ℝ → ℝ) = ((-1 : ℝ) * ·) := by ext x; simp
    rw [hmul, Real.map_volume_mul_left (by norm_num)]
    norm_num
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume := ⟨measurable_neg, hmap⟩
  have hmp' := hmp.restrict_preimage (s := Set.Ioo (-a) a) measurableSet_Ioo
  rwa [hpre] at hmp'

private def reflectLp (a : ℝ) :
    Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a)) →ₗ[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a)) :=
  Lp.compMeasurePreservingₗ ℂ Neg.neg (negMeasurePreserving a)

private lemma reflectLp_coeFn (a : ℝ) (f : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))) :
    (reflectLp a f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-a) a)] fun x ↦ (f : ℝ → ℂ) (-x) :=
  Lp.coeFn_compMeasurePreserving f (negMeasurePreserving a)

private lemma reflectLp_involutive (a : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))) :
    reflectLp a (reflectLp a f) = f := by
  apply Lp.ext
  have h1 := reflectLp_coeFn a (reflectLp a f)
  have h2 := (negMeasurePreserving a).quasiMeasurePreserving.ae (reflectLp_coeFn a f)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1]
  have hx2' : (reflectLp a f : ℝ → ℂ) (-x) = (f : ℝ → ℂ) (-(-x)) := hx2
  rw [hx2', neg_neg]

private lemma inner_reflectLp_reflectLp (a : ℝ)
    (f g : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))) :
    ⟪reflectLp a f, reflectLp a g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hcongr : (fun x : ℝ ↦ ⟪(reflectLp a f : ℝ → ℂ) x, (reflectLp a g : ℝ → ℂ) x⟫_ℂ) =ᵐ[
      volume.restrict (Set.Ioo (-a) a)] fun x : ℝ ↦ ⟪(f : ℝ → ℂ) (-x), (g : ℝ → ℂ) (-x)⟫_ℂ := by
    filter_upwards [reflectLp_coeFn a f, reflectLp_coeFn a g] with x hfx hgx
    rw [hfx, hgx]
  rw [integral_congr_ae hcongr]
  have hmp : MeasurePreserving (⇑(MeasurableEquiv.neg ℝ))
      (volume.restrict (Set.Ioo (-a) a)) (volume.restrict (Set.Ioo (-a) a)) :=
    negMeasurePreserving a
  exact hmp.integral_comp' (fun y : ℝ ↦ ⟪(f : ℝ → ℂ) y, (g : ℝ → ℂ) y⟫_ℂ)

private lemma polyLeftFun_memLp (a : ℝ) (p : Polynomial ℂ) :
    MemLp (fun x : ℝ ↦ if x < 0 then p.eval (x : ℂ) else 0) 2
      (volume.restrict (Set.Ioo (-a) a)) := by
  have hcont : Continuous (fun x : ℝ ↦ p.eval (x : ℂ)) :=
    (Polynomial.continuous_eval₂ p (RingHom.id ℂ)).comp Complex.continuous_ofReal
  have haesm : AEStronglyMeasurable
      (fun x : ℝ ↦ if x < 0 then p.eval (x : ℂ) else 0)
      (volume.restrict (Set.Ioo (-a) a)) :=
    (hcont.measurable.ite measurableSet_Iio measurable_const).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|a|) (b := |a|)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine MemLp.of_bound haesm (max C 0) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
  split_ifs with hlt
  · have hmem : x ∈ Set.Icc (-|a|) |a| := by
      simp only [Set.mem_Ioo] at hx
      exact ⟨le_trans (neg_le_neg (le_abs_self a)) hx.1.le,
        le_trans hx.2.le (le_abs_self a)⟩
    exact le_trans (hC x hmem) (le_max_left _ _)
  · simp only [norm_zero, le_max_right]

/-- Linear embedding of `Polynomial ℂ` into `L²(-a, a)` sending `p` to `x ↦ p(x) 1_{x < 0}`. -/
def polyLeftEmbed (a : ℝ) :
    Polynomial ℂ →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a)) where
  toFun p := (polyLeftFun_memLp a p).toLp _
  map_add' p q := by
    apply Lp.ext
    have h1 := MemLp.coeFn_toLp (polyLeftFun_memLp a (p + q))
    have h2 := Lp.coeFn_add ((polyLeftFun_memLp a p).toLp _) ((polyLeftFun_memLp a q).toLp _)
    have h3 := MemLp.coeFn_toLp (polyLeftFun_memLp a p)
    have h4 := MemLp.coeFn_toLp (polyLeftFun_memLp a q)
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Pi.add_apply, hx3, hx4]
    split_ifs <;> simp [Polynomial.eval_add]
  map_smul' c p := by
    apply Lp.ext
    have h1 := MemLp.coeFn_toLp (polyLeftFun_memLp a (c • p))
    have h2 := Lp.coeFn_smul c ((polyLeftFun_memLp a p).toLp _)
    have h3 := MemLp.coeFn_toLp (polyLeftFun_memLp a p)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, RingHom.id_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3]
    split_ifs <;> simp [Polynomial.eval_smul]

theorem polyLeftEmbed_coeFn (a : ℝ) (p : Polynomial ℂ) :
    (polyLeftEmbed a p : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-a) a)]
      fun x : ℝ ↦ if x < 0 then p.eval (x : ℂ) else 0 := by
  rw [polyLeftEmbed]
  exact MemLp.coeFn_toLp (polyLeftFun_memLp a p)

/-- For `0 < a`, `polyLeftEmbed a` is injective on `Polynomial ℂ`. -/
theorem polyLeftEmbed_injective {a : ℝ} (ha : 0 < a) :
    Function.Injective (polyLeftEmbed a) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have hae : (fun x : ℝ ↦ if x < 0 then p.eval (x : ℂ) else 0) =ᵐ[
      volume.restrict (Set.Ioo (-a) a)] 0 := by
    have h1 := (polyLeftEmbed_coeFn a p).symm
    have h2 : (polyLeftEmbed a p : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-a) a)] 0 := by
      rw [hp]
      exact Lp.coeFn_zero ℂ 2 _
    exact h1.trans h2
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hae
  let bad : Set ℝ := {x : ℝ | ¬(x ∈ Set.Ioo (-a) a →
    (if x < 0 then p.eval (x : ℂ) else 0) = 0)}
  have hbad : volume bad = 0 := ae_iff.mp hae
  let rootsR : Set ℝ := (fun x : ℝ ↦ (x : ℂ)) ⁻¹' ↑p.roots.toFinset
  have hroots_fin : rootsR.Finite :=
    (Finset.finite_toSet _).preimage Complex.ofReal_injective.injOn
  have hroots_vol : volume rootsR = 0 := hroots_fin.measure_zero volume
  have hsub : Set.Ioo (-a) 0 ⊆ rootsR ∪ bad := by
    intro x hx
    by_cases hxbad : x ∈ bad
    · exact Or.inr hxbad
    · refine Or.inl ?_
      simp only [bad, Set.mem_ofPred_eq, not_not] at hxbad
      have hxIoo : x ∈ Set.Ioo (-a) a := ⟨hx.1, lt_trans hx.2 ha⟩
      have hev := hxbad hxIoo
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2))] at hev
      change (x : ℂ) ∈ ↑p.roots.toFinset
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
      exact hev
  have hzero : volume (Set.Ioo (-a) 0) = 0 :=
    measure_mono_null hsub (measure_union_null hroots_vol hbad)
  rw [Real.volume_Ioo, sub_neg_eq_add, zero_add, ENNReal.ofReal_eq_zero] at hzero
  linarith

/-- Subspace of `L²(-a, a)` consisting of polynomials on `(-a, 0)` extended by `0` on `[0, a)`. -/
def polyLeftSub (a : ℝ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))) :=
  LinearMap.range (polyLeftEmbed a)

@[simp]
theorem mem_polyLeftSub_iff {a : ℝ} {f : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))} :
    f ∈ polyLeftSub a ↔ ∃ p : Polynomial ℂ, polyLeftEmbed a p = f := by
  rw [polyLeftSub, LinearMap.mem_range]

/-- Subspace of `L²(-a, a)` consisting of classes vanishing a.e. on `(-a, 0)`. -/
def l2RightSub (a : ℝ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))) where
  carrier := {f | ∀ᵐ x ∂(volume.restrict (Set.Ioo (-a) a)), x < 0 → (f : ℝ → ℂ) x = 0}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Ioo (-a) a))] with x hx _
    exact hx
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x hadd hfx hgx hlt
    rw [hadd, Pi.add_apply, hfx hlt, hgx hlt, add_zero]
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    filter_upwards [Lp.coeFn_smul c f, hf] with x hsmul hfx hlt
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hfx hlt, mul_zero]

@[simp]
theorem mem_l2RightSub_iff {a : ℝ} {f : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))} :
    f ∈ l2RightSub a ↔
      ∀ᵐ x ∂(volume.restrict (Set.Ioo (-a) a)), x < 0 → (f : ℝ → ℂ) x = 0 := by
  rw [l2RightSub]
  rfl

/-- Direct-sum ambient space on `(-a, a)` of polynomials on `(-a, 0)` and `L²(0, a)`. -/
def polyL2Space (a : ℝ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))) :=
  polyLeftSub a ⊔ l2RightSub a

theorem polyL2Space_def (a : ℝ) :
    polyL2Space a = polyLeftSub a ⊔ l2RightSub a := by
  rw [polyL2Space]

private lemma disjoint_polyLeftSub_l2RightSub (a : ℝ) :
    Disjoint (polyLeftSub a) (l2RightSub a) := by
  rw [Submodule.disjoint_def]
  intro f hf1 hf2
  rw [mem_polyLeftSub_iff] at hf1
  rw [mem_l2RightSub_iff] at hf2
  rcases hf1 with ⟨p, rfl⟩
  apply Lp.ext
  filter_upwards [polyLeftEmbed_coeFn a p, hf2,
    Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Ioo (-a) a))] with x h1 h2 h0
  rw [h0, Pi.zero_apply]
  by_cases hlt : x < 0
  · exact h2 hlt
  · rw [h1, ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h))]

/-- The $\mathcal{PT}$ indefinite sesquilinear form
`[f, g] = ∫ x in Set.Ioo (-a) a, starRingEnd ℂ (f (-x)) * g x` on `polyL2Space a`. -/
def ptIntervalForm (a : ℝ) : polyL2Space a →ₗ⋆[ℂ] polyL2Space a →ₗ[ℂ] ℂ where
  toFun f := (innerSL ℂ (reflectLp a f.1)).toLinearMap.comp (polyL2Space a).subtype
  map_add' f₁ f₂ := by
    ext g
    change ⟪reflectLp a (f₁.1 + f₂.1), g.1⟫_ℂ =
      ⟪reflectLp a f₁.1, g.1⟫_ℂ + ⟪reflectLp a f₂.1, g.1⟫_ℂ
    rw [map_add, inner_add_left]
  map_smul' c f := by
    ext g
    change ⟪reflectLp a (c • f.1), g.1⟫_ℂ = starRingEnd ℂ c * ⟪reflectLp a f.1, g.1⟫_ℂ
    rw [map_smul, inner_smul_left]

private lemma ptIntervalForm_apply_inner (a : ℝ) (f g : polyL2Space a) :
    ptIntervalForm a f g = ⟪reflectLp a f.1, g.1⟫_ℂ := by
  rw [ptIntervalForm]
  rfl

theorem ptIntervalForm_apply (a : ℝ) (f g : polyL2Space a) :
    ptIntervalForm a f g =
      ∫ x in Set.Ioo (-a) a, starRingEnd ℂ ((f.1 : ℝ → ℂ) (-x)) * (g.1 : ℝ → ℂ) x := by
  rw [ptIntervalForm_apply_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [reflectLp_coeFn a f.1] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

/-- The $\mathcal{PT}$ form `ptIntervalForm a` is Hermitian symmetric. -/
theorem ptIntervalForm_isSymm (a : ℝ) : (ptIntervalForm a).IsSymm := by
  refine ⟨fun f g ↦ ?_⟩
  rw [ptIntervalForm_apply_inner, ptIntervalForm_apply_inner]
  rw [inner_conj_symm]
  conv_lhs => rw [← reflectLp_involutive a g.1]
  exact inner_reflectLp_reflectLp a (reflectLp a g.1) f.1

/-- Submodule of `polyL2Space a` consisting of polynomials supported on `(-a, 0)`. -/
def polyLeftInSpace (a : ℝ) : Submodule ℂ (polyL2Space a) :=
  (polyLeftSub a).comap (polyL2Space a).subtype

/-- Submodule of `polyL2Space a` consisting of `L²(0, a)` functions supported on `(0, a)`. -/
def l2RightInSpace (a : ℝ) : Submodule ℂ (polyL2Space a) :=
  (l2RightSub a).comap (polyL2Space a).subtype

@[simp]
theorem mem_polyLeftInSpace_iff {a : ℝ} {f : polyL2Space a} :
    f ∈ polyLeftInSpace a ↔ f.1 ∈ polyLeftSub a := Iff.rfl

@[simp]
theorem mem_l2RightInSpace_iff {a : ℝ} {f : polyL2Space a} :
    f ∈ l2RightInSpace a ↔ f.1 ∈ l2RightSub a := Iff.rfl

/-- `polyLeftInSpace a` and `l2RightInSpace a` form a direct-sum complement in `polyL2Space a`. -/
theorem ptInterval_isCompl (a : ℝ) :
    IsCompl (polyLeftInSpace a) (l2RightInSpace a) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro f ⟨hf1, hf2⟩
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp (disjoint_polyLeftSub_l2RightSub a)) f.1 hf1 hf2
  · rw [codisjoint_iff, eq_top_iff]
    intro f _
    have hmem : f.1 ∈ polyLeftSub a ⊔ l2RightSub a := f.2
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨f₁, hf1, f₂, hf2, hsum⟩
    let g₁ : polyL2Space a := ⟨f₁, Submodule.mem_sup_left hf1⟩
    let g₂ : polyL2Space a := ⟨f₂, Submodule.mem_sup_right hf2⟩
    have hg : g₁ + g₂ = f := Subtype.ext hsum
    rw [← hg]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hf1) (Submodule.mem_sup_right hf2)

private lemma reflectLp_polyLeft_mem_l2Right (a : ℝ)
    {f : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))} (hf : f ∈ polyLeftSub a) :
    reflectLp a f ∈ l2RightSub a := by
  rw [mem_polyLeftSub_iff] at hf
  rcases hf with ⟨p, rfl⟩
  rw [mem_l2RightSub_iff]
  have h1 := reflectLp_coeFn a (polyLeftEmbed a p)
  have h2 := (negMeasurePreserving a).quasiMeasurePreserving.ae (polyLeftEmbed_coeFn a p)
  filter_upwards [h1, h2] with x hx1 hx2 hlt
  rw [hx1]
  have hx2' : (polyLeftEmbed a p : ℝ → ℂ) (-x) = if -x < 0 then p.eval ((-x : ℝ) : ℂ) else 0 :=
    hx2
  rw [hx2']
  exact ite_eq_right_iff.mpr fun hneg ↦ False.elim (by linarith)

private lemma inner_reflectLp_eq_zero_of_mem_polyLeft (a : ℝ)
    {f g : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))}
    (hf : f ∈ polyLeftSub a) (hg : g ∈ polyLeftSub a) :
    ⟪reflectLp a f, g⟫_ℂ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  have hrf : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-a) a)), x < 0 → (reflectLp a f : ℝ → ℂ) x = 0 :=
    mem_l2RightSub_iff.mp (reflectLp_polyLeft_mem_l2Right a hf)
  rw [mem_polyLeftSub_iff] at hg
  rcases hg with ⟨q, rfl⟩
  filter_upwards [hrf, polyLeftEmbed_coeFn a q] with x hfx hgx
  change ⟪(reflectLp a f : ℝ → ℂ) x, (polyLeftEmbed a q : ℝ → ℂ) x⟫_ℂ = 0
  by_cases hlt : x < 0
  · rw [hfx hlt, inner_zero_left]
  · rw [hgx, ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h)), inner_zero_right]

private lemma inner_reflectLp_eq_zero_of_mem_l2Right (a : ℝ)
    {f g : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))}
    (hf : f ∈ l2RightSub a) (hg : g ∈ l2RightSub a) :
    ⟪reflectLp a f, g⟫_ℂ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  have hf_neg : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-a) a)), -x < 0 → (f : ℝ → ℂ) (-x) = 0 :=
    (negMeasurePreserving a).quasiMeasurePreserving.ae (mem_l2RightSub_iff.mp hf)
  have hne0 : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-a) a)), x ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp
  filter_upwards [reflectLp_coeFn a f, hf_neg, mem_l2RightSub_iff.mp hg, hne0] with
      x hrx hfx hgx hx0
  change ⟪(reflectLp a f : ℝ → ℂ) x, (g : ℝ → ℂ) x⟫_ℂ = 0
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · rw [hgx hlt, inner_zero_right]
  · rw [hrx, hfx (by linarith), inner_zero_left]

/-- `polyLeftInSpace a` is neutral with respect to `ptIntervalForm a`. -/
theorem polyLeftInSpace_isNeutral (a : ℝ) :
    IsNeutralSubspace (ptIntervalForm a) (polyLeftInSpace a) := by
  rw [isNeutralSubspace_iff]
  intro f hf
  rw [ptIntervalForm_apply_inner]
  exact inner_reflectLp_eq_zero_of_mem_polyLeft a hf hf

/-- `l2RightInSpace a` is neutral with respect to `ptIntervalForm a`. -/
theorem l2RightInSpace_isNeutral (a : ℝ) :
    IsNeutralSubspace (ptIntervalForm a) (l2RightInSpace a) := by
  rw [isNeutralSubspace_iff]
  intro f hf
  rw [ptIntervalForm_apply_inner]
  exact inner_reflectLp_eq_zero_of_mem_l2Right a hf hf

private lemma restrict_Ioo_measure_ne_top (a s t : ℝ) :
    (volume.restrict (Set.Ioo (-a) a)) (Set.Ioo s t) ≠ ⊤ := by
  rw [Measure.restrict_apply measurableSet_Ioo]
  exact ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.inter_subset_left)

private lemma indicator_Ioo_mem_l2Right (a t : ℝ) :
    indicatorConstLp 2 (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 t))
        (restrict_Ioo_measure_ne_top a 0 t) (1 : ℂ) ∈
      l2RightSub a := by
  rw [mem_l2RightSub_iff]
  filter_upwards [indicatorConstLp_coeFn (s := Set.Ioo 0 t) (c := (1 : ℂ))] with x hx hlt
  rw [hx, Set.indicator_of_notMem]
  intro hxmem
  exact absurd (lt_trans hlt hxmem.1) (lt_irrefl x)

/-- For `0 < a`, the $\mathcal{PT}$ sesquilinear form on `polyL2Space a` is indefinite. -/
theorem ptIntervalForm_isIndefinite {a : ℝ} (ha : 0 < a) :
    IsIndefiniteForm (ptIntervalForm a) := by
  rw [isIndefiniteForm_iff]
  let f₁Lp := polyLeftEmbed a 1
  have hf₁mem : f₁Lp ∈ polyLeftSub a := ⟨1, rfl⟩
  let f₁ : polyL2Space a := ⟨f₁Lp, Submodule.mem_sup_left hf₁mem⟩
  let g₂Lp : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a)) :=
    indicatorConstLp 2 (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 a))
      (restrict_Ioo_measure_ne_top a 0 a) (1 : ℂ)
  have hg₂mem : g₂Lp ∈ l2RightSub a := indicator_Ioo_mem_l2Right a a
  let g₂ : polyL2Space a := ⟨g₂Lp, Submodule.mem_sup_right hg₂mem⟩
  have h11 : ptIntervalForm a f₁ f₁ = 0 :=
    (isNeutralSubspace_iff.mp (polyLeftInSpace_isNeutral a)) f₁ hf₁mem
  have h22 : ptIntervalForm a g₂ g₂ = 0 :=
    (isNeutralSubspace_iff.mp (l2RightInSpace_isNeutral a)) g₂ hg₂mem
  have h12 : ptIntervalForm a f₁ g₂ = (a : ℂ) := by
    rw [ptIntervalForm_apply]
    have hmp := (negMeasurePreserving a).quasiMeasurePreserving.ae (polyLeftEmbed_coeFn a 1)
    have hcongr : (fun x : ℝ ↦ starRingEnd ℂ ((f₁.1 : ℝ → ℂ) (-x)) * (g₂.1 : ℝ → ℂ) x) =ᵐ[
        volume.restrict (Set.Ioo (-a) a)]
        (Set.Ioo 0 a).indicator (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [hmp,
        indicatorConstLp_coeFn (s := Set.Ioo 0 a) (c := (1 : ℂ))] with x hx1 hx2
      have hx1' : (f₁Lp : ℝ → ℂ) (-x) = if -x < 0 then (1 : ℂ) else 0 := by
        simpa [f₁Lp] using hx1
      change starRingEnd ℂ ((f₁Lp : ℝ → ℂ) (-x)) * (g₂Lp : ℝ → ℂ) x =
        (Set.Ioo 0 a).indicator (fun _ ↦ (1 : ℂ)) x
      rw [hx1', hx2]
      by_cases hxmem : x ∈ Set.Ioo 0 a
      · have hneg : -x < 0 := by linarith [hxmem.1]
        rw [Set.indicator_of_mem hxmem, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hneg))]
        simp
      · rw [Set.indicator_of_notMem hxmem, mul_zero]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioo, setIntegral_const,
      Complex.real_smul, mul_one]
    have hvol : (volume.restrict (Set.Ioo (-a) a)).real (Set.Ioo 0 a) = a := by
      rw [Measure.real, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left (by linarith)),
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.le]
    rw [hvol]
  have h21 : ptIntervalForm a g₂ f₁ = (a : ℂ) := by
    have hsym := (ptIntervalForm_isSymm a).eq f₁ g₂
    rw [h12] at hsym
    simp only [Complex.conj_ofReal] at hsym
    exact hsym.symm
  refine ⟨⟨f₁ + g₂, ?_⟩, ⟨f₁ - g₂, ?_⟩⟩
  · rw [mem_posVecSet_iff]
    have hval : ptIntervalForm a (f₁ + g₂) (f₁ + g₂) = ((2 * a : ℝ) : ℂ) := by
      simp only [map_add, LinearMap.add_apply, h11, h12, h21, h22]
      push_cast
      ring
    rw [hval, Complex.ofReal_re]
    linarith
  · rw [mem_negVecSet_iff]
    have hval : ptIntervalForm a (f₁ - g₂) (f₁ - g₂) = ((-(2 * a) : ℝ) : ℂ) := by
      simp only [map_sub, LinearMap.sub_apply, h11, h12, h21, h22]
      push_cast
      ring
    rw [hval, Complex.ofReal_re]
    linarith

private lemma l2Right_inner_restrict_eq {a : ℝ}
    {f : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))} (hf : f ∈ l2RightSub a)
    (v : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))) :
    ⟪f, v⟫_ℂ =
      ⟪LpToLpRestrictCLM ℝ ℂ ℂ (volume.restrict (Set.Ioo (-a) a)) 2 (Set.Ioo 0 a) f,
        LpToLpRestrictCLM ℝ ℂ ℂ (volume.restrict (Set.Ioo (-a) a)) 2 (Set.Ioo 0 a) v⟫_ℂ := by
  let μa := volume.restrict (Set.Ioo (-a) a)
  let R := LpToLpRestrictCLM ℝ ℂ ℂ μa 2 (Set.Ioo 0 a)
  rw [L2.inner_def, L2.inner_def]
  have hcongr_pos : (fun x : ℝ ↦ ⟪(R f : ℝ → ℂ) x, (R v : ℝ → ℂ) x⟫_ℂ) =ᵐ[
      μa.restrict (Set.Ioo 0 a)] fun x : ℝ ↦ ⟪(f : ℝ → ℂ) x, (v : ℝ → ℂ) x⟫_ℂ := by
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ (Set.Ioo 0 a) f,
      LpToLpRestrictCLM_coeFn ℂ (Set.Ioo 0 a) v] with x hfx hvx
    rw [hfx, hvx]
  rw [integral_congr_ae hcongr_pos]
  conv_rhs => rw [← integral_indicator (μ := μa) measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hmem : ∀ᵐ x ∂μa, x ∈ Set.Ioo (-a) a := ae_restrict_mem measurableSet_Ioo
  have hne0 : ∀ᵐ x ∂μa, x ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp
  filter_upwards [mem_l2RightSub_iff.mp hf, hmem, hne0] with x hfx hxIoo hx0
  by_cases hxpos : x ∈ Set.Ioo 0 a
  · rw [Set.indicator_of_mem hxpos]
  · rw [Set.indicator_of_notMem hxpos]
    have hlt : x < 0 := by
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hxpos hxIoo
      rcases hxpos with hle | hge
      · exact lt_of_le_of_ne hle hx0
      · exact False.elim (not_lt.mpr hge hxIoo.2)
    rw [hfx hlt, inner_zero_left]

private lemma poly_approx_bound_on_Ioo {a : ℝ} (ψ : BoundedContinuousFunction ℝ ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Polynomial ℂ, ∀ x ∈ Set.Ioo 0 a, ‖q.eval (-x : ℂ) - ψ x‖ ≤ ε := by
  let ψRe : C(Set.Icc 0 a, ℝ) :=
    ⟨fun x ↦ (ψ x.1).re, Complex.continuous_re.comp (ψ.continuous.comp continuous_subtype_val)⟩
  let ψIm : C(Set.Icc 0 a, ℝ) :=
    ⟨fun x ↦ (ψ x.1).im, Complex.continuous_im.comp (ψ.continuous.comp continuous_subtype_val)⟩
  have htop := polynomialFunctions_closure_eq_top 0 a
  have hRe_cl : ψRe ∈ closure (polynomialFunctions (Set.Icc 0 a) : Set C(Set.Icc 0 a, ℝ)) := by
    change ψRe ∈ (polynomialFunctions (Set.Icc 0 a)).topologicalClosure
    rw [htop]
    trivial
  have hIm_cl : ψIm ∈ closure (polynomialFunctions (Set.Icc 0 a) : Set C(Set.Icc 0 a, ℝ)) := by
    change ψIm ∈ (polynomialFunctions (Set.Icc 0 a)).topologicalClosure
    rw [htop]
    trivial
  obtain ⟨p₁, hp₁_mem, hp₁_dist⟩ := Metric.mem_closure_iff.mp hRe_cl (ε / 2) (half_pos hε)
  obtain ⟨p₂, hp₂_mem, hp₂_dist⟩ := Metric.mem_closure_iff.mp hIm_cl (ε / 2) (half_pos hε)
  have hp₁_rng : p₁ ∈ Set.range ⇑(Polynomial.toContinuousMapOnAlgHom (Set.Icc 0 a)) := by
    rw [← polynomialFunctions_coe]
    exact hp₁_mem
  have hp₂_rng : p₂ ∈ Set.range ⇑(Polynomial.toContinuousMapOnAlgHom (Set.Icc 0 a)) := by
    rw [← polynomialFunctions_coe]
    exact hp₂_mem
  obtain ⟨P₁, hP₁⟩ := hp₁_rng
  obtain ⟨P₂, hP₂⟩ := hp₂_rng
  refine ⟨(P₁.comp (-Polynomial.X)).map (algebraMap ℝ ℂ) +
      Polynomial.C Complex.I * (P₂.comp (-Polynomial.X)).map (algebraMap ℝ ℂ), fun x hx ↦ ?_⟩
  have hxicc : x ∈ Set.Icc 0 a := ⟨hx.1.le, hx.2.le⟩
  let x' : Set.Icc 0 a := ⟨x, hxicc⟩
  have hd1 : dist (p₁ x') (ψRe x') ≤ dist p₁ ψRe :=
    ContinuousMap.dist_apply_le_dist x'
  have hd2 : dist (p₂ x') (ψIm x') ≤ dist p₂ ψIm :=
    ContinuousMap.dist_apply_le_dist x'
  have hp1_val : p₁ x' = P₁.eval x := by
    rw [← hP₁, Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_apply]
    simp [x']
  have hp2_val : p₂ x' = P₂.eval x := by
    rw [← hP₂, Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_apply]
    simp [x']
  have hq_val : ((P₁.comp (-Polynomial.X)).map (algebraMap ℝ ℂ) +
      Polynomial.C Complex.I * (P₂.comp (-Polynomial.X)).map (algebraMap ℝ ℂ)).eval (-x : ℂ) =
      ((P₁.eval x : ℝ) : ℂ) + Complex.I * ((P₂.eval x : ℝ) : ℂ) := by
    have hnegx : (-x : ℂ) = algebraMap ℝ ℂ (-x) := by simp
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hnegx,
      Polynomial.eval_map_apply, Polynomial.eval_map_apply, Polynomial.eval_comp,
      Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg,
      Complex.coe_algebraMap]
  rw [hq_val]
  have hsplit : ((P₁.eval x : ℝ) : ℂ) + Complex.I * ((P₂.eval x : ℝ) : ℂ) - ψ x =
      ((P₁.eval x - (ψ x).re : ℝ) : ℂ) + Complex.I * ((P₂.eval x - (ψ x).im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.I_re, Complex.I_im]
  rw [hsplit]
  have htri := norm_add_le ((P₁.eval x - (ψ x).re : ℝ) : ℂ)
    (Complex.I * ((P₂.eval x - (ψ x).im : ℝ) : ℂ))
  rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at htri
  have he1 : ‖P₁.eval x - (ψ x).re‖ < ε / 2 := by
    simpa [Real.dist_eq, hp1_val, ψRe, x'] using
      lt_of_le_of_lt hd1 (by rwa [dist_comm] at hp₁_dist)
  have he2 : ‖P₂.eval x - (ψ x).im‖ < ε / 2 := by
    simpa [Real.dist_eq, hp2_val, ψIm, x'] using
      lt_of_le_of_lt hd2 (by rwa [dist_comm] at hp₂_dist)
  linarith

private lemma l2Right_eq_zero_of_ortho_poly {a : ℝ} (ha : 0 < a)
    {f : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))} (hf : f ∈ l2RightSub a)
    (hortho : ∀ q : Polynomial ℂ, ⟪f, reflectLp a (polyLeftEmbed a q)⟫_ℂ = 0) :
    f = 0 := by
  let μa := volume.restrict (Set.Ioo (-a) a)
  let ν := μa.restrict (Set.Ioo 0 a)
  have hν_eq : ν = volume.restrict (Set.Ioo 0 a) := by
    dsimp [ν, μa]
    rw [Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left (by linarith))]
  have hfin_ν : IsFiniteMeasure ν := by rw [hν_eq]; infer_instance
  have hreg_ν : ν.WeaklyRegular := by rw [hν_eq]; infer_instance
  let R := LpToLpRestrictCLM ℝ ℂ ℂ μa 2 (Set.Ioo 0 a)
  let fPos : Lp ℂ 2 ν := R f
  have hq_ortho : ∀ q : Polynomial ℂ, ⟪fPos, R (reflectLp a (polyLeftEmbed a q))⟫_ℂ = 0 := by
    intro q
    rw [← l2Right_inner_restrict_eq hf (reflectLp a (polyLeftEmbed a q))]
    exact hortho q
  have hψ_ortho : ∀ ψ : BoundedContinuousFunction ℝ ℂ,
      ⟪fPos, BoundedContinuousFunction.toLp 2 ν ℂ ψ⟫_ℂ = 0 := by
    intro ψ
    let ψLp := BoundedContinuousFunction.toLp 2 ν ℂ ψ
    by_contra hne
    have hpos_norm : 0 < ‖⟪fPos, ψLp⟫_ℂ‖ := norm_pos_iff.mpr hne
    set M : ℝ := ‖fPos‖ * ((ν.real Set.univ) ^ (2 : ℝ)⁻¹) + 1
    have hM : 0 < M := by positivity
    set ε : ℝ := ‖⟪fPos, ψLp⟫_ℂ‖ / (2 * M)
    have hε : 0 < ε := div_pos hpos_norm (by positivity)
    obtain ⟨q, hq⟩ := poly_approx_bound_on_Ioo ψ hε
    let qLp : Lp ℂ 2 ν := R (reflectLp a (polyLeftEmbed a q))
    have hq_ae : (qLp : ℝ → ℂ) =ᵐ[ν] fun x ↦ if 0 < x then q.eval (-x : ℂ) else 0 := by
      have h1 := LpToLpRestrictCLM_coeFn ℂ (Set.Ioo 0 a) (reflectLp a (polyLeftEmbed a q))
      have h2 := ae_mono (Measure.restrict_le_self : ν ≤ μa)
        (reflectLp_coeFn a (polyLeftEmbed a q))
      have h3 := ae_mono (Measure.restrict_le_self : ν ≤ μa)
        ((negMeasurePreserving a).quasiMeasurePreserving.ae (polyLeftEmbed_coeFn a q))
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      rw [hx1, hx2]
      have hx3' : (polyLeftEmbed a q : ℝ → ℂ) (-x) =
          if -x < 0 then q.eval ((-x : ℝ) : ℂ) else 0 := hx3
      rw [hx3']
      by_cases h0 : 0 < x
      · have hneg : -x < 0 := by linarith
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hneg))]
        simp
      · have hneg : ¬(-x < 0) := by linarith
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg h))]
    have hdiff_bound : ∀ᵐ x ∂ν, ‖((qLp - ψLp : Lp ℂ 2 ν) : ℝ → ℂ) x‖ ≤ ε := by
      have hsub := Lp.coeFn_sub qLp ψLp
      have hψ := BoundedContinuousFunction.coeFn_toLp 2 ν ℂ ψ
      have hIoo : ∀ᵐ x ∂ν, x ∈ Set.Ioo 0 a := ae_restrict_mem measurableSet_Ioo
      filter_upwards [hsub, hq_ae, hψ, hIoo] with x hxsub hxq hxψ hxIoo
      rw [hxsub, Pi.sub_apply, hxq, hxψ, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxIoo.1))]
      exact hq x hxIoo
    have hnorm_diff : ‖qLp - ψLp‖ ≤ (ν.real Set.univ) ^ (2 : ℝ)⁻¹ * ε := by
      rw [Lp.norm_def]
      have hel :=
        eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable (qLp - ψLp)) hdiff_bound
      have hel_real := ENNReal.toReal_mono (by finiteness) hel
      simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal hε.le]
        using hel_real
    have hinner_le : ‖⟪fPos, ψLp⟫_ℂ‖ ≤ ‖fPos‖ * ((ν.real Set.univ) ^ (2 : ℝ)⁻¹ * ε) := by
      have hsub_eq : ⟪fPos, ψLp⟫_ℂ = ⟪fPos, ψLp - qLp⟫_ℂ := by
        rw [inner_sub_right, hq_ortho q, sub_zero]
      rw [hsub_eq]
      calc ‖⟪fPos, ψLp - qLp⟫_ℂ‖
          ≤ ‖fPos‖ * ‖ψLp - qLp‖ := norm_inner_le_norm fPos (ψLp - qLp)
        _ = ‖fPos‖ * ‖qLp - ψLp‖ := by rw [norm_sub_rev]
        _ ≤ ‖fPos‖ * ((ν.real Set.univ) ^ (2 : ℝ)⁻¹ * ε) :=
            mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg _)
    have hlt_half : ‖fPos‖ * ((ν.real Set.univ) ^ (2 : ℝ)⁻¹ * ε) < ‖⟪fPos, ψLp⟫_ℂ‖ := by
      have h1 : ‖fPos‖ * (ν.real Set.univ) ^ (2 : ℝ)⁻¹ < M := by dsimp [M]; linarith
      calc ‖fPos‖ * ((ν.real Set.univ) ^ (2 : ℝ)⁻¹ * ε)
          = (‖fPos‖ * (ν.real Set.univ) ^ (2 : ℝ)⁻¹) * ε := by ring
        _ ≤ M * ε := mul_le_mul_of_nonneg_right h1.le hε.le
        _ = ‖⟪fPos, ψLp⟫_ℂ‖ / 2 := by
            dsimp [ε]
            field_simp
        _ < ‖⟪fPos, ψLp⟫_ℂ‖ := half_lt_self hpos_norm
    exact absurd (lt_of_le_of_lt hinner_le hlt_half) (lt_irrefl _)
  have hdense : DenseRange (BoundedContinuousFunction.toLp 2 ν ℂ) :=
    BoundedContinuousFunction.toLp_denseRange ℂ ν ℂ (by norm_num)
  have hfPos_zero : fPos = 0 := by
    have hcont : Continuous (fun h : Lp ℂ 2 ν ↦ ⟪fPos, h⟫_ℂ) :=
      continuous_const.inner continuous_id
    have hzero : ⟪fPos, fPos⟫_ℂ = 0 :=
      hdense.induction_on (p := fun h : Lp ℂ 2 ν ↦ ⟪fPos, h⟫_ℂ = 0) fPos
        (isClosed_eq hcont continuous_const) hψ_ortho
    exact inner_self_eq_zero.mp hzero
  apply Lp.ext
  have h1 : (fPos : ℝ → ℂ) =ᵐ[ν] (f : ℝ → ℂ) := LpToLpRestrictCLM_coeFn ℂ (Set.Ioo 0 a) f
  have h2 : (fPos : ℝ → ℂ) =ᵐ[ν] 0 := by rw [hfPos_zero]; exact Lp.coeFn_zero ℂ 2 ν
  have hzero_pos : ∀ᵐ x ∂μa, x ∈ Set.Ioo 0 a → (f : ℝ → ℂ) x = 0 := by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    exact h1.symm.trans h2
  have hmem : ∀ᵐ x ∂μa, x ∈ Set.Ioo (-a) a := ae_restrict_mem measurableSet_Ioo
  have hne0 : ∀ᵐ x ∂μa, x ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp
  filter_upwards [mem_l2RightSub_iff.mp hf, hzero_pos, hmem, hne0, Lp.coeFn_zero ℂ 2 μa] with
      x hfx hpos hxIoo hx0 h0
  rw [h0, Pi.zero_apply]
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · exact hfx hlt
  · exact hpos ⟨hgt, hxIoo.2⟩

/-- For `0 < a`, the $\mathcal{PT}$ sesquilinear form on `polyL2Space a` is non-degenerate. -/
theorem ptIntervalForm_isNondegenerate {a : ℝ} (ha : 0 < a) :
    IsNondegenerateForm (ptIntervalForm a) := by
  rw [isNondegenerateForm_def]
  intro f hf
  have hcompl := ptInterval_isCompl a
  have hmem : f ∈ polyLeftInSpace a ⊔ l2RightInSpace a := by
    rw [hcompl.codisjoint.eq_top]
    trivial
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨f₁, hf₁, f₂, hf₂, hsum⟩
  have hrf₁_mem : reflectLp a f₁.1 ∈ l2RightSub a := reflectLp_polyLeft_mem_l2Right a hf₁
  let g₁ : polyL2Space a := ⟨reflectLp a f₁.1, Submodule.mem_sup_right hrf₁_mem⟩
  have hf₁_zero : f₁ = 0 := by
    have h0 := hf g₁
    rw [← hsum, map_add, LinearMap.add_apply, ptIntervalForm_apply_inner,
      ptIntervalForm_apply_inner] at h0
    have h2 : ⟪reflectLp a f₂.1, reflectLp a f₁.1⟫_ℂ = 0 :=
      inner_reflectLp_eq_zero_of_mem_l2Right a hf₂ hrf₁_mem
    rw [h2, add_zero, inner_self_eq_zero] at h0
    apply Subtype.ext
    have hinv := congrArg (reflectLp a) h0
    rwa [reflectLp_involutive, map_zero] at hinv
  rw [hf₁_zero, zero_add] at hsum
  rw [← hsum]
  apply Subtype.ext
  refine l2Right_eq_zero_of_ortho_poly ha hf₂ fun q ↦ ?_
  have hq := hf ⟨polyLeftEmbed a q, Submodule.mem_sup_left ⟨q, rfl⟩⟩
  rw [← hsum, ptIntervalForm_apply_inner] at hq
  have heq : ⟪f₂.1, reflectLp a (polyLeftEmbed a q)⟫_ℂ =
      ⟪reflectLp a f₂.1, polyLeftEmbed a q⟫_ℂ := by
    rw [← inner_reflectLp_reflectLp a f₂.1 (reflectLp a (polyLeftEmbed a q)),
      reflectLp_involutive]
  rw [heq]
  exact hq

/-- Linear equivalence `polyLeftInSpace a ≃ₗ[ℂ] Polynomial ℂ` for `0 < a`. -/
def polyLeftInSpaceEquiv {a : ℝ} (ha : 0 < a) :
    polyLeftInSpace a ≃ₗ[ℂ] Polynomial ℂ :=
  (Submodule.comapSubtypeEquivOfLe (le_sup_left : polyLeftSub a ≤ polyL2Space a)).trans
    (LinearEquiv.ofInjective (polyLeftEmbed a) (polyLeftEmbed_injective ha)).symm

private lemma lp_coeFn_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]

private lemma l2Right_indicator_linearIndependent (a : ℝ) :
    LinearIndependent ℂ (fun t : Set.Ioo (0 : ℝ) a ↦
      (⟨⟨indicatorConstLp 2 (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 t.1))
          (restrict_Ioo_measure_ne_top a 0 t.1) (1 : ℂ),
        Submodule.mem_sup_right (indicator_Ioo_mem_l2Right a t.1)⟩,
        indicator_Ioo_mem_l2Right a t.1⟩ : l2RightInSpace a)) := by
  classical
  let χ : Set.Ioo (0 : ℝ) a → Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a)) := fun t ↦
    indicatorConstLp 2 (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 t.1))
      (restrict_Ioo_measure_ne_top a 0 t.1) (1 : ℂ)
  rw [linearIndependent_iff']
  intro s c hsum
  by_contra hne
  push Not at hne
  rcases hne with ⟨u_any, _, _⟩
  let s₀ : Finset (Set.Ioo (0 : ℝ) a) := s.filter (fun t ↦ c t ≠ 0)
  have hs₀ : s₀.Nonempty := by
    refine ⟨u_any, Finset.mem_filter.mpr ⟨‹u_any ∈ s›, ‹c u_any ≠ 0›⟩⟩
  let vals : Finset ℝ := s₀.image Subtype.val
  have hvals : vals.Nonempty := hs₀.image _
  let t₀ : ℝ := vals.max' hvals
  have ht₀_mem : t₀ ∈ vals := Finset.max'_mem vals hvals
  obtain ⟨u₀, hu₀_mem, hu₀_val⟩ := Finset.mem_image.mp ht₀_mem
  have hu₀_s : u₀ ∈ s := (Finset.mem_filter.mp hu₀_mem).1
  have hcu₀ : c u₀ ≠ 0 := (Finset.mem_filter.mp hu₀_mem).2
  let rest : Finset ℝ := vals.erase t₀
  let t₁ : ℝ := if hrest : rest.Nonempty then rest.max' hrest else 0
  have ht₁_nonneg : 0 ≤ t₁ := by
    dsimp [t₁]
    split_ifs with hrest
    · obtain ⟨v, hv_mem, hv_val⟩ := Finset.mem_image.mp
        (Finset.mem_of_mem_erase (Finset.max'_mem rest hrest))
      linarith [v.2.1]
    · exact le_rfl
  have ht₁_lt_t₀ : t₁ < t₀ := by
    dsimp [t₁]
    split_ifs with hrest
    · have hmem := Finset.max'_mem rest hrest
      have hne_t₀ : rest.max' hrest ≠ t₀ := (Finset.mem_erase.mp hmem).1
      have hle_t₀ : rest.max' hrest ≤ t₀ := Finset.le_max' vals _ (Finset.mem_of_mem_erase hmem)
      exact lt_of_le_of_ne hle_t₀ hne_t₀
    · rw [← hu₀_val]
      exact u₀.2.1
  have hsum_lp : ∑ t ∈ s, c t • χ t = 0 := by
    have h := congrArg (fun z : l2RightInSpace a ↦ z.1.1) hsum
    simpa [χ, Submodule.coe_sum, SetLike.val_smul] using h
  have hsum_ae : (fun x : ℝ ↦ ∑ t ∈ s, c t * ((χ t : ℝ → ℂ) x)) =ᵐ[
      volume.restrict (Set.Ioo (-a) a)] 0 := by
    have h1 := lp_coeFn_sum s (fun t ↦ c t • χ t)
    have h2 : ((∑ t ∈ s, c t • χ t : Lp ℂ 2 (volume.restrict (Set.Ioo (-a) a))) : ℝ → ℂ) =ᵐ[
        volume.restrict (Set.Ioo (-a) a)] 0 := by
      rw [hsum_lp]
      exact Lp.coeFn_zero ℂ 2 _
    have hsmul : ∀ t ∈ s, ((c t • χ t : Lp ℂ 2 _) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-a) a)]
        fun x ↦ c t * (χ t : ℝ → ℂ) x := by
      intro t _
      filter_upwards [Lp.coeFn_smul (c t) (χ t)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    have hall := (Filter.eventually_all_finset s).mpr hsmul
    filter_upwards [h1, h2, hall] with x hx1 hx2 hxs
    have hsum_pts : (∑ t ∈ s, c t * (χ t : ℝ → ℂ) x) =
        ∑ t ∈ s, ((c t • χ t : Lp ℂ 2 _) : ℝ → ℂ) x :=
      Finset.sum_congr rfl fun t ht ↦ (hxs t ht).symm
    rw [hsum_pts, ← hx1, hx2, Pi.zero_apply]
  have hind_all : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-a) a)), ∀ t ∈ s,
      (χ t : ℝ → ℂ) x = (Set.Ioo 0 t.1).indicator (fun _ ↦ (1 : ℂ)) x := by
    refine (Filter.eventually_all_finset s).mpr fun t _ ↦ ?_
    exact indicatorConstLp_coeFn (s := Set.Ioo 0 t.1) (c := (1 : ℂ))
  have hzero_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-a) a)),
      (∑ t ∈ s, c t * (Set.Ioo 0 t.1).indicator (fun _ ↦ (1 : ℂ)) x) = 0 := by
    filter_upwards [hsum_ae, hind_all] with x hsum_x hind_x
    calc (∑ t ∈ s, c t * (Set.Ioo 0 t.1).indicator (fun _ ↦ (1 : ℂ)) x)
        = ∑ t ∈ s, c t * (χ t : ℝ → ℂ) x := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [hind_x t ht]
      _ = 0 := hsum_x
  have hIoo_sub : Set.Ioo t₁ t₀ ⊆ Set.Ioo (-a) a := by
    intro x hx
    exact ⟨by linarith [hx.1, u₀.2.1, u₀.2.2], by linarith [hx.2, u₀.2.2]⟩
  have hpos_vol : (volume.restrict (Set.Ioo (-a) a)) (Set.Ioo t₁ t₀) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hIoo_sub,
      Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hex : ∃ x ∈ Set.Ioo t₁ t₀,
      (∑ t ∈ s, c t * (Set.Ioo 0 t.1).indicator (fun _ ↦ (1 : ℂ)) x) = 0 := by
    by_contra hno
    push Not at hno
    have hnull : (volume.restrict (Set.Ioo (-a) a)) (Set.Ioo t₁ t₀) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hzero_ae)
      exact hno x hx
    exact hpos_vol hnull
  rcases hex with ⟨x, hxIoo, hxeq⟩
  have hsum_val : (∑ t ∈ s, c t * (Set.Ioo 0 t.1).indicator (fun _ ↦ (1 : ℂ)) x) = c u₀ := by
    rw [← Finset.add_sum_erase s _ hu₀_s]
    have hx_u₀ : x ∈ Set.Ioo 0 u₀.1 := ⟨by linarith [hxIoo.1], by linarith [hxIoo.2]⟩
    have hrest_zero :
        ∑ t ∈ s.erase u₀, c t * (Set.Ioo 0 t.1).indicator (fun _ ↦ (1 : ℂ)) x = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_erase] at ht
      by_cases hct : c t = 0
      · rw [hct, zero_mul]
      · have ht_vals : t.1 ∈ rest := by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr
            ⟨t, Finset.mem_filter.mpr ⟨ht.2, hct⟩, rfl⟩⟩
          intro heq
          apply ht.1
          exact Subtype.ext (heq.trans hu₀_val.symm)
        have hle_t₁ : t.1 ≤ t₁ := by
          have hne_rest : rest.Nonempty := ⟨t.1, ht_vals⟩
          dsimp [t₁]
          split_ifs
          exact Finset.le_max' rest _ ht_vals
        have hnot_mem : x ∉ Set.Ioo 0 t.1 := by
          intro hmem
          linarith [hxIoo.1, hmem.2, hle_t₁]
        rw [Set.indicator_of_notMem hnot_mem, mul_zero]
    rw [Set.indicator_of_mem hx_u₀, mul_one, hrest_zero, add_zero]
  rw [hsum_val] at hxeq
  exact hcu₀ hxeq

/-- For `0 < a`, `polyLeftInSpace a` and `l2RightInSpace a` have different `ℂ`-linear ranks
and are therefore not linearly isomorphic. -/
theorem ptInterval_not_equiv {a : ℝ} (ha : 0 < a) :
    IsEmpty (polyLeftInSpace a ≃ₗ[ℂ] l2RightInSpace a) := by
  refine ⟨fun e ↦ ?_⟩
  have hrank : Module.rank ℂ (polyLeftInSpace a) = Module.rank ℂ (l2RightInSpace a) := e.rank_eq
  have hpoly : Module.rank ℂ (polyLeftInSpace a) = Cardinal.aleph0 := by
    rw [(polyLeftInSpaceEquiv ha).rank_eq]
    have hbas := (Polynomial.basisMonomials (R := ℂ)).mk_eq_rank''
    simpa [Cardinal.mk_nat] using hbas.symm
  have hle : Cardinal.continuum ≤ Module.rank ℂ (l2RightInSpace a) := by
    rw [← Cardinal.mk_Ioo_real ha]
    exact (l2Right_indicator_linearIndependent a).cardinal_le_rank
  have hlt : Cardinal.aleph0 < Cardinal.continuum := Cardinal.aleph0_lt_continuum
  exact (hlt.trans_le (hle.trans (hrank.symm.trans hpoly).le)).false

/-- For `0 < a`, the $[-a, a]$ polynomial / $L^2(0, a)$ $\mathcal{PT}$-space admits no
fundamental decomposition. -/
theorem ptIntervalForm_nondecomposable {a : ℝ} (ha : 0 < a) :
    IsEmpty (FundamentalDecomp (ptIntervalForm a)) :=
  uf4 (ptInterval_isCompl a)
    (polyLeftInSpace_isNeutral a) (l2RightInSpace_isNeutral a) (ptInterval_not_equiv ha)

end PTIntervalSpace

end Papers.arxiv_2411_04247
