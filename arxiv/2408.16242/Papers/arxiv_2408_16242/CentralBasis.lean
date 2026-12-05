module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2408_16242.CentralDefs

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Group.Conj

/-!
# Central Character Ideals, Basis Indices, and Factorization of `μ(G)`

This module formalizes the remaining results of Section 3.1 (Lemma 3.1, Lemma 3.2, and the
trivial-subgroup identities) and all of Section 3.2 (Theorem 3.4) of Toshiyuki Abe's preprint on
Harada's conjecture II and Gramian determinants.

## Main declarations

* `Papers.«arxiv-2408.16242».phiIdeal`, `phiLmul`, `trace_lmul_eq_trace_phiIdeal`,
  `trace_lmul_of_basis_phiIdeal`, `centerInner_eq_trace_phiIdeal`: the central ideal
  $e_\phi Z(\mathbb{C} G)$ and restriction of left-multiplication traces and the center Hermitian
  form to any basis of $e_\phi Z(\mathbb{C} G)$.
* `Papers.«arxiv-2408.16242».quotSubgroup`, `annZ_map_quotientGroup_mk'`,
  `annZ_map_quotientGroup_mk'_eq_bot_iff`, `sum_orbitIndexCard_eq_quotient`,
  `sum_orbitIndexCard_le_centralKer`: Lemma 3.1 (`\label{lemma3-1}`).
* `Papers.«arxiv-2408.16242».charMatrix_conjTranspose_mul`, `natCard_monoidHom_units_eq`,
  `norm_det_charMatrix_sq`: character-matrix determinant identity equation `(3.2)`
  (`\label{index2-1}`).
* `Papers.«arxiv-2408.16242».centralIdempotent_mul_classSumCenter_eq_zero_of_not_le`,
  `basisIndex_centralFamily_sq`, `linearIndependent_phiBasisVec`, `phiBasis`,
  `finrank_phiIdeal_eq_sum_orbitIndexCard`, `finrank_phiIdeal_eq_quotient`: Lemma 3.2
  (`\label{lemma2-2}`) and equation `(3.4)` (`\label{eqn3-16}`).
* `Papers.«arxiv-2408.16242».gammaPhi_bot`, `cPhi_bot`, `muPhi_bot`: trivial central subgroup
  identities (`Z = ⊥`).
* `Papers.«arxiv-2408.16242».centerInner_phiBasisVec_eq_zero_of_ne`,
  `gammaVal_eq_prod_gammaPhi_mul`, `cVal_eq_prod_cPhi_mul`, `muVal_eq_prod_muPhi`: Theorem 3.4
  (`\label{thm3-7}`, `\label{gram3-12}`).

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`):
  * Section 3.1, equation `(3.2)` (`\label{index2-1}`, lines 616–624): `norm_det_charMatrix_sq`.
  * Section 3.1, Lemma 3.1 (`\label{lemma3-1}`, lines 659–675): `annZ_map_quotientGroup_mk'`,
    `sum_orbitIndexCard_eq_quotient`, `sum_orbitIndexCard_le_centralKer`.
  * Section 3.1, Lemma 3.2 (`\label{lemma2-2}`, `\label{eqn3-16}`, lines 685–755):
    `centralIdempotent_mul_classSumCenter_eq_zero_of_not_le`, `basisIndex_centralFamily_sq`,
    `linearIndependent_phiBasisVec`, `phiBasis`, `finrank_phiIdeal_eq_sum_orbitIndexCard`,
    `finrank_phiIdeal_eq_quotient`.
  * Section 3.1 (lines 771–777): `gammaPhi_bot`, `cPhi_bot`, `muPhi_bot`.
  * Section 3.2, Theorem 3.4 (`\label{thm3-7}`, `\label{gram3-11}`, `\label{gram3-12}`,
    lines 799–858): `gammaVal_eq_prod_gammaPhi_mul`, `cVal_eq_prod_cPhi_mul`,
    `muVal_eq_prod_muPhi`.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators Matrix

universe u v

/-! ### 1. The ideal `e_φ Z(ℂ G)` and trace restriction -/

section PhiIdeal

variable {G : Type u} [Group G] {Z : Subgroup G}

/-- The central ideal `e_φ Z(ℂ[G])` viewed as a `ℂ`-submodule of `Z(ℂ[G])`. -/
noncomputable def phiIdeal [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    Submodule ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :=
  LinearMap.range
    (Algebra.lmul ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (centralIdempotent hZ φ))

/-- Definitional equation for `phiIdeal`. -/
theorem phiIdeal_def [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    phiIdeal hZ φ =
      LinearMap.range
        (Algebra.lmul ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (centralIdempotent hZ φ)) :=
  (rfl)

/-- Membership in `phiIdeal hZ φ` is equivalent to invariance under multiplication by `e_φ`. -/
@[simp]
theorem mem_phiIdeal_iff [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    {x : Subalgebra.center ℂ (MonoidAlgebra ℂ G)} :
    x ∈ phiIdeal hZ φ ↔ centralIdempotent hZ φ * x = x := by
  rw [phiIdeal_def, LinearMap.mem_range]
  refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
  rintro ⟨y, rfl⟩
  change centralIdempotent hZ φ * (centralIdempotent hZ φ * y) = centralIdempotent hZ φ * y
  rw [← mul_assoc, centralIdempotent_mul_self]

/-- Multiplying any element of `Z(ℂ[G])` on the left by `e_φ` lands in `phiIdeal hZ φ`. -/
theorem centralIdempotent_mul_mem_phiIdeal [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (x : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    centralIdempotent hZ φ * x ∈ phiIdeal hZ φ := by
  rw [mem_phiIdeal_iff, ← mul_assoc, centralIdempotent_mul_self]

/-- The central idempotent `e_φ` lies in `phiIdeal hZ φ`. -/
theorem centralIdempotent_mem_phiIdeal [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    centralIdempotent hZ φ ∈ phiIdeal hZ φ := by
  rw [mem_phiIdeal_iff, centralIdempotent_mul_self]

/-- `phiIdeal hZ φ` is closed under right multiplication by arbitrary elements of `Z(ℂ[G])`. -/
theorem mul_mem_phiIdeal_left [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    {u : Subalgebra.center ℂ (MonoidAlgebra ℂ G)} (hu : u ∈ phiIdeal hZ φ)
    (x : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    u * x ∈ phiIdeal hZ φ := by
  rw [mem_phiIdeal_iff] at hu ⊢
  rw [← mul_assoc, hu]

/-- `phiIdeal hZ φ` is closed under left multiplication by arbitrary elements of `Z(ℂ[G])`. -/
theorem mul_mem_phiIdeal_right [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (x : Subalgebra.center ℂ (MonoidAlgebra ℂ G))
    {u : Subalgebra.center ℂ (MonoidAlgebra ℂ G)} (hu : u ∈ phiIdeal hZ φ) :
    x * u ∈ phiIdeal hZ φ :=
  mul_comm x u ▸ mul_mem_phiIdeal_left hZ φ hu x

/-- `phiIdeal hZ φ` is stable under the skew-linear involution `centerConj G`. -/
theorem centerConj_mem_phiIdeal [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    {u : Subalgebra.center ℂ (MonoidAlgebra ℂ G)} (hu : u ∈ phiIdeal hZ φ) :
    centerConj G u ∈ phiIdeal hZ φ := by
  rw [mem_phiIdeal_iff] at hu ⊢
  rw [← centerConj_centralIdempotent hZ φ, ← centerConj_mul, hu]

/-- Left multiplication on `phiIdeal hZ φ` by an element `u : Z(ℂ[G])`. -/
noncomputable def phiLmul [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (u : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    phiIdeal hZ φ →ₗ[ℂ] phiIdeal hZ φ where
  toFun x := ⟨u * x.1, mul_mem_phiIdeal_right hZ φ u x.2⟩
  map_add' x y := Subtype.ext (mul_add u x.1 y.1)
  map_smul' c x := Subtype.ext (Algebra.mul_smul_comm c u x.1)

/-- Coercion rule for `phiLmul`. -/
@[simp]
theorem phiLmul_coe [Finite Z] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (u : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (x : phiIdeal hZ φ) :
    (phiLmul hZ φ u x : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) = u * x.1 :=
  (rfl)

/-- For `u ∈ e_φ Z(ℂ[G])`, the trace of left multiplication by `u` on `Z(ℂ[G])` equals the trace of
its restriction `phiLmul hZ φ u` to `e_φ Z(ℂ[G])`. -/
theorem trace_lmul_eq_trace_phiIdeal [Finite G] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    {u : Subalgebra.center ℂ (MonoidAlgebra ℂ G)} (hu : u ∈ phiIdeal hZ φ) :
    LinearMap.trace ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (Algebra.lmul ℂ _ u) =
      LinearMap.trace ℂ (phiIdeal hZ φ) (phiLmul hZ φ u) := by
  have he_ker : ∀ x : Subalgebra.center ℂ (MonoidAlgebra ℂ G),
      x - centralIdempotent hZ φ * x ∈ LinearMap.ker (Algebra.lmul ℂ _ (centralIdempotent hZ φ)) :=
    fun x ↦ LinearMap.mem_ker.mpr <| Subtype.ext <| by
      change (centralIdempotent hZ φ : MonoidAlgebra ℂ G) *
        (x.1 - (centralIdempotent hZ φ : MonoidAlgebra ℂ G) * x.1) = 0
      have hidem : (centralIdempotent hZ φ : MonoidAlgebra ℂ G) *
          (centralIdempotent hZ φ : MonoidAlgebra ℂ G) = centralIdempotent hZ φ :=
        congrArg Subtype.val (centralIdempotent_mul_self hZ φ)
      rw [mul_sub, ← mul_assoc, hidem, sub_self]
  let decomp : Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₗ[ℂ]
      (phiIdeal hZ φ × LinearMap.ker (Algebra.lmul ℂ _ (centralIdempotent hZ φ))) :=
    { toFun := fun x ↦
        (⟨centralIdempotent hZ φ * x, centralIdempotent_mul_mem_phiIdeal hZ φ x⟩,
          ⟨x - centralIdempotent hZ φ * x, he_ker x⟩)
      invFun := fun p ↦ p.1.1 + p.2.1
      left_inv := fun x ↦ by simp
      right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
        have hy0 : centralIdempotent hZ φ * y = 0 := LinearMap.mem_ker.mp hy
        have hsum : centralIdempotent hZ φ * (x + y) = x := by
          rw [mul_add, (mem_phiIdeal_iff hZ φ).mp hx, hy0, add_zero]
        refine Prod.ext (Subtype.ext hsum) (Subtype.ext ?_)
        change (x + y) - centralIdempotent hZ φ * (x + y) = y
        rw [hsum, add_sub_cancel_left]
      map_add' := fun x y ↦ Prod.ext (Subtype.ext (mul_add _ x y)) (Subtype.ext <| by
        change (x + y) - centralIdempotent hZ φ * (x + y) =
          (x - centralIdempotent hZ φ * x) + (y - centralIdempotent hZ φ * y)
        rw [mul_add]; abel)
      map_smul' := fun c x ↦ Prod.ext (Subtype.ext (Algebra.mul_smul_comm c _ x)) (Subtype.ext <| by
        change c • x - centralIdempotent hZ φ * (c • x) = c • (x - centralIdempotent hZ φ * x)
        rw [Algebra.mul_smul_comm, smul_sub]) }
  have hu_e : u * centralIdempotent hZ φ = u := mul_comm u _ ▸ (mem_phiIdeal_iff hZ φ).mp hu
  have hconj : decomp.conj (Algebra.lmul ℂ _ u) = LinearMap.prodMap (phiLmul hZ φ u) 0 := by
    apply LinearMap.ext; rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hy0 : centralIdempotent hZ φ * y = 0 := LinearMap.mem_ker.mp hy
    have huy : u * y = 0 := by rw [← hu_e, mul_assoc, hy0, mul_zero]
    have hux : centralIdempotent hZ φ * (u * x) = u * x :=
      (mem_phiIdeal_iff hZ φ).mp (mul_mem_phiIdeal_right hZ φ u hx)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change centralIdempotent hZ φ * (u * (x + y)) = u * x; rw [mul_add, huy, add_zero, hux]
    · change u * (x + y) - centralIdempotent hZ φ * (u * (x + y)) = 0
      rw [mul_add, huy, add_zero, hux, sub_self]
  rw [← LinearMap.trace_conj' (Algebra.lmul ℂ _ u) decomp, hconj, LinearMap.trace_prodMap',
    map_zero, add_zero]

/-- Evaluates the trace of left multiplication by `u ∈ phiIdeal hZ φ` on `Z(ℂ[G])` using any basis
`b` of `phiIdeal hZ φ`. -/
theorem trace_lmul_of_basis_phiIdeal {ι : Type*} [Fintype ι] [Finite G]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) (b : Module.Basis ι ℂ (phiIdeal hZ φ))
    {u : Subalgebra.center ℂ (MonoidAlgebra ℂ G)} (hu : u ∈ phiIdeal hZ φ) :
    LinearMap.trace ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (Algebra.lmul ℂ _ u) =
      ∑ i : ι, b.repr ⟨u * (b i).1, mul_mem_phiIdeal_left hZ φ hu (b i).1⟩ i := by
  classical
  rw [trace_lmul_eq_trace_phiIdeal hZ φ hu, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply]
  congr 2

/-- Evaluates `centerInner u v` for `u ∈ phiIdeal hZ φ` on any basis `b` of `phiIdeal hZ φ`. -/
theorem centerInner_eq_trace_phiIdeal {ι : Type*} [Fintype ι] [Finite G]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) (b : Module.Basis ι ℂ (phiIdeal hZ φ))
    {u v : Subalgebra.center ℂ (MonoidAlgebra ℂ G)}
    (hu : u ∈ phiIdeal hZ φ) :
    centerInner u v =
      ∑ i : ι, b.repr ⟨centerConj G u * v * (b i).1,
        mul_mem_phiIdeal_left hZ φ
          (mul_mem_phiIdeal_left hZ φ (centerConj_mem_phiIdeal hZ φ hu) v) (b i).1⟩ i := by
  rw [centerInner_def, traceForm_def]
  exact trace_lmul_of_basis_phiIdeal hZ φ b
    (mul_mem_phiIdeal_left hZ φ (centerConj_mem_phiIdeal hZ φ hu) v)

end PhiIdeal

/-! ### 2. Lemma 3.1: Quotient orbit stabilizers and orbit-index sums -/

section Lemma31

variable {G : Type u} [Group G] {Z : Subgroup G}

/-- The image `Z / N` of a central subgroup `Z ≤ Z(G)` inside `G / N`. -/
def quotSubgroup (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) [N.Normal] : Subgroup (G ⧸ N) :=
  let _ := hZ
  Z.map (QuotientGroup.mk' N)

/-- Definitional equation for `quotSubgroup`. -/
theorem quotSubgroup_def (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) [N.Normal] :
    quotSubgroup hZ N = Z.map (QuotientGroup.mk' N) :=
  (rfl)

/-- Membership in `quotSubgroup hZ N`. -/
@[simp]
theorem mem_quotSubgroup_iff (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) [N.Normal]
    {u : G ⧸ N} :
    u ∈ quotSubgroup hZ N ↔ ∃ z ∈ Z, QuotientGroup.mk' N z = u :=
  Subgroup.mem_map

/-- `quotSubgroup hZ N` is a central subgroup of `G / N`. -/
theorem quotSubgroup_le_center (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) [N.Normal] :
    quotSubgroup hZ N ≤ Subgroup.center (G ⧸ N) := by
  rintro u hu
  obtain ⟨z, hz, rfl⟩ := (mem_quotSubgroup_iff hZ N).mp hu
  rw [Subgroup.mem_center_iff]
  intro v
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N v
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hZ hz) g]

scoped instance quotSubgroup_normal (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) [N.Normal] :
    (quotSubgroup hZ N).Normal :=
  Subgroup.normal_of_le_center (quotSubgroup_le_center hZ N)

/-- Equivariance of `zMulClass` under the quotient map `G →* G ⧸ N`. -/
theorem zMulClass_map_quotientGroup_mk' (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) [N.Normal]
    (z : Z) (C : ConjClasses G) :
    zMulClass (quotSubgroup_le_center hZ N)
        ⟨QuotientGroup.mk' N z.1, (mem_quotSubgroup_iff hZ N).mpr ⟨z.1, z.2, rfl⟩⟩
        (ConjClasses.map (QuotientGroup.mk' N) C) =
      ConjClasses.map (QuotientGroup.mk' N) (zMulClass hZ z C) := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [zMulClass_mk, ConjClasses.map_mk, zMulClass_mk, ConjClasses.map_mk, map_mul]

/-- **Quotient stabilizer identity (Lemma 3.1 proof)**:
for `N ≤ Z` and `C : ConjClasses G`, `Ann_{Z/N}(π_N(C)) = π_N(Ann_Z(C) · N)`. -/
theorem annZ_map_quotientGroup_mk' (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) [N.Normal]
    (hNZ : N ≤ Z) (C : ConjClasses G) :
    annZ (quotSubgroup_le_center hZ N) (ConjClasses.map (QuotientGroup.mk' N) C) =
      (annZ hZ C ⊔ N).map (QuotientGroup.mk' N) := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  ext u
  rw [mem_annZ_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨huZ, huC⟩
    obtain ⟨z, hzZ, rfl⟩ := (mem_quotSubgroup_iff hZ N).mp huZ
    have hconj : ConjClasses.mk (QuotientGroup.mk' N (z * g)) =
        ConjClasses.mk (QuotientGroup.mk' N g) := by
      simpa [ConjClasses.map_mk, zMulClass_mk, map_mul] using huC
    obtain ⟨v, hv⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hconj)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N v
    have hq : QuotientGroup.mk' N (x * (z * g) * x⁻¹) = QuotientGroup.mk' N g := by
      simpa [map_mul, map_inv] using hv
    set n := (x * (z * g) * x⁻¹) * g⁻¹
    have hn : n ∈ N := (QuotientGroup.eq_one_iff n).mp <| by
      change QuotientGroup.mk' N ((x * (z * g) * x⁻¹) * g⁻¹) = 1
      rw [map_mul, map_inv, hq, mul_inv_cancel]
    have hnZ : n ∈ Z := hNZ hn
    have hzn_ann : z * n⁻¹ ∈ annZ hZ (ConjClasses.mk g) := by
      refine (mem_annZ_iff hZ _).mpr ⟨Z.mul_mem hzZ (Z.inv_mem hnZ), ?_⟩
      rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj]
      refine isConj_iff.mpr ⟨x, ?_⟩
      have hcomm_n := (Subgroup.mem_center_iff.mp (hZ (Z.inv_mem hnZ)) g).symm
      have hcomm_xg := Subgroup.mem_center_iff.mp (hZ (Z.inv_mem hnZ)) (x * (z * g))
      have hcomm_ng := (Subgroup.mem_center_iff.mp (hZ hnZ) g).symm
      have hng' : g * n = x * (z * g) * x⁻¹ := by rw [← hcomm_ng]; dsimp only [n]; group
      calc
        x * (z * n⁻¹ * g) * x⁻¹ = (x * (z * (n⁻¹ * g))) * x⁻¹ := by group
        _ = ((x * (z * g)) * n⁻¹) * x⁻¹ := by rw [hcomm_n]; group
        _ = n⁻¹ * (x * (z * g) * x⁻¹) := by rw [hcomm_xg]; group
        _ = n⁻¹ * (n * g) := by rw [← hng', hcomm_ng]
        _ = g := by group
    exact ⟨z, (by group : z = (z * n⁻¹) * n) ▸ Subgroup.mul_mem_sup hzn_ann hn, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hwZ : w ∈ Z := (sup_le (annZ_le hZ _) hNZ) hw
    refine ⟨(mem_quotSubgroup_iff hZ N).mpr ⟨w, hwZ, rfl⟩, ?_⟩
    have hker : N ≤ (annZ (quotSubgroup_le_center hZ N)
        (ConjClasses.map (QuotientGroup.mk' N) (ConjClasses.mk g))).comap
          (QuotientGroup.mk' N) := fun n hn ↦ by
      rw [Subgroup.mem_comap, mem_annZ_iff]
      have hn1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
      refine ⟨hn1 ▸ (quotSubgroup hZ N).one_mem, ?_⟩
      have hsub : (⟨QuotientGroup.mk' N n, hn1.symm ▸ (quotSubgroup hZ N).one_mem⟩ :
          quotSubgroup hZ N) = 1 := Subtype.ext hn1
      rw [hsub, zMulClass_one]
    have hann : annZ hZ (ConjClasses.mk g) ≤ (annZ (quotSubgroup_le_center hZ N)
        (ConjClasses.map (QuotientGroup.mk' N) (ConjClasses.mk g))).comap
          (QuotientGroup.mk' N) := fun a ha ↦ by
      obtain ⟨haZ, haC⟩ := (mem_annZ_iff hZ (ConjClasses.mk g)).mp ha
      rw [Subgroup.mem_comap, mem_annZ_iff]
      exact ⟨(mem_quotSubgroup_iff hZ N).mpr ⟨a, haZ, rfl⟩,
        (zMulClass_map_quotientGroup_mk' hZ N ⟨a, haZ⟩ (ConjClasses.mk g)).trans
          (congrArg _ haC)⟩
    exact ((mem_annZ_iff _ _).mp (Subgroup.mem_comap.mp ((sup_le hann hker) hw))).2

/-- `Ann_{Z/N}(π_N(C)) = ⊥` if and only if `Ann_Z(C) ≤ N`. -/
theorem annZ_map_quotientGroup_mk'_eq_bot_iff (hZ : Z ≤ Subgroup.center G)
    (N : Subgroup G) [N.Normal] (hNZ : N ≤ Z) (C : ConjClasses G) :
    annZ (quotSubgroup_le_center hZ N) (ConjClasses.map (QuotientGroup.mk' N) C) = ⊥ ↔
      annZ hZ C ≤ N := by
  rw [annZ_map_quotientGroup_mk' hZ N hNZ C]
  constructor
  · intro hbot a ha
    have hmk : QuotientGroup.mk' N a ∈ (annZ hZ C ⊔ N).map (QuotientGroup.mk' N) :=
      Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left ha)
    rw [hbot, Subgroup.mem_bot] at hmk
    exact (QuotientGroup.eq_one_iff a).mp hmk
  · intro hle
    rw [sup_eq_right.mpr hle, eq_bot_iff]
    rintro u ⟨n, hn, rfl⟩
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff n).mpr hn)

/-- Canonical equivalence `(G ⧸ N) ⧸ (Z ⧸ N) ≃* G ⧸ Z` for `N ≤ Z`. -/
noncomputable def quotQuotEquiv [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (N : Subgroup G) [N.Normal] (hNZ : N ≤ Z) :
    (G ⧸ N) ⧸ quotSubgroup hZ N ≃* G ⧸ Z :=
  QuotientGroup.quotientQuotientEquivQuotient N Z hNZ

/-- Orbit stabilizer in `G ⧸ N` under `quotQuotEquiv.symm`. -/
theorem quotQuotEquiv_symm_conjClasses_orbitAnnZ [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (N : Subgroup G) [N.Normal] (hNZ : N ≤ Z) (q : ConjClasses (G ⧸ Z)) :
    orbitAnnZ (quotSubgroup_le_center hZ N) ((quotQuotEquiv hZ N hNZ).symm.conjClassesEquiv q) =
      (orbitAnnZ hZ q ⊔ N).map (QuotientGroup.mk' N) := by
  obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z u
  have hsymm : (quotQuotEquiv hZ N hNZ).symm.conjClassesEquiv
      (ConjClasses.mk (QuotientGroup.mk' Z g)) =
      ConjClasses.map (QuotientGroup.mk' (quotSubgroup hZ N))
        (ConjClasses.map (QuotientGroup.mk' N) (ConjClasses.mk g)) := by
    rw [MulEquiv.conjClassesEquiv_mk, ConjClasses.map_mk, ConjClasses.map_mk]
    exact congrArg ConjClasses.mk (QuotientGroup.quotientQuotientEquivQuotient_symm_mk N Z hNZ g)
  rw [hsymm, ← ConjClasses.map_mk (QuotientGroup.mk' Z) g, orbitAnnZ_map_mk, orbitAnnZ_map_mk,
    annZ_map_quotientGroup_mk' hZ N hNZ]

/-- Triviality of the quotient orbit stabilizer is equivalent to `orbitAnnZ hZ q ≤ N`. -/
theorem quotQuotEquiv_symm_orbitAnnZ_eq_bot_iff [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (N : Subgroup G) [N.Normal] (hNZ : N ≤ Z) (q : ConjClasses (G ⧸ Z)) :
    orbitAnnZ (quotSubgroup_le_center hZ N) ((quotQuotEquiv hZ N hNZ).symm.conjClassesEquiv q) =
        ⊥ ↔ orbitAnnZ hZ q ≤ N := by
  rw [quotQuotEquiv_symm_conjClasses_orbitAnnZ hZ N hNZ q]
  constructor
  · intro hbot a ha
    have hmk : QuotientGroup.mk' N a ∈ (orbitAnnZ hZ q ⊔ N).map (QuotientGroup.mk' N) :=
      Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left ha)
    rw [hbot, Subgroup.mem_bot] at hmk
    exact (QuotientGroup.eq_one_iff a).mp hmk
  · intro hle
    rw [sup_eq_right.mpr hle, eq_bot_iff]
    rintro u ⟨n, hn, rfl⟩
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff n).mpr hn)

/-- **Lemma 3.1 (`\label{lemma3-1}`)**:
for any subgroup `N ≤ Z` of a central subgroup `Z ≤ Z(G)`,
`∑_{X ≤ N} |I(G : Z)_X| = |I(G/N : Z/N)_{1}|`. -/
theorem sum_orbitIndexCard_eq_quotient [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (N : Subgroup G) [N.Normal] (hNZ : N ≤ Z) [Fintype {X : Subgroup G // X ≤ N}] :
    ∑ X : {X : Subgroup G // X ≤ N}, orbitIndexCard hZ X.1 =
      orbitIndexCard (quotSubgroup_le_center hZ N) ⊥ := by
  classical
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ N} := Fintype.ofFinite _
  let _ : ∀ X : {X : Subgroup G // X ≤ N},
      Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q = X.1} := fun _ ↦ Fintype.ofFinite _
  have hsum_card : ∑ X : {X : Subgroup G // X ≤ N}, orbitIndexCard hZ X.1 =
      Nat.card {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ N} := by
    simp_rw [orbitIndexCard_def, ← Fintype.card_eq_nat_card]
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun p ↦ ⟨p.2.1, p.2.2.symm ▸ p.1.2⟩
        invFun := fun q ↦ ⟨⟨orbitAnnZ hZ q.1, q.2⟩, ⟨q.1, rfl⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, hq⟩⟩ ↦ by dsimp only at hq ⊢; subst hq; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hsum_card, orbitIndexCard_def]
  let eC := (quotQuotEquiv hZ N hNZ).conjClassesEquiv
  refine Nat.card_congr
    { toFun := fun q ↦ ⟨eC.symm q.1, by
        rw [← MulEquiv.conjClassesEquiv_symm]
        exact (quotQuotEquiv_symm_orbitAnnZ_eq_bot_iff hZ N hNZ q.1).mpr q.2⟩
      invFun := fun r ↦ ⟨eC r.1, by
        have hr := r.2
        have h1 : (quotQuotEquiv hZ N hNZ).symm.conjClassesEquiv (eC r.1) = r.1 := by
          rw [MulEquiv.conjClassesEquiv_symm]; exact eC.symm_apply_apply r.1
        rw [← h1] at hr
        exact (quotQuotEquiv_symm_orbitAnnZ_eq_bot_iff hZ N hNZ _).mp hr⟩
      left_inv := fun q ↦ Subtype.ext (eC.apply_symm_apply q.1)
      right_inv := fun r ↦ Subtype.ext (eC.symm_apply_apply r.1) }

private theorem orbitIndexCard_eq_of_eq {H : Type*} [Group H] {Z₁ Z₂ : Subgroup H}
    [n₁ : Z₁.Normal] [n₂ : Z₂.Normal] (h₁ : Z₁ ≤ Subgroup.center H) (h₂ : Subgroup.center H ≥ Z₂)
    (hZeq : Z₁ = Z₂) (M : Subgroup H) :
    orbitIndexCard h₁ M = orbitIndexCard h₂ M := by
  subst hZeq
  obtain rfl : n₁ = n₂ := Subsingleton.elim _ _
  rfl

/-- Specialization of **Lemma 3.1** to `N = centralKer hZ φ`. -/
theorem sum_orbitIndexCard_le_centralKer [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (φ : Z →* ℂˣ) [Fintype {X : Subgroup G // X ≤ centralKer hZ φ}] :
    ∑ X : {X : Subgroup G // X ≤ centralKer hZ φ}, orbitIndexCard hZ X.1 =
      orbitIndexCard (quotCentralSubgroup_le_center hZ φ) ⊥ := by
  rw [sum_orbitIndexCard_eq_quotient hZ (centralKer hZ φ) (centralKer_le hZ φ)]
  exact orbitIndexCard_eq_of_eq (quotSubgroup_le_center hZ (centralKer hZ φ))
    (quotCentralSubgroup_le_center hZ φ)
    ((quotSubgroup_def hZ (centralKer hZ φ)).trans (quotCentralSubgroup_def hZ φ).symm) ⊥

end Lemma31

/-! ### 3. Character-matrix determinant identity (equation `(3.2)`) -/

section CharacterMatrix

/-- **Character-matrix orthogonality**: for a finite commutative group `A`, the matrix
`M_{φ, a} = conj (φ a)` satisfies `Mᴴ * M = |A| • 1`. -/
theorem charMatrix_conjTranspose_mul {A : Type*} [Group A] [IsMulCommutative A] [Finite A]
    [DecidableEq A] :
    (Matrix.of fun (φ : A →* ℂˣ) (a : A) ↦ star (φ a : ℂ))ᴴ *
      (Matrix.of fun (φ : A →* ℂˣ) (a : A) ↦ star (φ a : ℂ)) =
        (Nat.card A : ℂ) • (1 : Matrix A A ℂ) := by
  let _ : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := IsMulCommutative.is_comm.comm }
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_star]
  simp_rw [show ∀ φ : A →* ℂˣ, (φ a : ℂ) * star (φ b : ℂ) = (((φ b)⁻¹ : ℂˣ) : ℂ) * (φ a : ℂ) from
    fun φ ↦ by rw [star_char_eq_inv, mul_comm]]
  rw [CommGroup.sum_inv_mul_monoidHom_apply_eq_ite (G := A) (M := ℂ) b a]
  by_cases hab : a = b <;> simp [hab]

/-- Every finite commutative group `A` has the same cardinality as its complex character group
`A →* ℂˣ`. -/
theorem natCard_monoidHom_units_eq (A : Type*) [Group A] [IsMulCommutative A] [Finite A] :
    Nat.card (A →* ℂˣ) = Nat.card A := by
  let _ : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := IsMulCommutative.is_comm.comm }
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ

/-- **Character-matrix determinant identity (equation `(3.2)`, `\label{index2-1}`)**:
for any finite commutative group `A` and bijection `e : A ≃ (A →* ℂˣ)`,
`‖det (conj (e a b))_{a, b ∈ A}‖² = |A|^{|A|}`. -/
theorem norm_det_charMatrix_sq {A : Type*} [Group A] [IsMulCommutative A] [Fintype A]
    [DecidableEq A] (e : A ≃ (A →* ℂˣ)) :
    ‖(Matrix.of fun a b : A ↦ star (e a b : ℂ)).det‖ ^ 2 = (Nat.card A : ℝ) ^ Nat.card A := by
  set M : Matrix A A ℂ := Matrix.of fun a b : A ↦ star (e a b : ℂ)
  have hprod : Mᴴ * M = (Nat.card A : ℂ) • (1 : Matrix A A ℂ) := by
    ext a b
    have h0 := congrFun (congrFun (charMatrix_conjTranspose_mul (A := A)) a) b
    rw [Matrix.mul_apply] at h0 ⊢
    rw [← h0]
    exact Fintype.sum_equiv e _ _ fun x ↦ by simp [M]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_eq_nat_card] at hdet
  have hnorm := congrArg norm hdet
  rwa [norm_mul, norm_star, norm_pow, Complex.norm_natCast, ← sq] at hnorm

end CharacterMatrix

/-! ### 4. Lemma 3.2 and equation `(3.4)`: Basis `B(G)_φ` of `e_φ Z(ℂ G)` -/

section Lemma32

variable {G : Type u} [Group G] {Z : Subgroup G}

/-- Every basis vector `phiBasisVec hZ φ rep q` lies in `phiIdeal hZ φ`. -/
theorem phiBasisVec_mem_phiIdeal [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (rep : ConjClasses (G ⧸ Z) → ConjClasses G)
    (q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}) :
    phiBasisVec hZ φ rep q ∈ phiIdeal hZ φ := by
  rw [phiBasisVec_apply]
  exact centralIdempotent_mul_mem_phiIdeal hZ φ _

/-- **Lemma 3.2(1) (`\label{lemma2-2}`)**:
for `C : ConjClasses G`, if `Ann_Z(C)` is not a subgroup of `ker φ`, then `e_φ [C] = 0`. -/
theorem centralIdempotent_mul_classSumCenter_eq_zero_of_not_le [Fintype G] [DecidableEq G]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) {C : ConjClasses G}
    (h : ¬ annZ hZ C ≤ centralKer hZ φ) :
    centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) C = 0 := by
  have hex : ∃ g ∈ annZ hZ C, g ∉ centralKer hZ φ := by by_contra! hall; exact h hall
  obtain ⟨g, hg_ann, hg_not_ker⟩ := hex
  obtain ⟨hz, hzC⟩ := (mem_annZ_iff hZ C).mp hg_ann
  have hφ_ne : φ ⟨g, hz⟩ ≠ 1 := fun h1 ↦ hg_not_ker ((mem_centralKer_iff hZ φ).mpr ⟨hz, h1⟩)
  have hval_ne : (φ ⟨g, hz⟩ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun hval ↦ hφ_ne (Units.ext hval)
  have hscale := centralIdempotent_mul_classSumCenter_zMulClass hZ φ ⟨g, hz⟩ C
  rw [hzC] at hscale
  have hsub : ((φ ⟨g, hz⟩ : ℂ) - 1) •
      (centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) C) = 0 := by
    rw [sub_smul, one_smul, ← hscale, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left hval_ne

/-- Every subgroup of `Z ≤ Z(G)` is normal in `Z`. -/
theorem normal_subgroupOf_center (hZ : Z ≤ Subgroup.center G) (N : Subgroup G) :
    (N.subgroupOf Z).Normal := by
  let _ : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ b.2) a.1) }
  infer_instance

private theorem isMulCommutative_quot_subgroupOf (hZ : Z ≤ Subgroup.center G) (N : Subgroup G)
    [(N.subgroupOf Z).Normal] :
    IsMulCommutative (Z ⧸ N.subgroupOf Z) := by
  let _ : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ b.2) a.1) }
  exact ⟨⟨fun u v ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf Z) u
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf Z) v
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩

private theorem card_quot_subgroupOf_eq (N : Subgroup G) (hNZ : N ≤ Z) [Finite Z] :
    Nat.card (Z ⧸ N.subgroupOf Z) = Nat.card Z / Nat.card N := by
  have hcard_sub : Nat.card (N.subgroupOf Z) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNZ).toEquiv
  have hpos : 0 < Nat.card N := hcard_sub ▸ Nat.card_pos
  have hmul := Subgroup.index_mul_card (N.subgroupOf Z)
  rw [hcard_sub] at hmul
  exact (Nat.div_eq_of_eq_mul_left hpos hmul.symm).symm

private theorem card_filter_orbitAnnZ [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    [Fintype (ConjClasses (G ⧸ Z))] [DecidableEq (Subgroup G)] (N : Subgroup G) :
    (Finset.univ.filter (fun q : ConjClasses (G ⧸ Z) ↦ orbitAnnZ hZ q = N)).card =
      orbitIndexCard hZ N := by
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q = N} := Fintype.ofFinite _
  rw [orbitIndexCard_def, ← Fintype.card_eq_nat_card]
  exact Finset.card_bij (fun q hq ↦ ⟨q, (Finset.mem_filter.mp hq).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    fun q _ ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩

private scoped instance orbitAnnZ_normal [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (q : ConjClasses (G ⧸ Z)) : (orbitAnnZ hZ q).Normal :=
  Subgroup.normal_of_le_center ((orbitAnnZ_le hZ q).trans hZ)

/-- Action of the coset space `Z / Ann_Z(q)` on the representative `orbitRep hZ q`. -/
noncomputable def zQuotMulOrbitRep [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (q : ConjClasses (G ⧸ Z)) :
    (Z ⧸ (orbitAnnZ hZ q).subgroupOf Z) → ConjClasses G :=
  Quotient.lift (fun z : Z ↦ zMulClass hZ z (orbitRep hZ q)) fun z₁ z₂ hrel ↦ by
    have hann : (z₁⁻¹ * z₂ : Z).1 ∈ annZ hZ (orbitRep hZ q) := by
      rw [← orbitAnnZ_def]
      exact Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)
    calc
      zMulClass hZ z₁ (orbitRep hZ q)
          = zMulClass hZ z₁ (zMulClass hZ (z₁⁻¹ * z₂) (orbitRep hZ q)) := by
            rw [((mem_annZ_iff hZ _).mp hann).2]
      _ = zMulClass hZ z₂ (orbitRep hZ q) := by rw [← zMulClass_mul, mul_inv_cancel_left]

/-- Evaluation of `zQuotMulOrbitRep` on a coset representative `z : Z`. -/
@[simp]
theorem zQuotMulOrbitRep_mk [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (q : ConjClasses (G ⧸ Z)) (z : Z) :
    zQuotMulOrbitRep hZ q (QuotientGroup.mk z) = zMulClass hZ z (orbitRep hZ q) :=
  (rfl)

/-- Bijection between `Σ q : ConjClasses (G ⧸ Z), Z ⧸ Ann_Z(q)` and `ConjClasses G`
(equation `(3.3)` / lines 715–717). -/
noncomputable def orbitCosetEquivConjClasses [Z.Normal] (hZ : Z ≤ Subgroup.center G) :
    (Σ q : ConjClasses (G ⧸ Z), Z ⧸ (orbitAnnZ hZ q).subgroupOf Z) ≃ ConjClasses G :=
  Equiv.ofBijective (fun p ↦ zQuotMulOrbitRep hZ p.1 p.2)
    ⟨by
      rintro ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ heq
      obtain ⟨z₁, rfl⟩ := QuotientGroup.mk_surjective u₁
      obtain ⟨z₂, rfl⟩ := QuotientGroup.mk_surjective u₂
      change zMulClass hZ z₁ (orbitRep hZ q₁) = zMulClass hZ z₂ (orbitRep hZ q₂) at heq
      have hq : q₁ = q₂ := by
        calc
          q₁ = ConjClasses.map (QuotientGroup.mk' Z) (zMulClass hZ z₁ (orbitRep hZ q₁)) := by
            rw [map_mk_zMulClass, map_mk_orbitRep]
          _ = q₂ := by rw [heq, map_mk_zMulClass, map_mk_orbitRep]
      subst hq
      refine Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.mpr ?_))
      rw [Subgroup.mem_subgroupOf, orbitAnnZ_def, mem_annZ_iff]
      refine ⟨(z₁⁻¹ * z₂).2, ?_⟩
      rw [zMulClass_mul, ← heq, ← zMulClass_mul, inv_mul_cancel, zMulClass_one],
    fun C ↦ by
      set q := ConjClasses.map (QuotientGroup.mk' Z) C
      obtain ⟨z, hz⟩ := (map_mk_eq_iff_exists_zMulClass hZ (orbitRep hZ q) C).mp
        (map_mk_orbitRep hZ q)
      exact ⟨⟨q, QuotientGroup.mk z⟩, hz⟩⟩

private theorem fins_sum_apply {α ι : Type*} (s : Finset ι) (f : ι → α →₀ ℂ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finsupp.add_apply, Finset.sum_insert hj, ih]

/-- Equivalence between characters of `Z / N` and characters `φ : Z →* ℂˣ` with `N ≤ ker φ`
(equation `(3.3)` / line 738). -/
noncomputable def charQuotEquiv (hZ : Z ≤ Subgroup.center G) (N : Subgroup G)
    [(N.subgroupOf Z).Normal] (hNZ : N ≤ Z) :
    (Z ⧸ N.subgroupOf Z →* ℂˣ) ≃ {φ : Z →* ℂˣ // N ≤ centralKer hZ φ} where
  toFun ψ :=
    ⟨ψ.comp (QuotientGroup.mk' (N.subgroupOf Z)), fun g hg ↦
      (mem_centralKer_iff hZ _).mpr ⟨hNZ hg, by
        have hmem : (⟨g, hNZ hg⟩ : Z) ∈ N.subgroupOf Z := hg
        have h1 : QuotientGroup.mk' (N.subgroupOf Z) ⟨g, hNZ hg⟩ = 1 :=
          (QuotientGroup.eq_one_iff (⟨g, hNZ hg⟩ : Z)).mpr hmem
        change ψ (QuotientGroup.mk' (N.subgroupOf Z) ⟨g, hNZ hg⟩) = 1
        rw [h1, map_one]⟩⟩
  invFun φ := QuotientGroup.lift (N.subgroupOf Z) φ.1 fun z hz ↦
    ((mem_centralKer_iff hZ φ.1).mp (φ.2 (Subgroup.mem_subgroupOf.mp hz))).2
  left_inv ψ := MonoidHom.ext fun u ↦ by obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective u; rfl
  right_inv _ := Subtype.ext (MonoidHom.ext fun _ ↦ rfl)

/-- Expansion of `phiBasisVec hZ φ (orbitRep hZ) q` along the `Z`-orbit cosets of `orbitRep hZ q`:
`e_φ [K_q] = |Z / Ann_Z(q)|⁻¹ ∑_{u ∈ Z / Ann_Z(q)} conj (φ̄ u) [u · K_q]`. -/
theorem phiBasisVec_eq_sum_zQuot [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ})
    [((orbitAnnZ hZ q.1).subgroupOf Z).Normal]
    [Fintype (Z ⧸ (orbitAnnZ hZ q.1).subgroupOf Z)] :
    phiBasisVec hZ φ (orbitRep hZ) q =
      (Nat.card (Z ⧸ (orbitAnnZ hZ q.1).subgroupOf Z) : ℂ)⁻¹ •
        ∑ u : Z ⧸ (orbitAnnZ hZ q.1).subgroupOf Z,
          star (((charQuotEquiv hZ (orbitAnnZ hZ q.1) (orbitAnnZ_le hZ q.1)).symm
            ⟨φ, q.2⟩ u : ℂˣ) : ℂ) •
              TauCeti.classSumCenter (k := ℂ) (zQuotMulOrbitRep hZ q.1 u) := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  let H : Subgroup Z := (orbitAnnZ hZ q.1).subgroupOf Z
  let _ : Fintype H := Fintype.ofFinite H
  set ψ : Z ⧸ H →* ℂˣ :=
    (charQuotEquiv hZ (orbitAnnZ hZ q.1) (orbitAnnZ_le hZ q.1)).symm ⟨φ, q.2⟩
  apply Subtype.ext
  rw [phiBasisVec_apply, MulMemClass.coe_mul, centralIdempotent_coe_eq_sum,
    TauCeti.classSumCenter_coe, Algebra.smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ z : Z,
      star (φ z : ℂ) • MonoidAlgebra.of ℂ G (z : G) * TauCeti.classSum ℂ (orbitRep hZ q.1) =
        star (ψ (QuotientGroup.mk z) : ℂ) •
          (TauCeti.classSumCenter (k := ℂ)
            (zQuotMulOrbitRep hZ q.1 (QuotientGroup.mk z)) : MonoidAlgebra ℂ G) := fun z ↦ by
    rw [Algebra.smul_mul_assoc, of_mem_mul_classSum hZ z (orbitRep hZ q.1),
      zQuotMulOrbitRep_mk, TauCeti.classSumCenter_coe]
    rfl
  simp_rw [hterm]
  set f : Z ⧸ H → MonoidAlgebra ℂ G := fun u ↦
    star (ψ u : ℂ) • (TauCeti.classSumCenter (k := ℂ) (zQuotMulOrbitRep hZ q.1 u)).1
  have hfiber : ∑ z : Z, f (QuotientGroup.mk z) = (Nat.card H : ℂ) • ∑ u : Z ⧸ H, f u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Z ↦ (QuotientGroup.mk z : Z ⧸ H))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    obtain ⟨z₀, rfl⟩ := QuotientGroup.mk_surjective u
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1; norm_cast
    rw [← Fintype.card_eq_nat_card, ← Finset.card_univ]
    exact Finset.card_bij (fun x hx ↦ ⟨z₀⁻¹ * x,
        QuotientGroup.eq.mp (Finset.mem_filter.mp hx).2.symm⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ mul_left_cancel (Subtype.ext_iff.mp h))
      fun h _ ↦ ⟨z₀ * h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        QuotientGroup.eq.mpr (by simp)⟩, Subtype.ext (inv_mul_cancel_left z₀ h.1)⟩
  change (Nat.card Z : ℂ)⁻¹ • ∑ z : Z, f (QuotientGroup.mk z) = _
  rw [hfiber, smul_smul]
  have hcardZ : (Nat.card Z : ℂ) = (Nat.card (Z ⧸ H) : ℂ) * (Nat.card H : ℂ) := by
    exact_mod_cast (Subgroup.index_mul_card H).symm
  have hH_ne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hscalar : (Nat.card Z : ℂ)⁻¹ * (Nat.card H : ℂ) = (Nat.card (Z ⧸ H) : ℂ)⁻¹ := by
    rw [hcardZ, mul_inv_rev, mul_comm (Nat.card H : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hH_ne, mul_one]
  rw [hscalar, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum]; rfl

/-- Combined central family `B(G : Z)` indexed by
`Σ φ : Z →* ℂˣ, {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}`
(equation `(3.3)` / `\label{eqn3-17}`). -/
noncomputable def centralFamily [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) :
    (Σ φ : Z →* ℂˣ, {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}) →
      Subalgebra.center ℂ (MonoidAlgebra ℂ G) :=
  fun p ↦ phiBasisVec hZ p.1 (orbitRep hZ) p.2

/-- Noncomputable bijection between `Z / Ann_Z(q)` and its complex character group. -/
noncomputable def quotCharEquiv [Finite G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (q : ConjClasses (G ⧸ Z))
    [((orbitAnnZ hZ q).subgroupOf Z).Normal] :
    (Z ⧸ (orbitAnnZ hZ q).subgroupOf Z) ≃ (Z ⧸ (orbitAnnZ hZ q).subgroupOf Z →* ℂˣ) :=
  let _ : IsMulCommutative (Z ⧸ (orbitAnnZ hZ q).subgroupOf Z) :=
    isMulCommutative_quot_subgroupOf hZ (orbitAnnZ hZ q)
  let _ : Fintype (Z ⧸ (orbitAnnZ hZ q).subgroupOf Z) := Fintype.ofFinite _
  (Fintype.equivOfCardEq (by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    exact natCard_monoidHom_units_eq (Z ⧸ (orbitAnnZ hZ q).subgroupOf Z))).symm

/-- Canonical bijection matching the index type of `centralFamily hZ` with `ConjClasses G`
via orbit cosets and character duality on each `Z / Ann_Z(q)`. -/
noncomputable def centralFamilyIndexEquiv [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) :
    (Σ φ : Z →* ℂˣ, {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}) ≃
      ConjClasses G :=
  let e₁ : (Σ φ : Z →* ℂˣ, {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}) ≃
      (Σ q : ConjClasses (G ⧸ Z), {φ : Z →* ℂˣ // orbitAnnZ hZ q ≤ centralKer hZ φ}) :=
    { toFun := fun p ↦ ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
      invFun := fun p ↦ ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  let e₂ : (Σ q : ConjClasses (G ⧸ Z), {φ : Z →* ℂˣ // orbitAnnZ hZ q ≤ centralKer hZ φ}) ≃
      (Σ q : ConjClasses (G ⧸ Z), Z ⧸ (orbitAnnZ hZ q).subgroupOf Z) :=
    Equiv.sigmaCongrRight fun q ↦
      let _ : ((orbitAnnZ hZ q).subgroupOf Z).Normal :=
        normal_subgroupOf_center hZ (orbitAnnZ hZ q)
      (charQuotEquiv hZ (orbitAnnZ hZ q) (orbitAnnZ_le hZ q)).symm.trans (quotCharEquiv hZ q).symm
  (e₁.trans e₂).trans (orbitCosetEquivConjClasses hZ)

/-- Module-level top-subspace basis corresponding to `TauCeti.classSumBasis`. -/
noncomputable def classSumTopBasis [Fintype G] [DecidableEq G] :
    Module.Basis (ConjClasses G) ℂ
      (⊤ : Submodule ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G))) :=
  (TauCeti.classSumBasis (k := ℂ) (G := G)).map Submodule.topEquiv.symm

/-- Coercion of `classSumTopBasis` to `Z(ℂ[G])`. -/
@[simp]
theorem classSumTopBasis_coe [Fintype G] [DecidableEq G] (C : ConjClasses G) :
    ((classSumTopBasis C : (⊤ : Submodule ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)))) :
      Subalgebra.center ℂ (MonoidAlgebra ℂ G)) =
      TauCeti.classSumCenter (k := ℂ) C := by
  simp [classSumTopBasis, TauCeti.classSumBasis_apply]

/-- **Basis-index formula (equation `(3.4)`, `\label{eqn3-16}`)**:
`[B(G : Z) : B_conj(G)]² = ∏_{N ≤ Z} |Z / N|^{- |Z / N| · |I(G : Z)_N|}`. -/
theorem basisIndex_centralFamily_sq [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G)
    [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)]
    [Fintype {N : Subgroup G // N ≤ Z}] :
    basisIndex (classSumTopBasis (G := G))
        (fun C ↦ ⟨centralFamily hZ ((centralFamilyIndexEquiv hZ).symm C), Submodule.mem_top⟩) ^ 2 =
      ∏ N : {N : Subgroup G // N ≤ Z},
        ((((Nat.card Z / Nat.card N.1 : ℕ) : ℝ) ^
          ((Nat.card Z / Nat.card N.1) * orbitIndexCard hZ N.1))⁻¹) := by
  classical
  let _ : ∀ q : ConjClasses (G ⧸ Z), ((orbitAnnZ hZ q).subgroupOf Z).Normal :=
    fun q ↦ normal_subgroupOf_center hZ (orbitAnnZ hZ q)
  let _ : Fintype (ConjClasses (G ⧸ Z)) := Fintype.ofFinite _
  let _ : ∀ q : ConjClasses (G ⧸ Z), Fintype (Z ⧸ (orbitAnnZ hZ q).subgroupOf Z) :=
    fun _ ↦ Fintype.ofFinite _
  let eC := orbitCosetEquivConjClasses hZ
  let eB := quotCharEquiv hZ
  set F : ConjClasses G → (⊤ : Submodule ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G))) :=
    fun C ↦ ⟨centralFamily hZ ((centralFamilyIndexEquiv hZ).symm C), Submodule.mem_top⟩
  rw [basisIndex_def]
  set T : Matrix (ConjClasses G) (ConjClasses G) ℂ := (classSumTopBasis (G := G)).toMatrix F
  rw [show ‖T.det‖ = ‖(T.submatrix eC eC).det‖ by rw [Matrix.det_submatrix_equiv_self]]
  have hentry : ∀ (q₁ q₂ : ConjClasses (G ⧸ Z))
      (u₁ : Z ⧸ (orbitAnnZ hZ q₁).subgroupOf Z) (u₂ : Z ⧸ (orbitAnnZ hZ q₂).subgroupOf Z),
      (T.submatrix eC eC) ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ =
        if hq : q₁ = q₂ then
          (Nat.card (Z ⧸ (orbitAnnZ hZ q₂).subgroupOf Z) : ℂ)⁻¹ *
            star ((eB q₂ u₂ (hq ▸ u₁) : ℂˣ) : ℂ)
        else 0 := by
    intro q₁ q₂ u₁ u₂
    change (classSumTopBasis (G := G)).repr (F (eC ⟨q₂, u₂⟩)) (eC ⟨q₁, u₁⟩) = _
    have hsymm_eq : (centralFamilyIndexEquiv hZ).symm (eC ⟨q₂, u₂⟩) =
        ⟨(charQuotEquiv hZ (orbitAnnZ hZ q₂) (orbitAnnZ_le hZ q₂) (eB q₂ u₂)).1,
          ⟨q₂, (charQuotEquiv hZ (orbitAnnZ hZ q₂) (orbitAnnZ_le hZ q₂) (eB q₂ u₂)).2⟩⟩ := by
      apply (centralFamilyIndexEquiv hZ).injective; rw [Equiv.apply_symm_apply]
      change eC ⟨q₂, u₂⟩ =
        eC ⟨q₂, (eB q₂).symm ((charQuotEquiv hZ (orbitAnnZ hZ q₂) (orbitAnnZ_le hZ q₂)).symm
          (charQuotEquiv hZ (orbitAnnZ hZ q₂) (orbitAnnZ_le hZ q₂) (eB q₂ u₂)))⟩
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hF_val : (F (eC ⟨q₂, u₂⟩)).1 =
        (Nat.card (Z ⧸ (orbitAnnZ hZ q₂).subgroupOf Z) : ℂ)⁻¹ •
          ∑ u : Z ⧸ (orbitAnnZ hZ q₂).subgroupOf Z,
            star ((eB q₂ u₂ u : ℂˣ) : ℂ) •
              TauCeti.classSumCenter (k := ℂ) (eC ⟨q₂, u⟩) := by
      change centralFamily hZ ((centralFamilyIndexEquiv hZ).symm (eC ⟨q₂, u₂⟩)) = _
      rw [hsymm_eq, centralFamily, phiBasisVec_eq_sum_zQuot]
      dsimp only
      rw [(charQuotEquiv hZ (orbitAnnZ hZ q₂) (orbitAnnZ_le hZ q₂)).symm_apply_apply (eB q₂ u₂)]
      rfl
    have hrepr_eq : (classSumTopBasis (G := G)).repr (F (eC ⟨q₂, u₂⟩)) =
        (TauCeti.classSumBasis (k := ℂ) (G := G)).repr (F (eC ⟨q₂, u₂⟩)).1 := rfl
    rw [hrepr_eq, hF_val, map_smul, map_sum, Finsupp.smul_apply, fins_sum_apply, smul_eq_mul]
    simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← TauCeti.classSumBasis_apply,
      Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    split_ifs with hq
    · subst hq
      rw [Finset.sum_eq_single u₁]
      · simp
      · intro b _ hb
        simp [show eC ⟨q₁, b⟩ ≠ eC ⟨q₁, u₁⟩ from fun h ↦
          hb (eq_of_heq (Sigma.mk.inj_iff.mp (eC.injective h)).2)]
      · simp
    · rw [Finset.sum_eq_zero, mul_zero]
      intro b _
      simp [show eC ⟨q₂, b⟩ ≠ eC ⟨q₁, u₁⟩ from fun h ↦
        hq (Sigma.mk.inj_iff.mp (eC.injective h)).1.symm]
  have hblock : ∀ q₁ q₂ (u₁ : Z ⧸ (orbitAnnZ hZ q₁).subgroupOf Z)
      (u₂ : Z ⧸ (orbitAnnZ hZ q₂).subgroupOf Z),
      q₁ ≠ q₂ → (T.submatrix eC eC) ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ = 0 :=
    fun q₁ q₂ u₁ u₂ hne ↦ by rw [hentry, dite_eq_right hne]
  rw [det_blockDiagonal_sigma (T.submatrix eC eC) hblock, norm_prod, ← Finset.prod_pow]
  have hq_factor : ∀ q : ConjClasses (G ⧸ Z),
      ‖(Matrix.of fun u₁ u₂ : Z ⧸ (orbitAnnZ hZ q).subgroupOf Z ↦
          (T.submatrix eC eC) ⟨q, u₁⟩ ⟨q, u₂⟩).det‖ ^ 2 =
        ((((Nat.card Z / Nat.card (orbitAnnZ hZ q) : ℕ) : ℝ) ^
          (Nat.card Z / Nat.card (orbitAnnZ hZ q)))⁻¹) := by
    intro q
    let Q := Z ⧸ (orbitAnnZ hZ q).subgroupOf Z
    let _ : IsMulCommutative Q := isMulCommutative_quot_subgroupOf hZ (orbitAnnZ hZ q)
    have hmat_eq : (Matrix.of fun u₁ u₂ : Q ↦ (T.submatrix eC eC) ⟨q, u₁⟩ ⟨q, u₂⟩) =
        ((Nat.card Q : ℂ)⁻¹ • (Matrix.of fun u₂ u₁ : Q ↦ star ((eB q u₂ u₁ : ℂˣ) : ℂ))ᵀ) := by
      ext u₁ u₂
      rw [Matrix.of_apply, hentry q q u₁ u₂, dite_eq_left rfl, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
    rw [hmat_eq, Matrix.det_smul, Matrix.det_transpose, Fintype.card_eq_nat_card,
      norm_mul, norm_pow, norm_inv, Complex.norm_natCast, mul_pow, norm_det_charMatrix_sq (eB q)]
    have hcardQ := card_quot_subgroupOf_eq (orbitAnnZ hZ q) (orbitAnnZ_le hZ q)
    have hpow_ne : (Nat.card Q : ℝ) ^ Nat.card Q ≠ 0 :=
      pow_ne_zero _ (Nat.cast_pos.mpr Nat.card_pos).ne'
    rw [inv_pow, sq, mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one, hcardQ]
  simp_rw [hq_factor]
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := fun q : ConjClasses (G ⧸ Z) ↦ (⟨orbitAnnZ hZ q, orbitAnnZ_le hZ q⟩ :
      {N : Subgroup G // N ≤ Z}))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun N _ ↦ ?_
  have hconst : ∏ q ∈ Finset.univ.filter (fun q : ConjClasses (G ⧸ Z) ↦
        (⟨orbitAnnZ hZ q, orbitAnnZ_le hZ q⟩ : {N : Subgroup G // N ≤ Z}) = N),
        ((((Nat.card Z / Nat.card (orbitAnnZ hZ q) : ℕ) : ℝ) ^
          (Nat.card Z / Nat.card (orbitAnnZ hZ q)))⁻¹) =
      ∏ _q ∈ Finset.univ.filter (fun q : ConjClasses (G ⧸ Z) ↦ orbitAnnZ hZ q = N.1),
        ((((Nat.card Z / Nat.card N.1 : ℕ) : ℝ) ^ (Nat.card Z / Nat.card N.1))⁻¹) :=
    Finset.prod_congr (by ext q; simp [Subtype.ext_iff]) fun q hq ↦ by
      rw [(Finset.mem_filter.mp hq).2]
  rw [hconst, Finset.prod_const, card_filter_orbitAnnZ hZ N.1, inv_pow, ← pow_mul]

/-- The combined central family `B(G : Z)` is linearly independent over `ℂ`. -/
theorem linearIndependent_centralFamily [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) :
    LinearIndependent ℂ (centralFamily hZ) := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  let _ : Fintype {N : Subgroup G // N ≤ Z} := Fintype.ofFinite _
  set F : ConjClasses G → (⊤ : Submodule ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G))) :=
    fun C ↦ ⟨centralFamily hZ ((centralFamilyIndexEquiv hZ).symm C), Submodule.mem_top⟩
  have hpos_rhs : 0 < ∏ N : {N : Subgroup G // N ≤ Z},
      ((((Nat.card Z / Nat.card N.1 : ℕ) : ℝ) ^
        ((Nat.card Z / Nat.card N.1) * orbitIndexCard hZ N.1))⁻¹) :=
    Finset.prod_pos fun N _ ↦ inv_pos.mpr <| pow_pos
      (Nat.cast_pos.mpr (Nat.div_pos (Subgroup.card_le_of_le N.2) Nat.card_pos)) _
  rw [← basisIndex_centralFamily_sq hZ] at hpos_rhs
  have hdet_ne : ((classSumTopBasis (G := G)).toMatrix F).det ≠ 0 := fun h0 ↦ by
    rw [basisIndex_def, h0, norm_zero, zero_pow two_ne_zero] at hpos_rhs
    exact lt_irrefl 0 hpos_rhs
  have hinj : Function.Injective ((classSumTopBasis (G := G)).toMatrix F).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne))
  have hF_li : LinearIndependent ℂ F := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmul : ((classSumTopBasis (G := G)).toMatrix F).mulVec g = 0 := by
      ext i; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      set r := (classSumTopBasis (G := G)).repr.toLinearMap
      have hrepr := congrArg (fun v ↦ r v i) hg
      rw [map_sum, map_zero, fins_sum_apply, Finsupp.zero_apply] at hrepr
      rw [← hrepr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.toMatrix_apply, mul_comm]; rfl
    exact fun j ↦
      congrFun (hinj (hmul.trans ((classSumTopBasis (G := G)).toMatrix F).mulVec_zero.symm)) j
  have hval_li : LinearIndependent ℂ (fun C ↦ (F C).1) :=
    hF_li.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hcomp : centralFamily hZ = (fun C ↦ (F C).1) ∘ centralFamilyIndexEquiv hZ :=
    funext fun p ↦ by
      change centralFamily hZ p =
        centralFamily hZ ((centralFamilyIndexEquiv hZ).symm (centralFamilyIndexEquiv hZ p))
      rw [Equiv.symm_apply_apply]
  rw [hcomp]
  exact hval_li.comp (centralFamilyIndexEquiv hZ) (centralFamilyIndexEquiv hZ).injective

/-- **Lemma 3.2(2), linear independence**:
`B(G)_φ` (`phiBasisVec hZ φ (orbitRep hZ)`) is linearly independent over `ℂ`. -/
theorem linearIndependent_phiBasisVec [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    LinearIndependent ℂ (phiBasisVec hZ φ (orbitRep hZ)) :=
  (linearIndependent_centralFamily hZ).comp (fun q ↦ ⟨φ, q⟩) fun _ _ h ↦
    eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- `B(G)_φ` spans `phiIdeal hZ φ` over `ℂ`. -/
theorem span_phiBasisVec_eq_phiIdeal [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    Submodule.span ℂ (Set.range (phiBasisVec hZ φ (orbitRep hZ))) = phiIdeal hZ φ := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨q, rfl⟩; exact phiBasisVec_mem_phiIdeal hZ φ (orbitRep hZ) q
  · intro x hx
    rw [mem_phiIdeal_iff] at hx
    let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
    have hsum_x : x = ∑ C : ConjClasses G,
        (TauCeti.classSumBasis (k := ℂ) (G := G)).repr x C •
          TauCeti.classSumCenter (k := ℂ) C :=
      ((TauCeti.classSumBasis (k := ℂ) (G := G)).sum_repr x).symm.trans <|
        (Fintype.sum_congr _ _ fun _ ↦ rfl).trans <|
          Finset.sum_congr rfl fun C _ ↦ by rw [TauCeti.classSumBasis_apply]
    have hx_eq : x = centralIdempotent hZ φ * ∑ C : ConjClasses G,
        (TauCeti.classSumBasis (k := ℂ) (G := G)).repr x C •
          TauCeti.classSumCenter (k := ℂ) C := by
      conv_lhs => rw [← hx]
      rw [← hsum_x]
    rw [hx_eq, Finset.mul_sum]
    refine Submodule.sum_mem _ fun C _ ↦ ?_
    rw [Algebra.mul_smul_comm]
    refine Submodule.smul_mem _ _ ?_
    set q := ConjClasses.map (QuotientGroup.mk' Z) C
    obtain ⟨z, hz⟩ := (map_mk_eq_iff_exists_zMulClass hZ (orbitRep hZ q) C).mp
      (map_mk_orbitRep hZ q)
    rw [← hz, centralIdempotent_mul_classSumCenter_zMulClass]
    refine Submodule.smul_mem _ _ ?_
    by_cases hle : orbitAnnZ hZ q ≤ centralKer hZ φ
    · rw [← phiBasisVec_apply hZ φ (orbitRep hZ) ⟨q, hle⟩]
      exact Submodule.subset_span ⟨⟨q, hle⟩, rfl⟩
    · have hnot : ¬ annZ hZ (orbitRep hZ q) ≤ centralKer hZ φ := by rwa [← orbitAnnZ_def]
      rw [centralIdempotent_mul_classSumCenter_eq_zero_of_not_le hZ φ hnot]
      exact Submodule.zero_mem _

/-- **Lemma 3.2(2), basis construction (`\label{lemma2-2}`)**:
`B(G)_φ` forms a `ℂ`-basis of the central ideal `phiIdeal hZ φ = e_φ Z(ℂ[G])`. -/
noncomputable def phiBasis [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    Module.Basis {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} ℂ
      (phiIdeal hZ φ) :=
  Module.Basis.mk
    (v := fun q ↦ ⟨phiBasisVec hZ φ (orbitRep hZ) q, phiBasisVec_mem_phiIdeal hZ φ (orbitRep hZ) q⟩)
    (LinearIndependent.of_comp (phiIdeal hZ φ).subtype (linearIndependent_phiBasisVec hZ φ))
    (fun y _ ↦ by
      have hy : y.1 ∈ Submodule.span ℂ (Set.range (phiBasisVec hZ φ (orbitRep hZ))) := by
        rw [span_phiBasisVec_eq_phiIdeal]; exact y.2
      have hmap : Submodule.span ℂ (Set.range (phiBasisVec hZ φ (orbitRep hZ))) =
          (Submodule.span ℂ (Set.range fun q ↦
            (⟨phiBasisVec hZ φ (orbitRep hZ) q,
              phiBasisVec_mem_phiIdeal hZ φ (orbitRep hZ) q⟩ : phiIdeal hZ φ))).map
            (phiIdeal hZ φ).subtype := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [hmap, Submodule.mem_map] at hy
      obtain ⟨w, hw, hwy⟩ := hy
      exact Subtype.ext hwy ▸ hw)

/-- Coercion of `phiBasis hZ φ q` to `Z(ℂ[G])`. -/
@[simp]
theorem phiBasis_apply [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    (q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}) :
    (phiBasis hZ φ q : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) =
      phiBasisVec hZ φ (orbitRep hZ) q := by
  rw [phiBasis, Module.Basis.mk_apply]

/-- **Lemma 3.2(2), dimension formula (first equality, `\label{lemma2-2}`)**:
`dim_ℂ (e_φ Z(ℂ[G])) = ∑_{X ≤ ker φ} |I(G : Z)_X|`. -/
theorem finrank_phiIdeal_eq_sum_orbitIndexCard [Finite G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ)
    [Fintype {X : Subgroup G // X ≤ centralKer hZ φ}] :
    Module.finrank ℂ (phiIdeal hZ φ) =
      ∑ X : {X : Subgroup G // X ≤ centralKer hZ φ}, orbitIndexCard hZ X.1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  let _ : ∀ X : {X : Subgroup G // X ≤ centralKer hZ φ},
      Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q = X.1} := fun _ ↦ Fintype.ofFinite _
  rw [Module.finrank_eq_card_basis (phiBasis hZ φ)]
  simp_rw [orbitIndexCard_def, ← Fintype.card_eq_nat_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr
    { toFun := fun q ↦ ⟨⟨orbitAnnZ hZ q.1, q.2⟩, ⟨q.1, rfl⟩⟩
      invFun := fun p ↦ ⟨p.2.1, p.2.2.symm ▸ p.1.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, hq⟩⟩ ↦ by dsimp only at hq ⊢; subst hq; rfl }

/-- **Lemma 3.2(2), dimension formula (second equality, `\label{lemma2-2}`)**:
`dim_ℂ (e_φ Z(ℂ[G])) = |I(G / ker φ : Z / ker φ)_{1}|`. -/
theorem finrank_phiIdeal_eq_quotient [Finite G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    Module.finrank ℂ (phiIdeal hZ φ) =
      orbitIndexCard (quotCentralSubgroup_le_center hZ φ) ⊥ := by
  let _ : Fintype {X : Subgroup G // X ≤ centralKer hZ φ} := Fintype.ofFinite _
  rw [finrank_phiIdeal_eq_sum_orbitIndexCard hZ φ, sum_orbitIndexCard_le_centralKer hZ φ]

end Lemma32

/-! ### 5. Trivial central subgroup (`Z = ⊥`) -/

section TrivialSubgroup

variable {G : Type u} [Group G]

private theorem centralIdempotent_bot :
    centralIdempotent (bot_le : (⊥ : Subgroup G) ≤ Subgroup.center G) 1 = 1 := by
  classical
  let _ : Fintype (⊥ : Subgroup G) := Fintype.ofFinite _
  apply Subtype.ext
  rw [centralIdempotent_coe_eq_sum, Subgroup.card_bot, Nat.cast_one, inv_one, one_smul]
  have huniv : (Finset.univ : Finset (⊥ : Subgroup G)) = {1} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x 1
  rw [huniv, Finset.sum_singleton, map_one, Units.val_one, star_one, one_smul,
    OneMemClass.coe_one, map_one, OneMemClass.coe_one]

private noncomputable def botOrbitEquiv :
    {q : ConjClasses (G ⧸ (⊥ : Subgroup G)) //
      orbitAnnZ (bot_le : (⊥ : Subgroup G) ≤ Subgroup.center G) q ≤ centralKer bot_le 1} ≃
    ConjClasses G where
  toFun q := (QuotientGroup.quotientBot : G ⧸ (⊥ : Subgroup G) ≃* G).conjClassesEquiv q.1
  invFun C := ⟨(QuotientGroup.quotientBot : G ⧸ (⊥ : Subgroup G) ≃* G).conjClassesEquiv.symm C, by
    rw [centralKer_one]; exact orbitAnnZ_le bot_le _⟩
  left_inv q := Subtype.ext <|
    (QuotientGroup.quotientBot : G ⧸ (⊥ : Subgroup G) ≃* G).conjClassesEquiv.symm_apply_apply q.1
  right_inv C :=
    (QuotientGroup.quotientBot : G ⧸ (⊥ : Subgroup G) ≃* G).conjClassesEquiv.apply_symm_apply C

/-- For the trivial central subgroup `⊥ ≤ Z(G)`, `γ_1(G) = γ(G)` (lines 771–774). -/
@[simp]
theorem gammaPhi_bot [Finite G] :
    gammaPhi (bot_le : (⊥ : Subgroup G) ≤ Subgroup.center G) 1 = gammaVal G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  let _ : Fintype {q : ConjClasses (G ⧸ (⊥ : Subgroup G)) //
      orbitAnnZ (bot_le : (⊥ : Subgroup G) ≤ Subgroup.center G) q ≤ centralKer bot_le 1} :=
    Fintype.ofFinite _
  let rep : ConjClasses (G ⧸ (⊥ : Subgroup G)) → ConjClasses G :=
    (QuotientGroup.quotientBot : G ⧸ (⊥ : Subgroup G) ≃* G).conjClassesEquiv
  have hrep : ∀ q, ConjClasses.map (QuotientGroup.mk' (⊥ : Subgroup G)) (rep q) = q := fun q ↦ by
    obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (⊥ : Subgroup G) u
    simp only [rep, MulEquiv.conjClassesEquiv_mk, ConjClasses.map_mk]; rfl
  rw [gammaPhi_eq_gramDet_of_reps bot_le 1 rep hrep, gammaVal_eq_gramDet,
    ← gramDet_reindex (centerConj G)
      (fun C : ConjClasses G ↦ TauCeti.classSumCenter (k := ℂ) C) (botOrbitEquiv (G := G))]
  congr 1; funext q
  simp only [Function.comp_apply, phiBasisVec_apply, centralIdempotent_bot, one_mul, rep,
    botOrbitEquiv, Equiv.coe_fn_mk]

/-- For the trivial central subgroup `⊥ ≤ Z(G)`, `c_1(G) = c(G)` (lines 771–774). -/
@[simp]
theorem cPhi_bot [Finite G] :
    cPhi (bot_le : (⊥ : Subgroup G) ≤ Subgroup.center G) 1 = cVal G := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  let _ : Fintype {q : ConjClasses (G ⧸ (⊥ : Subgroup G)) //
      orbitAnnZ (bot_le : (⊥ : Subgroup G) ≤ Subgroup.center G) q ≤ centralKer bot_le 1} :=
    Fintype.ofFinite _
  rw [cPhi_eq_prod, cVal_eq_prod]
  refine Fintype.prod_equiv (botOrbitEquiv (G := G)) _ _ fun ⟨q₁, hq₁⟩ ↦ ?_
  have hann : orbitAnnZ (bot_le : (⊥ : Subgroup G) ≤ Subgroup.center G) q₁ = ⊥ :=
    le_bot_iff.mp (orbitAnnZ_le bot_le q₁)
  dsimp only
  rw [hann, Subgroup.card_bot, Nat.div_self zero_lt_one, Nat.div_one]
  obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q₁
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (⊥ : Subgroup G) u
  have heIdx : botOrbitEquiv ⟨ConjClasses.mk (QuotientGroup.mk' (⊥ : Subgroup G) g), hq₁⟩ =
      ConjClasses.mk g := by
    change (QuotientGroup.quotientBot : G ⧸ (⊥ : Subgroup G) ≃* G).conjClassesEquiv
        (ConjClasses.mk (QuotientGroup.mk' (⊥ : Subgroup G) g)) = ConjClasses.mk g
    rw [MulEquiv.conjClassesEquiv_mk]
    rfl
  rw [heIdx, ← ConjClasses.map_mk, orbitCentralizerCard_map_mk]

/-- For the trivial central subgroup `⊥ ≤ Z(G)`, `μ_1(G) = μ(G)` (equation on line 776). -/
@[simp]
theorem muPhi_bot [Finite G] :
    muPhi (bot_le : (⊥ : Subgroup G) ≤ Subgroup.center G) 1 = muVal G := by
  rw [muPhi_def, muVal_def, gammaPhi_bot, cPhi_bot]

end TrivialSubgroup

/-! ### 6. Section 3.2, Theorem 3.4: Factorization of `γ(G)`, `c(G)`, and `μ(G)` -/

section Factorization

variable {G : Type u} [Group G] {Z : Subgroup G}

/-- Distinct central characters give orthogonal subspaces under `centerInner`
(line 813: `⟨B(G)_φ | B(G)_ψ⟩ = 0` for `φ ≠ ψ`). -/
theorem centerInner_phiBasisVec_eq_zero_of_ne [Fintype G] [DecidableEq G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) {φ ψ : Z →* ℂˣ} (hne : φ ≠ ψ)
    (rep₁ rep₂ : ConjClasses (G ⧸ Z) → ConjClasses G)
    (q₁ : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ})
    (q₂ : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ ψ}) :
    centerInner (phiBasisVec hZ φ rep₁ q₁) (phiBasisVec hZ ψ rep₂ q₂) = 0 := by
  rw [centerInner_def, traceForm_def, phiBasisVec_apply, phiBasisVec_apply, centerConj_mul,
    centerConj_centralIdempotent]
  have hzero : centralIdempotent hZ φ * centerConj G (TauCeti.classSumCenter (k := ℂ) (rep₁ q₁.1)) *
      (centralIdempotent hZ ψ * TauCeti.classSumCenter (k := ℂ) (rep₂ q₂.1)) = 0 := by
    rw [mul_comm (centralIdempotent hZ φ) _, mul_assoc, ← mul_assoc (centralIdempotent hZ φ),
      centralIdempotent_mul_of_ne hZ hne, zero_mul, mul_zero]
  rw [hzero, map_zero, map_zero]

/-- **Equation `(3.6)` (`\label{gram3-11}`, line 820)**:
`γ(G) = (∏_{φ ∈ Irr(Z)} γ_φ(G)) · ∏_{N ≤ Z} |Z / N|^{|Z / N| · |I(G : Z)_N|}`. -/
theorem gammaVal_eq_prod_gammaPhi_mul [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    [Fintype {N : Subgroup G // N ≤ Z}] :
    gammaVal G =
      (∏ φ : Z →* ℂˣ, gammaPhi hZ φ) *
        ∏ N : {N : Subgroup G // N ≤ Z},
          ((Nat.card Z / Nat.card N.1 : ℕ) : ℝ) ^
            ((Nat.card Z / Nat.card N.1) * orbitIndexCard hZ N.1) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  let _ : ∀ φ : Z →* ℂˣ,
      Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    fun _ ↦ Fintype.ofFinite _
  set F : ConjClasses G → (⊤ : Submodule ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G))) :=
    fun C ↦ ⟨centralFamily hZ ((centralFamilyIndexEquiv hZ).symm C), Submodule.mem_top⟩
  have hgram_F : gramDet (centerConj G) (centralFamily hZ ∘ (centralFamilyIndexEquiv hZ).symm) =
      basisIndex (classSumTopBasis (G := G)) F ^ 2 * gammaVal G := by
    change gramDet (centerConj G) (fun C ↦ (F C).1) = _
    rw [gramDet_eq_basisIndex_sq_mul (centerConj G) (classSumTopBasis (G := G)) F,
      gammaVal_eq_gramDet]
    congr 2; funext C; exact classSumTopBasis_coe C
  have hgram_orth : gramDet (centerConj G) (centralFamily hZ) = ∏ φ : Z →* ℂˣ, gammaPhi hZ φ := by
    rw [gramDet_sigma_orthogonal (centerConj G) (centralFamily hZ)]
    · exact Finset.prod_congr rfl fun φ _ ↦
        (gammaPhi_eq_gramDet_of_reps hZ φ (orbitRep hZ) (map_mk_orbitRep hZ)).symm
    · intro φ ψ q₁ q₂ hne
      rw [← centerInner_def]
      exact centerInner_phiBasisVec_eq_zero_of_ne hZ hne (orbitRep hZ) (orbitRep hZ) q₁ q₂
  rw [gramDet_reindex (centerConj G) (centralFamily hZ) (centralFamilyIndexEquiv hZ).symm,
    hgram_orth, basisIndex_centralFamily_sq hZ, Finset.prod_inv_distrib] at hgram_F
  set P : ℝ := ∏ N : {N : Subgroup G // N ≤ Z},
    ((Nat.card Z / Nat.card N.1 : ℕ) : ℝ) ^ ((Nat.card Z / Nat.card N.1) * orbitIndexCard hZ N.1)
  have hP_pos : 0 < P := Finset.prod_pos fun N _ ↦ pow_pos
    (Nat.cast_pos.mpr (Nat.div_pos (Subgroup.card_le_of_le N.2) Nat.card_pos)) _
  calc
    gammaVal G = P * (P⁻¹ * gammaVal G) := by rw [← mul_assoc, mul_inv_cancel₀ hP_pos.ne', one_mul]
    _ = (∏ φ : Z →* ℂˣ, gammaPhi hZ φ) * P := by rw [← hgram_F, mul_comm]

/-- **Centralizer factorization (`c(G)` identity, lines 823–837)**:
`c(G) = (∏_{φ ∈ Irr(Z)} c_φ(G)) · ∏_{N ≤ Z} |Z / N|^{|Z / N| · |I(G : Z)_N|}`. -/
theorem cVal_eq_prod_cPhi_mul [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    [Fintype {N : Subgroup G // N ≤ Z}] :
    cVal G =
      (∏ φ : Z →* ℂˣ, cPhi hZ φ) *
        ∏ N : {N : Subgroup G // N ≤ Z},
          (Nat.card Z / Nat.card N.1) ^
            ((Nat.card Z / Nat.card N.1) * orbitIndexCard hZ N.1) := by
  classical
  let _ : ∀ q : ConjClasses (G ⧸ Z), ((orbitAnnZ hZ q).subgroupOf Z).Normal :=
    fun q ↦ normal_subgroupOf_center hZ (orbitAnnZ hZ q)
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  let _ : Fintype (ConjClasses (G ⧸ Z)) := Fintype.ofFinite _
  let _ : ∀ q : ConjClasses (G ⧸ Z), Fintype (Z ⧸ (orbitAnnZ hZ q).subgroupOf Z) :=
    fun _ ↦ Fintype.ofFinite _
  let _ : ∀ φ : Z →* ℂˣ,
      Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    fun _ ↦ Fintype.ofFinite _
  let _ : ∀ q : ConjClasses (G ⧸ Z),
      Fintype {φ : Z →* ℂˣ // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    fun _ ↦ Fintype.ofFinite _
  have hprod_cPhi : ∏ φ : Z →* ℂˣ, cPhi hZ φ =
      ∏ q : ConjClasses (G ⧸ Z),
        (orbitCentralizerCard hZ q / (Nat.card Z / Nat.card (orbitAnnZ hZ q))) ^
          (Nat.card Z / Nat.card (orbitAnnZ hZ q)) := by
    simp_rw [cPhi_eq_prod]
    rw [← Fintype.prod_sigma
      (f := fun p : (Σ φ : Z →* ℂˣ, {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}) ↦
        orbitCentralizerCard hZ p.2.1 / (Nat.card Z / Nat.card (orbitAnnZ hZ p.2.1)))]
    have hswap : (∏ p : (Σ φ : Z →* ℂˣ,
          {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}),
          orbitCentralizerCard hZ p.2.1 / (Nat.card Z / Nat.card (orbitAnnZ hZ p.2.1))) =
        ∏ p : (Σ q : ConjClasses (G ⧸ Z), {φ : Z →* ℂˣ // orbitAnnZ hZ q ≤ centralKer hZ φ}),
          orbitCentralizerCard hZ p.1 / (Nat.card Z / Nat.card (orbitAnnZ hZ p.1)) :=
      Fintype.prod_equiv
        { toFun := fun p ↦ ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
          invFun := fun p ↦ ⟨p.2.1, ⟨p.1, p.2.2⟩⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl } _ _ fun _ ↦ rfl
    rw [hswap, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]
    let _ : IsMulCommutative (Z ⧸ (orbitAnnZ hZ q).subgroupOf Z) :=
      isMulCommutative_quot_subgroupOf hZ (orbitAnnZ hZ q)
    rw [← Nat.card_congr (charQuotEquiv hZ (orbitAnnZ hZ q) (orbitAnnZ_le hZ q)),
      natCard_monoidHom_units_eq, card_quot_subgroupOf_eq (orbitAnnZ hZ q) (orbitAnnZ_le hZ q)]
  have hprod_scale : ∏ N : {N : Subgroup G // N ≤ Z},
      (Nat.card Z / Nat.card N.1) ^ ((Nat.card Z / Nat.card N.1) * orbitIndexCard hZ N.1) =
      ∏ q : ConjClasses (G ⧸ Z),
        (Nat.card Z / Nat.card (orbitAnnZ hZ q)) ^ (Nat.card Z / Nat.card (orbitAnnZ hZ q)) := by
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun q : ConjClasses (G ⧸ Z) ↦ (⟨orbitAnnZ hZ q, orbitAnnZ_le hZ q⟩ :
        {N : Subgroup G // N ≤ Z}))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun N _ ↦ ?_
    have hconst : ∏ q ∈ Finset.univ.filter (fun q : ConjClasses (G ⧸ Z) ↦
          (⟨orbitAnnZ hZ q, orbitAnnZ_le hZ q⟩ : {N : Subgroup G // N ≤ Z}) = N),
          (Nat.card Z / Nat.card (orbitAnnZ hZ q)) ^ (Nat.card Z / Nat.card (orbitAnnZ hZ q)) =
        ∏ _q ∈ Finset.univ.filter (fun q : ConjClasses (G ⧸ Z) ↦ orbitAnnZ hZ q = N.1),
          (Nat.card Z / Nat.card N.1) ^ (Nat.card Z / Nat.card N.1) :=
      Finset.prod_congr (by ext q; simp [Subtype.ext_iff]) fun q hq ↦ by
        rw [(Finset.mem_filter.mp hq).2]
    rw [hconst, Finset.prod_const, card_filter_orbitAnnZ hZ N.1, ← pow_mul]
  rw [hprod_cPhi, hprod_scale, ← Finset.prod_mul_distrib]
  simp_rw [show ∀ q : ConjClasses (G ⧸ Z),
      (orbitCentralizerCard hZ q / (Nat.card Z / Nat.card (orbitAnnZ hZ q))) ^
          (Nat.card Z / Nat.card (orbitAnnZ hZ q)) *
        (Nat.card Z / Nat.card (orbitAnnZ hZ q)) ^ (Nat.card Z / Nat.card (orbitAnnZ hZ q)) =
        (orbitCentralizerCard hZ q) ^ (Nat.card Z / Nat.card (orbitAnnZ hZ q)) from fun q ↦ by
    rw [← mul_pow, Nat.div_mul_cancel (natCard_div_orbitAnnZ_dvd_orbitCentralizerCard hZ q)]]
  rw [cVal_eq_prod, ← Fintype.prod_equiv (orbitCosetEquivConjClasses hZ)
    (fun p ↦ Nat.card G / Nat.card (orbitCosetEquivConjClasses hZ p).carrier)
    (fun C ↦ Nat.card G / Nat.card C.carrier) (fun _ ↦ rfl), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have hcoset : ∀ u : Z ⧸ (orbitAnnZ hZ q).subgroupOf Z,
      Nat.card G / Nat.card (orbitCosetEquivConjClasses hZ ⟨q, u⟩).carrier =
        orbitCentralizerCard hZ q := fun u ↦ by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective u
    change Nat.card G / Nat.card (zMulClass hZ z (orbitRep hZ q)).carrier = _
    rw [natCard_zMulClass, orbitCentralizerCard_def]
  simp_rw [hcoset]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
    card_quot_subgroupOf_eq (orbitAnnZ hZ q) (orbitAnnZ_le hZ q)]

/-- **Theorem 3.4 (`\label{thm3-7}`, `\label{gram3-12}`, line 855)**:
for any finite group `G` and central subgroup `Z ≤ Z(G)`,
`μ(G) = ∏_{φ ∈ Irr(Z)} μ_φ(G)`. -/
theorem muVal_eq_prod_muPhi [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G) :
    muVal G = ∏ φ : Z →* ℂˣ, muPhi hZ φ := by
  let _ : Fintype {N : Subgroup G // N ≤ Z} := Fintype.ofFinite _
  rw [muVal_def, gammaVal_eq_prod_gammaPhi_mul hZ, cVal_eq_prod_cPhi_mul hZ]
  push_cast
  set P : ℝ := ∏ N : {N : Subgroup G // N ≤ Z},
    ((Nat.card Z / Nat.card N.1 : ℕ) : ℝ) ^ ((Nat.card Z / Nat.card N.1) * orbitIndexCard hZ N.1)
  have hP_pos : 0 < P := Finset.prod_pos fun N _ ↦ pow_pos
    (Nat.cast_pos.mpr (Nat.div_pos (Subgroup.card_le_of_le N.2) Nat.card_pos)) _
  rw [mul_div_mul_right _ _ hP_pos.ne', ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun φ _ ↦ (muPhi_def hZ φ).symm

end Factorization

end Papers.arxiv_2408_16242
