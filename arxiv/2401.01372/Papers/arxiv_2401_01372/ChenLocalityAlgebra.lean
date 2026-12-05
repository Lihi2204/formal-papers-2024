module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Guo, Wenchuan Hu, Hongyu Xiang, Bin
   Zhang, "Hopf algebras for the shuffle algebra and fractions from multiple zeta values",
   arXiv:2401.01372, https://arxiv.org/abs/2401.01372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01372/README.md.
-/

public import Papers.arxiv_2401_01372.ChenWords
public import Papers.arxiv_2401_01372.ChenDerivations
public import PaperLib.Algebra.HopfAlgebra.LocalityAlgebra

/-!
# Locality Multi-Differential Graded Algebra of Chen Fractions and $\phi$ Isomorphism

This module formalizes the locality algebraic structures from Sections 3.1 and 4.1 of Li Guo,
Wenchuan Hu, Hongyu Xiang, and Bin Zhang, *Hopf algebras for the shuffle algebra and fractions
from multiple zeta values* (`arXiv:2401.01372`), under standard Lean axioms:

1. **Locality module and commutative locality algebra on $\mathbb{Q} F^{\mathrm{Ch}}$**:
   the symmetric disjoint-variable relation `Disjoint idx₁.varFinset idx₂.varFinset` on
   `chenBasis` induces `LocalityModule ℚ ChenFractionSpace` and `LocalityCommAlgebra ℚ
   ChenFractionSpace` via function multiplication in `ChenRatFunc` (`prop:localchen`), plus
   Example 3.2 in locality form.
2. **Locality multi-differential graded algebra**: `chenPartial i` (with $\partial_0 = 0$)
   preserves polars and satisfies the locality Leibniz rule, yielding
   `LocalityMultiDiffAlgebra ℚ ChenFractionSpace ℕ` and `LocalityGradedAlgebra ℚ
   ChenFractionSpace chenWeightSubmodule` (`p:chenlocda`).
3. **Distinct-variable word locality algebra and isomorphism $\phi$**:
   `DistinctWordSpace` carries the disjoint-variable locality commutative algebra structure
   (`eq:wordloc`), and $\phi$ promotes to a locality algebra isomorphism
   `phiLocalityAlgEquiv : LocalityAlgEquiv ℚ ChenFractionSpace DistinctWordSpace`
   (`prop:phiisomorphism`).

## Source correspondence

- `Shuffle_Hopf_AlgebraMZV.tex` Subsection 3.1 (`L810–894`):
  - Locality relation and `LocalityCommAlgebra` on $\mathbb{Q} F^{\mathrm{Ch}}$ (`L810–850`,
    `prop:localchen`): `chenLocalityModule`, `instLocalityCommAlgebraChenFractionSpace`,
    `chenFractionSpace_isLocal_iff`, `chenFrac_isLocal_iff`, `coe_lmul_chenFractionSpace`.
  - Example 3.2 (`L852–858`): `chenFrac_singleton_lmul_singleton`.
  - Locality derivations, weight grading, and multi-differential graded algebra (`L860–884`,
    `eq:diffa`, `eq:partial`, `p:chenlocda`): `chenPartial_preservesPolar`,
    `chenPartial_isLocalityDerivation`, `instLocalityMultiDiffAlgebraChenFractionSpace`,
    `instLocalityGradedAlgebraChenFractionSpace`.
- `Shuffle_Hopf_AlgebraMZV.tex` Subsection 4.1 (`L1175–1213`):
  - Distinct-variable word locality commutative algebra (`L1175–1186`, `eq:wordloc`):
    `distinctWordLocalityModule`, `instLocalityCommAlgebraDistinctWordSpace`,
    `distinctWordSpace_isLocal_iff`, `distinctWordBasis_isLocal_iff`.
  - Locality algebra isomorphism $\phi$ (`L1202–1213`, `prop:phiisomorphism`):
    `phiLocalityAlgEquiv`, `phiLocalityAlgEquiv_chenFrac`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_01372

open Locality
open scoped TensorProduct

/-! ### Part 1: Disjoint-Variable Locality Relation and Commutative Algebra on Chen Fractions -/

/-- The `LocalityModule ℚ ChenFractionSpace` induced by `chenBasis` and the disjoint-variable
relation `Disjoint idx₁.varFinset idx₂.varFinset`. -/
@[expose, instance_reducible]
noncomputable def chenLocalityModule : LocalityModule ℚ ChenFractionSpace where
  IsLocal f g :=
    ∀ idx₁ ∈ (chenBasis.repr f).support, ∀ idx₂ ∈ (chenBasis.repr g).support,
      Disjoint idx₁.varFinset idx₂.varFinset
  isLocal_symm h j hj i hi := (h i hi j hj).symm
  zero_mem_polar _ _ _ i hi := by simp at hi
  add_mem_polar hx hy u hu i hi j hj := by
    classical
    rw [map_add] at hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi' | hi'
    · exact hx u hu i hi' j hj
    · exact hy u hu i hi' j hj
  smul_mem_polar := fun r {_ x} hx u hu i hi j hj ↦ by
    have hsm : (chenBasis.repr (r • x)).support ⊆ (chenBasis.repr x).support := by
      rw [map_smul]; exact Finsupp.support_smul
    exact hx u hu i (hsm hi) j hj

private lemma chenLocalityModule_isLocal_iff (f g : ChenFractionSpace) :
    @IsLocal ChenFractionSpace
        (@LocalityAddCommMonoid.toLocalitySet ChenFractionSpace _
          (@LocalityModule.toLocalityAddCommMonoid ℚ ChenFractionSpace _ _ _ chenLocalityModule))
        f g ↔
      ∀ idx₁ ∈ (chenBasis.repr f).support, ∀ idx₂ ∈ (chenBasis.repr g).support,
        Disjoint idx₁.varFinset idx₂.varFinset := by
  rfl

private lemma coe_mul_mem_chenFractionSpace_of_isLocal {f g : ChenFractionSpace}
    (hfg : @IsLocal ChenFractionSpace chenLocalityModule.toLocalitySet f g) :
    (f : ChenRatFunc) * (g : ChenRatFunc) ∈ ChenFractionSpace := by
  have hf := chenBasis.linearCombination_repr f
  have hg := chenBasis.linearCombination_repr g
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hf hg
  have hf_coe : (f : ChenRatFunc) =
      ∑ idx₁ ∈ (chenBasis.repr f).support, (chenBasis.repr f) idx₁ • chenEval idx₁ := by
    conv_lhs => rw [← hf]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, ← coe_chenFrac idx₁]; rfl
  have hg_coe : (g : ChenRatFunc) =
      ∑ idx₂ ∈ (chenBasis.repr g).support, (chenBasis.repr g) idx₂ • chenEval idx₂ := by
    conv_lhs => rw [← hg]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun idx₂ _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, ← coe_chenFrac idx₂]; rfl
  rw [hf_coe, hg_coe, Finset.sum_mul_sum]
  refine Submodule.sum_mem _ fun idx₁ h1 ↦ Submodule.sum_mem _ fun idx₂ h2 ↦ ?_
  rw [smul_mul_smul_comm]
  exact Submodule.smul_mem _ _
    (chenEval_mul_mem_chenFractionSpace
      ((chenLocalityModule_isLocal_iff f g).mp hfg idx₁ h1 idx₂ h2))

private noncomputable def chenLmul (f g : ChenFractionSpace)
    (hfg : @IsLocal ChenFractionSpace chenLocalityModule.toLocalitySet f g) :
    ChenFractionSpace :=
  ⟨(f : ChenRatFunc) * (g : ChenRatFunc), by exact coe_mul_mem_chenFractionSpace_of_isLocal hfg⟩

private lemma chenLmul_isLocal_left {f g h : ChenFractionSpace}
    (hfg : @IsLocal ChenFractionSpace chenLocalityModule.toLocalitySet f g)
    (hfh : @IsLocal ChenFractionSpace chenLocalityModule.toLocalitySet f h)
    (hgh : @IsLocal ChenFractionSpace chenLocalityModule.toLocalitySet g h) :
    @IsLocal ChenFractionSpace chenLocalityModule.toLocalitySet (chenLmul f g hfg) h := by
  let _ : LocalityModule ℚ ChenFractionSpace := chenLocalityModule
  have hf := chenBasis.linearCombination_repr f
  have hg := chenBasis.linearCombination_repr g
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hf hg
  classical
  let term : ChenIdx → ChenIdx → ChenFractionSpace := fun idx₁ idx₂ ↦
    if hd : Disjoint idx₁.varFinset idx₂.varFinset then
      ((chenBasis.repr f) idx₁ * (chenBasis.repr g) idx₂) •
        ⟨chenEval idx₁ * chenEval idx₂, chenEval_mul_mem_chenFractionSpace hd⟩
    else 0
  have hsum : chenLmul f g hfg =
      ∑ idx₁ ∈ (chenBasis.repr f).support, ∑ idx₂ ∈ (chenBasis.repr g).support, term idx₁ idx₂ := by
    apply Subtype.ext
    change (f : ChenRatFunc) * (g : ChenRatFunc) =
      ((∑ idx₁ ∈ (chenBasis.repr f).support,
          ∑ idx₂ ∈ (chenBasis.repr g).support, term idx₁ idx₂ : ChenFractionSpace) : ChenRatFunc)
    have hf' : (f : ChenRatFunc) =
        ∑ idx₁ ∈ (chenBasis.repr f).support,
          (((chenBasis.repr f) idx₁ • chenBasis idx₁ : ChenFractionSpace) : ChenRatFunc) := by
      conv_lhs => rw [← hf]
      exact Submodule.coe_sum _ _ _
    have hg' : (g : ChenRatFunc) =
        ∑ idx₂ ∈ (chenBasis.repr g).support,
          (((chenBasis.repr g) idx₂ • chenBasis idx₂ : ChenFractionSpace) : ChenRatFunc) := by
      conv_lhs => rw [← hg]
      exact Submodule.coe_sum _ _ _
    rw [hf', hg', Submodule.coe_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx₁ h1 ↦ ?_
    have hcoe2 : ((∑ idx₂ ∈ (chenBasis.repr g).support, term idx₁ idx₂ : ChenFractionSpace) :
        ChenRatFunc) = ∑ idx₂ ∈ (chenBasis.repr g).support, (term idx₁ idx₂ : ChenRatFunc) :=
      Submodule.coe_sum _ _ _
    rw [hcoe2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx₂ h2 ↦ ?_
    have hd : Disjoint idx₁.varFinset idx₂.varFinset :=
      (chenLocalityModule_isLocal_iff f g).mp hfg idx₁ h1 idx₂ h2
    simp only [term, hd, ↓reduceDIte, Submodule.coe_smul_of_tower]
    change ((chenBasis.repr f) idx₁ • (chenFrac idx₁ : ChenRatFunc)) *
        ((chenBasis.repr g) idx₂ • (chenFrac idx₂ : ChenRatFunc)) = _
    rw [coe_chenFrac, coe_chenFrac, smul_mul_smul_comm]
  change IsLocal (chenLmul f g hfg) h
  rw [hsum]
  refine LocalitySet.IsLocal.sum_left _ fun idx₁ h1 ↦
    LocalitySet.IsLocal.sum_left _ fun idx₂ h2 ↦ ?_
  have hd : Disjoint idx₁.varFinset idx₂.varFinset :=
    (chenLocalityModule_isLocal_iff f g).mp hfg idx₁ h1 idx₂ h2
  simp only [term, hd, ↓reduceDIte]
  refine LocalitySet.IsLocal.smul_left _ ?_
  change @IsLocal ChenFractionSpace chenLocalityModule.toLocalitySet _ h
  rw [chenLocalityModule_isLocal_iff]
  intro idx' hidx' idx₃ h3
  have hsupp := chenEval_mul_support_varFinset_weight hd (Finsupp.mem_support_iff.mp hidx')
  rw [hsupp.1, Finset.disjoint_union_left]
  exact ⟨(chenLocalityModule_isLocal_iff f h).mp hfh idx₁ h1 idx₃ h3,
    (chenLocalityModule_isLocal_iff g h).mp hgh idx₂ h2 idx₃ h3⟩

/-- Bilinear extension of multiplication on `ChenFractionSpace` into `ChenRatFunc`. -/
noncomputable def chenMulLinear :
    ChenFractionSpace ⊗[ℚ] ChenFractionSpace →ₗ[ℚ] ChenRatFunc :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun b ↦ (a : ChenRatFunc) * (b : ChenRatFunc)
          map_add' := fun x y ↦ by rw [Submodule.coe_add, mul_add]
          map_smul' := fun q x ↦ by
            rw [Submodule.coe_smul_of_tower, Algebra.mul_smul_comm]; rfl }
      map_add' := fun x y ↦ LinearMap.ext fun b ↦ by
        simp [Submodule.coe_add, add_mul]
      map_smul' := fun q x ↦ LinearMap.ext fun b ↦ by
        change ((q • x : ChenFractionSpace) : ChenRatFunc) * (b : ChenRatFunc) =
          q • ((x : ChenRatFunc) * (b : ChenRatFunc))
        rw [Submodule.coe_smul_of_tower, Algebra.smul_mul_assoc] }

/-- Ternary linear extension of multiplication on `ChenFractionSpace` into `ChenRatFunc`. -/
noncomputable def chenMul3Linear :
    ChenFractionSpace ⊗[ℚ] (ChenFractionSpace ⊗[ℚ] ChenFractionSpace) →ₗ[ℚ] ChenRatFunc :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun t ↦ (a : ChenRatFunc) * chenMulLinear t
          map_add' := fun x y ↦ by rw [map_add, mul_add]
          map_smul' := fun q x ↦ by rw [map_smul, Algebra.mul_smul_comm]; rfl }
      map_add' := fun x y ↦ LinearMap.ext fun t ↦ by
        simp [Submodule.coe_add, add_mul]
      map_smul' := fun q x ↦ LinearMap.ext fun t ↦ by
        change ((q • x : ChenFractionSpace) : ChenRatFunc) * chenMulLinear t =
          q • ((x : ChenRatFunc) * chenMulLinear t)
        rw [Submodule.coe_smul_of_tower, Algebra.smul_mul_assoc] }

private lemma chenOne_isLocal (f : ChenFractionSpace) :
    @IsLocal ChenFractionSpace chenLocalityModule.toLocalitySet (1 : ChenFractionSpace) f := by
  rw [one_eq_chenFrac_empty, chenLocalityModule_isLocal_iff]
  intro idx₁ h₁ idx₂ _
  change idx₁ ∈ (chenBasis.repr (chenBasis ChenIdx.empty)).support at h₁
  rw [chenBasis.repr_self] at h₁
  have h1 : idx₁ = ChenIdx.empty := Finset.mem_singleton.mp (Finsupp.support_single_subset h₁)
  subst h1
  simp

private lemma chenMulLinear_mem_of_mem_localTensor
    {t : ChenFractionSpace ⊗[ℚ] ChenFractionSpace}
    (ht : t ∈ @localTensor ℚ ChenFractionSpace _ _ _ chenLocalityModule) :
    chenMulLinear t ∈ ChenFractionSpace := by
  refine Submodule.span_induction (p := fun x _ ↦ chenMulLinear x ∈ ChenFractionSpace)
    (fun _ h ↦ ?_) (by simp)
    (fun _ _ _ _ ihx ihy ↦ by rw [map_add]; exact Submodule.add_mem _ ihx ihy)
    (fun r _ _ ihx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ihx) ht
  rcases h with ⟨a, b, hab, rfl⟩
  exact coe_mul_mem_chenFractionSpace_of_isLocal hab

private lemma chenMul3Linear_mem_of_mem_localTripleTensor
    {t : ChenFractionSpace ⊗[ℚ] (ChenFractionSpace ⊗[ℚ] ChenFractionSpace)}
    (ht : t ∈ @localTripleTensor ℚ ChenFractionSpace _ _ _ chenLocalityModule) :
    chenMul3Linear t ∈ ChenFractionSpace := by
  refine Submodule.span_induction (p := fun x _ ↦ chenMul3Linear x ∈ ChenFractionSpace)
    (fun _ h ↦ ?_) (by simp)
    (fun _ _ _ _ ihx ihy ↦ by rw [map_add]; exact Submodule.add_mem _ ihx ihy)
    (fun r _ _ ihx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ihx) ht
  rcases h with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have habc := chenLocalityModule.isLocal_symm (chenLmul_isLocal_left
    (chenLocalityModule.isLocal_symm hbc) (chenLocalityModule.isLocal_symm hac)
    (chenLocalityModule.isLocal_symm hab))
  have hbc_comm : chenLmul b c hbc = chenLmul c b (chenLocalityModule.isLocal_symm hbc) :=
    Subtype.ext (mul_comm _ _)
  rw [← hbc_comm] at habc
  change (a : ChenRatFunc) * ((b : ChenRatFunc) * (c : ChenRatFunc)) ∈ ChenFractionSpace
  exact coe_mul_mem_chenFractionSpace_of_isLocal habc

/-- Proposition 3.1 (`prop:localchen`): restricted rational function multiplication equips
$\mathbb{Q} F^{\mathrm{Ch}}$ with a commutative locality $\mathbb{Q}$-algebra structure. -/
noncomputable instance instLocalityCommAlgebraChenFractionSpace :
    LocalityCommAlgebra ℚ ChenFractionSpace :=
  let _ : LocalityModule ℚ ChenFractionSpace := chenLocalityModule
  { toLocalityModule := chenLocalityModule
    toOne := instOneChenFractionSpace
    lmul := fun f g hfg ↦
      ⟨(f : ChenRatFunc) * (g : ChenRatFunc), by exact coe_mul_mem_chenFractionSpace_of_isLocal hfg⟩
    lmulTensor :=
      LinearMap.codRestrict ChenFractionSpace
        (chenMulLinear.comp (localTensor ℚ ChenFractionSpace).subtype)
        (fun ⟨_, ht⟩ ↦ by exact chenMulLinear_mem_of_mem_localTensor ht)
    lmulTensor_tmul := fun {_ _} _ ↦ by exact Subtype.ext rfl
    lmul_isLocal_left := fun hfg hfh hgh ↦ by exact chenLmul_isLocal_left hfg hfh hgh
    lmul_isLocal_right := fun {a b c} hab hac hbc ↦ by
      have hcomm :
          (⟨(b : ChenRatFunc) * (c : ChenRatFunc),
              coe_mul_mem_chenFractionSpace_of_isLocal hbc⟩ : ChenFractionSpace) =
            chenLmul c b (chenLocalityModule.isLocal_symm hbc) := Subtype.ext (mul_comm _ _)
      rw [hcomm]
      exact chenLocalityModule.isLocal_symm
        (chenLmul_isLocal_left (chenLocalityModule.isLocal_symm hbc)
          (chenLocalityModule.isLocal_symm hac) (chenLocalityModule.isLocal_symm hab))
    lmul_assoc := fun _ _ _ ↦ by exact Subtype.ext (mul_assoc _ _ _)
    lmulTripleTensor :=
      LinearMap.codRestrict ChenFractionSpace
        (chenMul3Linear.comp (localTripleTensor ℚ ChenFractionSpace).subtype)
        (fun ⟨_, ht⟩ ↦ by exact chenMul3Linear_mem_of_mem_localTripleTensor ht)
    lmulTripleTensor_tmul := fun {_ _ _} _ _ _ ↦ by exact Subtype.ext rfl
    one_isLocal := fun a ↦ by exact chenOne_isLocal a
    lmul_one_left := fun a ↦ by
      apply Subtype.ext
      change ((1 : ChenFractionSpace) : ChenRatFunc) * (a : ChenRatFunc) = (a : ChenRatFunc)
      rw [coe_one_chenFractionSpace, one_mul]
    lmul_one_right := fun a ↦ by
      apply Subtype.ext
      change (a : ChenRatFunc) * ((1 : ChenFractionSpace) : ChenRatFunc) = (a : ChenRatFunc)
      rw [coe_one_chenFractionSpace, mul_one]
    lmul_comm := fun _ ↦ by exact Subtype.ext (mul_comm _ _) }

/-- Characterization of locality in `ChenFractionSpace`: `f ⊤ g` iff all basis indices in their
supports have disjoint variable sets. -/
theorem chenFractionSpace_isLocal_iff (f g : ChenFractionSpace) :
    IsLocal f g ↔
      ∀ idx₁ ∈ (chenBasis.repr f).support, ∀ idx₂ ∈ (chenBasis.repr g).support,
        Disjoint idx₁.varFinset idx₂.varFinset := by
  rfl

/-- Two basis Chen fractions are local iff their variable sets are disjoint. -/
@[simp, grind =]
theorem chenFrac_isLocal_iff (idx₁ idx₂ : ChenIdx) :
    IsLocal (chenFrac idx₁) (chenFrac idx₂) ↔ Disjoint idx₁.varFinset idx₂.varFinset := by
  rw [chenFractionSpace_isLocal_iff]
  change (∀ a ∈ (chenBasis.repr (chenBasis idx₁)).support,
      ∀ b ∈ (chenBasis.repr (chenBasis idx₂)).support, Disjoint a.varFinset b.varFinset) ↔
    Disjoint idx₁.varFinset idx₂.varFinset
  rw [chenBasis.repr_self, chenBasis.repr_self]
  refine ⟨fun h ↦ h idx₁ ?_ idx₂ ?_, fun h a ha b hb ↦ ?_⟩
  · exact Finsupp.mem_support_iff.mpr (by rw [Finsupp.single_eq_same]; exact one_ne_zero)
  · exact Finsupp.mem_support_iff.mpr (by rw [Finsupp.single_eq_same]; exact one_ne_zero)
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ha),
      Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
    exact h

/-- Coercion of `lmul f g hfg` to `ChenRatFunc` equals `(f : ChenRatFunc) * (g : ChenRatFunc)`. -/
@[simp, grind =]
theorem coe_lmul_chenFractionSpace {f g : ChenFractionSpace} (hfg : IsLocal f g) :
    ((lmul f g hfg : ChenFractionSpace) : ChenRatFunc) = (f : ChenRatFunc) * (g : ChenRatFunc) := by
  rfl

/-- Example 3.2 in locality form: for distinct variables $i \ne j$,
$\binom{1}{x_i} \top \binom{1}{x_j}$ and
$\binom{1}{x_i} \cdot \binom{1}{x_j} = \binom{1,1}{x_j, x_i} + \binom{1,1}{x_i, x_j}$. -/
theorem chenFrac_singleton_lmul_singleton {i j : ℕ+} (hij : i ≠ j) :
    let fi := chenFrac (ChenIdx.ofLists [1] [i] rfl (List.nodup_singleton i))
    let fj := chenFrac (ChenIdx.ofLists [1] [j] rfl (List.nodup_singleton j))
    ∃ hloc : IsLocal fi fj,
      lmul fi fj hloc =
        chenFrac (ChenIdx.ofLists [1, 1] [j, i] rfl (by simp [hij.symm])) +
          chenFrac (ChenIdx.ofLists [1, 1] [i, j] rfl (by simp [hij])) := by
  intro fi fj
  have hloc : IsLocal fi fj := by
    rw [chenFrac_isLocal_iff, ChenIdx.varFinset_ofLists, ChenIdx.varFinset_ofLists]
    simpa using hij
  refine ⟨hloc, Subtype.ext ?_⟩
  rw [coe_lmul_chenFractionSpace, Submodule.coe_add]
  simp only [fi, fj, coe_chenFrac]
  exact chenEval_singleton_mul_singleton hij

/-! ### Part 2: Locality Multi-Differential Graded Algebra of Chen Fractions -/

/-- Every partial derivation `chenPartial i` preserves polars on `ChenFractionSpace`. -/
theorem chenPartial_preservesPolar (i : ℕ) : PreservesPolar (chenPartial i) := by
  intro f g hfg
  rw [chenFractionSpace_isLocal_iff]
  intro idx' hidx' idx₂ h2
  have hf := chenBasis.linearCombination_repr f
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hf
  have hmap : chenPartial i f =
      ∑ idx₁ ∈ (chenBasis.repr f).support,
        (chenBasis.repr f) idx₁ • chenPartial i (chenBasis idx₁) := by
    conv_lhs => rw [← hf, map_sum]
    refine Finset.sum_congr rfl fun idx₁ _ ↦ by rw [map_smul]
  rw [hmap, map_sum, Finsupp.mem_support_iff] at hidx'
  have hex : ∃ idx₁ ∈ (chenBasis.repr f).support,
      (chenBasis.repr (chenPartial i (chenBasis idx₁))) idx' ≠ 0 := by
    by_contra hnot
    push Not at hnot
    apply hidx'
    rw [← Finsupp.lapply_apply (R := ℚ), map_sum]
    refine Finset.sum_eq_zero fun idx₁ h1 ↦ ?_
    rw [Finsupp.lapply_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      hnot idx₁ h1, mul_zero]
  rcases hex with ⟨idx₁, h1, hsupp₁⟩
  have hvar := chenBasis_repr_chenPartial_varFinset_subset i idx₁ idx' hsupp₁
  rw [hvar]
  exact (chenFractionSpace_isLocal_iff f g).mp hfg idx₁ h1 idx₂ h2

/-- Every partial derivation `chenPartial i` is a locality derivation on `ChenFractionSpace`. -/
theorem chenPartial_isLocalityDerivation (i : ℕ) : IsLocalityDerivation (chenPartial i) := by
  rw [isLocalityDerivation_iff]
  refine ⟨chenPartial_preservesPolar i, fun f g hfg h1 h2 ↦ Subtype.ext ?_⟩
  rw [Submodule.coe_add, coe_lmul_chenFractionSpace, coe_lmul_chenFractionSpace]
  exact coe_chenPartial_mul i (coe_lmul_chenFractionSpace hfg).symm

/-- Multi-differential structure on `ChenFractionSpace` via `{chenPartial i}`. -/
noncomputable instance instLocalityMultiDiffAlgebraChenFractionSpace :
    LocalityMultiDiffAlgebra ℚ ChenFractionSpace ℕ where
  deriv := chenPartial
  deriv_preservesPolar := chenPartial_preservesPolar
  deriv_comm := chenPartial_comm
  deriv_isLocalityDerivation := chenPartial_isLocalityDerivation

/-- `ℕ`-graded locality algebra structure on `ChenFractionSpace` by `chenWeightSubmodule`. -/
noncomputable instance instLocalityGradedAlgebraChenFractionSpace :
    LocalityGradedAlgebra ℚ ChenFractionSpace chenWeightSubmodule where
  decompose' := directSum_isInternal_chenWeightSubmodule
  one_mem_zero := one_mem_chenWeightSubmodule_zero
  lmul_mem {m n f g} hf hg hfg := by
    rw [mem_chenWeightSubmodule_iff] at hf hg ⊢
    intro idx' hidx'
    have hf_repr := chenBasis.linearCombination_repr f
    have hg_repr := chenBasis.linearCombination_repr g
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hf_repr hg_repr
    classical
    let term : ChenIdx → ChenIdx → ChenFractionSpace := fun idx₁ idx₂ ↦
      if hd : Disjoint idx₁.varFinset idx₂.varFinset then
        ((chenBasis.repr f) idx₁ * (chenBasis.repr g) idx₂) •
          ⟨chenEval idx₁ * chenEval idx₂, chenEval_mul_mem_chenFractionSpace hd⟩
      else 0
    have hmul_sum : lmul f g hfg =
        ∑ idx₁ ∈ (chenBasis.repr f).support, ∑ idx₂ ∈ (chenBasis.repr g).support,
          term idx₁ idx₂ := by
      apply Subtype.ext
      rw [coe_lmul_chenFractionSpace]
      have hf' : (f : ChenRatFunc) =
          ∑ idx₁ ∈ (chenBasis.repr f).support,
            (((chenBasis.repr f) idx₁ • chenBasis idx₁ : ChenFractionSpace) : ChenRatFunc) := by
        conv_lhs => rw [← hf_repr]
        exact Submodule.coe_sum _ _ _
      have hg' : (g : ChenRatFunc) =
          ∑ idx₂ ∈ (chenBasis.repr g).support,
            (((chenBasis.repr g) idx₂ • chenBasis idx₂ : ChenFractionSpace) : ChenRatFunc) := by
        conv_lhs => rw [← hg_repr]
        exact Submodule.coe_sum _ _ _
      rw [hf', hg', Submodule.coe_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx₁ h1 ↦ ?_
      have hcoe2 : ((∑ idx₂ ∈ (chenBasis.repr g).support, term idx₁ idx₂ : ChenFractionSpace) :
          ChenRatFunc) = ∑ idx₂ ∈ (chenBasis.repr g).support, (term idx₁ idx₂ : ChenRatFunc) :=
        Submodule.coe_sum _ _ _
      rw [hcoe2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx₂ h2 ↦ ?_
      have hd : Disjoint idx₁.varFinset idx₂.varFinset :=
        (chenFractionSpace_isLocal_iff f g).mp hfg idx₁ h1 idx₂ h2
      simp only [term, hd, ↓reduceDIte, Submodule.coe_smul_of_tower]
      change ((chenBasis.repr f) idx₁ • (chenFrac idx₁ : ChenRatFunc)) *
          ((chenBasis.repr g) idx₂ • (chenFrac idx₂ : ChenRatFunc)) = _
      rw [coe_chenFrac, coe_chenFrac, smul_mul_smul_comm]
    rw [hmul_sum, map_sum] at hidx'
    have hex : ∃ idx₁ ∈ (chenBasis.repr f).support, ∃ idx₂ ∈ (chenBasis.repr g).support,
        (chenBasis.repr (term idx₁ idx₂)) idx' ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hidx'
      rw [← Finsupp.lapply_apply (R := ℚ), map_sum]
      refine Finset.sum_eq_zero fun idx₁ h1 ↦ ?_
      rw [map_sum, Finsupp.lapply_apply, ← Finsupp.lapply_apply (R := ℚ), map_sum]
      refine Finset.sum_eq_zero fun idx₂ h2 ↦ ?_
      exact hnot idx₁ h1 idx₂ h2
    rcases hex with ⟨idx₁, h1, idx₂, h2, hne'⟩
    have hd : Disjoint idx₁.varFinset idx₂.varFinset :=
      (chenFractionSpace_isLocal_iff f g).mp hfg idx₁ h1 idx₂ h2
    simp only [term, hd, ↓reduceDIte, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      at hne'
    have hsupp := chenEval_mul_support_varFinset_weight hd (right_ne_zero_of_mul hne')
    rw [hsupp.2, hf idx₁ (Finsupp.mem_support_iff.mp h1), hg idx₂ (Finsupp.mem_support_iff.mp h2)]

/-- Proposition 3.3 (`p:chenlocda`): `ChenFractionSpace` is a locality multi-differential graded
commutative $\mathbb{Q}$-algebra. -/
theorem chenFractionSpace_localityMultiDiffGraded :
    Nonempty (LocalityMultiDiffAlgebra ℚ ChenFractionSpace ℕ) ∧
      LocalityGradedAlgebra ℚ ChenFractionSpace chenWeightSubmodule :=
  ⟨⟨inferInstance⟩, inferInstance⟩

/-! ### Part 3: Distinct-Variable Word Locality Algebra and Locality Isomorphism $\phi$ -/

/-- The `LocalityModule ℚ DistinctWordSpace` induced by `distinctWordBasis` and disjoint variable
sets `Disjoint idx₁.varFinset idx₂.varFinset` (Eq. `eq:wordloc`). -/
@[expose, instance_reducible]
noncomputable def distinctWordLocalityModule : LocalityModule ℚ DistinctWordSpace where
  IsLocal u v :=
    ∀ idx₁ ∈ (distinctWordBasis.repr u).support, ∀ idx₂ ∈ (distinctWordBasis.repr v).support,
      Disjoint idx₁.varFinset idx₂.varFinset
  isLocal_symm h j hj i hi := (h i hi j hj).symm
  zero_mem_polar _ _ _ i hi := by simp at hi
  add_mem_polar hx hy u hu i hi j hj := by
    classical
    rw [map_add] at hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi' | hi'
    · exact hx u hu i hi' j hj
    · exact hy u hu i hi' j hj
  smul_mem_polar := fun r {_ x} hx u hu i hi j hj ↦ by
    have hsm : (distinctWordBasis.repr (r • x)).support ⊆ (distinctWordBasis.repr x).support := by
      rw [map_smul]; exact Finsupp.support_smul
    exact hx u hu i (hsm hi) j hj

private lemma distinctWordLocalityModule_isLocal_iff (u v : DistinctWordSpace) :
    @IsLocal DistinctWordSpace
        (@LocalityAddCommMonoid.toLocalitySet DistinctWordSpace _
          (@LocalityModule.toLocalityAddCommMonoid ℚ DistinctWordSpace _ _ _
            distinctWordLocalityModule))
        u v ↔
      ∀ idx₁ ∈ (distinctWordBasis.repr u).support, ∀ idx₂ ∈ (distinctWordBasis.repr v).support,
        Disjoint idx₁.varFinset idx₂.varFinset := by
  rfl

private lemma distinctWordSpace_one_mem : (1 : InfWordShuffleAlgebra) ∈ DistinctWordSpace := by
  rw [← InfWordShuffleAlgebra.singleWord_one_one, ← wordOfChenIdx_empty, ← coe_distinctWordBasis]
  exact (distinctWordBasis ChenIdx.empty).2

/-- Unit element $1 \in \mathbb{Q} W_1$. -/
noncomputable instance instOneDistinctWordSpace : One DistinctWordSpace :=
  ⟨⟨1, by exact distinctWordSpace_one_mem⟩⟩

/-- Coercion of `(1 : DistinctWordSpace)` to `InfWordShuffleAlgebra` is `1`. -/
@[simp]
theorem coe_one_distinctWordSpace :
    ((1 : DistinctWordSpace) : InfWordShuffleAlgebra) = 1 :=
  rfl

private lemma distinctWord_mul_mem_of_isLocal {u v : DistinctWordSpace}
    (huv : @IsLocal DistinctWordSpace distinctWordLocalityModule.toLocalitySet u v) :
    (u : InfWordShuffleAlgebra) * (v : InfWordShuffleAlgebra) ∈ DistinctWordSpace := by
  have hu := distinctWordBasis.linearCombination_repr u
  have hv := distinctWordBasis.linearCombination_repr v
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hu hv
  have hu_coe : (u : InfWordShuffleAlgebra) =
      ∑ idx₁ ∈ (distinctWordBasis.repr u).support,
        (distinctWordBasis.repr u) idx₁ • (distinctWordBasis idx₁ : InfWordShuffleAlgebra) := by
    conv_lhs => rw [← hu]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
    rw [Submodule.coe_smul_of_tower]
  have hv_coe : (v : InfWordShuffleAlgebra) =
      ∑ idx₂ ∈ (distinctWordBasis.repr v).support,
        (distinctWordBasis.repr v) idx₂ • (distinctWordBasis idx₂ : InfWordShuffleAlgebra) := by
    conv_lhs => rw [← hv]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun idx₂ _ ↦ ?_
    rw [Submodule.coe_smul_of_tower]
  rw [hu_coe, hv_coe, Finset.sum_mul_sum]
  refine Submodule.sum_mem _ fun idx₁ h1 ↦ Submodule.sum_mem _ fun idx₂ h2 ↦ ?_
  rw [smul_mul_smul_comm]
  exact Submodule.smul_mem _ _
    (distinctWord_mul_mem ((distinctWordLocalityModule_isLocal_iff u v).mp huv idx₁ h1 idx₂ h2))

private noncomputable def distinctWordLmul (u v : DistinctWordSpace)
    (huv : @IsLocal DistinctWordSpace distinctWordLocalityModule.toLocalitySet u v) :
    DistinctWordSpace :=
  ⟨(u : InfWordShuffleAlgebra) * (v : InfWordShuffleAlgebra), distinctWord_mul_mem_of_isLocal huv⟩

private lemma phiLinearEquiv_isLocal_distinct_iff (f g : ChenFractionSpace) :
    @IsLocal DistinctWordSpace
        (@LocalityAddCommMonoid.toLocalitySet DistinctWordSpace _
          (@LocalityModule.toLocalityAddCommMonoid ℚ DistinctWordSpace _ _ _
            distinctWordLocalityModule))
        (phiLinearEquiv f) (phiLinearEquiv g) ↔
      IsLocal f g := by
  have hrepr : ∀ x : ChenFractionSpace,
      distinctWordBasis.repr (phiLinearEquiv x) = chenBasis.repr x := by
    intro x
    have hx := chenBasis.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hx
    conv_lhs => rw [← hx, map_sum]
    ext idx
    rw [map_sum, ← Finsupp.lapply_apply (R := ℚ), map_sum]
    change (∑ idx₁ ∈ (chenBasis.repr x).support,
        distinctWordBasis.repr (phiLinearEquiv ((chenBasis.repr x) idx₁ • chenBasis idx₁)) idx) =
      (chenBasis.repr x) idx
    have hterm : ∀ idx₁ : ChenIdx,
        distinctWordBasis.repr (phiLinearEquiv ((chenBasis.repr x) idx₁ • chenBasis idx₁)) idx =
          Finsupp.single idx₁ ((chenBasis.repr x) idx₁) idx := fun idx₁ ↦ by
      rw [map_smul, map_smul]
      change (chenBasis.repr x) idx₁ *
          (distinctWordBasis.repr (phiLinearEquiv (chenFrac idx₁))) idx = _
      rw [phiLinearEquiv_chenFrac, distinctWordBasis.repr_self, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    by_cases hmem : idx ∈ (chenBasis.repr x).support
    · rw [Finset.sum_eq_single idx (fun idx₁ _ hne ↦ Finsupp.single_eq_of_ne hne.symm)
        (fun hnot ↦ absurd hmem hnot), Finsupp.single_eq_same]
    · rw [Finsupp.notMem_support_iff.mp hmem]
      exact Finset.sum_eq_zero fun idx₁ h1 ↦
        Finsupp.single_eq_of_ne fun h ↦ hmem (h ▸ h1)
  rw [distinctWordLocalityModule_isLocal_iff, chenFractionSpace_isLocal_iff]
  simp only [hrepr]

private lemma phiLinearEquiv_lmul (f g : ChenFractionSpace) (hfg : IsLocal f g) :
    phiLinearEquiv (lmul f g hfg) =
      distinctWordLmul (phiLinearEquiv f) (phiLinearEquiv g)
        ((phiLinearEquiv_isLocal_distinct_iff f g).mpr hfg) := by
  have hf := chenBasis.linearCombination_repr f
  have hg := chenBasis.linearCombination_repr g
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hf hg
  classical
  let term : ChenIdx → ChenIdx → ChenFractionSpace := fun idx₁ idx₂ ↦
    if hd : Disjoint idx₁.varFinset idx₂.varFinset then
      ((chenBasis.repr f) idx₁ * (chenBasis.repr g) idx₂) •
        ⟨chenEval idx₁ * chenEval idx₂, chenEval_mul_mem_chenFractionSpace hd⟩
    else 0
  have hmul_eq : lmul f g hfg =
      ∑ idx₁ ∈ (chenBasis.repr f).support, ∑ idx₂ ∈ (chenBasis.repr g).support,
        term idx₁ idx₂ := by
    apply Subtype.ext
    rw [coe_lmul_chenFractionSpace]
    have hf' : (f : ChenRatFunc) =
        ∑ idx₁ ∈ (chenBasis.repr f).support,
          (((chenBasis.repr f) idx₁ • chenBasis idx₁ : ChenFractionSpace) : ChenRatFunc) := by
      conv_lhs => rw [← hf]
      exact Submodule.coe_sum _ _ _
    have hg' : (g : ChenRatFunc) =
        ∑ idx₂ ∈ (chenBasis.repr g).support,
          (((chenBasis.repr g) idx₂ • chenBasis idx₂ : ChenFractionSpace) : ChenRatFunc) := by
      conv_lhs => rw [← hg]
      exact Submodule.coe_sum _ _ _
    rw [hf', hg', Submodule.coe_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx₁ h1 ↦ ?_
    have hcoe2 : ((∑ idx₂ ∈ (chenBasis.repr g).support, term idx₁ idx₂ : ChenFractionSpace) :
        ChenRatFunc) = ∑ idx₂ ∈ (chenBasis.repr g).support, (term idx₁ idx₂ : ChenRatFunc) :=
      Submodule.coe_sum _ _ _
    rw [hcoe2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx₂ h2 ↦ ?_
    have hd : Disjoint idx₁.varFinset idx₂.varFinset :=
      (chenFractionSpace_isLocal_iff f g).mp hfg idx₁ h1 idx₂ h2
    simp only [term, hd, ↓reduceDIte, Submodule.coe_smul_of_tower]
    change ((chenBasis.repr f) idx₁ • (chenFrac idx₁ : ChenRatFunc)) *
        ((chenBasis.repr g) idx₂ • (chenFrac idx₂ : ChenRatFunc)) = _
    rw [coe_chenFrac, coe_chenFrac, smul_mul_smul_comm]
  rw [hmul_eq, map_sum]
  let termW : ChenIdx → ChenIdx → DistinctWordSpace := fun idx₁ idx₂ ↦
    if hd : Disjoint idx₁.varFinset idx₂.varFinset then
      ((chenBasis.repr f) idx₁ * (chenBasis.repr g) idx₂) •
        ⟨(distinctWordBasis idx₁ : InfWordShuffleAlgebra) *
            (distinctWordBasis idx₂ : InfWordShuffleAlgebra),
          distinctWord_mul_mem hd⟩
    else 0
  have hsum :
      distinctWordLmul (phiLinearEquiv f) (phiLinearEquiv g)
        ((phiLinearEquiv_isLocal_distinct_iff f g).mpr hfg) =
        ∑ idx₁ ∈ (chenBasis.repr f).support, ∑ idx₂ ∈ (chenBasis.repr g).support,
          termW idx₁ idx₂ := by
    apply Subtype.ext
    change (phiLinearEquiv f : InfWordShuffleAlgebra) *
        (phiLinearEquiv g : InfWordShuffleAlgebra) =
      ((∑ idx₁ ∈ (chenBasis.repr f).support,
          ∑ idx₂ ∈ (chenBasis.repr g).support, termW idx₁ idx₂ : DistinctWordSpace) :
        InfWordShuffleAlgebra)
    have hf' : (phiLinearEquiv f : InfWordShuffleAlgebra) =
        ∑ idx₁ ∈ (chenBasis.repr f).support,
          ((phiLinearEquiv ((chenBasis.repr f) idx₁ • chenBasis idx₁) : DistinctWordSpace) :
            InfWordShuffleAlgebra) := by
      conv_lhs => rw [← hf, map_sum]
      exact Submodule.coe_sum _ _ _
    have hg' : (phiLinearEquiv g : InfWordShuffleAlgebra) =
        ∑ idx₂ ∈ (chenBasis.repr g).support,
          ((phiLinearEquiv ((chenBasis.repr g) idx₂ • chenBasis idx₂) : DistinctWordSpace) :
            InfWordShuffleAlgebra) := by
      conv_lhs => rw [← hg, map_sum]
      exact Submodule.coe_sum _ _ _
    rw [hf', hg', Submodule.coe_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx₁ h1 ↦ ?_
    have hcoe2 : ((∑ idx₂ ∈ (chenBasis.repr g).support, termW idx₁ idx₂ : DistinctWordSpace) :
        InfWordShuffleAlgebra) =
        ∑ idx₂ ∈ (chenBasis.repr g).support, (termW idx₁ idx₂ : InfWordShuffleAlgebra) :=
      Submodule.coe_sum _ _ _
    rw [hcoe2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx₂ h2 ↦ ?_
    have hd : Disjoint idx₁.varFinset idx₂.varFinset :=
      (chenFractionSpace_isLocal_iff f g).mp hfg idx₁ h1 idx₂ h2
    simp only [termW, hd, ↓reduceDIte, map_smul, Submodule.coe_smul_of_tower]
    change ((chenBasis.repr f) idx₁ •
          (phiLinearEquiv (chenFrac idx₁) : InfWordShuffleAlgebra)) *
        ((chenBasis.repr g) idx₂ •
          (phiLinearEquiv (chenFrac idx₂) : InfWordShuffleAlgebra)) = _
    rw [phiLinearEquiv_chenFrac, phiLinearEquiv_chenFrac, smul_mul_smul_comm]
  rw [hsum]
  refine Finset.sum_congr rfl fun idx₁ h1 ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun idx₂ h2 ↦ ?_
  have hd : Disjoint idx₁.varFinset idx₂.varFinset :=
    (chenFractionSpace_isLocal_iff f g).mp hfg idx₁ h1 idx₂ h2
  simp only [term, termW, hd, ↓reduceDIte, map_smul]
  congr 1
  apply Subtype.ext
  have hphi := phiLinearEquiv_mul_of_disjoint hd
  rw [phiLinearEquiv_chenFrac, phiLinearEquiv_chenFrac] at hphi
  exact hphi

/-- Bilinear extension of shuffle multiplication on `DistinctWordSpace` into
`InfWordShuffleAlgebra`. -/
noncomputable def distinctWordMulLinear :
    DistinctWordSpace ⊗[ℚ] DistinctWordSpace →ₗ[ℚ] InfWordShuffleAlgebra :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun b ↦ (a : InfWordShuffleAlgebra) * (b : InfWordShuffleAlgebra)
          map_add' := fun x y ↦ by rw [Submodule.coe_add, mul_add]
          map_smul' := fun q x ↦ by
            rw [Submodule.coe_smul_of_tower, Algebra.mul_smul_comm]; rfl }
      map_add' := fun x y ↦ LinearMap.ext fun b ↦ by simp [Submodule.coe_add, add_mul]
      map_smul' := fun q x ↦ LinearMap.ext fun b ↦ by
        change ((q • x : DistinctWordSpace) : InfWordShuffleAlgebra) *
            (b : InfWordShuffleAlgebra) =
          q • ((x : InfWordShuffleAlgebra) * (b : InfWordShuffleAlgebra))
        rw [Submodule.coe_smul_of_tower, Algebra.smul_mul_assoc] }

/-- Ternary linear extension of shuffle multiplication on `DistinctWordSpace` into
`InfWordShuffleAlgebra`. -/
noncomputable def distinctWordMul3Linear :
    DistinctWordSpace ⊗[ℚ] (DistinctWordSpace ⊗[ℚ] DistinctWordSpace) →ₗ[ℚ]
      InfWordShuffleAlgebra :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun t ↦ (a : InfWordShuffleAlgebra) * distinctWordMulLinear t
          map_add' := fun x y ↦ by rw [map_add, mul_add]
          map_smul' := fun q x ↦ by rw [map_smul, Algebra.mul_smul_comm]; rfl }
      map_add' := fun x y ↦ LinearMap.ext fun t ↦ by simp [Submodule.coe_add, add_mul]
      map_smul' := fun q x ↦ LinearMap.ext fun t ↦ by
        change ((q • x : DistinctWordSpace) : InfWordShuffleAlgebra) * distinctWordMulLinear t =
          q • ((x : InfWordShuffleAlgebra) * distinctWordMulLinear t)
        rw [Submodule.coe_smul_of_tower, Algebra.smul_mul_assoc] }

private lemma distinctWordLmul_isLocal_left {u v w : DistinctWordSpace}
    (huv : @IsLocal DistinctWordSpace distinctWordLocalityModule.toLocalitySet u v)
    (huw : @IsLocal DistinctWordSpace distinctWordLocalityModule.toLocalitySet u w)
    (hvw : @IsLocal DistinctWordSpace distinctWordLocalityModule.toLocalitySet v w) :
    @IsLocal DistinctWordSpace distinctWordLocalityModule.toLocalitySet
      (distinctWordLmul u v huv) w := by
  have hp := phiLinearEquiv_lmul (phiLinearEquiv.symm u) (phiLinearEquiv.symm v)
    ((phiLinearEquiv_isLocal_distinct_iff _ _).mp (by simpa using huv))
  simp only [LinearEquiv.apply_symm_apply] at hp
  rw [← hp, ← phiLinearEquiv.apply_symm_apply w, phiLinearEquiv_isLocal_distinct_iff]
  exact lmul_isLocal_left (R := ℚ)
    ((phiLinearEquiv_isLocal_distinct_iff _ _).mp (by simpa using huv))
    ((phiLinearEquiv_isLocal_distinct_iff _ _).mp (by simpa using huw))
    ((phiLinearEquiv_isLocal_distinct_iff _ _).mp (by simpa using hvw))

private lemma distinctWordOne_isLocal (u : DistinctWordSpace) :
    @IsLocal DistinctWordSpace distinctWordLocalityModule.toLocalitySet
      (1 : DistinctWordSpace) u := by
  have h1 : (1 : DistinctWordSpace) = phiLinearEquiv (1 : ChenFractionSpace) := by
    apply Subtype.ext
    rw [coe_one_distinctWordSpace, one_eq_chenFrac_empty, phiLinearEquiv_chenFrac,
      coe_distinctWordBasis, wordOfChenIdx_empty, InfWordShuffleAlgebra.singleWord_one_one]
  rw [h1, ← phiLinearEquiv.apply_symm_apply u, phiLinearEquiv_isLocal_distinct_iff]
  exact one_isLocal (R := ℚ) (phiLinearEquiv.symm u)

private lemma distinctWordMulLinear_mem_of_mem_localTensor
    {t : DistinctWordSpace ⊗[ℚ] DistinctWordSpace}
    (ht : t ∈ @localTensor ℚ DistinctWordSpace _ _ _ distinctWordLocalityModule) :
    distinctWordMulLinear t ∈ DistinctWordSpace := by
  refine Submodule.span_induction (p := fun x _ ↦ distinctWordMulLinear x ∈ DistinctWordSpace)
    (fun _ h ↦ ?_) (by simp)
    (fun _ _ _ _ ihx ihy ↦ by rw [map_add]; exact Submodule.add_mem _ ihx ihy)
    (fun r _ _ ihx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ihx) ht
  rcases h with ⟨a, b, hab, rfl⟩
  exact distinctWord_mul_mem_of_isLocal hab

private lemma distinctWordMul3Linear_mem_of_mem_localTripleTensor
    {t : DistinctWordSpace ⊗[ℚ] (DistinctWordSpace ⊗[ℚ] DistinctWordSpace)}
    (ht : t ∈ @localTripleTensor ℚ DistinctWordSpace _ _ _ distinctWordLocalityModule) :
    distinctWordMul3Linear t ∈ DistinctWordSpace := by
  refine Submodule.span_induction (p := fun x _ ↦ distinctWordMul3Linear x ∈ DistinctWordSpace)
    (fun _ h ↦ ?_) (by simp)
    (fun _ _ _ _ ihx ihy ↦ by rw [map_add]; exact Submodule.add_mem _ ihx ihy)
    (fun r _ _ ihx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ihx) ht
  rcases h with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have habc := distinctWordLocalityModule.isLocal_symm (distinctWordLmul_isLocal_left
    (distinctWordLocalityModule.isLocal_symm hbc) (distinctWordLocalityModule.isLocal_symm hac)
    (distinctWordLocalityModule.isLocal_symm hab))
  have hbc_comm : distinctWordLmul b c hbc =
      distinctWordLmul c b (distinctWordLocalityModule.isLocal_symm hbc) :=
    Subtype.ext (mul_comm _ _)
  rw [← hbc_comm] at habc
  change (a : InfWordShuffleAlgebra) *
      ((b : InfWordShuffleAlgebra) * (c : InfWordShuffleAlgebra)) ∈ DistinctWordSpace
  exact distinctWord_mul_mem_of_isLocal habc

/-- Restricted shuffle multiplication equips $\mathbb{Q} W_1$ with a commutative locality
$\mathbb{Q}$-algebra structure. -/
noncomputable instance instLocalityCommAlgebraDistinctWordSpace :
    LocalityCommAlgebra ℚ DistinctWordSpace :=
  let _ : LocalityModule ℚ DistinctWordSpace := distinctWordLocalityModule
  { toLocalityModule := distinctWordLocalityModule
    toOne := instOneDistinctWordSpace
    lmul := fun u v huv ↦
      ⟨(u : InfWordShuffleAlgebra) * (v : InfWordShuffleAlgebra),
        by exact distinctWord_mul_mem_of_isLocal huv⟩
    lmulTensor :=
      LinearMap.codRestrict DistinctWordSpace
        (distinctWordMulLinear.comp (localTensor ℚ DistinctWordSpace).subtype)
        (fun ⟨_, ht⟩ ↦ by exact distinctWordMulLinear_mem_of_mem_localTensor ht)
    lmulTensor_tmul := fun {_ _} _ ↦ by exact Subtype.ext rfl
    lmul_isLocal_left := fun huv huw hvw ↦ by exact distinctWordLmul_isLocal_left huv huw hvw
    lmul_isLocal_right := fun {a b c} hab hac hbc ↦ by
      have hcomm :
          (⟨(b : InfWordShuffleAlgebra) * (c : InfWordShuffleAlgebra),
              distinctWord_mul_mem_of_isLocal hbc⟩ : DistinctWordSpace) =
            distinctWordLmul c b (distinctWordLocalityModule.isLocal_symm hbc) :=
        Subtype.ext (mul_comm _ _)
      rw [hcomm]
      exact distinctWordLocalityModule.isLocal_symm
        (distinctWordLmul_isLocal_left (distinctWordLocalityModule.isLocal_symm hbc)
          (distinctWordLocalityModule.isLocal_symm hac)
          (distinctWordLocalityModule.isLocal_symm hab))
    lmul_assoc := fun _ _ _ ↦ by exact Subtype.ext (mul_assoc _ _ _)
    lmulTripleTensor :=
      LinearMap.codRestrict DistinctWordSpace
        (distinctWordMul3Linear.comp (localTripleTensor ℚ DistinctWordSpace).subtype)
        (fun ⟨_, ht⟩ ↦ by exact distinctWordMul3Linear_mem_of_mem_localTripleTensor ht)
    lmulTripleTensor_tmul := fun {_ _ _} _ _ _ ↦ by exact Subtype.ext rfl
    one_isLocal := fun u ↦ by exact distinctWordOne_isLocal u
    lmul_one_left := fun u ↦ by
      apply Subtype.ext
      change ((1 : DistinctWordSpace) : InfWordShuffleAlgebra) * (u : InfWordShuffleAlgebra) =
        (u : InfWordShuffleAlgebra)
      rw [coe_one_distinctWordSpace, one_mul]
    lmul_one_right := fun u ↦ by
      apply Subtype.ext
      change (u : InfWordShuffleAlgebra) * ((1 : DistinctWordSpace) : InfWordShuffleAlgebra) =
        (u : InfWordShuffleAlgebra)
      rw [coe_one_distinctWordSpace, mul_one]
    lmul_comm := fun _ ↦ by exact Subtype.ext (mul_comm _ _) }

/-- Characterization of locality in `DistinctWordSpace` (Eq. `eq:wordloc`). -/
theorem distinctWordSpace_isLocal_iff (u v : DistinctWordSpace) :
    IsLocal u v ↔
      ∀ idx₁ ∈ (distinctWordBasis.repr u).support, ∀ idx₂ ∈ (distinctWordBasis.repr v).support,
        Disjoint idx₁.varFinset idx₂.varFinset := by
  rfl

/-- Two basis distinct-variable words are local iff their variable sets are disjoint. -/
@[simp, grind =]
theorem distinctWordBasis_isLocal_iff (idx₁ idx₂ : ChenIdx) :
    IsLocal (distinctWordBasis idx₁) (distinctWordBasis idx₂) ↔
      Disjoint idx₁.varFinset idx₂.varFinset := by
  rw [distinctWordSpace_isLocal_iff, distinctWordBasis.repr_self, distinctWordBasis.repr_self]
  refine ⟨fun h ↦ h idx₁ ?_ idx₂ ?_, fun h a ha b hb ↦ ?_⟩
  · exact Finsupp.mem_support_iff.mpr (by rw [Finsupp.single_eq_same]; exact one_ne_zero)
  · exact Finsupp.mem_support_iff.mpr (by rw [Finsupp.single_eq_same]; exact one_ne_zero)
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ha),
      Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
    exact h

/-- Equivalence of locality across `phiLinearEquiv`: `phiLinearEquiv f ⊤ phiLinearEquiv g` iff
`f ⊤ g`. -/
@[simp, grind =]
theorem phiLinearEquiv_isLocal_iff (f g : ChenFractionSpace) :
    IsLocal (phiLinearEquiv f) (phiLinearEquiv g) ↔ IsLocal f g := by
  change @IsLocal DistinctWordSpace
      (@LocalityAddCommMonoid.toLocalitySet DistinctWordSpace _
        (@LocalityModule.toLocalityAddCommMonoid ℚ DistinctWordSpace _ _ _
          distinctWordLocalityModule))
      (phiLinearEquiv f) (phiLinearEquiv g) ↔ IsLocal f g
  exact phiLinearEquiv_isLocal_distinct_iff f g

/-- Coercion of `lmul u v huv` in `DistinctWordSpace` to `InfWordShuffleAlgebra` equals shuffle
multiplication `(u : InfWordShuffleAlgebra) * (v : InfWordShuffleAlgebra)`. -/
@[simp, grind =]
theorem coe_lmul_distinctWordSpace {u v : DistinctWordSpace} (huv : IsLocal u v) :
    ((lmul u v huv : DistinctWordSpace) : InfWordShuffleAlgebra) =
      (u : InfWordShuffleAlgebra) * (v : InfWordShuffleAlgebra) := by
  rfl

/-- Proposition 4.2 (`prop:phiisomorphism`): the linear isomorphism
$\phi : (\mathbb{Q} F^{\mathrm{Ch}}, \top, \cdot) \xrightarrow{\sim}
(\mathbb{Q} W_1, \top_{\mathbb{Q} W_1}, \sha)$ is a locality algebra isomorphism. -/
noncomputable def phiLocalityAlgEquiv :
    LocalityAlgEquiv ℚ ChenFractionSpace DistinctWordSpace where
  toLinearEquiv := phiLinearEquiv
  map_isLocal_iff' {f g} := phiLinearEquiv_isLocal_iff f g
  map_lmul' {f g} hfg := by
    apply Subtype.ext
    rw [coe_lmul_distinctWordSpace]
    exact congrArg Subtype.val (phiLinearEquiv_lmul f g hfg)
  map_one' := by
    apply Subtype.ext
    change (phiLinearEquiv (1 : ChenFractionSpace) : InfWordShuffleAlgebra) =
      ((1 : DistinctWordSpace) : InfWordShuffleAlgebra)
    rw [one_eq_chenFrac_empty, phiLinearEquiv_chenFrac, coe_distinctWordBasis,
      wordOfChenIdx_empty, InfWordShuffleAlgebra.singleWord_one_one, coe_one_distinctWordSpace]

/-- Evaluation of `phiLocalityAlgEquiv` at any `f` coincides with `phiLinearEquiv f`. -/
@[simp, grind =]
theorem phiLocalityAlgEquiv_apply (f : ChenFractionSpace) :
    phiLocalityAlgEquiv f = phiLinearEquiv f := by
  rfl

/-- `phiLocalityAlgEquiv` sends `chenFrac idx` to `distinctWordBasis idx`. -/
@[grind =]
theorem phiLocalityAlgEquiv_chenFrac (idx : ChenIdx) :
    phiLocalityAlgEquiv (chenFrac idx) = distinctWordBasis idx := by
  rw [phiLocalityAlgEquiv_apply, phiLinearEquiv_chenFrac]

/-- Inverse `phiLocalityAlgEquiv.symm` sends `distinctWordBasis idx` to `chenFrac idx`. -/
@[simp, grind =]
theorem phiLocalityAlgEquiv_symm_distinctWordBasis (idx : ChenIdx) :
    phiLocalityAlgEquiv.symm (distinctWordBasis idx) = chenFrac idx := by
  rw [← phiLocalityAlgEquiv_chenFrac idx, LocalityAlgEquiv.symm_apply_apply]

end Papers.arxiv_2401_01372
