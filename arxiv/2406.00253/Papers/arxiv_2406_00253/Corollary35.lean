module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Guo, "Symmetry of Derived Delooping
   Level", arXiv:2406.00253 (v2), https://arxiv.org/abs/2406.00253v2, DOI:
   https://doi.org/10.1007/s10468-025-10355-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00253.MainTheorem

import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Injective
import Mathlib.Data.Finsupp.Defs

/-!
# Injective Embeddings and Corollary 3.6 (`cor:ddell stays the same after transformation`)

This module formalizes the injective/projective dimension transport results and Corollary 3.6
(`cor:ddell stays the same after transformation`, `Submission_v3.tex:431-434`) of Ruoyu Guo's
*Symmetry of Derived Delooping Level* (`arXiv:2406.00253v2`).

Specifically, `(I, 0, 0)` remains injective over `Λ = [[A, S̄], [0, B]]`
(`injective_zeroRightMod`), inflating left `A`-modules along `Λ → A` preserves projective
dimension (`hasProjectiveDimensionLE_zeroBotLeftMod`), yielding `Findim Aᵒᵖ ≤ Findim Λᵒᵖ`
(`FindimLeft_le_FindimLeft_triangularExtAlg`). Combined with Proposition 3.3
(`ddell Λ ≤ ddell A + 1`), this gives `Findim Aᵒᵖ ≤ Findim Λᵒᵖ ≤ ddell Λ ≤ ddell A + 1`
(`corollary_3_6_bounds`) and Corollary 3.6 (`corollary_3_6`): `Findim Aᵒᵖ ≤ Findim Λᵒᵖ ≤ ddell A
+ 1`, and if `ddell A = Findim Aᵒᵖ`, then `Findim Λᵒᵖ ∈ {ddell A, ddell A + 1}` (with
`corollary_3_5` retained for the `ddell A = Findim Aᵒᵖ` bound form).

## Main results

* `injective_zeroRightMod`: `(I, 0, 0)` is injective over `Λ` for every injective right `A`-module
  `I`.
* `zeroBotLeftMod`, `moduleProjective_zeroBotLeftMod`, `hasProjectiveDimensionLE_zeroBotLeftMod`:
  exact inflation of left `A`-modules along `Λ → A` preserving projectives and projective
  dimension.
* `FindimLeft_le_FindimLeft_triangularExtAlg`: `Findim Aᵒᵖ ≤ Findim Λᵒᵖ` for any ring `A`.
* `corollary_3_6_bounds`, `corollary_3_6`: Corollary 3.6
  (`cor:ddell stays the same after transformation`, `Submission_v3.tex:431-434`), proving
  `Findim Aᵒᵖ ≤ Findim Λᵒᵖ ≤ ddell Λ ≤ ddell A + 1`, `Findim Aᵒᵖ ≤ Findim Λᵒᵖ ≤ ddell A + 1`,
  and `ddell A = Findim Aᵒᵖ → Findim Λᵒᵖ = ddell A ∨ Findim Λᵒᵖ = ddell A + 1`.
* `corollary_3_5`: the `ddell A = Findim Aᵒᵖ` specialization
  `Findim Aᵒᵖ ≤ Findim Λᵒᵖ ≤ ddell Λ ≤ Findim Aᵒᵖ + 1`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open CategoryTheory CategoryTheory.Abelian MulOpposite

universe u v

section Corollary35

private lemma embedA_formalTriangular_add {A : Type u} [Ring A] (a b : Aᵐᵒᵖ) :
    op (⟨unop (a + b), 0, 0⟩ : TriangularExtAlg A) =
      op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) + op (⟨unop b, 0, 0⟩ : TriangularExtAlg A) := by
  apply unop_injective
  rw [← MulOpposite.op_add, unop_op, unop_op]
  apply FormalTriangular.ext
  · rfl
  · exact (add_zero (0 : TopAlg A)).symm
  · exact (add_zero (0 : TrivExtTopAlg A)).symm

private lemma embedA_formalTriangular_zero {A : Type u} [Ring A] :
    op (⟨unop (0 : Aᵐᵒᵖ), 0, 0⟩ : TriangularExtAlg A) = 0 := by
  apply unop_injective
  apply FormalTriangular.ext <;> rfl

private lemma embedA_formalTriangular_mul {A : Type u} [Ring A] (c a : Aᵐᵒᵖ) :
    op (⟨unop (c • a), 0, 0⟩ : TriangularExtAlg A) =
      op (⟨unop c, 0, 0⟩ : TriangularExtAlg A) * op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) := by
  apply unop_injective
  rw [← MulOpposite.op_mul, unop_op, unop_op]
  apply FormalTriangular.ext
  · rfl
  · change (0 : TopAlg A) = (unop a) • (0 : TopAlg A) + op (0 : TrivExtTopAlg A) • (0 : TopAlg A)
    rw [smul_zero, smul_zero, add_zero]
  · exact (mul_zero (0 : TrivExtTopAlg A)).symm

/-- For every injective right `A`-module `I`, `(I, 0, 0)` is injective over `Λ = [[A, S̄], [0, B]]`.
-/
theorem injective_zeroRightMod (A : Type u) [Ring A]
    (I : Type u) [AddCommGroup I] [Module Aᵐᵒᵖ I] [Module.Injective Aᵐᵒᵖ I] :
    Module.Injective (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A I) := by
  refine Module.Baer.injective fun J φ ↦ ?_
  let J_A : Ideal Aᵐᵒᵖ :=
    { carrier := { a | op (⟨unop a, 0, 0⟩ : TriangularExtAlg A) ∈ J }
      add_mem' := fun {a b} ha hb ↦ by
        change op (⟨unop (a + b), 0, 0⟩ : TriangularExtAlg A) ∈ J
        rw [embedA_formalTriangular_add]
        exact J.add_mem ha hb
      zero_mem' := by
        change op (⟨unop (0 : Aᵐᵒᵖ), 0, 0⟩ : TriangularExtAlg A) ∈ J
        rw [embedA_formalTriangular_zero]
        exact J.zero_mem
      smul_mem' := fun c {a} ha ↦ by
        change op (⟨unop (c • a), 0, 0⟩ : TriangularExtAlg A) ∈ J
        rw [embedA_formalTriangular_mul]
        exact J.mul_mem_left _ ha }
  let φ_A : J_A →ₗ[Aᵐᵒᵖ] I :=
    { toFun := fun a ↦ (φ ⟨op ⟨unop a.1, 0, 0⟩, a.2⟩).fst
      map_add' := fun a b ↦ by
        have h : (⟨op ⟨unop (a.1 + b.1), 0, 0⟩, (a + b).2⟩ : J) =
            ⟨op ⟨unop a.1, 0, 0⟩, a.2⟩ + ⟨op ⟨unop b.1, 0, 0⟩, b.2⟩ :=
          Subtype.ext (embedA_formalTriangular_add a.1 b.1)
        have hφ := congr_arg φ h
        rw [φ.map_add] at hφ
        exact congr_arg TriangularMod.fst hφ
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply]
        have h : (⟨op ⟨unop (c • a.1), 0, 0⟩, J_A.smul_mem c a.2⟩ : J) =
            op (⟨unop c, 0, 0⟩ : TriangularExtAlg A) • ⟨op ⟨unop a.1, 0, 0⟩, a.2⟩ :=
          Subtype.ext (embedA_formalTriangular_mul c a.1)
        have hφ := congr_arg φ h
        rw [φ.map_smul] at hφ
        exact congr_arg TriangularMod.fst hφ }
  obtain ⟨ψ_A, hψ_A⟩ := Module.Injective.out J_A.subtype Subtype.val_injective φ_A
  refine ⟨{ toFun := fun r ↦ ⟨ψ_A (op (unop r).fst), PUnit.unit⟩
            map_add' := fun r₁ r₂ ↦ by
              apply TriangularMod.ext
              · change ψ_A (op ((unop r₁).fst + (unop r₂).fst)) =
                  ψ_A (op (unop r₁).fst) + ψ_A (op (unop r₂).fst)
                rw [MulOpposite.op_add, ψ_A.map_add]
              · rfl
            map_smul' := fun r₁ r₂ ↦ by
              rw [RingHom.id_apply]
              apply TriangularMod.ext
              · change ψ_A (op ((unop r₂).fst * (unop r₁).fst)) =
                  op (unop r₁).fst • ψ_A (op (unop r₂).fst)
                rw [MulOpposite.op_mul, ← smul_eq_mul, ψ_A.map_smul]
              · rfl }, fun r hr ↦ ?_⟩
  have hmul_op : op (⟨(unop r).fst, 0, 0⟩ : TriangularExtAlg A) = op ⟨1, 0, 0⟩ * r := by
    apply unop_injective
    rw [unop_mul, unop_op, unop_op]
    apply FormalTriangular.ext
    · exact (mul_one (unop r).fst).symm
    · change (0 : TopAlg A) =
        (unop r).fst • (0 : TopAlg A) + op (0 : TrivExtTopAlg A) • (unop r).offDiag
      rw [smul_zero, op_zero, zero_smul, add_zero]
    · exact (mul_zero (unop r).snd).symm
  have hr_mem : op (unop r).fst ∈ J_A := by
    change op (⟨(unop r).fst, 0, 0⟩ : TriangularExtAlg A) ∈ J
    rw [hmul_op]
    exact J.mul_mem_left _ hr
  have hval : ψ_A (op (unop r).fst) = (φ ⟨op ⟨(unop r).fst, 0, 0⟩, hr_mem⟩).fst :=
    hψ_A ⟨op (unop r).fst, hr_mem⟩
  have hmul : (⟨op ⟨(unop r).fst, 0, 0⟩, hr_mem⟩ : J) =
      op (⟨1, 0, 0⟩ : TriangularExtAlg A) • ⟨r, hr⟩ :=
    Subtype.ext hmul_op
  apply TriangularMod.ext
  · change ψ_A (op (unop r).fst) = (φ ⟨r, hr⟩).fst
    rw [hval]
    have hφ := congr_arg φ hmul
    rw [φ.map_smul] at hφ
    have hfst : (φ ⟨op ⟨(unop r).fst, 0, 0⟩, hr_mem⟩).fst =
        (op (⟨1, 0, 0⟩ : TriangularExtAlg A) • φ ⟨r, hr⟩).fst :=
      congr_arg TriangularMod.fst hφ
    exact hfst.trans (one_smul Aᵐᵒᵖ (φ ⟨r, hr⟩).fst)
  · rfl

/-- Left `Λ`-module `(X, 0, 0)` obtained by inflating a left `A`-module `X` along
`Λ → A`, `[[a, m], [0, b]] ↦ a`. -/
structure zeroBotLeftMod (A : Type u) (X : Type v) where
  /-- Wrap an element of `X`. -/
  ofOrig ::
  /-- Unwrap an element of `X`. -/
  toOrig : X

instance instAddCommGroupZeroBotLeftMod (A : Type u) (X : Type v)
    [AddCommGroup X] : AddCommGroup (zeroBotLeftMod A X) where
  add x y := ⟨x.toOrig + y.toOrig⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toOrig⟩
  sub x y := ⟨x.toOrig - y.toOrig⟩
  nsmul n x := ⟨n • x.toOrig⟩
  zsmul n x := ⟨n • x.toOrig⟩
  add_assoc _ _ _ := congr_arg zeroBotLeftMod.ofOrig (add_assoc _ _ _)
  zero_add _ := congr_arg zeroBotLeftMod.ofOrig (zero_add _)
  add_zero _ := congr_arg zeroBotLeftMod.ofOrig (add_zero _)
  nsmul_zero _ := congr_arg zeroBotLeftMod.ofOrig (zero_nsmul _)
  nsmul_succ _ _ := congr_arg zeroBotLeftMod.ofOrig (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congr_arg zeroBotLeftMod.ofOrig (sub_eq_add_neg _ _)
  zsmul_zero' _ := congr_arg zeroBotLeftMod.ofOrig (zero_zsmul _)
  zsmul_succ' _ _ := congr_arg zeroBotLeftMod.ofOrig (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congr_arg zeroBotLeftMod.ofOrig (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congr_arg zeroBotLeftMod.ofOrig (neg_add_cancel _)
  add_comm _ _ := congr_arg zeroBotLeftMod.ofOrig (add_comm _ _)

instance instModuleZeroBotLeftMod (A : Type u) [Ring A] (X : Type v)
    [AddCommGroup X] [Module A X] : Module (TriangularExtAlg A) (zeroBotLeftMod A X) where
  smul r x := ⟨r.fst • x.toOrig⟩
  one_smul x := congr_arg zeroBotLeftMod.ofOrig (one_smul A x.toOrig)
  mul_smul r₁ r₂ x := congr_arg zeroBotLeftMod.ofOrig (mul_smul r₁.fst r₂.fst x.toOrig)
  smul_zero r := congr_arg zeroBotLeftMod.ofOrig (smul_zero r.fst)
  smul_add r x y := congr_arg zeroBotLeftMod.ofOrig (smul_add r.fst x.toOrig y.toOrig)
  add_smul r₁ r₂ x := congr_arg zeroBotLeftMod.ofOrig (add_smul r₁.fst r₂.fst x.toOrig)
  zero_smul x := congr_arg zeroBotLeftMod.ofOrig (zero_smul A x.toOrig)

/-- Inflating a projective left `A`-module along `Λ → A` yields a projective left `Λ`-module. -/
lemma moduleProjective_zeroBotLeftMod (A : Type u) [Ring A] (P : Type v)
    [AddCommGroup P] [Module A P] [hP : Module.Projective A P] :
    Module.Projective (TriangularExtAlg A) (zeroBotLeftMod A P) := by
  classical
  rw [Module.projective_def] at hP ⊢
  obtain ⟨sP, hsP⟩ := hP
  refine ⟨{ toFun := fun p ↦
              ((sP p.toOrig).mapDomain zeroBotLeftMod.ofOrig).mapRange
                (fun a ↦ (⟨a, 0, 0⟩ : TriangularExtAlg A)) rfl
            map_add' := fun p₁ p₂ ↦ by
              refine Finsupp.ext fun q ↦ FormalTriangular.ext ?_ ?_ ?_
              · change ((sP (p₁.toOrig + p₂.toOrig)).mapDomain zeroBotLeftMod.ofOrig) q =
                  ((sP p₁.toOrig).mapDomain zeroBotLeftMod.ofOrig) q +
                  ((sP p₂.toOrig).mapDomain zeroBotLeftMod.ofOrig) q
                rw [sP.map_add, Finsupp.mapDomain_add, Finsupp.add_apply]
              · exact (add_zero (0 : TopAlg A)).symm
              · exact (add_zero (0 : TrivExtTopAlg A)).symm
            map_smul' := fun r p ↦ by
              rw [RingHom.id_apply]
              refine Finsupp.ext fun q ↦ FormalTriangular.ext ?_ ?_ ?_
              · change ((sP (r.fst • p.toOrig)).mapDomain zeroBotLeftMod.ofOrig) q =
                  r.fst * ((sP p.toOrig).mapDomain zeroBotLeftMod.ofOrig) q
                rw [sP.map_smul, Finsupp.mapDomain_smul, Finsupp.smul_apply, smul_eq_mul]
              · change (0 : TopAlg A) =
                  r.fst • (0 : TopAlg A) + op (0 : TrivExtTopAlg A) • r.offDiag
                rw [smul_zero, op_zero, zero_smul, add_zero]
              · exact (mul_zero r.snd).symm }, fun p ↦ ?_⟩
  have hp := hsP p.toOrig
  rw [Finsupp.linearCombination_apply] at hp ⊢
  apply congr_arg zeroBotLeftMod.ofOrig
  have hf0 : ∀ q : zeroBotLeftMod A P, (0 : TriangularExtAlg A) • q = 0 :=
    fun _ ↦ zero_smul (TriangularExtAlg A) _
  have hsum : (((sP p.toOrig).mapDomain zeroBotLeftMod.ofOrig).mapRange
      (fun a ↦ (⟨a, 0, 0⟩ : TriangularExtAlg A)) rfl).sum
      (fun (q : zeroBotLeftMod A P) (r : TriangularExtAlg A) ↦ r • q) =
      ⟨∑ x ∈ (sP p.toOrig).support, sP p.toOrig x • x⟩ := by
    rw [Finsupp.sum_mapRange_index hf0,
      Finsupp.sum_mapDomain_index
        (h := fun (q : zeroBotLeftMod A P) (b : A) ↦ (⟨b, 0, 0⟩ : TriangularExtAlg A) • q)
        (fun _ ↦ zero_smul (TriangularExtAlg A) _)
        (fun _ b₁ b₂ ↦ by
          have hadd : (⟨b₁ + b₂, 0, 0⟩ : TriangularExtAlg A) = ⟨b₁, 0, 0⟩ + ⟨b₂, 0, 0⟩ :=
            FormalTriangular.ext rfl (add_zero _).symm (add_zero _).symm
          rw [hadd, add_smul])]
    change ((sP p.toOrig).sum fun a b ↦ (⟨b • a⟩ : zeroBotLeftMod A P)) = _
    rw [Finsupp.sum]
    have hfin : ∀ (s : Finset P) (f : P → P),
        (∑ x ∈ s, (⟨f x⟩ : zeroBotLeftMod A P)) = ⟨∑ x ∈ s, f x⟩ := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        rfl
    exact hfin _ _
  exact (congr_arg zeroBotLeftMod.toOrig hsum).trans hp

/-- Inflating a left `A`-module along `Λ → A` preserves projective dimension upper bounds. -/
lemma hasProjectiveDimensionLE_zeroBotLeftMod (A : Type u) [Ring A] :
    ∀ (d : ℕ) (X : ModuleCat.{u} A) [HasProjectiveDimensionLE X d],
      HasProjectiveDimensionLE (ModuleCat.of (TriangularExtAlg A) (zeroBotLeftMod A X)) d
  | 0, X, h => by
    simp only [HasProjectiveDimensionLE, zero_add] at h
    rw [← projective_iff_hasProjectiveDimensionLT_one, ← IsProjective.iff_projective] at h
    have hprojΛ : Module.Projective (TriangularExtAlg A) (zeroBotLeftMod A X) :=
      moduleProjective_zeroBotLeftMod A X
    have : Projective (ModuleCat.of (TriangularExtAlg A) (zeroBotLeftMod A X)) :=
      (IsProjective.iff_projective (zeroBotLeftMod A X)).mp hprojΛ
    rw [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one]
    infer_instance
  | d + 1, X, h => by
    let S := X.projectiveShortComplex
    have hS := X.shortExact_projectiveShortComplex
    have hprojX₂ : Module.Projective A S.X₂ :=
      (IsProjective.iff_projective S.X₂).mpr inferInstance
    have hprojX₂Λ : Module.Projective (TriangularExtAlg A) (zeroBotLeftMod A S.X₂) :=
      moduleProjective_zeroBotLeftMod A S.X₂
    let fΛ : zeroBotLeftMod A S.X₁ →ₗ[TriangularExtAlg A] zeroBotLeftMod A S.X₂ :=
      { toFun := fun x ↦ ⟨S.f.hom x.toOrig⟩
        map_add' := fun x₁ x₂ ↦
          congr_arg zeroBotLeftMod.ofOrig (S.f.hom.map_add x₁.toOrig x₂.toOrig)
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply]
          exact congr_arg zeroBotLeftMod.ofOrig (S.f.hom.map_smul r.fst x.toOrig) }
    let gΛ : zeroBotLeftMod A S.X₂ →ₗ[TriangularExtAlg A] zeroBotLeftMod A S.X₃ :=
      { toFun := fun x ↦ ⟨S.g.hom x.toOrig⟩
        map_add' := fun x₁ x₂ ↦
          congr_arg zeroBotLeftMod.ofOrig (S.g.hom.map_add x₁.toOrig x₂.toOrig)
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply]
          exact congr_arg zeroBotLeftMod.ofOrig (S.g.hom.map_smul r.fst x.toOrig) }
    let SΛ : ShortComplex (ModuleCat.{u} (TriangularExtAlg A)) :=
      ModuleCat.shortComplexOfCompEqZero fΛ gΛ (LinearMap.ext fun x ↦
        congr_arg zeroBotLeftMod.ofOrig
          (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp S.zero) x.toOrig))
    have hSΛ : SΛ.ShortExact :=
      ModuleCat.shortComplex_shortExact SΛ
        (LinearMap.exact_iff.mpr (Submodule.ext fun ⟨x⟩ ↦ by
          have hex := LinearMap.exact_iff.mp
            ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
          simp only [LinearMap.mem_ker, LinearMap.mem_range] at hex ⊢
          constructor
          · intro hx
            obtain ⟨y, hy⟩ := (Submodule.ext_iff.mp hex x).mp (congr_arg zeroBotLeftMod.toOrig hx)
            exact ⟨⟨y⟩, congr_arg zeroBotLeftMod.ofOrig hy⟩
          · rintro ⟨⟨y⟩, hy⟩
            exact congr_arg zeroBotLeftMod.ofOrig
              ((Submodule.ext_iff.mp hex x).mpr ⟨y, congr_arg zeroBotLeftMod.toOrig hy⟩)))
        (fun ⟨x₁⟩ ⟨x₂⟩ hx ↦ congr_arg zeroBotLeftMod.ofOrig
          ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f (congr_arg zeroBotLeftMod.toOrig hx)))
        (fun ⟨y⟩ ↦ by
          obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g y
          exact ⟨⟨x⟩, congr_arg zeroBotLeftMod.ofOrig hx⟩)
    have : Projective SΛ.X₂ :=
      (IsProjective.iff_projective (zeroBotLeftMod A S.X₂)).mp hprojX₂Λ
    have hX₁ : HasProjectiveDimensionLE S.X₁ d :=
      (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp h
    have _ := hasProjectiveDimensionLE_zeroBotLeftMod A d S.X₁
    exact (hSΛ.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr inferInstance

/-- Inflating a left `A`-module along `Λ → A` reflects projective dimension upper bounds. -/
lemma hasProjectiveDimensionLE_of_zeroBotLeftMod (A : Type u) [Ring A] :
    ∀ (d : ℕ) (X : ModuleCat.{u} A)
      [HasProjectiveDimensionLE (ModuleCat.of (TriangularExtAlg A) (zeroBotLeftMod A X)) d],
      HasProjectiveDimensionLE X d
  | 0, X, h => by
    simp only [HasProjectiveDimensionLE, zero_add] at h
    rw [← projective_iff_hasProjectiveDimensionLT_one, ← IsProjective.iff_projective] at h
    let eP : Module.Basis X A (X →₀ A) := Finsupp.basisSingleOne
    let π : (X →₀ A) →ₗ[A] X := eP.constr ℕ _root_.id
    have hπ : Function.Surjective π := fun x ↦ ⟨eP x, eP.constr_basis ℕ _root_.id x⟩
    let πΛ : zeroBotLeftMod A (X →₀ A) →ₗ[TriangularExtAlg A] zeroBotLeftMod A X :=
      { toFun := fun p ↦ ⟨π p.toOrig⟩
        map_add' := fun p₁ p₂ ↦ congr_arg zeroBotLeftMod.ofOrig (π.map_add p₁.toOrig p₂.toOrig)
        map_smul' := fun r p ↦ by
          rw [RingHom.id_apply]
          exact congr_arg zeroBotLeftMod.ofOrig (π.map_smul r.fst p.toOrig) }
    have hπΛ : Function.Surjective πΛ := fun ⟨x⟩ ↦ by
      obtain ⟨p, hp⟩ := hπ x
      exact ⟨⟨p⟩, congr_arg zeroBotLeftMod.ofOrig hp⟩
    obtain ⟨sΛ, hsΛ⟩ := Module.projective_lifting_property πΛ LinearMap.id hπΛ
    let s : X →ₗ[A] (X →₀ A) :=
      { toFun := fun x ↦ (sΛ ⟨x⟩).toOrig
        map_add' := fun x₁ x₂ ↦ congr_arg zeroBotLeftMod.toOrig (sΛ.map_add ⟨x₁⟩ ⟨x₂⟩)
        map_smul' := fun a x ↦ by
          rw [RingHom.id_apply]
          exact congr_arg zeroBotLeftMod.toOrig (sΛ.map_smul (⟨a, 0, 0⟩ : TriangularExtAlg A) ⟨x⟩) }
    have hs : π ∘ₗ s = LinearMap.id := LinearMap.ext fun x ↦
      congr_arg zeroBotLeftMod.toOrig (LinearMap.congr_fun hsΛ ⟨x⟩)
    have hproj : Module.Projective A X := Module.Projective.of_split s π hs
    have : Projective X := (IsProjective.iff_projective X).mp hproj
    rw [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one]
    infer_instance
  | d + 1, X, h => by
    let S := X.projectiveShortComplex
    have hS := X.shortExact_projectiveShortComplex
    let fΛ : zeroBotLeftMod A S.X₁ →ₗ[TriangularExtAlg A] zeroBotLeftMod A S.X₂ :=
      { toFun := fun x ↦ ⟨S.f.hom x.toOrig⟩
        map_add' := fun x₁ x₂ ↦
          congr_arg zeroBotLeftMod.ofOrig (S.f.hom.map_add x₁.toOrig x₂.toOrig)
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply]
          exact congr_arg zeroBotLeftMod.ofOrig (S.f.hom.map_smul r.fst x.toOrig) }
    let gΛ : zeroBotLeftMod A S.X₂ →ₗ[TriangularExtAlg A] zeroBotLeftMod A S.X₃ :=
      { toFun := fun x ↦ ⟨S.g.hom x.toOrig⟩
        map_add' := fun x₁ x₂ ↦
          congr_arg zeroBotLeftMod.ofOrig (S.g.hom.map_add x₁.toOrig x₂.toOrig)
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply]
          exact congr_arg zeroBotLeftMod.ofOrig (S.g.hom.map_smul r.fst x.toOrig) }
    let SΛ : ShortComplex (ModuleCat.{u} (TriangularExtAlg A)) :=
      ModuleCat.shortComplexOfCompEqZero fΛ gΛ (LinearMap.ext fun x ↦
        congr_arg zeroBotLeftMod.ofOrig
          (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp S.zero) x.toOrig))
    have hSΛ : SΛ.ShortExact :=
      ModuleCat.shortComplex_shortExact SΛ
        (LinearMap.exact_iff.mpr (Submodule.ext fun ⟨x⟩ ↦ by
          have hex := LinearMap.exact_iff.mp
            ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
          simp only [LinearMap.mem_ker, LinearMap.mem_range] at hex ⊢
          constructor
          · intro hx
            obtain ⟨y, hy⟩ := (Submodule.ext_iff.mp hex x).mp (congr_arg zeroBotLeftMod.toOrig hx)
            exact ⟨⟨y⟩, congr_arg zeroBotLeftMod.ofOrig hy⟩
          · rintro ⟨⟨y⟩, hy⟩
            exact congr_arg zeroBotLeftMod.ofOrig
              ((Submodule.ext_iff.mp hex x).mpr ⟨y, congr_arg zeroBotLeftMod.toOrig hy⟩)))
        (fun ⟨x₁⟩ ⟨x₂⟩ hx ↦ congr_arg zeroBotLeftMod.ofOrig
          ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f (congr_arg zeroBotLeftMod.toOrig hx)))
        (fun ⟨y⟩ ↦ by
          obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g y
          exact ⟨⟨x⟩, congr_arg zeroBotLeftMod.ofOrig hx⟩)
    have hprojX₂Λ : Module.Projective (TriangularExtAlg A) (zeroBotLeftMod A S.X₂) :=
      moduleProjective_zeroBotLeftMod A S.X₂
    have : Projective SΛ.X₂ :=
      (IsProjective.iff_projective (zeroBotLeftMod A S.X₂)).mp hprojX₂Λ
    have hX₁Λ : HasProjectiveDimensionLE SΛ.X₁ d :=
      (hSΛ.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp
        (h : HasProjectiveDimensionLT SΛ.X₃ (d + 1 + 1))
    have _ := hasProjectiveDimensionLE_of_zeroBotLeftMod A d S.X₁
    exact (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr inferInstance

/-- Preserves `HasProjectiveDimensionLE` along a ring isomorphism `e : S₁ ≃+* S₂`. -/
lemma hasProjectiveDimensionLE_compHomMod {S₁ S₂ : Type u} [Ring S₁] [Ring S₂]
    (e : S₁ ≃+* S₂) :
    ∀ (d : ℕ) (X : ModuleCat.{u} S₁) [HasProjectiveDimensionLE X d],
      HasProjectiveDimensionLE (ModuleCat.of S₂ (compHomMod e X)) d
  | 0, X, h => by
    simp only [HasProjectiveDimensionLE, zero_add] at h
    rw [← projective_iff_hasProjectiveDimensionLT_one, ← IsProjective.iff_projective] at h
    have hproj : Module.Projective S₂ (compHomMod e X) := moduleProjective_compHomMod e X
    have : Projective (ModuleCat.of S₂ (compHomMod e X)) :=
      (IsProjective.iff_projective (compHomMod e X)).mp hproj
    rw [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one]
    infer_instance
  | d + 1, X, h => by
    let S := X.projectiveShortComplex
    have hS := X.shortExact_projectiveShortComplex
    have hprojX₂ : Module.Projective S₁ S.X₂ :=
      (IsProjective.iff_projective S.X₂).mpr inferInstance
    let f₂ : compHomMod e S.X₁ →ₗ[S₂] compHomMod e S.X₂ :=
      { toFun := fun x ↦ ⟨S.f.hom x.toOrig⟩
        map_add' := fun x₁ x₂ ↦ congr_arg compHomMod.ofOrig (S.f.hom.map_add x₁.toOrig x₂.toOrig)
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply]
          exact congr_arg compHomMod.ofOrig (S.f.hom.map_smul (e.symm r) x.toOrig) }
    let g₂ : compHomMod e S.X₂ →ₗ[S₂] compHomMod e S.X₃ :=
      { toFun := fun x ↦ ⟨S.g.hom x.toOrig⟩
        map_add' := fun x₁ x₂ ↦ congr_arg compHomMod.ofOrig (S.g.hom.map_add x₁.toOrig x₂.toOrig)
        map_smul' := fun r x ↦ by
          rw [RingHom.id_apply]
          exact congr_arg compHomMod.ofOrig (S.g.hom.map_smul (e.symm r) x.toOrig) }
    let S₂c : ShortComplex (ModuleCat.{u} S₂) :=
      ModuleCat.shortComplexOfCompEqZero f₂ g₂ (LinearMap.ext fun x ↦
        congr_arg compHomMod.ofOrig
          (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp S.zero) x.toOrig))
    have hS₂c : S₂c.ShortExact :=
      ModuleCat.shortComplex_shortExact S₂c
        (LinearMap.exact_iff.mpr (Submodule.ext fun ⟨x⟩ ↦ by
          have hex := LinearMap.exact_iff.mp
            ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
          simp only [LinearMap.mem_ker, LinearMap.mem_range] at hex ⊢
          constructor
          · intro hx
            obtain ⟨y, hy⟩ := (Submodule.ext_iff.mp hex x).mp (congr_arg compHomMod.toOrig hx)
            exact ⟨⟨y⟩, congr_arg compHomMod.ofOrig hy⟩
          · rintro ⟨⟨y⟩, hy⟩
            exact congr_arg compHomMod.ofOrig
              ((Submodule.ext_iff.mp hex x).mpr ⟨y, congr_arg compHomMod.toOrig hy⟩)))
        (fun ⟨x₁⟩ ⟨x₂⟩ hx ↦ congr_arg compHomMod.ofOrig
          ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f (congr_arg compHomMod.toOrig hx)))
        (fun ⟨y⟩ ↦ by
          obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g y
          exact ⟨⟨x⟩, congr_arg compHomMod.ofOrig hx⟩)
    have : Projective S₂c.X₂ :=
      (IsProjective.iff_projective (compHomMod e S.X₂)).mp (moduleProjective_compHomMod e S.X₂)
    have hX₁ : HasProjectiveDimensionLE S.X₁ d :=
      (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp h
    have _ := hasProjectiveDimensionLE_compHomMod e d S.X₁
    exact (hS₂c.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr inferInstance

private lemma hasProjectiveDimensionLE_of_linearEquiv {S : Type u} [Ring S]
    {X Y : ModuleCat.{u} S} (φ : X ≃ₗ[S] Y) (d : ℕ) [HasProjectiveDimensionLE X d] :
    HasProjectiveDimensionLE Y d :=
  hasProjectiveDimensionLT_of_iso φ.toModuleIso (d + 1)

/-- Corollary 3.6 (`cor:ddell stays the same after transformation`,
`Submission_v3.tex:431-434`) lower bound: `Findim Aᵒᵖ ≤ Findim Λᵒᵖ`. -/
theorem FindimLeft_le_FindimLeft_triangularExtAlg
    (A : Type u) [Ring A] :
    FindimLeft.{u, u} A ≤ FindimLeft.{u, u} (TriangularExtAlg A) := by
  refine iSup_le fun X ↦ iSup_le fun hX_ne_top ↦ ?_
  induction hpd : projectiveDimension X using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe x =>
    induction x with
    | top => exact absurd hpd hX_ne_top
    | coe d =>
      have hX_le : HasProjectiveDimensionLE X d := (projectiveDimension_le_iff X d).mp hpd.le
      let eOpOpA : A ≃+* Aᵐᵒᵖᵐᵒᵖ := RingEquiv.opOp A
      let XA : ModuleCat.{u} A := ModuleCat.of A (compHomMod eOpOpA.symm X)
      have hXA_le : HasProjectiveDimensionLE XA d :=
        hasProjectiveDimensionLE_compHomMod eOpOpA.symm d X
      let YΛ : ModuleCat.{u} (TriangularExtAlg A) :=
        ModuleCat.of (TriangularExtAlg A) (zeroBotLeftMod A XA)
      have hYΛ_le : HasProjectiveDimensionLE YΛ d :=
        hasProjectiveDimensionLE_zeroBotLeftMod A d XA
      let eOpOpΛ : TriangularExtAlg A ≃+* (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ :=
        RingEquiv.opOp (TriangularExtAlg A)
      let Y : ModuleCat.{u} (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ :=
        ModuleCat.of (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ (compHomMod eOpOpΛ YΛ)
      have hY_le : HasProjectiveDimensionLE Y d :=
        hasProjectiveDimensionLE_compHomMod eOpOpΛ d YΛ
      have hY_pd_le : projectiveDimension Y ≤ ((d : ℕ∞) : WithBot ℕ∞) :=
        (projectiveDimension_le_iff Y d).mpr hY_le
      have hY_ne_top : projectiveDimension Y ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt hY_pd_le (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top d)))
      have hY_eq : projectiveDimension Y = ((d : ℕ∞) : WithBot ℕ∞) := by
        refine le_antisymm hY_pd_le ?_
        induction hp : projectiveDimension Y using WithBot.recBotCoe with
        | bot =>
          have hzero : Limits.IsZero Y := (projectiveDimension_eq_bot_iff Y).mp hp
          have hsub : Subsingleton Y := ModuleCat.isZero_iff_subsingleton.mp hzero
          have hsubX : Subsingleton X := ⟨fun a b ↦ by
            have heq : (⟨⟨⟨a⟩⟩⟩ : Y) = ⟨⟨⟨b⟩⟩⟩ := hsub.elim _ _
            exact congr_arg (fun z : Y ↦ z.toOrig.toOrig.toOrig) heq⟩
          have hzeroX : Limits.IsZero X := ModuleCat.isZero_iff_subsingleton.mpr hsubX
          rw [(projectiveDimension_eq_bot_iff X).mpr hzeroX] at hpd
          exact absurd hpd WithBot.bot_ne_coe
        | coe y =>
          induction y with
          | top => exact absurd hp hY_ne_top
          | coe d' =>
            have hY_le' : HasProjectiveDimensionLE Y d' :=
              (projectiveDimension_le_iff Y d').mp hp.le
            have hYΛ_comp : HasProjectiveDimensionLE
                (ModuleCat.of (TriangularExtAlg A) (compHomMod eOpOpΛ.symm Y)) d' :=
              hasProjectiveDimensionLE_compHomMod eOpOpΛ.symm d' Y
            have hYΛ_le' : HasProjectiveDimensionLE YΛ d' :=
              hasProjectiveDimensionLE_of_linearEquiv
                (X := ModuleCat.of (TriangularExtAlg A) (compHomMod eOpOpΛ.symm Y))
                (compHomModSymmEquiv eOpOpΛ.symm YΛ) d'
            have hXA_le' : HasProjectiveDimensionLE XA d' :=
              hasProjectiveDimensionLE_of_zeroBotLeftMod A d' XA
            have hX_comp : HasProjectiveDimensionLE
                (ModuleCat.of Aᵐᵒᵖᵐᵒᵖ (compHomMod eOpOpA XA)) d' :=
              hasProjectiveDimensionLE_compHomMod eOpOpA d' XA
            have hX_le' : HasProjectiveDimensionLE X d' :=
              hasProjectiveDimensionLE_of_linearEquiv
                (X := ModuleCat.of Aᵐᵒᵖᵐᵒᵖ (compHomMod eOpOpA XA))
                (compHomModSymmEquiv eOpOpA X) d'
            have hX_pd' : projectiveDimension X ≤ ((d' : ℕ∞) : WithBot ℕ∞) :=
              (projectiveDimension_le_iff X d').mpr hX_le'
            rw [hpd] at hX_pd'
            exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr
              (ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hX_pd')))
      rw [← hY_eq]
      exact le_iSup₂ (f := fun (Z : ModuleCat.{u} (TriangularExtAlg A)ᵐᵒᵖᵐᵒᵖ)
        (_ : projectiveDimension Z ≠ ⊤) ↦ projectiveDimension Z) Y hY_ne_top

/-- Conditional specialization of Corollary 3.6 (`cor:ddell stays the same after transformation`,
`Submission_v3.tex:431-434`): for any Artin `R`-algebra `A` satisfying `ddell A = Findim Aᵒᵖ`,
`Λ = [[A, S̄], [0, B]]` satisfies `Findim Aᵒᵖ ≤ Findim Λᵒᵖ ≤ ddell Λ ≤ Findim Aᵒᵖ + 1`. -/
theorem corollary_3_5
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (h : have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
      ddellAlg A = FindimLeft.{u, u} A) :
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    FindimLeft.{u, u} A ≤ FindimLeft.{u, u} (TriangularExtAlg A) ∧
      FindimLeft.{u, u} (TriangularExtAlg A) ≤ ddellAlg (TriangularExtAlg A) ∧
      ddellAlg (TriangularExtAlg A) ≤ FindimLeft.{u, u} A + 1 := by
  have _ : IsSemiprimaryRing A := isSemiprimaryRing_of_artinAlg R A
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsSemiprimaryRing (TriangularExtAlg A) := instIsSemiprimaryRingTriangularExtAlg A
  have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
    isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
  have _ : IsArtinianRing (TriangularExtAlg A)ᵐᵒᵖ := isArtinianRing_triangularExtAlg_op R A
  refine ⟨FindimLeft_le_FindimLeft_triangularExtAlg A, FindimLeft_le_ddellAlg _, ?_⟩
  rw [← h]
  exact ddellAlg_triangularExtAlg_le_add_one R A

/-- Corollary 3.6 (`cor:ddell stays the same after transformation`,
`Submission_v3.tex:431-434`) inequality chain:
`Findim Aᵒᵖ ≤ Findim Λᵒᵖ ≤ ddell Λ ≤ ddell A + 1`. -/
theorem corollary_3_6_bounds
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    FindimLeft.{u, u} A ≤ FindimLeft.{u, u} (TriangularExtAlg A) ∧
      FindimLeft.{u, u} (TriangularExtAlg A) ≤ ddellAlg (TriangularExtAlg A) ∧
      ddellAlg (TriangularExtAlg A) ≤ ddellAlg A + 1 := by
  have _ : IsSemiprimaryRing A := isSemiprimaryRing_of_artinAlg R A
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsSemiprimaryRing (TriangularExtAlg A) := instIsSemiprimaryRingTriangularExtAlg A
  have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
    isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
  have _ : IsArtinianRing (TriangularExtAlg A)ᵐᵒᵖ := isArtinianRing_triangularExtAlg_op R A
  exact ⟨FindimLeft_le_FindimLeft_triangularExtAlg A, FindimLeft_le_ddellAlg _,
    ddellAlg_triangularExtAlg_le_add_one R A⟩

private lemma withBot_enat_eq_or_eq_add_one {a x : WithBot ℕ∞}
    (hax : a ≤ x) (hxa : x ≤ a + 1) : x = a ∨ x = a + 1 := by
  cases a using WithBot.recBotCoe with
  | bot =>
    left
    have hbot : (⊥ : WithBot ℕ∞) + 1 = ⊥ := WithBot.bot_add 1
    rw [hbot] at hxa
    exact le_antisymm hxa hax
  | coe a' =>
    cases a' with
    | top =>
      left
      have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) = ⊤ := WithBot.coe_top
      rw [htop] at hax ⊢
      exact le_antisymm le_top hax
    | coe n =>
      cases x using WithBot.recBotCoe with
      | bot => exact absurd hax (not_le_of_gt (WithBot.bot_lt_coe _))
      | coe x' =>
        cases x' with
        | top =>
          rw [← WithBot.coe_one, ← WithBot.coe_add, ← Nat.cast_one, ← Nat.cast_add] at hxa
          have hle : (⊤ : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp hxa
          exact absurd (lt_of_lt_of_le (ENat.natCast_lt_top (n + 1)) hle) (lt_irrefl _)
        | coe m =>
          have hnm : n ≤ m := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hax)
          rw [← WithBot.coe_one, ← WithBot.coe_add, ← Nat.cast_one, ← Nat.cast_add] at hxa
          have hmn : m ≤ n + 1 := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hxa)
          rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
          · left; rfl
          · right
            have hm_eq : m = n + 1 := Nat.le_antisymm hmn hlt
            subst hm_eq
            simp only [WithBot.coe_add, WithBot.coe_one, Nat.cast_add, Nat.cast_one]

/-- Corollary 3.6 (`cor:ddell stays the same after transformation`,
`Submission_v3.tex:431-434`): for any Artin `R`-algebra `A` and `Λ = [[A, S̄], [0, B]]`,
`Findim Aᵒᵖ ≤ Findim Λᵒᵖ ≤ ddell A + 1`; in particular, if `ddell A = Findim Aᵒᵖ`, then
`Findim Λᵒᵖ ∈ {ddell A, ddell A + 1}`. -/
theorem corollary_3_6
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    (FindimLeft.{u, u} A ≤ FindimLeft.{u, u} (TriangularExtAlg A) ∧
      FindimLeft.{u, u} (TriangularExtAlg A) ≤ ddellAlg A + 1) ∧
    (ddellAlg A = FindimLeft.{u, u} A →
      FindimLeft.{u, u} (TriangularExtAlg A) = ddellAlg A ∨
        FindimLeft.{u, u} (TriangularExtAlg A) = ddellAlg A + 1) := by
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
    isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
  obtain ⟨h1, h2, h3⟩ := corollary_3_6_bounds R A
  have hle_add : FindimLeft.{u, u} (TriangularExtAlg A) ≤ ddellAlg A + 1 := h2.trans h3
  refine ⟨⟨h1, hle_add⟩, fun heq ↦ ?_⟩
  have hle_dd : ddellAlg A ≤ FindimLeft.{u, u} (TriangularExtAlg A) := heq ▸ h1
  exact withBot_enat_eq_or_eq_add_one hle_dd hle_add

end Corollary35

end Papers.arxiv_2406_00253
