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

public import Papers.arxiv_2406_00253.Corollary35
public import Papers.arxiv_2406_00253.Example
public import Papers.arxiv_2406_00253.Example37GlobalDim

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# Example 3.7: Strict Increase `ddell A = Findim Aᵒᵖ < Findim Λᵒᵖ = dell Λ = ddell Λ`

This module completes Example 3.7 (`Submission_v3.tex:457-488`) of Ruoyu Guo's *Symmetry of
Derived Delooping Level* (`arXiv:2406.00253v2`), proving that for `A = Example37Alg K n`
(`2 ≤ n`) and `Λ = TriangularExtAlg A` (`(Aᵒᵖ~)ᵒᵖ`):
`n - 1 = Findim Aᵒᵖ = dell A = ddell A < Findim Λᵒᵖ = dell Λ = ddell Λ = n`.

## Main declarations

* `example37ExtAlg_FindimLeft_ge`: `(n : WithBot ℕ∞) ≤ FindimLeft.{u, u} (TriangularExtAlg A)`
  for `2 ≤ n`.
* `example_3_7`: the complete equality and strict-inequality chain of Example 3.7 (`2 ≤ n`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_00253

open CategoryTheory CategoryTheory.Abelian MulOpposite TauCeti

universe u

/-! ### 1. Left Projective Dimension of `TopAlg (Example37Alg K n)` -/

section LeftLowerBound

variable (K : Type u) [Field K] (n : ℕ)

@[ext]
private structure Example37SimpleLeft (v : Example37Vertex n) : Type u where
  val : K

private instance instAddCommGroupExample37SimpleLeft (v : Example37Vertex n) :
    AddCommGroup (Example37SimpleLeft K n v) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc _ _ _ := Example37SimpleLeft.ext (add_assoc _ _ _)
  zero_add _ := Example37SimpleLeft.ext (zero_add _)
  add_zero _ := Example37SimpleLeft.ext (add_zero _)
  nsmul_zero _ := Example37SimpleLeft.ext (zero_nsmul _)
  nsmul_succ k x := Example37SimpleLeft.ext (succ_nsmul x.val k)
  zsmul_zero' _ := Example37SimpleLeft.ext (zero_zsmul _)
  zsmul_succ' k x := Example37SimpleLeft.ext (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := Example37SimpleLeft.ext (SubNegMonoid.zsmul_neg' k x.val)
  neg_add_cancel _ := Example37SimpleLeft.ext (neg_add_cancel _)
  add_comm _ _ := Example37SimpleLeft.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Example37SimpleLeft.ext (sub_eq_add_neg _ _)

private instance instModuleExample37SimpleLeft (v : Example37Vertex n) :
    Module (Example37Alg K n) (Example37SimpleLeft K n v) where
  smul a x := ⟨(example37Basis K n).repr a (Sum.inl v) * x.val⟩
  one_smul x := Example37SimpleLeft.ext (by
    let f : Example37Alg K n →ₗ[K] (Example37Vertex n ⊕ Σ u z : Example37Vertex n, u ⟶ z) →₀ K :=
      (example37Basis K n).repr.toLinearMap
    change f 1 (Sum.inl v) * x.val = x.val
    rw [← sum_example37Idem K n, map_sum, finsupp_sum_apply_37, Finset.sum_eq_single v]
    · change (example37Basis K n).repr (example37Idem K n v) (Sum.inl v) * x.val = x.val
      rw [← example37Basis_inl, Module.Basis.repr_self, Finsupp.single_eq_same, one_mul]
    · intro w _ hw
      change (example37Basis K n).repr (example37Idem K n w) (Sum.inl v) = 0
      rw [← example37Basis_inl, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Sum.inl_injective.ne hw.symm)]
    · intro hv; exact absurd (Finset.mem_univ v) hv)
  mul_smul a b x := Example37SimpleLeft.ext (by
    change (example37Basis K n).repr (a * b) (Sum.inl v) * x.val =
      (example37Basis K n).repr a (Sum.inl v) *
        ((example37Basis K n).repr b (Sum.inl v) * x.val)
    rw [example37Basis_repr_mul_inl K n v a b, mul_assoc])
  smul_zero _ := Example37SimpleLeft.ext (mul_zero _)
  smul_add _ _ _ := Example37SimpleLeft.ext (mul_add _ _ _)
  add_smul a b x := Example37SimpleLeft.ext (by
    change (example37Basis K n).repr (a + b) (Sum.inl v) * x.val =
      (example37Basis K n).repr a (Sum.inl v) * x.val +
        (example37Basis K n).repr b (Sum.inl v) * x.val
    rw [map_add, Finsupp.add_apply, add_mul])
  zero_smul x := Example37SimpleLeft.ext (by
    change (example37Basis K n).repr (0 : Example37Alg K n) (Sum.inl v) * x.val = 0
    rw [map_zero, Finsupp.zero_apply, zero_mul])

private def Example37ProjLeft (v : Example37Vertex n) :
    Submodule (Example37Alg K n) (Example37Alg K n) :=
  Submodule.span (Example37Alg K n) {example37Idem K n v}

private lemma mem_example37ProjLeft_iff (v : Example37Vertex n) (x : Example37Alg K n) :
    x ∈ Example37ProjLeft K n v ↔ x * example37Idem K n v = x := by
  rw [Example37ProjLeft, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    change (r * example37Idem K n v) * example37Idem K n v = r * example37Idem K n v
    rw [mul_assoc, example37Idem_mul_self]
  · intro hx
    exact ⟨x, hx⟩

private def example37ProjLeftRetract (v : Example37Vertex n) :
    Example37Alg K n →ₗ[Example37Alg K n] Example37ProjLeft K n v where
  toFun x := ⟨x * example37Idem K n v,
    (mem_example37ProjLeft_iff K n v _).mpr (by rw [mul_assoc, example37Idem_mul_self])⟩
  map_add' _ _ := Subtype.ext (add_mul _ _ _)
  map_smul' r x := Subtype.ext (by
    change (r * x) * example37Idem K n v = r * (x * example37Idem K n v)
    rw [mul_assoc])

private instance instModuleProjectiveExample37ProjLeft (v : Example37Vertex n) :
    Module.Projective (Example37Alg K n) (Example37ProjLeft K n v) := by
  refine Module.Projective.of_split
    (Example37ProjLeft K n v).subtype (example37ProjLeftRetract K n v) ?_
  ext x : 1
  exact Subtype.ext ((mem_example37ProjLeft_iff K n v x.1).mp x.2)

private def example37ProjLeftToSimple (v : Example37Vertex n) :
    Example37ProjLeft K n v →ₗ[Example37Alg K n] Example37SimpleLeft K n v where
  toFun p := ⟨(example37Basis K n).repr p.1 (Sum.inl v)⟩
  map_add' p q := Example37SimpleLeft.ext (by
    change (example37Basis K n).repr (p.1 + q.1) (Sum.inl v) =
      (example37Basis K n).repr p.1 (Sum.inl v) + (example37Basis K n).repr q.1 (Sum.inl v)
    rw [map_add, Finsupp.add_apply])
  map_smul' r p := Example37SimpleLeft.ext (by
    rw [RingHom.id_apply]
    change (example37Basis K n).repr (r * p.1) (Sum.inl v) =
      (example37Basis K n).repr r (Sum.inl v) * (example37Basis K n).repr p.1 (Sum.inl v)
    exact example37Basis_repr_mul_inl K n v r p.1)

private lemma example37ProjLeftToSimple_surjective (v : Example37Vertex n) :
    Function.Surjective (example37ProjLeftToSimple K n v) := by
  intro c
  let p : Example37ProjLeft K n v := ⟨c.val • example37Idem K n v,
    (mem_example37ProjLeft_iff K n v _).mpr (by
      rw [Algebra.smul_mul_assoc, example37Idem_mul_self])⟩
  refine ⟨p, Example37SimpleLeft.ext ?_⟩
  change (example37Basis K n).repr (c.val • example37Idem K n v) (Sum.inl v) = c.val
  rw [map_smul, Finsupp.smul_apply, ← example37Basis_inl, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

private lemma decompose_example37ProjLeft (v : Example37Vertex n) (p : Example37ProjLeft K n v) :
    p.1 = (example37Basis K n).repr p.1 (Sum.inl v) • example37Idem K n v +
      ∑ e : Σ u w : Example37Vertex n, u ⟶ w,
        if e.1 = v then
          (example37Basis K n).repr p.1 (Sum.inr e) • example37ArrowElem K n e.2.2
        else 0 := by
  have hp : p.1 * example37Idem K n v = p.1 := (mem_example37ProjLeft_iff K n v p.1).mp p.2
  conv_lhs => rw [← hp, decompose_example37Alg K n p.1]
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_eq_single v]
    · rw [Algebra.smul_mul_assoc, example37Idem_mul_self]
    · intro w _ hw
      rw [Algebra.smul_mul_assoc, example37Idem_mul_of_ne K n hw, smul_zero]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e.1 = v
    · subst he
      simp only [↓reduceIte]
      rw [Algebra.smul_mul_assoc, example37ArrowElem_mul_example37Idem_self]
    · simp only [he, ↓reduceIte]
      rw [Algebra.smul_mul_assoc,
        example37ArrowElem_mul_example37Idem_of_ne K n e.2.2 (Ne.symm he), smul_zero]

private def arrow37ElemToSimpleLeft (u v : Example37Vertex n) (a : u ⟶ v) :
    Example37SimpleLeft K n v →ₗ[Example37Alg K n] Example37ProjLeft K n u where
  toFun c := ⟨c.val • example37ArrowElem K n a,
    (mem_example37ProjLeft_iff K n u _).mpr (by
      rw [Algebra.smul_mul_assoc, example37ArrowElem_mul_example37Idem_self])⟩
  map_add' _ _ := Subtype.ext (add_smul _ _ _)
  map_smul' r c := Subtype.ext (by
    rw [RingHom.id_apply]
    change ((example37Basis K n).repr r (Sum.inl v) * c.val) • example37ArrowElem K n a =
      r * (c.val • example37ArrowElem K n a)
    conv_rhs => rw [decompose_example37Alg K n r]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    have hsum1 : ∑ w : Example37Vertex n,
        ((example37Basis K n).repr r (Sum.inl w) • example37Idem K n w) *
          (c.val • example37ArrowElem K n a) =
        ((example37Basis K n).repr r (Sum.inl v) * c.val) • example37ArrowElem K n a := by
      rw [Finset.sum_eq_single v]
      · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          example37Idem_mul_example37ArrowElem_self, smul_smul]
      · intro w _ hw
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          example37Idem_mul_example37ArrowElem_of_ne K n a hw, smul_zero, smul_zero]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    have hsum2 : ∑ e : Σ w₁ w₂ : Example37Vertex n, w₁ ⟶ w₂,
        ((example37Basis K n).repr r (Sum.inr e) • example37ArrowElem K n e.2.2) *
          (c.val • example37ArrowElem K n a) = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, example37ArrowElem_mul_example37ArrowElem,
        smul_zero, smul_zero]
    rw [hsum1, hsum2, add_zero])

private lemma arrow37ElemToSimpleLeft_injective {u v : Example37Vertex n} (a : u ⟶ v) :
    Function.Injective (arrow37ElemToSimpleLeft K n u v a) := by
  intro c₁ c₂ h
  have heq : c₁.val • example37ArrowElem K n a = c₂.val • example37ArrowElem K n a :=
    congr_arg Subtype.val h
  by_contra hne
  have hval_ne : c₁.val ≠ c₂.val := fun hv ↦ hne (Example37SimpleLeft.ext hv)
  have hsub : (c₁.val - c₂.val) • example37ArrowElem K n a = 0 := by
    rw [sub_smul, heq, sub_self]
  exact (smul_ne_zero (sub_ne_zero.mpr hval_ne) (example37ArrowElem_ne_zero K n a)) hsub

private def projLeft0EquivSimple (hn : 1 ≤ n) :
    Example37ProjLeft K n ⟨⟨0, hn⟩⟩ ≃ₗ[Example37Alg K n] Example37SimpleLeft K n ⟨⟨0, hn⟩⟩ := by
  let v₀ : Example37Vertex n := ⟨⟨0, hn⟩⟩
  refine LinearEquiv.ofBijective (example37ProjLeftToSimple K n v₀)
    ⟨?_, example37ProjLeftToSimple_surjective K n v₀⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  apply Subtype.ext
  rw [decompose_example37ProjLeft K n v₀ p]
  have hp0 : (example37Basis K n).repr p.1 (Sum.inl v₀) = 0 :=
    congr_arg Example37SimpleLeft.val hp
  rw [hp0, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun ⟨u, w, a⟩ _ ↦ ?_
  split_ifs with hu
  · subst hu
    exfalso
    have ha := a.down
    exact Nat.succ_ne_zero _ ha.symm
  · rfl

private def kerProjLeftEquiv (k : ℕ) (hk : k + 1 < n) :
    Example37SimpleLeft K n ⟨⟨k, Nat.lt_of_succ_lt hk⟩⟩ ≃ₗ[Example37Alg K n]
      LinearMap.ker (example37ProjLeftToSimple K n ⟨⟨k + 1, hk⟩⟩) := by
  let vK : Example37Vertex n := ⟨⟨k, Nat.lt_of_succ_lt hk⟩⟩
  let vNext : Example37Vertex n := ⟨⟨k + 1, hk⟩⟩
  let f : Example37SimpleLeft K n vK →ₗ[Example37Alg K n]
      LinearMap.ker (example37ProjLeftToSimple K n vNext) :=
    (arrow37ElemToSimpleLeft K n vNext vK (example37Horiz k hk)).codRestrict _ fun c ↦ by
      rw [LinearMap.mem_ker]
      apply Example37SimpleLeft.ext
      change (example37Basis K n).repr
        (c.val • example37ArrowElem K n (example37Horiz k hk)) (Sum.inl vNext) = 0
      have hne : (Sum.inr ⟨vNext, vK, example37Horiz k hk⟩ :
          Example37Vertex n ⊕ Σ u w : Example37Vertex n, u ⟶ w) ≠ Sum.inl vNext :=
        Sum.inr_ne_inl
      rw [map_smul, Finsupp.smul_apply,
        ← example37Basis_inr K n ⟨vNext, vK, example37Horiz k hk⟩,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero]
  refine LinearEquiv.ofBijective f ⟨fun c₁ c₂ h ↦
    arrow37ElemToSimpleLeft_injective K n (example37Horiz k hk) (congr_arg Subtype.val h), ?_⟩
  rintro ⟨p, hp⟩
  refine ⟨⟨(example37Basis K n).repr p.1 (Sum.inr ⟨vNext, vK, example37Horiz k hk⟩)⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  have hdec := decompose_example37ProjLeft K n vNext p
  have hp0 : (example37Basis K n).repr p.1 (Sum.inl vNext) = 0 :=
    congr_arg Example37SimpleLeft.val hp
  rw [hp0, zero_smul, zero_add] at hdec
  change ((example37Basis K n).repr p.1
    (Sum.inr ⟨vNext, vK, example37Horiz k hk⟩)) • example37ArrowElem K n (example37Horiz k hk) =
    p.1
  conv_rhs => rw [hdec]
  rw [Finset.sum_eq_single ⟨vNext, vK, example37Horiz k hk⟩]
  · simp only [↓reduceIte]
  · rintro ⟨u, w, a⟩ _ hne
    split_ifs with hu
    · subst hu
      have ha := a.down
      change k + 1 = w.val.val + 1 at ha
      have hw : w = vK := Example37Vertex.ext (Fin.ext (by change w.val.val = k; omega))
      subst hw
      exact absurd rfl hne
    · rfl
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma projDim_example37SimpleLeft :
    ∀ (k : ℕ) (hk : k < n),
      projectiveDimension (ModuleCat.of (Example37Alg K n)
        (Example37SimpleLeft K n ⟨⟨k, hk⟩⟩)) = (k : WithBot ℕ∞)
  | 0, hk => by
    have hproj : CategoryTheory.Projective
        (ModuleCat.of (Example37Alg K n) (Example37SimpleLeft K n ⟨⟨0, hk⟩⟩)) :=
      (IsProjective.iff_projective _).mp
        (Module.Projective.of_equiv (projLeft0EquivSimple K n hk))
    exact (projectiveDimension_eq_zero_iff _).mpr ⟨hproj, fun hzero ↦ by
      have hsub : Subsingleton (Example37SimpleLeft K n ⟨⟨0, hk⟩⟩) :=
        ModuleCat.isZero_iff_subsingleton.mp hzero
      exact zero_ne_one (congr_arg Example37SimpleLeft.val (hsub.elim ⟨0⟩ ⟨1⟩))⟩
  | k + 1, hk => by
    have hk0 : k < n := Nat.lt_of_succ_lt hk
    have ih := projDim_example37SimpleLeft k hk0
    have hker_iso : ModuleCat.of (Example37Alg K n)
        (LinearMap.ker (example37ProjLeftToSimple K n ⟨⟨k + 1, hk⟩⟩)) ≅
        ModuleCat.of (Example37Alg K n) (Example37SimpleLeft K n ⟨⟨k, hk0⟩⟩) :=
      (kerProjLeftEquiv K n k hk).symm.toModuleIso
    have hpd_ker : projectiveDimension (ModuleCat.of (Example37Alg K n)
        (LinearMap.ker (example37ProjLeftToSimple K n ⟨⟨k + 1, hk⟩⟩))) = (k : WithBot ℕ∞) :=
      (projectiveDimension_eq_of_iso hker_iso).trans ih
    have _ : CategoryTheory.Projective
        (ModuleCat.of (Example37Alg K n) (Example37ProjLeft K n ⟨⟨k + 1, hk⟩⟩)) :=
      (IsProjective.iff_projective _).mp inferInstance
    let T : ShortComplex (ModuleCat.{u} (Example37Alg K n)) :=
      { X₁ := ModuleCat.of (Example37Alg K n)
          (LinearMap.ker (example37ProjLeftToSimple K n ⟨⟨k + 1, hk⟩⟩))
        X₂ := ModuleCat.of (Example37Alg K n) (Example37ProjLeft K n ⟨⟨k + 1, hk⟩⟩)
        X₃ := ModuleCat.of (Example37Alg K n) (Example37SimpleLeft K n ⟨⟨k + 1, hk⟩⟩)
        f := ModuleCat.ofHom (LinearMap.ker (example37ProjLeftToSimple K n ⟨⟨k + 1, hk⟩⟩)).subtype
        g := ModuleCat.ofHom (example37ProjLeftToSimple K n ⟨⟨k + 1, hk⟩⟩)
        zero := by ext x; exact congr_arg Example37SimpleLeft.val (LinearMap.mem_ker.mp x.2) }
    have hT : T.ShortExact :=
      { exact := (ShortComplex.moduleCat_exact_iff T).mpr fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective _).mpr
          (example37ProjLeftToSimple_surjective K n _) }
    have hle : HasProjectiveDimensionLE
        (ModuleCat.of (Example37Alg K n) (Example37SimpleLeft K n ⟨⟨k + 1, hk⟩⟩))
        (k + 1) := by
      rw [LinearMap.hasProjectiveDimensionLE_succ_iff_ker
        (example37ProjLeftToSimple_surjective K n _) k]
      exact (projectiveDimension_le_iff _ k).mp hpd_ker.le
    refine le_antisymm ((projectiveDimension_le_iff _ (k + 1)).mpr hle) ?_
    by_contra hnot
    push Not at hnot
    have hlt_pd : HasProjectiveDimensionLT
        (ModuleCat.of (Example37Alg K n) (Example37SimpleLeft K n ⟨⟨k + 1, hk⟩⟩))
        (k + 1) :=
      projectiveDimension_lt_iff.mp hnot
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hproj_s : Module.Projective (Example37Alg K n)
          (Example37SimpleLeft K n ⟨⟨1, hk⟩⟩) :=
        (IsProjective.iff_projective (Example37SimpleLeft K n ⟨⟨1, hk⟩⟩)).mpr
          (projective_iff_hasProjectiveDimensionLT_one.mpr hlt_pd)
      obtain ⟨s, hs⟩ := Module.projective_lifting_property
        (example37ProjLeftToSimple K n ⟨⟨1, hk⟩⟩) LinearMap.id
        (example37ProjLeftToSimple_surjective K n ⟨⟨1, hk⟩⟩)
      let oneS : Example37SimpleLeft K n ⟨⟨1, hk⟩⟩ := ⟨1⟩
      have hcoeff : (example37Basis K n).repr (s oneS).1 (Sum.inl ⟨⟨1, hk⟩⟩) = 1 :=
        congr_arg Example37SimpleLeft.val (LinearMap.congr_fun hs oneS)
      have hact0 : example37ArrowElem K n (example37Horiz 0 hk) • oneS = 0 := by
        apply Example37SimpleLeft.ext
        have hne : (Sum.inr ⟨⟨⟨1, hk⟩⟩, ⟨⟨0, hk0⟩⟩, example37Horiz 0 hk⟩ :
            Example37Vertex n ⊕ Σ u w : Example37Vertex n, u ⟶ w) ≠ Sum.inl ⟨⟨1, hk⟩⟩ :=
          Sum.inr_ne_inl
        change (example37Basis K n).repr (example37ArrowElem K n (example37Horiz 0 hk))
          (Sum.inl ⟨⟨1, hk⟩⟩) * (1 : K) = 0
        rw [← example37Basis_inr K n ⟨⟨⟨1, hk⟩⟩, ⟨⟨0, hk0⟩⟩, example37Horiz 0 hk⟩,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, zero_mul]
      have hs_zero : example37ArrowElem K n (example37Horiz 0 hk) * (s oneS).1 = 0 := by
        have hmap := congr_arg Subtype.val
          (s.map_smul (example37ArrowElem K n (example37Horiz 0 hk)) oneS)
        rw [hact0, map_zero] at hmap
        exact hmap.symm
      have hdec := decompose_example37ProjLeft K n ⟨⟨1, hk⟩⟩ (s oneS)
      rw [hcoeff, one_smul] at hdec
      have hmul : example37ArrowElem K n (example37Horiz 0 hk) * (s oneS).1 =
          example37ArrowElem K n (example37Horiz 0 hk) := by
        conv_lhs => rw [hdec]
        rw [mul_add, example37ArrowElem_mul_example37Idem_self, Finset.mul_sum]
        have hsum0 : ∑ e : Σ u w : Example37Vertex n, u ⟶ w,
            example37ArrowElem K n (example37Horiz 0 hk) *
              (if e.1 = ⟨⟨1, hk⟩⟩ then
                (example37Basis K n).repr (s oneS).1 (Sum.inr e) •
                  example37ArrowElem K n e.2.2
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          split_ifs with he
          · rw [Algebra.mul_smul_comm, example37ArrowElem_mul_example37ArrowElem, smul_zero]
          · exact mul_zero _
        rw [hsum0, add_zero]
      exact example37ArrowElem_ne_zero K n (example37Horiz 0 hk) (hmul.symm.trans hs_zero)
    · have hlt_ker : HasProjectiveDimensionLT
          (ModuleCat.of (Example37Alg K n)
            (LinearMap.ker (example37ProjLeftToSimple K n ⟨⟨k + 1, hk⟩⟩))) k := by
        have _ : HasProjectiveDimensionLT T.X₂ 1 :=
          projective_iff_hasProjectiveDimensionLT_one.mp ‹_›
        have hX₂ : HasProjectiveDimensionLT T.X₂ k :=
          hasProjectiveDimensionLT_of_ge T.X₂ 1 k (by omega)
        exact ShortComplex.ShortExact.hasProjectiveDimensionLT_X₁ hT k hX₂ hlt_pd
      have hcontra := projectiveDimension_lt_iff.mpr hlt_ker
      rw [hpd_ker] at hcontra
      exact lt_irrefl _ hcontra

private lemma isDirectSummand_example37SimpleLeft_topAlg (v : Example37Vertex n) :
    IsDirectSummand (Example37Alg K n) (Example37SimpleLeft K n v)
      (TopAlg (Example37Alg K n)) := by
  let ι : Example37SimpleLeft K n v →ₗ[Example37Alg K n] TopAlg (Example37Alg K n) :=
    { toFun := fun c ↦ topAlgMkHom (Example37Alg K n) (c.val • example37Idem K n v)
      map_add' := fun c₁ c₂ ↦ by
        rw [← map_add]
        congr 1
        exact add_smul c₁.val c₂.val _
      map_smul' := fun r c ↦ by
        rw [RingHom.id_apply, smul_topAlg_left, ← map_mul]
        have hdiff : r * (c.val • example37Idem K n v) -
            ((example37Basis K n).repr r (Sum.inl v) * c.val) • example37Idem K n v ∈
            Ring.jacobson (Example37Alg K n) := by
          rw [mem_jacobson_example37Alg_iff]
          intro w
          rw [map_sub, Finsupp.sub_apply, example37Basis_repr_mul_inl]
          by_cases hw : w = v
          · subst hw
            rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
              ← example37Basis_inl, Module.Basis.repr_self, Finsupp.single_eq_same,
              smul_eq_mul, smul_eq_mul, mul_one, mul_one, sub_self]
          · have hne : (Sum.inl v : Example37Vertex n ⊕ Σ u z : Example37Vertex n, u ⟶ z) ≠
                Sum.inl w :=
              Sum.inl_injective.ne (Ne.symm hw)
            rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
              ← example37Basis_inl, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm,
              smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, mul_zero, sub_self]
        have hzero : topAlgMkHom (Example37Alg K n) (r * (c.val • example37Idem K n v) -
            ((example37Basis K n).repr r (Sum.inl v) * c.val) • example37Idem K n v) = 0 :=
          (topAlgMkHom_eq_zero_iff (Example37Alg K n)).mpr hdiff
        rw [map_sub, sub_eq_zero] at hzero
        exact hzero.symm }
  let πFun : TopAlg (Example37Alg K n) → Example37SimpleLeft K n v :=
    fun s ↦ ⟨Quotient.liftOn s.toQuot (fun a ↦ (example37Basis K n).repr a (Sum.inl v))
      fun a b hab ↦ by
        have hmem : a - b ∈ Ring.jacobson (Example37Alg K n) :=
          (Submodule.quotientRel_def (Ring.jacobson (Example37Alg K n))).mp hab
        have h0 := (mem_jacobson_example37Alg_iff K n _).mp hmem v
        rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at h0
        exact h0⟩
  let π : TopAlg (Example37Alg K n) →ₗ[Example37Alg K n] Example37SimpleLeft K n v :=
    { toFun := πFun
      map_add' := fun s₁ s₂ ↦ by
        obtain ⟨a₁, ha₁⟩ := topAlgMkHom_surjective (Example37Alg K n) s₁
        obtain ⟨a₂, ha₂⟩ := topAlgMkHom_surjective (Example37Alg K n) s₂
        subst ha₁ ha₂
        apply Example37SimpleLeft.ext
        change (example37Basis K n).repr (a₁ + a₂) (Sum.inl v) =
          (example37Basis K n).repr a₁ (Sum.inl v) + (example37Basis K n).repr a₂ (Sum.inl v)
        rw [map_add, Finsupp.add_apply]
      map_smul' := fun r s ↦ by
        rw [RingHom.id_apply]
        obtain ⟨a, ha⟩ := topAlgMkHom_surjective (Example37Alg K n) s
        subst ha
        apply Example37SimpleLeft.ext
        change (example37Basis K n).repr (r * a) (Sum.inl v) =
          (example37Basis K n).repr r (Sum.inl v) * (example37Basis K n).repr a (Sum.inl v)
        exact example37Basis_repr_mul_inl K n v r a }
  refine ⟨ι, π, ?_⟩
  ext c : 1
  apply Example37SimpleLeft.ext
  change (example37Basis K n).repr (c.val • example37Idem K n v) (Sum.inl v) = c.val
  rw [map_smul, Finsupp.smul_apply, ← example37Basis_inl, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

private lemma isDirectSummand_hasProjectiveDimensionLE_37
    {S : Type u} [Ring S] [IsSemiprimaryRing S] {X Y : Type u}
    [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
    (hds : IsDirectSummand S X Y) (d : ℕ)
    [HasProjectiveDimensionLE (ModuleCat.of S Y) d] :
    HasProjectiveDimensionLE (ModuleCat.of S X) d := by
  have hprojY : Module.Projective S (syzygy S d Y) :=
    syzygy_projective_of_hasProjectiveDimensionLE d Y ‹_›
  have hds' : IsDirectSummand S (syzygy S d X) (syzygy S d Y) :=
    syzygy_isDirectSummand_of_isDirectSummand S d hds
  rcases hds' with ⟨s, r, hsr⟩
  have hprojX : Module.Projective S (syzygy S d X) := Module.Projective.of_split s r hsr
  exact hasProjectiveDimensionLE_of_projective_syzygy d X hprojX

private lemma not_hasProjectiveDimensionLT_topAlg (hn : 2 ≤ n) :
    ¬ HasProjectiveDimensionLT
      (ModuleCat.of (Example37Alg K n) (TopAlg (Example37Alg K n))) (n - 1) := by
  intro hlt
  have _ : IsSemiprimaryRing (Example37Alg K n) := isSemiprimaryRing_example37Alg K n
  have h1 : 1 ≤ n := by omega
  have hsub1 : n - 1 < n := Nat.sub_lt h1 Nat.zero_lt_one
  let vLast : Example37Vertex n := ⟨⟨n - 1, hsub1⟩⟩
  have hle_eq : n - 1 = (n - 2) + 1 := by omega
  have hleTop : HasProjectiveDimensionLE
      (ModuleCat.of (Example37Alg K n) (TopAlg (Example37Alg K n))) (n - 2) := by
    rw [HasProjectiveDimensionLE, ← hle_eq]
    exact hlt
  have _ := isDirectSummand_hasProjectiveDimensionLE_37
    (isDirectSummand_example37SimpleLeft_topAlg K n vLast) (n - 2)
  have hpd_le : projectiveDimension (ModuleCat.of (Example37Alg K n)
      (Example37SimpleLeft K n vLast)) ≤ ((n - 2 : ℕ) : WithBot ℕ∞) :=
    (projectiveDimension_le_iff _ (n - 2)).mpr inferInstance
  have hpd_eq : projectiveDimension (ModuleCat.of (Example37Alg K n)
      (Example37SimpleLeft K n vLast)) = ((n - 1 : ℕ) : WithBot ℕ∞) :=
    projDim_example37SimpleLeft K n (n - 1) hsub1
  rw [hpd_eq] at hpd_le
  have hle_nat := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hpd_le)
  omega

end LeftLowerBound

/-! ### 2. Lower Bound `n ≤ Findim Λᵒᵖ` and Example 3.7 Main Theorem -/

section ExtLowerBound

variable (K : Type u) [Field K] (n : ℕ)

@[ext]
private structure LeftColE2_37 where
  m : TopAlg (Example37Alg K n)
  b : TrivExtTopAlg (Example37Alg K n)

private def LeftColE2_37.toΛ (x : LeftColE2_37 K n) :
    TriangularExtAlg (Example37Alg K n) :=
  ⟨0, x.m, x.b⟩

private lemma LeftColE2_37.toΛ_smul (r : TriangularExtAlg (Example37Alg K n))
    (x : LeftColE2_37 K n) :
    (⟨(r * x.toΛ).offDiag, (r * x.toΛ).snd⟩ : LeftColE2_37 K n).toΛ = r * x.toΛ :=
  FormalTriangular.ext (mul_zero r.fst).symm rfl rfl

private instance instAddCommGroupLeftColE2_37 : AddCommGroup (LeftColE2_37 K n) where
  add x y := ⟨x.m + y.m, x.b + y.b⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.m, -x.b⟩
  sub x y := ⟨x.m - y.m, x.b - y.b⟩
  nsmul k x := ⟨k • x.m, k • x.b⟩
  zsmul k x := ⟨k • x.m, k • x.b⟩
  add_assoc _ _ _ := LeftColE2_37.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := LeftColE2_37.ext (zero_add _) (zero_add _)
  add_zero _ := LeftColE2_37.ext (add_zero _) (add_zero _)
  nsmul_zero _ := LeftColE2_37.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ k x := LeftColE2_37.ext (succ_nsmul x.m k) (succ_nsmul x.b k)
  sub_eq_add_neg _ _ := LeftColE2_37.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := LeftColE2_37.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' k x :=
    LeftColE2_37.ext (SubNegMonoid.zsmul_succ' k x.m) (SubNegMonoid.zsmul_succ' k x.b)
  zsmul_neg' k x :=
    LeftColE2_37.ext (SubNegMonoid.zsmul_neg' k x.m) (SubNegMonoid.zsmul_neg' k x.b)
  neg_add_cancel _ := LeftColE2_37.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := LeftColE2_37.ext (add_comm _ _) (add_comm _ _)

private instance instModuleLeftColE2_37 :
    Module (TriangularExtAlg (Example37Alg K n)) (LeftColE2_37 K n) where
  smul r x := ⟨(r * x.toΛ).offDiag, (r * x.toΛ).snd⟩
  one_smul x := by
    have h := one_mul x.toΛ
    exact LeftColE2_37.ext (congr_arg FormalTriangular.offDiag h) (congr_arg FormalTriangular.snd h)
  mul_smul r₁ r₂ x := by
    have h := (mul_assoc r₁ r₂ x.toΛ).trans
      (congr_arg (r₁ * ·) (LeftColE2_37.toΛ_smul K n r₂ x).symm)
    exact LeftColE2_37.ext (congr_arg FormalTriangular.offDiag h) (congr_arg FormalTriangular.snd h)
  smul_zero r := by
    have h := mul_zero r
    exact LeftColE2_37.ext (congr_arg FormalTriangular.offDiag h) (congr_arg FormalTriangular.snd h)
  smul_add r x y := by
    have hadd : (x + y).toΛ = x.toΛ + y.toΛ :=
      FormalTriangular.ext (add_zero 0).symm rfl rfl
    have h := mul_add r x.toΛ y.toΛ
    rw [← hadd] at h
    exact LeftColE2_37.ext (congr_arg FormalTriangular.offDiag h) (congr_arg FormalTriangular.snd h)
  add_smul r₁ r₂ x := by
    have h := add_mul r₁ r₂ x.toΛ
    exact LeftColE2_37.ext (congr_arg FormalTriangular.offDiag h) (congr_arg FormalTriangular.snd h)
  zero_smul x := by
    have h := zero_mul x.toΛ
    exact LeftColE2_37.ext (congr_arg FormalTriangular.offDiag h) (congr_arg FormalTriangular.snd h)

private lemma moduleProjective_leftColE2_37 :
    Module.Projective (TriangularExtAlg (Example37Alg K n)) (LeftColE2_37 K n) := by
  let Λ := TriangularExtAlg (Example37Alg K n)
  let i : LeftColE2_37 K n →ₗ[Λ] Λ :=
    { toFun := LeftColE2_37.toΛ K n
      map_add' := fun _ _ ↦ FormalTriangular.ext (add_zero 0).symm rfl rfl
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        exact LeftColE2_37.toΛ_smul K n r x }
  let ret : Λ →ₗ[Λ] LeftColE2_37 K n :=
    { toFun := fun r ↦ ⟨r.offDiag, r.snd⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply]
        apply LeftColE2_37.ext <;> rfl }
  exact Module.Projective.of_split i ret (LinearMap.ext fun _ ↦ rfl)

@[ext]
private structure BLeft_37 where
  b : TrivExtTopAlg (Example37Alg K n)

private instance instAddCommGroupBLeft_37 : AddCommGroup (BLeft_37 K n) where
  add x y := ⟨x.b + y.b⟩
  zero := ⟨0⟩
  neg x := ⟨-x.b⟩
  sub x y := ⟨x.b - y.b⟩
  nsmul k x := ⟨k • x.b⟩
  zsmul k x := ⟨k • x.b⟩
  add_assoc _ _ _ := BLeft_37.ext (add_assoc _ _ _)
  zero_add _ := BLeft_37.ext (zero_add _)
  add_zero _ := BLeft_37.ext (add_zero _)
  nsmul_zero _ := BLeft_37.ext (zero_nsmul _)
  nsmul_succ k x := BLeft_37.ext (succ_nsmul x.b k)
  sub_eq_add_neg _ _ := BLeft_37.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := BLeft_37.ext (zero_zsmul _)
  zsmul_succ' k x := BLeft_37.ext (SubNegMonoid.zsmul_succ' k x.b)
  zsmul_neg' k x := BLeft_37.ext (SubNegMonoid.zsmul_neg' k x.b)
  neg_add_cancel _ := BLeft_37.ext (neg_add_cancel _)
  add_comm _ _ := BLeft_37.ext (add_comm _ _)

private instance instModuleBLeft_37 :
    Module (TriangularExtAlg (Example37Alg K n)) (BLeft_37 K n) where
  smul r x := ⟨r.snd * x.b⟩
  one_smul x := BLeft_37.ext (one_mul x.b)
  mul_smul r₁ r₂ x := BLeft_37.ext (mul_assoc r₁.snd r₂.snd x.b)
  smul_zero r := BLeft_37.ext (mul_zero r.snd)
  smul_add r x y := BLeft_37.ext (mul_add r.snd x.b y.b)
  add_smul r₁ r₂ x := BLeft_37.ext (add_mul r₁.snd r₂.snd x.b)
  zero_smul x := BLeft_37.ext (zero_mul x.b)

private lemma topAlg_example37_one_ne_zero (hn : 1 ≤ n) :
    (1 : TopAlg (Example37Alg K n)) ≠ 0 := by
  intro h
  have hmem : (1 : Example37Alg K n) ∈ Ring.jacobson (Example37Alg K n) :=
    (topAlgMkHom_eq_zero_iff (Example37Alg K n)).mp h
  have hmul := (Ring.jacobson (Example37Alg K n)).mul_mem_left
    (example37Idem K n ⟨⟨0, hn⟩⟩) hmem
  rw [mul_one] at hmul
  exact example37Idem_notMem_jacobson K n ⟨⟨0, hn⟩⟩ hmul

/-- For `2 ≤ n`, `n ≤ Findim (TriangularExtAlg (Example37Alg K n))ᵒᵖ`. -/
theorem example37ExtAlg_FindimLeft_ge (hn : 2 ≤ n) :
    (n : WithBot ℕ∞) ≤ FindimLeft.{u, u} (TriangularExtAlg (Example37Alg K n)) := by
  let A := Example37Alg K n
  let Λ := TriangularExtAlg A
  have hn1 : 1 ≤ n := by omega
  have _ : Module.Finite K A := moduleFinite_example37Alg K n
  have hinv := example37Alg_invariants_eq K n hn1
  have hgL : gldimLeft.{u, u} A = ((n - 1 : ℕ) : WithBot ℕ∞) := hinv.2.2.2.2
  have htop_pd_le : projectiveDimension (ModuleCat.of A (TopAlg A)) ≤
      ((n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [← hgL, gldimLeft_def]
    exact ModuleCat.projectiveDimension_le_globalDimension _
  have _ : HasProjectiveDimensionLE (ModuleCat.of A (TopAlg A)) (n - 1) :=
    (projectiveDimension_le_iff _ (n - 1)).mp htop_pd_le
  have _ : Module.Projective Λ (LeftColE2_37 K n) := moduleProjective_leftColE2_37 K n
  let ι : zeroBotLeftMod A (TopAlg A) →ₗ[Λ] LeftColE2_37 K n :=
    { toFun := fun x ↦ ⟨x.toOrig, 0⟩
      map_add' := fun _ _ ↦ LeftColE2_37.ext rfl (add_zero 0).symm
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        apply LeftColE2_37.ext
        · change r.fst • x.toOrig = r.fst • x.toOrig + op (0 : TrivExtTopAlg A) • r.offDiag
          simp
        · exact (mul_zero r.snd).symm }
  let π : LeftColE2_37 K n →ₗ[Λ] BLeft_37 K n :=
    { toFun := fun x ↦ ⟨x.b⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι := fun x y hxy ↦
    congr_arg zeroBotLeftMod.ofOrig (congr_arg LeftColE2_37.m hxy)
  have hπ_surj : Function.Surjective π := fun x ↦ ⟨⟨0, x.b⟩, rfl⟩
  let SΛ : ShortComplex (ModuleCat.{u} Λ) :=
    ModuleCat.shortComplexOfCompEqZero ι π (LinearMap.ext fun _ ↦ rfl)
  have hSΛ : SΛ.ShortExact :=
    ModuleCat.shortComplex_shortExact SΛ
      (LinearMap.exact_iff.mpr (Submodule.ext fun x ↦ by
        simp only [LinearMap.mem_ker, LinearMap.mem_range]
        constructor
        · intro hx
          have hxb : x.b = 0 := congr_arg BLeft_37.b hx
          refine ⟨⟨x.m⟩, LeftColE2_37.ext rfl hxb.symm⟩
        · rintro ⟨y, rfl⟩
          rfl))
      hι_inj hπ_surj
  have _ : Projective SΛ.X₂ := (IsProjective.iff_projective (LeftColE2_37 K n)).mp inferInstance
  have hX₁_le : HasProjectiveDimensionLE SΛ.X₁ (n - 1) :=
    hasProjectiveDimensionLE_zeroBotLeftMod A (n - 1) (ModuleCat.of A (TopAlg A))
  have hX₃_le : HasProjectiveDimensionLE SΛ.X₃ n := by
    have heq : (n - 1) + 1 + 1 = n + 1 := by omega
    have h := (hSΛ.hasProjectiveDimensionLT_X₃_iff (n - 1) inferInstance).mpr hX₁_le
    change HasProjectiveDimensionLT SΛ.X₃ ((n - 1) + 1 + 1) at h
    rw [HasProjectiveDimensionLE, ← heq]
    exact h
  have hX₃_not_lt : ¬ HasProjectiveDimensionLT SΛ.X₃ n := by
    intro hlt
    have _ : HasProjectiveDimensionLT SΛ.X₂ 1 :=
      projective_iff_hasProjectiveDimensionLT_one.mp ‹_›
    have hX₂_lt : HasProjectiveDimensionLT SΛ.X₂ (n - 1) :=
      hasProjectiveDimensionLT_of_ge SΛ.X₂ 1 (n - 1) (by omega)
    have hlt' : HasProjectiveDimensionLT SΛ.X₃ ((n - 1) + 1) := by
      simpa only [show (n - 1) + 1 = n by omega] using hlt
    have hX₁_lt : HasProjectiveDimensionLT SΛ.X₁ (n - 1) :=
      ShortComplex.ShortExact.hasProjectiveDimensionLT_X₁ hSΛ (n - 1) hX₂_lt hlt'
    have hX₁_le2 : HasProjectiveDimensionLE SΛ.X₁ (n - 2) := by
      have heq : (n - 2) + 1 = n - 1 := by omega
      rw [HasProjectiveDimensionLE, heq]
      exact hX₁_lt
    have hTop_le : HasProjectiveDimensionLE (ModuleCat.of A (TopAlg A)) (n - 2) :=
      hasProjectiveDimensionLE_of_zeroBotLeftMod A (n - 2) (ModuleCat.of A (TopAlg A))
    have hTop_lt : HasProjectiveDimensionLT (ModuleCat.of A (TopAlg A)) (n - 1) := by
      have heq : (n - 2) + 1 = n - 1 := by omega
      rw [← heq]
      exact hTop_le
    exact not_hasProjectiveDimensionLT_topAlg K n hn hTop_lt
  let eOpOp : Λ ≃+* Λᵐᵒᵖᵐᵒᵖ := RingEquiv.opOp Λ
  let Y : ModuleCat.{u} Λᵐᵒᵖᵐᵒᵖ := ModuleCat.of Λᵐᵒᵖᵐᵒᵖ (compHomMod eOpOp (BLeft_37 K n))
  have hY_le : HasProjectiveDimensionLE Y n :=
    hasProjectiveDimensionLE_compHomMod eOpOp n SΛ.X₃
  have hY_not_lt : ¬ HasProjectiveDimensionLT Y n := by
    intro hlt
    let X₃' : ModuleCat.{u} Λ := ModuleCat.of Λ (compHomMod eOpOp.symm Y)
    have hle_eq : (n - 1) + 1 = n := by omega
    have hlt' : HasProjectiveDimensionLE Y (n - 1) := by
      rw [HasProjectiveDimensionLE, hle_eq]
      exact hlt
    have _ : HasProjectiveDimensionLE X₃' (n - 1) :=
      hasProjectiveDimensionLE_compHomMod eOpOp.symm (n - 1) Y
    have hX₃_le' : HasProjectiveDimensionLE SΛ.X₃ (n - 1) :=
      hasProjectiveDimensionLT_of_iso (X := X₃')
        (compHomModSymmEquiv eOpOp.symm (BLeft_37 K n)).toModuleIso ((n - 1) + 1)
    have hX₃_lt : HasProjectiveDimensionLT SΛ.X₃ n :=
      @Eq.ndrec ℕ ((n - 1) + 1) (fun m ↦ HasProjectiveDimensionLT SΛ.X₃ m) hX₃_le' n hle_eq
    exact hX₃_not_lt hX₃_lt
  have hY_nt : Nontrivial Y := ⟨⟨⟨⟨0⟩⟩, ⟨⟨1⟩⟩, fun h ↦
    topAlg_example37_one_ne_zero K n hn1 (congr_arg TrivExtTopAlg.fst (congr_arg BLeft_37.b
      (congr_arg compHomMod.toOrig h))).symm⟩⟩
  have hY_pd_le : projectiveDimension Y ≤ (n : WithBot ℕ∞) :=
    (projectiveDimension_le_iff Y n).mpr hY_le
  have hY_pd_eq : projectiveDimension Y = (n : WithBot ℕ∞) := by
    induction hpd : projectiveDimension Y using WithBot.recBotCoe with
    | bot =>
      have hsub := ModuleCat.isZero_iff_subsingleton.mp ((projectiveDimension_eq_bot_iff Y).mp hpd)
      exact absurd hsub (not_subsingleton_iff_nontrivial.mpr hY_nt)
    | coe x =>
      cases x with
      | top =>
        rw [hpd] at hY_pd_le
        exact absurd (WithBot.coe_le_coe.mp hY_pd_le) (not_le_of_gt (ENat.natCast_lt_top n))
      | coe d =>
        have hd_le : d ≤ n := by
          rw [hpd] at hY_pd_le
          exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hY_pd_le)
        have hd_ge : n ≤ d := by
          by_contra hlt_d
          push Not at hlt_d
          have hle_d : HasProjectiveDimensionLE Y d := (projectiveDimension_le_iff Y d).mp hpd.le
          have hlt_n : HasProjectiveDimensionLT Y n :=
            hasProjectiveDimensionLT_of_ge Y (d + 1) n hlt_d
          exact hY_not_lt hlt_n
        have hdn : d = n := le_antisymm hd_le hd_ge
        subst hdn
        rfl
  have hY_ne_top : projectiveDimension Y ≠ ⊤ := by
    rw [hY_pd_eq]
    exact WithBot.coe_inj.ne.mpr (ENat.natCast_ne_top n)
  rw [FindimLeft_def, FindimRight_def, ← hY_pd_eq]
  exact le_iSup_of_le Y (le_iSup_of_le hY_ne_top le_rfl)

/-- Example 3.7 (`Submission_v3.tex:457-488`): for `2 ≤ n`, `A = K A_n / rad²`, and
`Λ = TriangularExtAlg A` (`(Aᵒᵖ~)ᵒᵖ`),
`n - 1 = Findim Aᵒᵖ = dell A = ddell A < Findim Λᵒᵖ = dell Λ = ddell Λ = n`. -/
theorem example_3_7 (hn : 2 ≤ n) :
    have _ : IsSemiprimaryRing (Example37Alg K n) := isSemiprimaryRing_example37Alg K n
    have _ : IsSemiprimaryRing (Example37Alg K n)ᵐᵒᵖ :=
      (TauCeti.isSemiprimaryRing_mulOpposite_iff (Example37Alg K n)).mpr inferInstance
    have _ : IsSemiprimaryRing (TriangularExtAlg (Example37Alg K n))ᵐᵒᵖ :=
      (TauCeti.isSemiprimaryRing_mulOpposite_iff (TriangularExtAlg (Example37Alg K n))).mpr
        (instIsSemiprimaryRingTriangularExtAlg (Example37Alg K n))
    FindimLeft.{u, u} (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) ∧
      dellAlg (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) ∧
      ddellAlg (Example37Alg K n) = ((n - 1 : ℕ) : WithBot ℕ∞) ∧
      ddellAlg (Example37Alg K n) < FindimLeft.{u, u} (TriangularExtAlg (Example37Alg K n)) ∧
      FindimLeft.{u, u} (TriangularExtAlg (Example37Alg K n)) = (n : WithBot ℕ∞) ∧
      dellAlg (TriangularExtAlg (Example37Alg K n)) = (n : WithBot ℕ∞) ∧
      ddellAlg (TriangularExtAlg (Example37Alg K n)) = (n : WithBot ℕ∞) := by
  let A := Example37Alg K n
  let Λ := TriangularExtAlg A
  have _ : Module.Finite K A := moduleFinite_example37Alg K n
  have _ : IsSemiprimaryRing A := isSemiprimaryRing_example37Alg K n
  have hartOp : IsArtinian K Aᵐᵒᵖ := isArtinian_of_fg_of_artinian'
  have hArtOp := isArtinian_of_tower K (S := Aᵐᵒᵖ) hartOp
  have _ : IsArtinianRing Aᵐᵒᵖ := ⟨hArtOp.apply⟩
  have _ : IsSemiprimaryRing Aᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff A).mpr inferInstance
  have _ : IsSemiprimaryRing Λ := instIsSemiprimaryRingTriangularExtAlg A
  have _ : IsArtinianRing Λᵐᵒᵖ := isArtinianRing_triangularExtAlg_op K A
  have _ : IsSemiprimaryRing Λᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff Λ).mpr inferInstance
  obtain ⟨hFinA, hdellA, hddellA, _, _⟩ := example37Alg_invariants_eq K n (by omega)
  have hFinΛ_ge : (n : WithBot ℕ∞) ≤ FindimLeft.{u, u} Λ :=
    example37ExtAlg_FindimLeft_ge K n hn
  have hFin_le_dd : FindimLeft.{u, u} Λ ≤ ddellAlg Λ := FindimLeft_le_ddellAlg Λ
  have hdd_le_dell : ddellAlg Λ ≤ dellAlg Λ := ddellAlg_le_dellAlg Λ
  have hdell_le : dellAlg Λ ≤ (n : WithBot ℕ∞) := by
    have hkd := kdellAlg_triangularExtAlg_le_add_one K A 1 le_rfl
    change dellAlg Λ ≤ dellAlg A + 1 at hkd
    rw [hdellA] at hkd
    have hsucc : ((n - 1 : ℕ) : WithBot ℕ∞) + 1 = (n : WithBot ℕ∞) := by
      norm_cast
      omega
    exact hkd.trans hsucc.le
  have hFinΛ_eq : FindimLeft.{u, u} Λ = (n : WithBot ℕ∞) :=
    le_antisymm (hFin_le_dd.trans (hdd_le_dell.trans hdell_le)) hFinΛ_ge
  have hddΛ_eq : ddellAlg Λ = (n : WithBot ℕ∞) :=
    le_antisymm (hdd_le_dell.trans hdell_le) (hFinΛ_eq ▸ hFin_le_dd)
  have hdellΛ_eq : dellAlg Λ = (n : WithBot ℕ∞) :=
    le_antisymm hdell_le (hddΛ_eq ▸ hdd_le_dell)
  have hlt : ddellAlg A < FindimLeft.{u, u} Λ := by
    rw [hddellA, hFinΛ_eq]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (by omega))
  exact ⟨hFinA, hdellA, hddellA, hlt, hFinΛ_eq, hdellΛ_eq, hddΛ_eq⟩

end ExtLowerBound

end Papers.arxiv_2406_00253
