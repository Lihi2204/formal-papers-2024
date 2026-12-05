module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Inductive description
   of quadratic Hom-Lie algebras with twist maps in the centroid", arXiv:2409.04546,
   https://arxiv.org/abs/2409.04546. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04546.Section1
public import Papers.arxiv_2409_04546.LeviSplitting

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Twist-Annihilated Bracket Obstruction (`Lemma \ref{T y Lambda}`)

Formalizes repaired Lemma `\ref{T y Lambda}` (`main.tex:344-381`) together with Witt-shift
isotropization (`exists_isotropic_compl_twist_lambda_eq_zero`) of
`main.tex` (`arXiv:2409.04546`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_04546.pSub`, `Papers.arxiv_2409_04546.pMap`,
  `Papers.arxiv_2409_04546.pBracket`, `Papers.arxiv_2409_04546.pLie`:
  the auxiliary Lie algebra `(p, [·, ·]_p)` on `p = S₀ ⊔ T(I)` and surjective morphism `Ψ`.
- `Papers.arxiv_2409_04546.quotientLieOfPLie`: surjective Lie algebra homomorphism `Υ : p → g/I`.
- `Papers.arxiv_2409_04546.exists_compl_twist_lambda_eq_zero`:
  repaired Lemma `\ref{T y Lambda}` (`T ∘ Λ = 0` for an adapted complement `S₁`).
- `Papers.arxiv_2409_04546.exists_isotropic_compl_twist_lambda_eq_zero`:
  adapted totally isotropic complement `S` and nondegenerate complement `Hsub` with `T ∘ Λ_S = 0`.

## Source correspondence

- Lemma `\ref{T y Lambda}` (`main.tex:344-381`): `exists_compl_twist_lambda_eq_zero`,
  `exists_isotropic_compl_twist_lambda_eq_zero`.

## Formalization Notes

The source implicitly assumes `g / I` is simple and overlooks that an arbitrary complement `S₀`
of `I` may fail `T ∘ Λ = 0`. Replacing `S₀` via Levi splitting (or using `finrank = 1` abelian
quotients directly) produces `S₁` with `T ∘ Λ₁ = 0`, and Witt-shift isotropization preserves
`T ∘ Λ = 0` because `I⊥ ≤ ker T`.
-/

public section

namespace Papers.arxiv_2409_04546

open scoped LinearMap

/-! ### Repaired Lemma `\ref{T y Lambda}` -/

section TwistLambda
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
variable (Q : HomLie.QuadraticAlgebra K L) (I : Ideal Q.toAlgebra) (S₀ : Submodule K L)

/-- The submodule `p = S₀ ⊔ T(I)` inside `L`. -/
def pSub : Submodule K L := S₀ ⊔ I.toSubmodule.map Q.twist
theorem pSub_def : pSub Q I S₀ = S₀ ⊔ I.toSubmodule.map Q.twist := by rfl
theorem mem_pSub_of_mem_compl {x : L} (hx : x ∈ S₀) : x ∈ pSub Q I S₀ := Submodule.mem_sup_left hx
theorem mem_pSub_of_mem_map_twist {u : L} (hu : u ∈ I) : Q.twist u ∈ pSub Q I S₀ :=
  Submodule.mem_sup_right (Submodule.mem_map_of_mem hu)
theorem disjoint_compl_map_twist (hS₀ : IsCompl S₀ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) :
    Disjoint S₀ (I.toSubmodule.map Q.twist) :=
  Disjoint.mono_right (fun _ ⟨u, _, h⟩ ↦ h ▸ hrange ⟨u, rfl⟩) hS₀.disjoint

variable (hS₀ : IsCompl S₀ I.toSubmodule)
private lemma pMap_mem (x : L) : S₀.projection I.toSubmodule hS₀ x +
    Q.twist (I.toSubmodule.projection S₀ hS₀.symm x) ∈ pSub Q I S₀ :=
  Submodule.add_mem _ (mem_pSub_of_mem_compl Q I S₀ (Submodule.projection_apply_mem hS₀ x))
    (mem_pSub_of_mem_map_twist Q I S₀ (Submodule.projection_apply_mem hS₀.symm x))

/-- The linear surjection `Ψ : L → p` given by `x + u ↦ x + T(u)` for `x ∈ S₀`, `u ∈ I`. -/
noncomputable def pMap : L →ₗ[K] ↥(pSub Q I S₀) where
  toFun x := ⟨_, pMap_mem Q I S₀ hS₀ x⟩
  map_add' _ _ := by ext; simp only [map_add, AddMemClass.coe_add]; abel
  map_smul' _ _ := by ext; simp only [map_smul, RingHom.id_apply, SetLike.val_smul, smul_add]
@[simp] theorem coe_pMap_apply (x : L) : (pMap Q I S₀ hS₀ x : L) =
    S₀.projection I.toSubmodule hS₀ x +
      Q.twist (I.toSubmodule.projection S₀ hS₀.symm x) := by rfl
theorem pMap_apply_of_mem_compl {x : L} (hx : x ∈ S₀) : (pMap Q I S₀ hS₀ x : L) = x := by
  rw [coe_pMap_apply, Submodule.projection_apply_of_mem_left hS₀ hx,
    Submodule.projection_apply_of_mem_right hS₀.symm hx, map_zero, add_zero]
theorem pMap_apply_of_mem_ideal {u : L} (hu : u ∈ I) : (pMap Q I S₀ hS₀ u : L) = Q.twist u := by
  rw [coe_pMap_apply, Submodule.projection_apply_of_mem_right hS₀ hu,
    Submodule.projection_apply_of_mem_left hS₀.symm hu, zero_add]
theorem pMap_surjective : Function.Surjective (pMap Q I S₀ hS₀) := by
  rintro ⟨y, hy⟩; obtain ⟨x, hx, _, ⟨u, hu, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
  exact ⟨x + u, Subtype.ext (by rw [map_add, AddMemClass.coe_add,
    pMap_apply_of_mem_compl Q I S₀ hS₀ hx, pMap_apply_of_mem_ideal Q I S₀ hS₀ hu])⟩
theorem ker_pMap_eq_ker_twist (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) :
    LinearMap.ker (pMap Q I S₀ hS₀) = LinearMap.ker Q.twist := by
  ext z; simp only [LinearMap.mem_ker]; refine ⟨fun hz ↦ ?_, fun hz ↦ Subtype.ext ?_⟩
  · have hz' := congrArg Subtype.val hz; rw [coe_pMap_apply, ZeroMemClass.coe_zero] at hz'
    have hp0 : S₀.projection I.toSubmodule hS₀ z = 0 := (Submodule.mem_bot K).mp
      (hS₀.disjoint.le_bot ⟨Submodule.projection_apply_mem hS₀ z, by
        rw [eq_neg_of_add_eq_zero_left hz']; exact neg_mem (hrange ⟨_, rfl⟩)⟩)
    have hdec := Submodule.projection_add_projection_eq_self hS₀ z
    rw [hp0, zero_add] at hz' hdec; rw [← hdec, hz']
  · rw [pMap_apply_of_mem_ideal Q I S₀ hS₀ (hker hz), ZeroMemClass.coe_zero, hz]

private lemma pMap_bracket_ker [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) {x y : L}
    (h : x ∈ LinearMap.ker (pMap Q I S₀ hS₀) ∨ y ∈ LinearMap.ker (pMap Q I S₀ hS₀)) :
    pMap Q I S₀ hS₀ (Q.bracket x y) = 0 := by
  rw [ker_pMap_eq_ker_twist Q I S₀ hS₀ hker hrange, LinearMap.mem_ker] at h
  rcases h with hk | hk <;> ext
  · rw [pMap_apply_of_mem_ideal Q I S₀ hS₀ (I.bracket_mem_left (hker hk)),
      Q.twist_bracket_left, hk, map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  · rw [pMap_apply_of_mem_ideal Q I S₀ hS₀ (I.bracket_mem_right (hker hk)),
      Q.twist_bracket_right, hk, map_zero, ZeroMemClass.coe_zero]

private noncomputable def pBracketQuot [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) :
    (L ⧸ LinearMap.ker (pMap Q I S₀ hS₀)) →ₗ[K]
      (L ⧸ LinearMap.ker (pMap Q I S₀ hS₀)) →ₗ[K] ↥(pSub Q I S₀) :=
  let kp := LinearMap.ker (pMap Q I S₀ hS₀)
  kp.liftQ
    { toFun := fun x ↦ kp.liftQ ((pMap Q I S₀ hS₀).comp (Q.bracket x)) fun _ hy ↦
        pMap_bracket_ker Q I S₀ hS₀ hker hrange (Or.inr hy)
      map_add' := fun a b ↦ LinearMap.ext fun q ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change pMap Q I S₀ hS₀ (Q.bracket (a + b) w) =
          pMap Q I S₀ hS₀ (Q.bracket a w) + pMap Q I S₀ hS₀ (Q.bracket b w)
        simp only [map_add, LinearMap.add_apply]
      map_smul' := fun c a ↦ LinearMap.ext fun q ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change pMap Q I S₀ hS₀ (Q.bracket (c • a) w) = c • pMap Q I S₀ hS₀ (Q.bracket a w)
        simp only [map_smul, LinearMap.smul_apply] }
    fun _ hx ↦ LinearMap.ext fun q ↦ by
      obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact pMap_bracket_ker Q I S₀ hS₀ hker hrange (Or.inl hx)

/-- Bracket `[·, ·]_p` on `p = S₀ ⊔ T(I)` (`\eqref{corchete de p}`) induced via `Ψ`. -/
noncomputable def pBracket [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) :
    ↥(pSub Q I S₀) →ₗ[K] ↥(pSub Q I S₀) →ₗ[K] ↥(pSub Q I S₀) :=
  let e := LinearMap.quotKerEquivOfSurjective (pMap Q I S₀ hS₀) (pMap_surjective Q I S₀ hS₀)
  { toFun := fun a ↦ (pBracketQuot Q I S₀ hS₀ hker hrange (e.symm a)).comp e.symm.toLinearMap
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, LinearMap.add_apply]
    map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, LinearMap.smul_apply] }

theorem pMap_bracket [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) (x y : L) :
    pMap Q I S₀ hS₀ (Q.bracket x y) =
      pBracket Q I S₀ hS₀ hker hrange (pMap Q I S₀ hS₀ x) (pMap Q I S₀ hS₀ y) := by
  let e := LinearMap.quotKerEquivOfSurjective (pMap Q I S₀ hS₀) (pMap_surjective Q I S₀ hS₀)
  have he (z : L) : e.symm (pMap Q I S₀ hS₀ z) = Submodule.Quotient.mk z :=
    e.injective (by rw [e.apply_symm_apply]; rfl)
  change _ = pBracketQuot Q I S₀ hS₀ hker hrange
    (e.symm (pMap Q I S₀ hS₀ x)) (e.symm (pMap Q I S₀ hS₀ y)); rw [he x, he y]; rfl

private lemma pMap_s (x : ↥S₀) : pMap Q I S₀ hS₀ x.1 = ⟨x.1, mem_pSub_of_mem_compl Q I S₀ x.2⟩ :=
  Subtype.ext (pMap_apply_of_mem_compl Q I S₀ hS₀ x.2)
private lemma pMap_i (u : ↥I.toSubmodule) :
    pMap Q I S₀ hS₀ u.1 = ⟨Q.twist u.1, mem_pSub_of_mem_map_twist Q I S₀ u.2⟩ :=
  Subtype.ext (pMap_apply_of_mem_ideal Q I S₀ hS₀ u.2)
theorem pBracket_ss_eq [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) (x y : ↥S₀) :
    (pBracket Q I S₀ hS₀ hker hrange ⟨x.1, mem_pSub_of_mem_compl Q I S₀ x.2⟩
        ⟨y.1, mem_pSub_of_mem_compl Q I S₀ y.2⟩ : L) =
      S₀.projection I.toSubmodule hS₀ (Q.bracket x.1 y.1) +
        Q.twist (I.toSubmodule.projection S₀ hS₀.symm (Q.bracket x.1 y.1)) := by
  rw [← pMap_s Q I S₀ hS₀ x, ← pMap_s Q I S₀ hS₀ y, ← pMap_bracket Q I S₀ hS₀ hker hrange]; rfl
theorem pBracket_sTI_eq [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) (x : ↥S₀) (u : ↥I.toSubmodule) :
    (pBracket Q I S₀ hS₀ hker hrange ⟨x.1, mem_pSub_of_mem_compl Q I S₀ x.2⟩
        ⟨Q.twist u.1, mem_pSub_of_mem_map_twist Q I S₀ u.2⟩ : L) =
      Q.twist (Q.bracket x.1 u.1) := by
  rw [← pMap_s Q I S₀ hS₀ x, ← pMap_i Q I S₀ hS₀ u, ← pMap_bracket Q I S₀ hS₀ hker hrange,
    pMap_apply_of_mem_ideal Q I S₀ hS₀ (I.bracket_mem_right u.2)]
theorem pBracket_TITI_eq [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) (u v : ↥I.toSubmodule) :
    (pBracket Q I S₀ hS₀ hker hrange ⟨Q.twist u.1, mem_pSub_of_mem_map_twist Q I S₀ u.2⟩
        ⟨Q.twist v.1, mem_pSub_of_mem_map_twist Q I S₀ v.2⟩ : L) =
      Q.twist (Q.bracket u.1 v.1) := by
  rw [← pMap_i Q I S₀ hS₀ u, ← pMap_i Q I S₀ hS₀ v, ← pMap_bracket Q I S₀ hS₀ hker hrange,
    pMap_apply_of_mem_ideal Q I S₀ hS₀ (I.bracket_mem_left u.2)]

/-- Hom-Lie algebra structure on `p = S₀ ⊔ T(I)` with twist `0`. -/
noncomputable def pHomLie [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) : HomLie.Algebra K ↥(pSub Q I S₀) where
  bracket := pBracket Q I S₀ hS₀ hker hrange; twist := 0
  bracket_self' a := by
    obtain ⟨x, rfl⟩ := pMap_surjective Q I S₀ hS₀ a
    rw [← pMap_bracket Q I S₀ hS₀ hker hrange, Q.bracket_self, map_zero]
  hom_jacobi' _ _ _ := by simp only [LinearMap.zero_apply, map_zero, add_zero]
theorem pHomLie_isLieJacobi [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) :
    IsLieJacobi (pHomLie Q I S₀ hS₀ hker hrange) := by
  rw [isLieJacobi_iff]; intro a b c; obtain ⟨x, rfl⟩ := pMap_surjective Q I S₀ hS₀ a
  obtain ⟨y, rfl⟩ := pMap_surjective Q I S₀ hS₀ b; obtain ⟨z, rfl⟩ := pMap_surjective Q I S₀ hS₀ c
  dsimp only [pHomLie]; simp only [← pMap_bracket Q I S₀ hS₀ hker hrange, ← map_add]
  rw [← LinearMap.mem_ker, ker_pMap_eq_ker_twist Q I S₀ hS₀ hker hrange, LinearMap.mem_ker,
    map_add, map_add, Q.twist_bracket_left, Q.twist_bracket_left, Q.twist_bracket_left]
  exact Q.hom_jacobi x y z

/-- The Lie algebra `(p, [·, ·]_p)` built via `LieOfJacobi`. -/
noncomputable abbrev pLie [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) :=
  LieOfJacobi (pHomLie Q I S₀ hS₀ hker hrange) (pHomLie_isLieJacobi Q I S₀ hS₀ hker hrange)

private lemma quotientLieMk_pMap [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) (x : L) :
    Ideal.quotientLieMk I hker (pMap Q I S₀ hS₀ x : L) = Ideal.quotientLieMk I hker x := by
  have hp := Submodule.projection_add_projection_eq_self hS₀ x
  have hdiff : (pMap Q I S₀ hS₀ x : L) - x =
      Q.twist (I.toSubmodule.projection S₀ hS₀.symm x) -
        I.toSubmodule.projection S₀ hS₀.symm x := by
    rw [coe_pMap_apply]
    refine sub_eq_sub_iff_add_eq_add.mpr ?_
    set q := I.toSubmodule.projection S₀ hS₀.symm x
    calc S₀.projection I.toSubmodule hS₀ x + Q.twist q + q
        = Q.twist q + (S₀.projection I.toSubmodule hS₀ x + q) := by abel
      _ = Q.twist q + x := by rw [hp]
  rw [← sub_eq_zero, ← map_sub, Ideal.quotientLieMk_eq_zero, hdiff]
  exact sub_mem (I.twist_mem (Submodule.projection_apply_mem hS₀.symm x))
    (Submodule.projection_apply_mem hS₀.symm x)

/-- Surjective Lie algebra homomorphism `Υ : pLie →ₗ⁅K⁆ Ideal.QuotientLie I hker`. -/
noncomputable def quotientLieOfPLie [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) :
    pLie Q I S₀ hS₀ hker hrange →ₗ⁅K⁆ Ideal.QuotientLie I hker where
  toFun a := Ideal.quotientLieMk I hker (a.val : L)
  map_add' _ _ := by simp only [LieOfJacobi.val_add, AddMemClass.coe_add, map_add]
  map_smul' _ _ := by
    simp only [LieOfJacobi.val_smul, SetLike.val_smul, map_smul, RingHom.id_apply]
  map_lie' {a b} := by
    obtain ⟨x, hx⟩ := pMap_surjective Q I S₀ hS₀ a.val
    obtain ⟨y, hy⟩ := pMap_surjective Q I S₀ hS₀ b.val
    have hlie : (⁅a, b⁆ : pLie Q I S₀ hS₀ hker hrange).val = pMap Q I S₀ hS₀ (Q.bracket x y) := by
      rw [LieOfJacobi.val_lie]; change pBracket Q I S₀ hS₀ hker hrange a.val b.val = _
      rw [← hx, ← hy, ← pMap_bracket Q I S₀ hS₀ hker hrange]
    rw [hlie, quotientLieMk_pMap, ← Ideal.quotientLieMk_bracket I hker x y,
      ← quotientLieMk_pMap Q I S₀ hS₀ hker x, ← quotientLieMk_pMap Q I S₀ hS₀ hker y, hx, hy]
theorem quotientLieOfPLie_apply [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) (a : pLie Q I S₀ hS₀ hker hrange) :
    quotientLieOfPLie Q I S₀ hS₀ hker hrange a = Ideal.quotientLieMk I hker (a.val : L) := by rfl
theorem quotientLieOfPLie_surjective [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) :
    Function.Surjective (quotientLieOfPLie Q I S₀ hS₀ hker hrange) := by
  intro q; obtain ⟨x, rfl⟩ := Ideal.quotientLieMk_surjective I hker q
  exact ⟨⟨pMap Q I S₀ hS₀ x⟩, by rw [quotientLieOfPLie_apply, quotientLieMk_pMap]⟩

private lemma finrank_eq_one_complement_works [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hfin : Module.finrank K (Ideal.QuotientLie I hker) = 1) (x y : ↥S₀) :
    Q.twist (I.toSubmodule.projection S₀ hS₀.symm (Q.bracket x.1 y.1)) = 0 := by
  let e : ↥S₀ ≃ₗ[K] Ideal.QuotientLie I hker :=
    (I.toSubmodule.quotientEquivOfIsCompl S₀ hS₀.symm).symm.trans LieOfJacobi.linearEquiv.symm
  obtain ⟨_, _, hv⟩ := finrank_eq_one_iff'.mp
    (by rw [e.finrank_eq, hfin] : Module.finrank K ↥S₀ = 1)
  obtain ⟨_, ha⟩ := hv x; obtain ⟨_, hb⟩ := hv y
  rw [show Q.bracket x.1 y.1 = 0 from by
    rw [congrArg Subtype.val ha.symm, congrArg Subtype.val hb.symm]
    simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, Q.bracket_self, smul_zero],
    map_zero, map_zero]

/-- **Repaired Lemma (`T y Lambda`)**: for any maximal proper Hom-Lie ideal `I` containing
`Ker(T) + Im(T)`, there exists a complement `S₁` of `I` in `L` satisfying `T ∘ Λ₁ = 0`. -/
theorem exists_compl_twist_lambda_eq_zero
    [CharZero K] [FiniteDimensional K L] [HomLie.IsCentroidTwist Q.toAlgebra]
    (hI_lt : I < ⊤) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule)
    (hI_max : ∀ J : Ideal Q.toAlgebra, I ≤ J → J = I ∨ J = ⊤) :
    ∃ (S₁ : Submodule K L) (hS₁ : IsCompl S₁ I.toSubmodule), ∀ x y : ↥S₁, Q.twist
      (((S₁.prodEquivOfIsCompl I.toSubmodule hS₁).symm (Q.bracket x.1 y.1)).2 : L) = 0 := by
  obtain ⟨S₀, hS₀'⟩ := Submodule.exists_isCompl I.toSubmodule; have hS₀ := hS₀'.symm
  obtain ⟨_, hmin⟩ := quotient_ideal_dichotomy hI_lt hker hrange hI_max
  rcases isSimple_or_finrank_eq_one_of_forall_lieIdeal_eq_bot_or_top hmin with
      hSimple | ⟨_, hfin⟩
  · let ψ := pMap Q I S₀ hS₀; let Υ := quotientLieOfPLie Q I S₀ hS₀ hker hrange
    have : FiniteDimensional K (pLie Q I S₀ hS₀ hker hrange) :=
      Module.Finite.equiv LieOfJacobi.linearEquiv.symm
    obtain ⟨χ, hχ⟩ := exists_lieHom_section_of_isSimple Υ
      (quotientLieOfPLie_surjective Q I S₀ hS₀ hker hrange)
    let M₁ : Submodule K L :=
      (χ.range.toSubmodule.map LieOfJacobi.linearEquiv.toLinearMap).comap ψ
    have hM₁_inter : M₁ ⊓ I.toSubmodule = LinearMap.ker Q.twist := by
      refine le_antisymm ?_ fun z hz ↦ ⟨⟨0, χ.range.zero_mem, by
        rw [LinearEquiv.coe_coe, LieOfJacobi.linearEquiv_apply, LieOfJacobi.val_zero]
        exact (LinearMap.mem_ker.mp ((ker_pMap_eq_ker_twist Q I S₀ hS₀ hker hrange).ge hz)).symm⟩,
        hker hz⟩
      rintro z ⟨⟨a, haχ, haeq⟩, hzI⟩
      simp only [LinearEquiv.coe_coe, LieOfJacobi.linearEquiv_apply] at haeq
      have hΥ0 : Υ a = 0 := by
        change Ideal.quotientLieMk I hker (a.val : L) = 0
        rw [haeq, quotientLieMk_pMap, (Ideal.quotientLieMk_eq_zero I hker).mpr hzI]
      obtain ⟨q, rfl⟩ := (LieHom.mem_range χ a).mp haχ; rw [hχ q] at hΥ0
      rw [hΥ0, map_zero, LieOfJacobi.val_zero] at haeq
      rw [← ker_pMap_eq_ker_twist Q I S₀ hS₀ hker hrange, LinearMap.mem_ker, ← haeq]
    let kerInM₁ : Submodule K ↥M₁ := (LinearMap.ker Q.twist).comap M₁.subtype
    obtain ⟨S₁', hS₁'⟩ := Submodule.exists_isCompl kerInM₁
    let S₁ : Submodule K L := S₁'.map M₁.subtype
    have hS₁_comp : IsCompl S₁ I.toSubmodule := by
      refine ⟨disjoint_iff_inf_le.mpr fun z ⟨⟨⟨z', hz'M⟩, hz'S, hzeq⟩, hzI⟩ ↦
        hzeq ▸ congrArg Subtype.val ((Submodule.mem_bot K).mp
          (hS₁'.symm.disjoint.le_bot ⟨hz'S, hM₁_inter.le ⟨hz'M, hzeq.symm ▸ hzI⟩⟩)),
        codisjoint_iff_le_sup.mpr (top_le_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_))⟩
      set q := Ideal.quotientLieMk I hker z
      obtain ⟨w, hw⟩ := pMap_surjective Q I S₀ hS₀ (χ q).val
      obtain ⟨k, hk, s, hs, hks⟩ := Submodule.mem_sup.mp (show (⟨w, ⟨χ q,
        LieHom.mem_range_self χ q, by simp [ψ, hw]⟩⟩ : ↥M₁) ∈ kerInM₁ ⊔ S₁' by
        rw [hS₁'.sup_eq_top]; trivial)
      have hzs : z - s.1 ∈ I := by
        rw [← Ideal.quotientLieMk_eq_zero I hker, map_sub, sub_eq_zero,
          ← show Υ (χ q) = Ideal.quotientLieMk I hker z from hχ q]
        have hws : w = k.1 + s.1 := (congrArg Subtype.val hks).symm
        have hk0 : Ideal.quotientLieMk I hker k.1 = 0 :=
          (Ideal.quotientLieMk_eq_zero I hker).mpr (hker hk)
        change Ideal.quotientLieMk I hker (χ q).val = Ideal.quotientLieMk I hker s.1
        rw [← hw, quotientLieMk_pMap, hws, map_add, hk0, zero_add]
      exact Submodule.mem_sup.mpr ⟨s.1, ⟨s, hs, rfl⟩, z - s.1, hzs, add_sub_cancel s.1 z⟩
    refine ⟨S₁, hS₁_comp, fun x y ↦ ?_⟩
    obtain ⟨ax, hax, haeqx⟩ := Submodule.map_subtype_le M₁ S₁' x.2
    obtain ⟨ay, hay, haeqy⟩ := Submodule.map_subtype_le M₁ S₁' y.2
    simp only [LinearEquiv.coe_coe, LieOfJacobi.linearEquiv_apply] at haeqx haeqy
    have hbr_M : Q.bracket x.1 y.1 ∈ M₁ := ⟨⁅ax, ay⁆, χ.range.lie_mem hax hay, by
      simp only [LinearEquiv.coe_coe, LieOfJacobi.linearEquiv_apply, LieOfJacobi.val_lie]
      change pBracket Q I S₀ hS₀ hker hrange ax.val ay.val = ψ (Q.bracket x.1 y.1)
      rw [haeqx, haeqy, ← pMap_bracket Q I S₀ hS₀ hker hrange]⟩
    have hproj_M : I.toSubmodule.projection S₁ hS₁_comp.symm (Q.bracket x.1 y.1) ∈ M₁ := by
      rw [eq_sub_of_add_eq' (Submodule.projection_add_projection_eq_self hS₁_comp _)]
      exact sub_mem hbr_M (Submodule.map_subtype_le M₁ S₁' (Submodule.projection_apply_mem _ _))
    rw [Submodule.prodEquivOfIsCompl_symm_apply]
    exact LinearMap.mem_ker.mp
      (hM₁_inter.le ⟨hproj_M, Submodule.projection_apply_mem hS₁_comp.symm _⟩)
  · exact ⟨S₀, hS₀, fun x y ↦ by rw [Submodule.prodEquivOfIsCompl_symm_apply]; exact
      finrank_eq_one_complement_works Q I S₀ hS₀ hker hfin x y⟩

/-- Combined repaired Lemma `\ref{T y Lambda}` with Witt-shift isotropization:
under `I⊥ ≤ I`, there exist `S` and `Hsub` yielding `L = S ⊕ Hsub ⊕ I⊥` with `S` totally
isotropic and `T ∘ Λ_S = 0`. -/
theorem exists_isotropic_compl_twist_lambda_eq_zero
    [CharZero K] [FiniteDimensional K L] [HomLie.IsCentroidTwist Q.toAlgebra]
    (hI_lt : I < ⊤) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule)
    (hI_max : ∀ J : Ideal Q.toAlgebra, I ≤ J → J = I ∨ J = ⊤)
    (horth : Ideal.orthogonal Q I ≤ I) :
    ∃ (S Hsub : Submodule K L) (hS : IsCompl S I.toSubmodule),
      Hsub ≤ I.toSubmodule ∧ Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule ∧
      Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule ∧
      IsCompl Hsub (Q.metric.orthogonal Hsub) ∧ S ≤ Q.metric.orthogonal Hsub ∧
      Disjoint S (Ideal.orthogonal Q I).toSubmodule ∧
      S ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub ∧
      (∀ x ∈ S, ∀ y ∈ S, Q.metric x y = 0) ∧ (∀ x y : ↥S, Q.twist
        (((S.prodEquivOfIsCompl I.toSubmodule hS).symm (Q.bracket x.1 y.1)).2 : L) = 0) := by
  obtain ⟨S₁, hS₁, hTΛ₁⟩ := exists_compl_twist_lambda_eq_zero Q I hI_lt hker hrange hI_max
  obtain ⟨Hsub, ζ, hH_le, hH_disj, hH_sup, hH_orth, hS_le, hS_disj, hS_sup, hS_comp, hS_iso⟩ :=
    exists_isotropic_shift_from_isCompl horth hS₁
  let S := LinearMap.range (S₁.subtype + (Ideal.orthogonal Q I).toSubmodule.subtype.comp ζ)
  have horth_ker : (Ideal.orthogonal Q I).toSubmodule ≤ LinearMap.ker Q.twist := by
    rw [Q.ker_twist_eq_orthogonal_range, Ideal.orthogonal_toSubmodule]
    exact LinearMap.BilinForm.orthogonal_le hrange
  refine ⟨S, Hsub, hS_comp, hH_le, hH_disj, hH_sup, hH_orth, hS_le, hS_disj, hS_sup, hS_iso,
    fun x y ↦ ?_⟩
  obtain ⟨x₁, hx₁⟩ := x.2; obtain ⟨y₁, hy₁⟩ := y.2
  have h0_l (a : L) (b : ↥(Ideal.orthogonal Q I).toSubmodule) :
      Q.twist (Q.bracket a b.1) = 0 := by
    rw [Q.twist_bracket_right, LinearMap.mem_ker.mp (horth_ker b.2), map_zero]
  have h0_r (a : ↥(Ideal.orthogonal Q I).toSubmodule) (b : L) :
      Q.twist (Q.bracket a.1 b) = 0 := by
    rw [Q.twist_bracket_left, LinearMap.mem_ker.mp (horth_ker a.2), map_zero,
      LinearMap.zero_apply]
  have htw_br : Q.twist (Q.bracket x.1 y.1) = Q.twist (Q.bracket x₁.1 y₁.1) := by
    rw [hx₁.symm, hy₁.symm]; simp only [LinearMap.add_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, map_add, h0_l, h0_r, add_zero]
  let p₁ := S₁.projection I.toSubmodule hS₁ (Q.bracket x₁.1 y₁.1)
  let l₁ := I.toSubmodule.projection S₁ hS₁.symm (Q.bracket x₁.1 y₁.1)
  have htw_x1y1 : Q.twist (Q.bracket x₁.1 y₁.1) = Q.twist p₁ := by
    have hΛ := hTΛ₁ x₁ y₁; rw [Submodule.prodEquivOfIsCompl_symm_apply] at hΛ
    have hadd := congrArg Q.twist
      (Submodule.projection_add_projection_eq_self hS₁ (Q.bracket x₁.1 y₁.1))
    rw [map_add] at hadd; change Q.twist p₁ + Q.twist l₁ = _ at hadd
    change Q.twist l₁ = 0 at hΛ; rw [hΛ, add_zero] at hadd; exact hadd.symm
  let s := S.projectionOnto I.toSubmodule hS_comp (Q.bracket x.1 y.1)
  obtain ⟨s₁, hs₁⟩ := s.2; let lS := I.toSubmodule.projection S hS_comp.symm (Q.bracket x.1 y.1)
  have hbr_diff : Q.bracket x.1 y.1 - Q.bracket x₁.1 y₁.1 ∈ I := by
    rw [show Q.bracket x.1 y.1 - Q.bracket x₁.1 y₁.1 = Q.bracket x₁.1 (ζ y₁).1 +
        Q.bracket (ζ x₁).1 y₁.1 + Q.bracket (ζ x₁).1 (ζ y₁).1 from by
      rw [hx₁.symm, hy₁.symm]; simp only [LinearMap.add_apply, LinearMap.comp_apply,
        Submodule.coe_subtype, map_add]; abel]
    exact add_mem (add_mem (I.bracket_mem_right (horth (ζ y₁).2))
      (I.bracket_mem_left (horth (ζ x₁).2))) (I.bracket_mem_left (horth (ζ x₁).2))
  have hs₁_eq : s₁.1 = p₁ := by
    have hp' := Submodule.projection_add_projection_eq_self hS_comp (Q.bracket x.1 y.1)
    have hp₁ := Submodule.projection_add_projection_eq_self hS₁ (Q.bracket x₁.1 y₁.1)
    have hdiff_I : s₁.1 - p₁ ∈ I.toSubmodule := by
      rw [show s₁.1 - p₁ = (Q.bracket x.1 y.1 - Q.bracket x₁.1 y₁.1) + l₁ - lS - (ζ s₁).1 from by
        change s.1 + lS = _ at hp'; change p₁ + l₁ = _ at hp₁
        rw [← hp', ← hp₁, hs₁.symm]
        simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype]; abel]
      exact sub_mem (sub_mem (add_mem hbr_diff (Submodule.projection_apply_mem _ _))
        (Submodule.projection_apply_mem _ _)) (horth (ζ s₁).2)
    exact sub_eq_zero.mp ((Submodule.mem_bot K).mp
      (hS₁.disjoint.le_bot ⟨sub_mem s₁.2 (Submodule.projection_apply_mem hS₁ _), hdiff_I⟩))
  have htw_s : Q.twist s.1 = Q.twist p₁ := by
    rw [hs₁.symm]; simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      map_add, LinearMap.mem_ker.mp (horth_ker (ζ s₁).2), add_zero, hs₁_eq]
  rw [Submodule.prodEquivOfIsCompl_symm_apply]; change Q.twist lS = 0
  rw [eq_sub_of_add_eq' (show s.1 + lS = Q.bracket x.1 y.1 from
    Submodule.projection_add_projection_eq_self hS_comp _), map_sub, htw_br, htw_x1y1, htw_s,
    sub_self]
end TwistLambda

end Papers.arxiv_2409_04546
