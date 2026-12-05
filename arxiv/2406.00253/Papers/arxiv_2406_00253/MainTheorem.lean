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

public import Papers.arxiv_2406_00253.BoundsAndGlobalDim
public import Papers.arxiv_2406_00253.Symmetry

import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Symmetry of Derived Delooping Level (Proposition 3.3, Remark 3.4, and Theorem 1.1 / 3.5)

This module formalizes Proposition 3.3 (`prop:ddell A vs ddell lambda`), Remark 3.4
(`rmk:prop still true with kddell`), and the main theorem (Theorem 1.1 / Theorem 3.5,
`thm:main theorem in intro`, `thm:main theorem`) from `Submission_v3.tex` (lines 123–126,
372–427) of Ruoyu Guo's *Symmetry of Derived Delooping Level* (`arXiv:2406.00253v2`). For Corollary
3.6 (`cor:ddell stays the same after transformation`), see `Papers.arxiv_2406_00253.Corollary35`.

## Main results

* `ddellMod_le_ddellMod_zeroRightMod`, `ddellMod_zeroRightMod_le_add_one`,
  `ddellAlg_le_ddellAlg_triangularExtAlg`, `ddellAlg_triangularExtAlg_le_add_one`:
  Proposition 3.3 (`prop:ddell A vs ddell lambda`, `Submission_v3.tex:372-375`), establishing
  `ddell_A M ≤ ddell_Λ (M, 0, 0) ≤ ddell_A M + 1` and `ddell A ≤ ddell Λ ≤ ddell A + 1`.
* `ddellModGen`, `ddellAlgGen`, `ddellAlgGen_add_one`, `ddellModGen_le_ddellModGen_zeroRightMod`,
  `ddellModGen_zeroRightMod_le_add_one`, `ddellAlgGen_le_ddellAlgGen_triangularExtAlg`,
  `ddellAlgGen_triangularExtAlg_le_add_one`: Remark 3.4 (`rmk:prop still true with kddell`,
  `Submission_v3.tex:410-413`), generalizing Proposition 3.3 to arbitrary step functions
  `step : ℕ → ℕ` with `∀ i, 1 ≤ step i` (covering `k-ddell`, e.g. `step i = i + k` or
  `k * (i + 1)`).
* `derived_delooping_level_symmetry`, `derived_delooping_level_symmetry_eq_zero`: Theorem 1.1 /
  Theorem 3.5 (`thm:main theorem in intro`, `thm:main theorem`, `Submission_v3.tex:123-126,
  418-427`), proving that `ddell Λ < ∞` holds for all Artin algebras `Λ` if and only if
  `ddell Λ ≤ 0` (equivalently, `ddell Λ = 0`) implies `ddell Λᵒᵖ < ∞` for all Artin algebras `Λ`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open MulOpposite

universe u v w t

/-! ### 1. Exact Resolution Chains and Proposition 3.3 -/

section Proposition33

/-- Induce an `ExactResolutionChain` over `Λ` from one over `A` via `M ↦ (M, 0, 0)`. -/
private noncomputable def exactResolutionChain_zeroRightMod (A : Type u) [Ring A]
    {n : ℕ} {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (ch : ExactResolutionChain A M n) :
    ExactResolutionChain (TriangularExtAlg A) (zeroRightMod A M) n := by
  induction ch with
  | zero C₀ e =>
    have _ : Module.Finite (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A C₀) :=
      moduleFinite_triangularMod A C₀ PUnit.{u + 1} 0
    exact .zero (zeroRightMod A C₀)
      { toFun := fun z ↦ ⟨e z.fst, PUnit.unit⟩
        invFun := fun y ↦ ⟨e.symm y.fst, PUnit.unit⟩
        left_inv := fun ⟨c, ⟨⟩⟩ ↦ TriangularMod.ext (e.symm_apply_apply c) rfl
        right_inv := fun ⟨m, ⟨⟩⟩ ↦ TriangularMod.ext (e.apply_symm_apply m) rfl
        map_add' := fun _ _ ↦ TriangularMod.ext (e.map_add _ _) rfl
        map_smul' := fun r z ↦ by
          rw [RingHom.id_apply]
          exact TriangularMod.ext (e.map_smul _ _) rfl }
  | succ C₀ π hπ tail ih =>
    have _ : Module.Finite (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A C₀) :=
      moduleFinite_triangularMod A C₀ PUnit.{u + 1} 0
    let πΛ : zeroRightMod A C₀ →ₗ[(TriangularExtAlg A)ᵐᵒᵖ] zeroRightMod A _ :=
      { toFun := fun z ↦ ⟨π z.fst, PUnit.unit⟩
        map_add' := fun _ _ ↦ TriangularMod.ext (π.map_add _ _) rfl
        map_smul' := fun r z ↦ by
          rw [RingHom.id_apply]
          exact TriangularMod.ext (π.map_smul _ _) rfl }
    have hπΛ : Function.Surjective πΛ := fun ⟨m, ⟨⟩⟩ ↦ by
      obtain ⟨c, rfl⟩ := hπ m
      exact ⟨⟨c, PUnit.unit⟩, rfl⟩
    let eKer : zeroRightMod A (LinearMap.ker π) ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ] LinearMap.ker πΛ :=
      { toFun := fun z ↦ ⟨⟨z.fst.1, PUnit.unit⟩, LinearMap.mem_ker.mpr
          (TriangularMod.ext (LinearMap.mem_ker.mp z.fst.2) rfl)⟩
        invFun := fun x ↦ ⟨⟨x.1.fst, LinearMap.mem_ker.mpr (congr_arg TriangularMod.fst x.2)⟩,
          PUnit.unit⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, ⟨⟩⟩, _⟩ ↦ rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    exact .succ (zeroRightMod A C₀) πΛ hπΛ (exactResolutionChainCongr eKer ih)

private lemma exactResolutionChain_zeroRightMod_term_eq (A : Type u) [Ring A]
    {n : ℕ} {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (ch : ExactResolutionChain A M n) (i : ℕ) (hi : i ≤ n) :
    (exactResolutionChain_zeroRightMod A ch).termPack i hi =
      ⟨zeroRightMod A (ch.term i hi), inferInstance, inferInstance,
        moduleFinite_triangularMod A _ PUnit.{u + 1} 0⟩ := by
  induction ch generalizing i with
  | zero C₀ e =>
    cases i with
    | zero => rfl
    | succ j => exact absurd hi (Nat.not_succ_le_zero j)
  | succ C₀ π hπ tail ih =>
    cases i with
    | zero => rfl
    | succ j =>
      exact (exactResolutionChainCongr_termPack _ _ j (Nat.succ_le_succ_iff.mp hi)).trans
        (ih j (Nat.succ_le_succ_iff.mp hi))

/-- Restrict an `ExactResolutionChain` over `Λ` along the exact functor `X ↦ X e₁` to `A`. -/
private noncomputable def exactResolutionChain_modE1 (A : Type u) [Ring A]
    {n : ℕ} {X : Type u} [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X]
    (ch : ExactResolutionChain (TriangularExtAlg A) X n) :
    ExactResolutionChain A (modE1 A X) n := by
  induction ch with
  | zero C₀ e =>
    have _ : Module.Finite Aᵐᵒᵖ (modE1 A C₀) := modE1_finite A C₀
    exact .zero (modE1 A C₀) (modE1Equiv e)
  | succ C₀ π hπ tail ih =>
    have _ : Module.Finite Aᵐᵒᵖ (modE1 A C₀) := modE1_finite A C₀
    let πA : modE1 A C₀ →ₗ[Aᵐᵒᵖ] modE1 A _ := modE1Map π
    let e₁ : (TriangularExtAlg A)ᵐᵒᵖ := op ⟨1, 0, 0⟩
    have he₁ : e₁ * e₁ = e₁ := unop_injective (by
      dsimp only [e₁]
      rw [unop_mul, unop_op, FormalTriangular.mk_idemLeft, FormalTriangular.idemLeft_mul_idemLeft])
    have hπA : Function.Surjective πA := fun y ↦ by
      obtain ⟨c, hc⟩ := hπ y.1
      rcases y.2 with ⟨y₀, hy₀⟩
      refine ⟨⟨e₁ • c, ⟨c, rfl⟩⟩, Subtype.ext ?_⟩
      change π (e₁ • c) = y.1
      rw [π.map_smul, hc, hy₀, ← mul_smul, he₁]
    let eKer : modE1 A (LinearMap.ker π) ≃ₗ[Aᵐᵒᵖ] LinearMap.ker πA :=
      { toFun := fun x ↦ ⟨⟨x.1.1, by
          rcases x.2 with ⟨x₀, hx₀⟩
          exact ⟨x₀.1, congr_arg Subtype.val hx₀⟩⟩,
          LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp x.1.2))⟩
        invFun := fun z ↦
          let hz_ker : π z.1.1 = 0 := congr_arg Subtype.val (LinearMap.mem_ker.mp z.2)
          ⟨⟨z.1.1, LinearMap.mem_ker.mpr hz_ker⟩, by
            rcases z.1.2 with ⟨c₀, hc₀⟩
            have hc₀_ker : e₁ • c₀ ∈ LinearMap.ker π := by
              rw [LinearMap.mem_ker, ← hc₀]
              exact hz_ker
            refine ⟨⟨e₁ • c₀, hc₀_ker⟩, Subtype.ext ?_⟩
            have hact : e₁ • (e₁ • c₀) = e₁ • c₀ := by rw [← mul_smul, he₁]
            exact (hact.trans hc₀.symm).symm⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    exact .succ (modE1 A C₀) πA hπA (exactResolutionChainCongr eKer ih)

private lemma exactResolutionChain_modE1_term_eq (A : Type u) [Ring A]
    {n : ℕ} {X : Type u} [AddCommGroup X] [Module (TriangularExtAlg A)ᵐᵒᵖ X]
    (ch : ExactResolutionChain (TriangularExtAlg A) X n) (i : ℕ) (hi : i ≤ n) :
    (exactResolutionChain_modE1 A ch).termPack i hi =
      ⟨modE1 A (ch.term i hi), inferInstance, inferInstance, modE1_finite A _⟩ := by
  induction ch generalizing i with
  | zero C₀ e =>
    cases i with
    | zero => rfl
    | succ j => exact absurd hi (Nat.not_succ_le_zero j)
  | succ C₀ π hπ tail ih =>
    cases i with
    | zero => rfl
    | succ j =>
      exact (exactResolutionChainCongr_termPack _ _ j (Nat.succ_le_succ_iff.mp hi)).trans
        (ih j (Nat.succ_le_succ_iff.mp hi))

private lemma ddellMod_eq_of_linearEquiv (S : Type u) [Ring S] [IsSemiprimaryRing Sᵐᵒᵖ]
    {M₁ : Type v} {M₂ : Type w} [AddCommGroup M₁] [Module Sᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module Sᵐᵒᵖ M₂] (e : M₁ ≃ₗ[Sᵐᵒᵖ] M₂) :
    ddellMod S M₁ = ddellMod S M₂ := by
  rw [ddellMod_def, ddellMod_def]
  congr 1
  ext x
  constructor
  · rintro ⟨m, n, rfl, hnm, M₀, _, _, e₀, ch, hch⟩
    exact ⟨m, n, rfl, hnm, M₀, inferInstance, inferInstance, e₀.trans e, ch, hch⟩
  · rintro ⟨m, n, rfl, hnm, M₀, _, _, e₀, ch, hch⟩
    exact ⟨m, n, rfl, hnm, M₀, inferInstance, inferInstance, e₀.trans e.symm, ch, hch⟩

/-- Proposition 3.3 (`prop:ddell A vs ddell lambda`, `Submission_v3.tex:372-375`) lower bound:
`ddell_A M ≤ ddell_Λ (M, 0, 0)`. -/
theorem ddellMod_le_ddellMod_zeroRightMod
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (M : Type w) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    ddellMod A M ≤ ddellMod (TriangularExtAlg A) (zeroRightMod A M) := by
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
    isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
  intro _ _
  refine sInf_le_sInf ?_
  rintro x ⟨m, n, rfl, hnm, X₀, _, _, e₀, ch, hch⟩
  let e₀A : modE1 A X₀ ≃ₗ[Aᵐᵒᵖ] M := (modE1Equiv e₀).trans (modE1ZeroRightModEquiv A M)
  let chA := exactResolutionChain_modE1 A ch
  refine ⟨m, n, rfl, hnm, modE1 A X₀, inferInstance, inferInstance, e₀A, chA, ?_⟩
  intro i hi
  have hp := exactResolutionChain_modE1_term_eq A ch i hi
  have heq_pack : ∀ (P₁ P₂ : FiniteRightModule A), P₁ = P₂ →
      @kdellMod A _ _ (i + 1) P₁.carrier P₁.addCommGroup P₁.module =
      @kdellMod A _ _ (i + 1) P₂.carrier P₂.addCommGroup P₂.module := by
    rintro P₁ _ rfl; rfl
  change @kdellMod A _ _ (i + 1)
    (chA.termPack i hi).carrier (chA.termPack i hi).addCommGroup (chA.termPack i hi).module ≤ _
  rw [heq_pack (chA.termPack i hi) _ hp]
  dsimp only
  let Y := ch.term i hi
  have _ : Module.Finite Aᵐᵒᵖ (modE1 A Y) := modE1_finite A Y
  have _ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ (modE2 A Y) := modE2_finite A Y
  have htri := kdellMod_le_kdellMod_triangularMod R A (i + 1)
    (modE1 A Y) (modE2 A Y) (structMapOfRightMod A Y)
  have heq_tri : kdellMod (TriangularExtAlg A) (i + 1)
      (TriangularMod A (modE1 A Y) (modE2 A Y) (structMapOfRightMod A Y)) =
      kdellMod (TriangularExtAlg A) (i + 1) Y :=
    kdellMod_eq_of_linearEquiv (TriangularExtAlg A) (i + 1) (equivTriangularMod A Y).symm
  exact le_trans (heq_tri ▸ htri) (hch i hi)

/-- Proposition 3.3 (`prop:ddell A vs ddell lambda`, `Submission_v3.tex:372-375`) upper bound:
`ddell_Λ (M, 0, 0) ≤ ddell_A M + 1`. -/
theorem ddellMod_zeroRightMod_le_add_one
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (M : Type w) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    ddellMod (TriangularExtAlg A) (zeroRightMod A M) ≤ ddellMod A M + 1 := by
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
    isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
  intro _ _
  cases hdd : ddellMod A M with
  | top => exact le_top
  | coe d =>
    have hlt : ddellMod A M < ((d + 1 : ℕ) : ℕ∞) := by
      rw [hdd]
      exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self d)
    rcases sInf_lt_iff.mp hlt with ⟨_, ⟨m, n, rfl, hnm, M₀, _, _, e₀, ch, hch⟩, hm_lt⟩
    have hm_le : m ≤ d := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hm_lt)
    let e₀Λ : zeroRightMod A M₀ ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ] zeroRightMod A M :=
      { toFun := fun z ↦ ⟨e₀ z.fst, PUnit.unit⟩
        invFun := fun y ↦ ⟨e₀.symm y.fst, PUnit.unit⟩
        left_inv := fun ⟨c, ⟨⟩⟩ ↦ TriangularMod.ext (e₀.symm_apply_apply c) rfl
        right_inv := fun ⟨y, ⟨⟩⟩ ↦ TriangularMod.ext (e₀.apply_symm_apply y) rfl
        map_add' := fun _ _ ↦ TriangularMod.ext (e₀.map_add _ _) rfl
        map_smul' := fun r z ↦ by
          rw [RingHom.id_apply]
          exact TriangularMod.ext (e₀.map_smul _ _) rfl }
    let chΛ := exactResolutionChain_zeroRightMod A ch
    have hmem : ((m + 1 : ℕ) : ℕ∞) ∈
        { x : ℕ∞ | ∃ (m' n' : ℕ) (_ : x = m') (_ : n' ≤ m')
          (X₀ : Type u) (_ : AddCommGroup X₀) (_ : Module (TriangularExtAlg A)ᵐᵒᵖ X₀)
          (_ : X₀ ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ] zeroRightMod A M)
          (c : ExactResolutionChain (TriangularExtAlg A) X₀ n'),
            ∀ (i : ℕ) (hi : i ≤ n'),
              kdellMod (TriangularExtAlg A) (i + 1) (c.term i hi) ≤
                ((m' - i : ℕ) : ℕ∞) } := by
      refine ⟨m + 1, n, rfl, Nat.le_succ_of_le hnm, zeroRightMod A M₀,
        inferInstance, inferInstance, e₀Λ, chΛ, fun i hi ↦ ?_⟩
      have hp := exactResolutionChain_zeroRightMod_term_eq A ch i hi
      have heq_pack : ∀ (P₁ P₂ : FiniteRightModule (TriangularExtAlg A)), P₁ = P₂ →
          @kdellMod (TriangularExtAlg A) _ _ (i + 1) P₁.carrier P₁.addCommGroup P₁.module =
          @kdellMod (TriangularExtAlg A) _ _ (i + 1) P₂.carrier P₂.addCommGroup P₂.module := by
        rintro P₁ _ rfl; rfl
      change @kdellMod (TriangularExtAlg A) _ _ (i + 1)
        (chΛ.termPack i hi).carrier (chΛ.termPack i hi).addCommGroup (chΛ.termPack i hi).module ≤ _
      rw [heq_pack (chΛ.termPack i hi) _ hp]
      dsimp only
      have hsub : m + 1 - i = (m - i) + 1 := Nat.sub_add_comm (le_trans hi hnm)
      rw [hsub, Nat.cast_add, Nat.cast_one]
      exact (kdellMod_triangularMod_le_add_one R A (i + 1) (Nat.succ_pos i)
        (ch.term i hi) PUnit.{u + 1} 0).trans (add_le_add_left (hch i hi) 1)
    have hle_m : ddellMod (TriangularExtAlg A) (zeroRightMod A M) ≤ ((m + 1 : ℕ) : ℕ∞) :=
      sInf_le hmem
    have hle_succ : ((m + 1 : ℕ) : ℕ∞) ≤ ((d : ℕ) : ℕ∞) + 1 := by
      norm_cast
      omega
    exact hle_m.trans hle_succ

/-- Proposition 3.3 (`prop:ddell A vs ddell lambda`, `Submission_v3.tex:372-375`) lower bound:
for every Artin algebra `A` and `Λ = [[A, S̄], [0, B]]`, `ddell A ≤ ddell Λ`. -/
theorem ddellAlg_le_ddellAlg_triangularExtAlg
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    ddellAlg A ≤ ddellAlg (TriangularExtAlg A) := by
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
    isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
  intro _ _
  refine iSup_le fun S₀ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hS₀_simple ↦ ?_
  have _ : Module.Finite Aᵐᵒᵖ S₀ := moduleFinite_of_isSimpleModule Aᵐᵒᵖ S₀
  have hzeroS₀_simple : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A S₀) :=
    isSimpleModule_zeroRightMod A S₀
  have hle := WithBot.coe_le_coe.mpr (ddellMod_le_ddellMod_zeroRightMod R A S₀)
  exact hle.trans (le_iSup_of_le (zeroRightMod A S₀) (le_iSup_of_le inferInstance
    (le_iSup_of_le inferInstance (le_iSup (fun _ : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖ
      (zeroRightMod A S₀) ↦ (ddellMod (TriangularExtAlg A) (zeroRightMod A S₀) : WithBot ℕ∞))
      hzeroS₀_simple))))

/-- Proposition 3.3 (`prop:ddell A vs ddell lambda`, `Submission_v3.tex:372-375`) upper bound:
for every Artin algebra `A` and `Λ = [[A, S̄], [0, B]]`, `ddell Λ ≤ ddell A + 1`. -/
theorem ddellAlg_triangularExtAlg_le_add_one
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    ddellAlg (TriangularExtAlg A) ≤ ddellAlg A + 1 := by
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
    isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
  intro _ _
  refine iSup_le fun S ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
  rcases simple_triangularExtAlg_dichotomy A S with
    ⟨S', _, _, hS'_simple, ⟨e⟩⟩ | ⟨S₀, _, _, hS₀_simple, ⟨e⟩⟩
  · have _ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ S' :=
      moduleFinite_of_isSimpleModule (TrivExtTopAlg A)ᵐᵒᵖ S'
    have _ : Module.Finite (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A S') :=
      moduleFinite_triangularMod A PUnit.{u + 1} S' 0
    have hdd_zero : ddellMod (TriangularExtAlg A) S = 0 := by
      rw [ddellMod_eq_of_linearEquiv (TriangularExtAlg A) e, ← nonpos_iff_eq_zero]
      refine le_trans (ddellMod_le_dellMod (TriangularExtAlg A) (zeroLeftMod A S')) ?_
      rw [dellMod_def, isInfinitelyDeloopable_zeroLeftMod R A S' 1 le_rfl]
    rw [hdd_zero]
    have _ : Nontrivial S' := hS'_simple.nontrivial
    have _ : Nontrivial (TrivExtTopAlg A)ᵐᵒᵖ := Module.nontrivial (TrivExtTopAlg A)ᵐᵒᵖ S'
    have htriv_nt : Nontrivial (TrivExtTopAlg A) :=
      ⟨⟨unop (exists_pair_ne (TrivExtTopAlg A)ᵐᵒᵖ).choose,
        unop (exists_pair_ne (TrivExtTopAlg A)ᵐᵒᵖ).choose_spec.choose,
        fun h ↦ (exists_pair_ne (TrivExtTopAlg A)ᵐᵒᵖ).choose_spec.choose_spec
          (unop_injective h)⟩⟩
    have _ : Nontrivial (TopAlg A) := ⟨⟨0, 1, fun h01 ↦ by
      rcases htriv_nt with ⟨⟨x, y, hxy⟩⟩
      apply hxy
      have hzero : ∀ t : TopAlg A, t = 0 := fun t ↦ by
        calc t = t * 1 := (mul_one t).symm
          _ = t * 0 := by rw [← h01]
          _ = 0 := mul_zero t
      apply TrivExtTopAlg.ext'
      · rw [hzero x.fst, hzero y.fst]
      · rw [hzero x.snd, hzero y.snd]⟩⟩
    have _ : Nontrivial A :=
      ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congr_arg (topAlgMkHom A) h01)⟩⟩
    have _ : Nontrivial Aᵐᵒᵖ := ⟨⟨op 0, op 1, fun h ↦ zero_ne_one (op_injective h)⟩⟩
    obtain ⟨M₀, hM₀_max⟩ := Ideal.exists_maximal Aᵐᵒᵖ
    have hM₀_simple : IsSimpleModule Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ M₀) :=
      isSimpleModule_quotient_of_isMaximal Aᵐᵒᵖ M₀ hM₀_max
    have hle0 : ((0 : ℕ∞) : WithBot ℕ∞) ≤ (ddellMod A (Aᵐᵒᵖ ⧸ M₀) : WithBot ℕ∞) + 1 :=
      le_trans (WithBot.coe_le_coe.mpr bot_le) (le_add_of_nonneg_right zero_le_one)
    have hleS : (ddellMod A (Aᵐᵒᵖ ⧸ M₀) : WithBot ℕ∞) ≤ ddellAlg A :=
      le_iSup_of_le (Aᵐᵒᵖ ⧸ M₀) (le_iSup_of_le inferInstance
        (le_iSup_of_le inferInstance (le_iSup (fun _ : IsSimpleModule Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ M₀) ↦
          (ddellMod A (Aᵐᵒᵖ ⧸ M₀) : WithBot ℕ∞)) hM₀_simple)))
    exact hle0.trans (add_le_add_left hleS 1)
  · have _ : Module.Finite Aᵐᵒᵖ S₀ := moduleFinite_of_isSimpleModule Aᵐᵒᵖ S₀
    rw [ddellMod_eq_of_linearEquiv (TriangularExtAlg A) e]
    have hle1 : (ddellMod (TriangularExtAlg A) (zeroRightMod A S₀) : WithBot ℕ∞) ≤
        ((ddellMod A S₀ + 1 : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr (ddellMod_zeroRightMod_le_add_one R A S₀)
    have hleS : (ddellMod A S₀ : WithBot ℕ∞) ≤ ddellAlg A :=
      le_iSup_of_le S₀ (le_iSup_of_le inferInstance
        (le_iSup_of_le inferInstance (le_iSup (fun _ : IsSimpleModule Aᵐᵒᵖ S₀ ↦
          (ddellMod A S₀ : WithBot ℕ∞)) hS₀_simple)))
    exact hle1.trans (by
      rw [WithBot.coe_add, WithBot.coe_one]
      exact add_le_add_left hleS 1)

end Proposition33

/-! ### 2. Remark 3.4: Step-Generalized Derived Delooping Level (`k-ddell`) -/

section Remark34

/-- Generalized derived delooping level `ddellModGen A step M` parameterized by a step schedule
`step : ℕ → ℕ` (Remark 3.4, `rmk:prop still true with kddell`, `Submission_v3.tex:410-413`).
Taking `step = (· + 1)` recovers `ddellMod A M`, while `step i = i + k` or `k * (i + 1)`
captures the `k`-derived delooping level (`k-ddell`). -/
noncomputable def ddellModGen (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (step : ℕ → ℕ) (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] : ℕ∞ :=
  sInf { (x : ℕ∞) | ∃ (m n : ℕ) (_ : x = (m : ℕ∞)) (_ : n ≤ m)
    (M₀ : Type u) (_ : AddCommGroup M₀) (_ : Module Aᵐᵒᵖ M₀)
    (_ : M₀ ≃ₗ[Aᵐᵒᵖ] M) (ch : ExactResolutionChain A M₀ n),
    ∀ (i : ℕ) (hi : i ≤ n),
      kdellMod A (step i) (ch.term i hi) ≤ ((m - i : ℕ) : ℕ∞) }

/-- Definitional unfolding of `ddellModGen`. -/
lemma ddellModGen_def (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (step : ℕ → ℕ) (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    ddellModGen A step M =
      sInf { (x : ℕ∞) | ∃ (m n : ℕ) (_ : x = (m : ℕ∞)) (_ : n ≤ m)
        (M₀ : Type u) (_ : AddCommGroup M₀) (_ : Module Aᵐᵒᵖ M₀)
        (_ : M₀ ≃ₗ[Aᵐᵒᵖ] M) (ch : ExactResolutionChain A M₀ n),
        ∀ (i : ℕ) (hi : i ≤ n),
          kdellMod A (step i) (ch.term i hi) ≤ ((m - i : ℕ) : ℕ∞) } :=
  rfl

/-- `ddellModGen` at `step = (· + 1)` coincides with `ddellMod`. -/
theorem ddellModGen_add_one (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    ddellModGen A (· + 1) M = ddellMod A M :=
  rfl

/-- Generalized derived delooping level `ddellAlgGen A step` of an Artin algebra `A`
(Remark 3.4, `rmk:prop still true with kddell`, `Submission_v3.tex:410-413`), defined as the
supremum of `ddellModGen A step S` over all simple right `A`-modules `S`. -/
noncomputable def ddellAlgGen (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (step : ℕ → ℕ) : WithBot ℕ∞ :=
  ⨆ (S : Type u) (_ : AddCommGroup S) (_ : Module Aᵐᵒᵖ S) (_ : IsSimpleModule Aᵐᵒᵖ S),
    (ddellModGen A step S : WithBot ℕ∞)

/-- Definitional unfolding of `ddellAlgGen`. -/
lemma ddellAlgGen_def (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (step : ℕ → ℕ) :
    ddellAlgGen A step =
      ⨆ (S : Type u) (_ : AddCommGroup S) (_ : Module Aᵐᵒᵖ S) (_ : IsSimpleModule Aᵐᵒᵖ S),
        (ddellModGen A step S : WithBot ℕ∞) :=
  rfl

/-- `ddellAlgGen` at `step = (· + 1)` coincides with `ddellAlg`. -/
theorem ddellAlgGen_add_one (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ] :
    ddellAlgGen A (· + 1) = ddellAlg A :=
  rfl

private lemma ddellModGen_eq_of_linearEquiv (S : Type u) [Ring S] [IsSemiprimaryRing Sᵐᵒᵖ]
    (step : ℕ → ℕ) {M₁ : Type v} {M₂ : Type w} [AddCommGroup M₁] [Module Sᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module Sᵐᵒᵖ M₂] (e : M₁ ≃ₗ[Sᵐᵒᵖ] M₂) :
    ddellModGen S step M₁ = ddellModGen S step M₂ := by
  rw [ddellModGen_def, ddellModGen_def]
  congr 1
  ext x
  constructor
  · rintro ⟨m, n, rfl, hnm, M₀, _, _, e₀, ch, hch⟩
    exact ⟨m, n, rfl, hnm, M₀, inferInstance, inferInstance, e₀.trans e, ch, hch⟩
  · rintro ⟨m, n, rfl, hnm, M₀, _, _, e₀, ch, hch⟩
    exact ⟨m, n, rfl, hnm, M₀, inferInstance, inferInstance, e₀.trans e.symm, ch, hch⟩

private lemma ddellModGen_le_kdellMod_zero (A : Type u) [Ring A] [IsSemiprimaryRing Aᵐᵒᵖ]
    (step : ℕ → ℕ) (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module.Finite Aᵐᵒᵖ M] :
    ddellModGen A step M ≤ kdellMod A (step 0) M := by
  refine le_sInf ?_
  rintro x ⟨m, rfl, N, _, _, _, hsum⟩
  rcases exists_finite_model_linearEquiv Aᵐᵒᵖ M with ⟨M₀, _, _, _, ⟨e0⟩⟩
  refine sInf_le ⟨m, 0, rfl, Nat.zero_le m, M₀, inferInstance, inferInstance, e0.symm,
    .zero M₀ (LinearEquiv.refl Aᵐᵒᵖ M₀), fun i hi ↦ ?_⟩
  have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
  subst hi0
  rw [Nat.sub_zero]
  change kdellMod A (step 0) M₀ ≤ m
  rw [← kdellMod_eq_of_linearEquiv A (step 0) e0]
  exact kdellMod_le_of_exists A N hsum

/-- Remark 3.4 (`rmk:prop still true with kddell`, `Submission_v3.tex:410-413`) module-level
lower bound: `ddellModGen A step M ≤ ddellModGen Λ step (M, 0, 0)`. -/
theorem ddellModGen_le_ddellModGen_zeroRightMod
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (step : ℕ → ℕ) (M : Type w) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    ddellModGen A step M ≤ ddellModGen (TriangularExtAlg A) step (zeroRightMod A M) := by
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
    isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
  intro _ _
  refine sInf_le_sInf ?_
  rintro x ⟨m, n, rfl, hnm, X₀, _, _, e₀, ch, hch⟩
  let e₀A : modE1 A X₀ ≃ₗ[Aᵐᵒᵖ] M := (modE1Equiv e₀).trans (modE1ZeroRightModEquiv A M)
  let chA := exactResolutionChain_modE1 A ch
  refine ⟨m, n, rfl, hnm, modE1 A X₀, inferInstance, inferInstance, e₀A, chA, ?_⟩
  intro i hi
  have hp := exactResolutionChain_modE1_term_eq A ch i hi
  have heq_pack : ∀ (P₁ P₂ : FiniteRightModule A), P₁ = P₂ →
      @kdellMod A _ _ (step i) P₁.carrier P₁.addCommGroup P₁.module =
      @kdellMod A _ _ (step i) P₂.carrier P₂.addCommGroup P₂.module := by
    rintro P₁ _ rfl; rfl
  change @kdellMod A _ _ (step i)
    (chA.termPack i hi).carrier (chA.termPack i hi).addCommGroup (chA.termPack i hi).module ≤ _
  rw [heq_pack (chA.termPack i hi) _ hp]
  dsimp only
  let Y := ch.term i hi
  have _ : Module.Finite Aᵐᵒᵖ (modE1 A Y) := modE1_finite A Y
  have _ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ (modE2 A Y) := modE2_finite A Y
  have htri := kdellMod_le_kdellMod_triangularMod R A (step i)
    (modE1 A Y) (modE2 A Y) (structMapOfRightMod A Y)
  have heq_tri : kdellMod (TriangularExtAlg A) (step i)
      (TriangularMod A (modE1 A Y) (modE2 A Y) (structMapOfRightMod A Y)) =
      kdellMod (TriangularExtAlg A) (step i) Y :=
    kdellMod_eq_of_linearEquiv (TriangularExtAlg A) (step i) (equivTriangularMod A Y).symm
  exact le_trans (heq_tri ▸ htri) (hch i hi)

/-- Remark 3.4 (`rmk:prop still true with kddell`, `Submission_v3.tex:410-413`) module-level
upper bound: `ddellModGen Λ step (M, 0, 0) ≤ ddellModGen A step M + 1` whenever
`∀ i, 1 ≤ step i`. -/
theorem ddellModGen_zeroRightMod_le_add_one
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (step : ℕ → ℕ) (hstep : ∀ i, 1 ≤ step i)
    (M : Type w) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    ddellModGen (TriangularExtAlg A) step (zeroRightMod A M) ≤ ddellModGen A step M + 1 := by
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
    isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
  intro _ _
  cases hdd : ddellModGen A step M with
  | top => exact le_top
  | coe d =>
    have hlt : ddellModGen A step M < ((d + 1 : ℕ) : ℕ∞) := by
      rw [hdd]
      exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self d)
    rcases sInf_lt_iff.mp hlt with ⟨_, ⟨m, n, rfl, hnm, M₀, _, _, e₀, ch, hch⟩, hm_lt⟩
    have hm_le : m ≤ d := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hm_lt)
    let e₀Λ : zeroRightMod A M₀ ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ] zeroRightMod A M :=
      { toFun := fun z ↦ ⟨e₀ z.fst, PUnit.unit⟩
        invFun := fun y ↦ ⟨e₀.symm y.fst, PUnit.unit⟩
        left_inv := fun ⟨c, ⟨⟩⟩ ↦ TriangularMod.ext (e₀.symm_apply_apply c) rfl
        right_inv := fun ⟨y, ⟨⟩⟩ ↦ TriangularMod.ext (e₀.apply_symm_apply y) rfl
        map_add' := fun _ _ ↦ TriangularMod.ext (e₀.map_add _ _) rfl
        map_smul' := fun r z ↦ by
          rw [RingHom.id_apply]
          exact TriangularMod.ext (e₀.map_smul _ _) rfl }
    let chΛ := exactResolutionChain_zeroRightMod A ch
    have hmem : ((m + 1 : ℕ) : ℕ∞) ∈
        { x : ℕ∞ | ∃ (m' n' : ℕ) (_ : x = m') (_ : n' ≤ m')
          (X₀ : Type u) (_ : AddCommGroup X₀) (_ : Module (TriangularExtAlg A)ᵐᵒᵖ X₀)
          (_ : X₀ ≃ₗ[(TriangularExtAlg A)ᵐᵒᵖ] zeroRightMod A M)
          (c : ExactResolutionChain (TriangularExtAlg A) X₀ n'),
            ∀ (i : ℕ) (hi : i ≤ n'),
              kdellMod (TriangularExtAlg A) (step i) (c.term i hi) ≤
                ((m' - i : ℕ) : ℕ∞) } := by
      refine ⟨m + 1, n, rfl, Nat.le_succ_of_le hnm, zeroRightMod A M₀,
        inferInstance, inferInstance, e₀Λ, chΛ, fun i hi ↦ ?_⟩
      have hp := exactResolutionChain_zeroRightMod_term_eq A ch i hi
      have heq_pack : ∀ (P₁ P₂ : FiniteRightModule (TriangularExtAlg A)), P₁ = P₂ →
          @kdellMod (TriangularExtAlg A) _ _ (step i) P₁.carrier P₁.addCommGroup P₁.module =
          @kdellMod (TriangularExtAlg A) _ _ (step i) P₂.carrier P₂.addCommGroup P₂.module := by
        rintro P₁ _ rfl; rfl
      change @kdellMod (TriangularExtAlg A) _ _ (step i) (chΛ.termPack i hi).carrier
        (chΛ.termPack i hi).addCommGroup (chΛ.termPack i hi).module ≤ _
      rw [heq_pack (chΛ.termPack i hi) _ hp]
      dsimp only
      have hsub : m + 1 - i = (m - i) + 1 := Nat.sub_add_comm (le_trans hi hnm)
      rw [hsub, Nat.cast_add, Nat.cast_one]
      exact (kdellMod_triangularMod_le_add_one R A (step i) (hstep i)
        (ch.term i hi) PUnit.{u + 1} 0).trans (add_le_add_left (hch i hi) 1)
    have hle_m : ddellModGen (TriangularExtAlg A) step (zeroRightMod A M) ≤ ((m + 1 : ℕ) : ℕ∞) :=
      sInf_le hmem
    have hle_succ : ((m + 1 : ℕ) : ℕ∞) ≤ ((d : ℕ) : ℕ∞) + 1 := by
      norm_cast
      omega
    exact hle_m.trans hle_succ

/-- Remark 3.4 (`rmk:prop still true with kddell`, `Submission_v3.tex:410-413`) algebra-level
lower bound: `ddellAlgGen A step ≤ ddellAlgGen Λ step`. -/
theorem ddellAlgGen_le_ddellAlgGen_triangularExtAlg
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (step : ℕ → ℕ) :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    ddellAlgGen A step ≤ ddellAlgGen (TriangularExtAlg A) step := by
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
    isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
  intro _ _
  refine iSup_le fun S₀ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hS₀_simple ↦ ?_
  have _ : Module.Finite Aᵐᵒᵖ S₀ := moduleFinite_of_isSimpleModule Aᵐᵒᵖ S₀
  have hzeroS₀_simple : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖ (zeroRightMod A S₀) :=
    isSimpleModule_zeroRightMod A S₀
  have hle := WithBot.coe_le_coe.mpr (ddellModGen_le_ddellModGen_zeroRightMod R A step S₀)
  exact hle.trans (le_iSup_of_le (zeroRightMod A S₀) (le_iSup_of_le inferInstance
    (le_iSup_of_le inferInstance (le_iSup (fun _ : IsSimpleModule (TriangularExtAlg A)ᵐᵒᵖ
      (zeroRightMod A S₀) ↦ (ddellModGen (TriangularExtAlg A) step (zeroRightMod A S₀) :
        WithBot ℕ∞)) hzeroS₀_simple))))

/-- Remark 3.4 (`rmk:prop still true with kddell`, `Submission_v3.tex:410-413`) algebra-level
upper bound: `ddellAlgGen Λ step ≤ ddellAlgGen A step + 1` whenever `∀ i, 1 ≤ step i`. -/
theorem ddellAlgGen_triangularExtAlg_le_add_one
    (R : Type v) [CommRing R] [IsArtinianRing R]
    (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A]
    (step : ℕ → ℕ) (hstep : ∀ i, 1 ≤ step i) :
    have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
    have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
      isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
    ddellAlgGen (TriangularExtAlg A) step ≤ ddellAlgGen A step + 1 := by
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
    isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
  intro _ _
  refine iSup_le fun S ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
  rcases simple_triangularExtAlg_dichotomy A S with
    ⟨S', _, _, hS'_simple, ⟨e⟩⟩ | ⟨S₀, _, _, hS₀_simple, ⟨e⟩⟩
  · have _ : Module.Finite (TrivExtTopAlg A)ᵐᵒᵖ S' :=
      moduleFinite_of_isSimpleModule (TrivExtTopAlg A)ᵐᵒᵖ S'
    have _ : Module.Finite (TriangularExtAlg A)ᵐᵒᵖ (zeroLeftMod A S') :=
      moduleFinite_triangularMod A PUnit.{u + 1} S' 0
    have hdd_zero : ddellModGen (TriangularExtAlg A) step S = 0 := by
      rw [ddellModGen_eq_of_linearEquiv (TriangularExtAlg A) step e, ← nonpos_iff_eq_zero]
      refine le_trans (ddellModGen_le_kdellMod_zero (TriangularExtAlg A) step (zeroLeftMod A S')) ?_
      rw [isInfinitelyDeloopable_zeroLeftMod R A S' (step 0) (hstep 0)]
    rw [hdd_zero]
    have _ : Nontrivial S' := hS'_simple.nontrivial
    have _ : Nontrivial (TrivExtTopAlg A)ᵐᵒᵖ := Module.nontrivial (TrivExtTopAlg A)ᵐᵒᵖ S'
    have htriv_nt : Nontrivial (TrivExtTopAlg A) :=
      ⟨⟨unop (exists_pair_ne (TrivExtTopAlg A)ᵐᵒᵖ).choose,
        unop (exists_pair_ne (TrivExtTopAlg A)ᵐᵒᵖ).choose_spec.choose,
        fun h ↦ (exists_pair_ne (TrivExtTopAlg A)ᵐᵒᵖ).choose_spec.choose_spec
          (unop_injective h)⟩⟩
    have _ : Nontrivial (TopAlg A) := ⟨⟨0, 1, fun h01 ↦ by
      rcases htriv_nt with ⟨⟨x, y, hxy⟩⟩
      apply hxy
      have hzero : ∀ t : TopAlg A, t = 0 := fun t ↦ by
        calc t = t * 1 := (mul_one t).symm
          _ = t * 0 := by rw [← h01]
          _ = 0 := mul_zero t
      apply TrivExtTopAlg.ext'
      · rw [hzero x.fst, hzero y.fst]
      · rw [hzero x.snd, hzero y.snd]⟩⟩
    have _ : Nontrivial A :=
      ⟨⟨0, 1, fun h01 ↦ zero_ne_one (congr_arg (topAlgMkHom A) h01)⟩⟩
    have _ : Nontrivial Aᵐᵒᵖ := ⟨⟨op 0, op 1, fun h ↦ zero_ne_one (op_injective h)⟩⟩
    obtain ⟨M₀, hM₀_max⟩ := Ideal.exists_maximal Aᵐᵒᵖ
    have hM₀_simple : IsSimpleModule Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ M₀) :=
      isSimpleModule_quotient_of_isMaximal Aᵐᵒᵖ M₀ hM₀_max
    have hle0 : ((0 : ℕ∞) : WithBot ℕ∞) ≤ (ddellModGen A step (Aᵐᵒᵖ ⧸ M₀) : WithBot ℕ∞) + 1 :=
      le_trans (WithBot.coe_le_coe.mpr bot_le) (le_add_of_nonneg_right zero_le_one)
    have hleS : (ddellModGen A step (Aᵐᵒᵖ ⧸ M₀) : WithBot ℕ∞) ≤ ddellAlgGen A step :=
      le_iSup_of_le (Aᵐᵒᵖ ⧸ M₀) (le_iSup_of_le inferInstance
        (le_iSup_of_le inferInstance (le_iSup (fun _ : IsSimpleModule Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ M₀) ↦
          (ddellModGen A step (Aᵐᵒᵖ ⧸ M₀) : WithBot ℕ∞)) hM₀_simple)))
    exact hle0.trans (add_le_add_left hleS 1)
  · have _ : Module.Finite Aᵐᵒᵖ S₀ := moduleFinite_of_isSimpleModule Aᵐᵒᵖ S₀
    rw [ddellModGen_eq_of_linearEquiv (TriangularExtAlg A) step e]
    have hle1 : (ddellModGen (TriangularExtAlg A) step (zeroRightMod A S₀) : WithBot ℕ∞) ≤
        ((ddellModGen A step S₀ + 1 : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr (ddellModGen_zeroRightMod_le_add_one R A step hstep S₀)
    have hleS : (ddellModGen A step S₀ : WithBot ℕ∞) ≤ ddellAlgGen A step :=
      le_iSup_of_le S₀ (le_iSup_of_le inferInstance
        (le_iSup_of_le inferInstance (le_iSup (fun _ : IsSimpleModule Aᵐᵒᵖ S₀ ↦
          (ddellModGen A step S₀ : WithBot ℕ∞)) hS₀_simple)))
    exact hle1.trans (by
      rw [WithBot.coe_add, WithBot.coe_one]
      exact add_le_add_left hleS 1)

end Remark34

/-! ### 3. Ring-Equivalence Invariance and Theorem 1.1 / Theorem 3.5 -/

section MainTheorem

/-- Nominal wrapper restricting an `S₁`-module `M` along a ring isomorphism `e : S₁ ≃+* S₂`
to avoid orphan global `Module` instances. -/
structure compHomMod {S₁ : Type u} {S₂ : Type w} [Ring S₁] [Ring S₂]
    (_ : S₁ ≃+* S₂) (M : Type v) where
  /-- Wrap an element of `M`. -/
  ofOrig ::
  /-- Unwrap an element of `M`. -/
  toOrig : M

instance instAddCommMonoidCompHomMod {S₁ : Type u} {S₂ : Type w} [Ring S₁] [Ring S₂]
    (e : S₁ ≃+* S₂) (M : Type v) [AddCommMonoid M] :
    AddCommMonoid (compHomMod e M) where
  add x y := ⟨x.toOrig + y.toOrig⟩
  zero := ⟨0⟩
  nsmul n x := ⟨n • x.toOrig⟩
  add_assoc _ _ _ := congr_arg compHomMod.ofOrig (add_assoc _ _ _)
  zero_add _ := congr_arg compHomMod.ofOrig (zero_add _)
  add_zero _ := congr_arg compHomMod.ofOrig (add_zero _)
  nsmul_zero _ := congr_arg compHomMod.ofOrig (zero_nsmul _)
  nsmul_succ _ _ := congr_arg compHomMod.ofOrig (succ_nsmul _ _)
  add_comm _ _ := congr_arg compHomMod.ofOrig (add_comm _ _)

instance instAddCommGroupCompHomMod {S₁ : Type u} {S₂ : Type w} [Ring S₁] [Ring S₂]
    (e : S₁ ≃+* S₂) (M : Type v) [AddCommGroup M] :
    AddCommGroup (compHomMod e M) where
  toAddCommMonoid := instAddCommMonoidCompHomMod e M
  neg x := ⟨-x.toOrig⟩
  sub x y := ⟨x.toOrig - y.toOrig⟩
  zsmul n x := ⟨n • x.toOrig⟩
  sub_eq_add_neg _ _ := congr_arg compHomMod.ofOrig (sub_eq_add_neg _ _)
  zsmul_zero' _ := congr_arg compHomMod.ofOrig (zero_zsmul _)
  zsmul_succ' _ _ := congr_arg compHomMod.ofOrig (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congr_arg compHomMod.ofOrig (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congr_arg compHomMod.ofOrig (neg_add_cancel _)

instance instModuleCompHomMod {S₁ : Type u} {S₂ : Type w} [Ring S₁] [Ring S₂]
    (e : S₁ ≃+* S₂) (M : Type v) [AddCommMonoid M] [Module S₁ M] :
    Module S₂ (compHomMod e M) where
  smul r x := ⟨e.symm r • x.toOrig⟩
  one_smul x := congr_arg compHomMod.ofOrig (by rw [map_one, one_smul])
  mul_smul r s x := by
    change (⟨e.symm (r * s) • x.toOrig⟩ : compHomMod e M) =
      ⟨e.symm r • (e.symm s • x.toOrig)⟩
    rw [map_mul, mul_smul]
  smul_zero r := congr_arg compHomMod.ofOrig (smul_zero _)
  smul_add r x y := congr_arg compHomMod.ofOrig (smul_add _ _ _)
  add_smul r s x := by
    change (⟨e.symm (r + s) • x.toOrig⟩ : compHomMod e M) =
      ⟨e.symm r • x.toOrig + e.symm s • x.toOrig⟩
    rw [map_add, add_smul]
  zero_smul x := congr_arg compHomMod.ofOrig (by rw [map_zero, zero_smul])

private lemma moduleFinite_compHomMod {S₁ S₂ : Type u} [Ring S₁] [Ring S₂]
    (e : S₁ ≃+* S₂) (M : Type v) [AddCommGroup M] [Module S₁ M] [hfin : Module.Finite S₁ M] :
    Module.Finite S₂ (compHomMod e M) := by
  classical
  rcases hfin with ⟨s, hs⟩
  refine ⟨s.image compHomMod.ofOrig, eq_top_iff.mpr fun ⟨u₀⟩ _ ↦ ?_⟩
  have hu : u₀ ∈ Submodule.span S₁ (s : Set M) := by rw [hs]; trivial
  let S₂span : Submodule S₂ (compHomMod e M) :=
    Submodule.span S₂ ((s.image compHomMod.ofOrig : Finset (compHomMod e M)) : Set (compHomMod e M))
  change (⟨u₀⟩ : compHomMod e M) ∈ S₂span
  induction hu using Submodule.span_induction with
  | mem w hw =>
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw))
  | zero => exact S₂span.zero_mem
  | add a b _ _ ha hb => exact S₂span.add_mem (ha Submodule.mem_top) (hb Submodule.mem_top)
  | smul r₀ a _ ha =>
    have hsm := S₂span.smul_mem (e r₀) (ha Submodule.mem_top)
    have heq : (e r₀) • (⟨a⟩ : compHomMod e M) = ⟨r₀ • a⟩ :=
      congr_arg compHomMod.ofOrig (by rw [e.symm_apply_apply])
    rwa [heq] at hsm

/-- Projectivity is preserved under scalar restriction along a ring isomorphism. -/
lemma moduleProjective_compHomMod {S₁ : Type u} {S₂ : Type w} [Ring S₁] [Ring S₂]
    (e : S₁ ≃+* S₂) (P : Type v) [AddCommGroup P] [Module S₁ P]
    [hproj : Module.Projective S₁ P] :
    Module.Projective S₂ (compHomMod e P) := by
  classical
  rw [Module.projective_def] at hproj ⊢
  obtain ⟨sP, hsP⟩ := hproj
  refine ⟨{ toFun := fun p ↦
              ((sP p.toOrig).mapDomain compHomMod.ofOrig).mapRange e (map_zero e)
            map_add' := fun p₁ p₂ ↦ by
              ext q
              change e (((sP (p₁.toOrig + p₂.toOrig)).mapDomain compHomMod.ofOrig) q) =
                e (((sP p₁.toOrig).mapDomain compHomMod.ofOrig) q) +
                e (((sP p₂.toOrig).mapDomain compHomMod.ofOrig) q)
              rw [sP.map_add, Finsupp.mapDomain_add, Finsupp.add_apply, map_add]
            map_smul' := fun r p ↦ by
              ext q
              rw [RingHom.id_apply]
              change e (((sP (e.symm r • p.toOrig)).mapDomain compHomMod.ofOrig) q) =
                r * e (((sP p.toOrig).mapDomain compHomMod.ofOrig) q)
              rw [sP.map_smul, Finsupp.mapDomain_smul, Finsupp.smul_apply, smul_eq_mul,
                map_mul, e.apply_symm_apply] },
    fun p ↦ ?_⟩
  have hp := hsP p.toOrig
  rw [Finsupp.linearCombination_apply] at hp ⊢
  apply congr_arg compHomMod.ofOrig
  have hf0 : ∀ q : compHomMod e P, (0 : S₂) • q = 0 := fun _ ↦ zero_smul S₂ _
  have hsum : (((sP p.toOrig).mapDomain compHomMod.ofOrig).mapRange e (map_zero e)).sum
      (fun (q : compHomMod e P) (c : S₂) ↦ c • q) =
      ⟨∑ x ∈ (sP p.toOrig).support, sP p.toOrig x • x⟩ := by
    rw [Finsupp.sum_mapRange_index hf0,
      Finsupp.sum_mapDomain_index (fun _ ↦ by rw [map_zero, zero_smul])
        (fun _ _ _ ↦ by rw [map_add, add_smul]),
      Finsupp.sum]
    have hfin : ∀ (s : Finset P) (f : P → P),
        (∑ x ∈ s, (⟨f x⟩ : compHomMod e P)) = ⟨∑ x ∈ s, f x⟩ := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        rfl
    rw [hfin]
    apply congr_arg compHomMod.ofOrig
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact congr_arg (· • x) (e.symm_apply_apply _)
  exact (congr_arg compHomMod.toOrig hsum).trans hp

private def linearEquivCompHomMod {S₁ S₂ : Type u} [Ring S₁] [Ring S₂]
    (e : S₁ ≃+* S₂) {X : Type v} {Y : Type w} [AddCommMonoid X] [Module S₁ X]
    [AddCommMonoid Y] [Module S₁ Y] (φ : X ≃ₗ[S₁] Y) :
    compHomMod e X ≃ₗ[S₂] compHomMod e Y where
  toFun x := ⟨φ x.toOrig⟩
  invFun y := ⟨φ.symm y.toOrig⟩
  left_inv x := congr_arg compHomMod.ofOrig (φ.symm_apply_apply x.toOrig)
  right_inv y := congr_arg compHomMod.ofOrig (φ.apply_symm_apply y.toOrig)
  map_add' x₁ x₂ := congr_arg compHomMod.ofOrig (φ.map_add x₁.toOrig x₂.toOrig)
  map_smul' r x := by
    rw [RingHom.id_apply]
    exact congr_arg compHomMod.ofOrig (φ.map_smul (e.symm r) x.toOrig)

/-- Canonical `S₂`-linear equivalence `compHomMod e (compHomMod e.symm X) ≃ₗ[S₂] X`. -/
def compHomModSymmEquiv {S₁ : Type u} {S₂ : Type w} [Ring S₁] [Ring S₂]
    (e : S₁ ≃+* S₂) (X : Type v) [AddCommMonoid X] [Module S₂ X] :
    compHomMod e (compHomMod e.symm X) ≃ₗ[S₂] X where
  toFun x := x.toOrig.toOrig
  invFun x := ⟨⟨x⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    rw [RingHom.id_apply]
    change e.symm.symm (e.symm r) • x.toOrig.toOrig = r • x.toOrig.toOrig
    rw [e.symm_symm, e.apply_symm_apply]

private def mapCompHomMod {S₁ S₂ : Type u} [Ring S₁] [Ring S₂]
    (e : S₁ ≃+* S₂) {P : Type v} {M : Type w} [AddCommMonoid P] [Module S₁ P]
    [AddCommMonoid M] [Module S₁ M] (f : P →ₗ[S₁] M) :
    compHomMod e P →ₗ[S₂] compHomMod e M where
  toFun p := ⟨f p.toOrig⟩
  map_add' p₁ p₂ := congr_arg compHomMod.ofOrig (f.map_add p₁.toOrig p₂.toOrig)
  map_smul' r p := by
    rw [RingHom.id_apply]
    exact congr_arg compHomMod.ofOrig (f.map_smul (e.symm r) p.toOrig)

private lemma isProjectiveCover_compHomMod {S₁ S₂ : Type u} [Ring S₁] [Ring S₂]
    (e : S₁ ≃+* S₂) {P : Type v} {M : Type w} [AddCommGroup P] [Module S₁ P]
    [AddCommGroup M] [Module S₁ M] {f : P →ₗ[S₁] M} (hf : TauCeti.IsProjectiveCover f) :
    TauCeti.IsProjectiveCover (mapCompHomMod e f) := by
  have _ : Module.Projective S₁ P := hf.projective
  have _ : Module.Projective S₂ (compHomMod e P) := moduleProjective_compHomMod e P
  have hsurj : Function.Surjective (mapCompHomMod e f) := fun m ↦ by
    obtain ⟨p, hp⟩ := hf.surjective m.toOrig
    exact ⟨⟨p⟩, congr_arg compHomMod.ofOrig hp⟩
  refine (TauCeti.isProjectiveCover_iff_forall_surjective hsurj).mpr
    fun {P'} [AddCommMonoid P'] [Module S₂ P'] h hcomp ↦ ?_
  let h₁ : compHomMod e.symm P' →ₗ[S₁] P :=
    (compHomModSymmEquiv e.symm P).toLinearMap ∘ₗ mapCompHomMod e.symm h
  have hcomp₁ : Function.Surjective (f ∘ₗ h₁) := fun m ↦ by
    obtain ⟨p', hp'⟩ := hcomp ⟨m⟩
    refine ⟨⟨p'⟩, ?_⟩
    exact congr_arg compHomMod.toOrig hp'
  have hsurj₁ : Function.Surjective h₁ :=
    (TauCeti.isProjectiveCover_iff_forall_surjective hf.surjective).mp hf h₁ hcomp₁
  intro p
  obtain ⟨⟨p'⟩, hp'⟩ := hsurj₁ p.toOrig
  exact ⟨p', congr_arg compHomMod.ofOrig hp'⟩

private lemma syzygy1_compHomMod_nonempty_linearEquiv {S₁ S₂ : Type u} [Ring S₁] [Ring S₂]
    [IsSemiprimaryRing S₁] [IsSemiprimaryRing S₂]
    (e : S₁ ≃+* S₂) (M : Type v) [AddCommGroup M] [Module S₁ M] :
    Nonempty (syzygy1 S₂ (compHomMod e M) ≃ₗ[S₂] compHomMod e (syzygy1 S₁ M)) := by
  have hcov₂ := isProjectiveCover_compHomMod e (isProjectiveCover_projCoverMap S₁ M)
  obtain ⟨φ₁⟩ := syzygy1_nonempty_linearEquiv_of_isProjectiveCover S₂ hcov₂
  let φ₂ : LinearMap.ker (mapCompHomMod e (projCoverMap S₁ M)) ≃ₗ[S₂]
      compHomMod e (syzygy1 S₁ M) :=
    { toFun := fun x ↦ ⟨⟨x.1.toOrig, LinearMap.mem_ker.mpr
        (congr_arg compHomMod.toOrig (LinearMap.mem_ker.mp x.2))⟩⟩
      invFun := fun y ↦ ⟨⟨y.toOrig.1⟩, LinearMap.mem_ker.mpr
        (congr_arg compHomMod.ofOrig (LinearMap.mem_ker.mp y.toOrig.2))⟩
      left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩⟩ ↦ rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact ⟨φ₁.trans φ₂⟩

private lemma syzygy_compHomMod_nonempty_linearEquiv {S₁ S₂ : Type u} [Ring S₁] [Ring S₂]
    [IsSemiprimaryRing S₁] [IsSemiprimaryRing S₂] (e : S₁ ≃+* S₂) :
    ∀ (k : ℕ) (M : Type v) [AddCommGroup M] [Module S₁ M],
      Nonempty (syzygy S₂ k (compHomMod e M) ≃ₗ[S₂] compHomMod e (syzygy S₁ k M)) := by
  intro k
  induction k with
  | zero =>
    intro M _ _
    exact ⟨(syzygyZeroEquiv S₂ (compHomMod e M)).trans
      (linearEquivCompHomMod e (syzygyZeroEquiv S₁ M).symm)⟩
  | succ k ih =>
    intro M _ _
    obtain ⟨ihM⟩ := ih M
    obtain ⟨hstep₁⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv S₂ ihM
    obtain ⟨hstep₂⟩ := syzygy1_compHomMod_nonempty_linearEquiv e (syzygy S₁ k M)
    exact ⟨(syzygySuccEquiv S₂ k (compHomMod e M)).trans
      (hstep₁.trans (hstep₂.trans (linearEquivCompHomMod e (syzygySuccEquiv S₁ k M).symm)))⟩

private lemma isStableDirectSummand_compHomMod_iff {S₁ S₂ : Type u} [Ring S₁] [Ring S₂]
    (e : S₁ ≃+* S₂) {X : Type v} {Y : Type w} [AddCommGroup X] [Module S₁ X]
    [AddCommGroup Y] [Module S₁ Y] :
    IsStableDirectSummand S₂ (compHomMod e X) (compHomMod e Y) ↔
      IsStableDirectSummand S₁ X Y := by
  constructor
  · rintro ⟨Q, _, _, hQ_fin, hQ_proj, ⟨s, r, hsr⟩⟩
    refine ⟨compHomMod e.symm Q, inferInstance, inferInstance,
      moduleFinite_compHomMod e.symm Q, moduleProjective_compHomMod e.symm Q,
      ⟨{ toFun := fun x ↦ ((s ⟨x⟩).1.toOrig, compHomMod.ofOrig (s ⟨x⟩).2)
         map_add' := fun x₁ x₂ ↦ by
           have h := s.map_add ⟨x₁⟩ ⟨x₂⟩
           exact Prod.ext (congr_arg (fun p ↦ p.1.toOrig) h)
             (congr_arg (fun p ↦ compHomMod.ofOrig p.2) h)
         map_smul' := fun r₁ x ↦ by
           rw [RingHom.id_apply]
           have h := s.map_smul (e r₁) ⟨x⟩
           have heq : (e r₁) • (⟨x⟩ : compHomMod e X) = ⟨r₁ • x⟩ :=
             congr_arg compHomMod.ofOrig (by rw [e.symm_apply_apply])
           rw [heq] at h
           have h1 : (s ⟨r₁ • x⟩).1.toOrig = e.symm (e r₁) • (s ⟨x⟩).1.toOrig :=
             congr_arg (fun p ↦ p.1.toOrig) h
           rw [e.symm_apply_apply] at h1
           exact Prod.ext h1 (congr_arg (fun p ↦ compHomMod.ofOrig p.2) h) },
       { toFun := fun yq ↦ (r (⟨yq.1⟩, yq.2.toOrig)).toOrig
         map_add' := fun yq₁ yq₂ ↦ congr_arg compHomMod.toOrig
           (r.map_add (⟨yq₁.1⟩, yq₁.2.toOrig) (⟨yq₂.1⟩, yq₂.2.toOrig))
         map_smul' := fun r₁ yq ↦ by
           rw [RingHom.id_apply]
           have h := r.map_smul (e r₁) (⟨yq.1⟩, yq.2.toOrig)
           have h1 : (r ((e r₁) • (⟨yq.1⟩, yq.2.toOrig))).toOrig =
               e.symm (e r₁) • (r (⟨yq.1⟩, yq.2.toOrig)).toOrig :=
             congr_arg compHomMod.toOrig h
           have harg : (e r₁) • ((⟨yq.1⟩, yq.2.toOrig) : compHomMod e Y × Q) =
               (⟨r₁ • yq.1⟩, (r₁ • yq.2).toOrig) :=
             Prod.ext (congr_arg compHomMod.ofOrig (by rw [e.symm_apply_apply])) rfl
           rw [harg, e.symm_apply_apply] at h1
           exact h1 },
       LinearMap.ext fun x ↦ congr_arg compHomMod.toOrig (LinearMap.congr_fun hsr ⟨x⟩)⟩⟩
  · rintro ⟨Q, _, _, hQ_fin, hQ_proj, ⟨s, r, hsr⟩⟩
    refine ⟨compHomMod e Q, inferInstance, inferInstance,
      moduleFinite_compHomMod e Q, moduleProjective_compHomMod e Q,
      ⟨{ toFun := fun x ↦ (compHomMod.ofOrig (s x.toOrig).1, compHomMod.ofOrig (s x.toOrig).2)
         map_add' := fun x₁ x₂ ↦ by
           have h := s.map_add x₁.toOrig x₂.toOrig
           exact Prod.ext (congr_arg (fun p ↦ compHomMod.ofOrig p.1) h)
             (congr_arg (fun p ↦ compHomMod.ofOrig p.2) h)
         map_smul' := fun r₂ x ↦ by
           rw [RingHom.id_apply]
           have h := s.map_smul (e.symm r₂) x.toOrig
           exact Prod.ext (congr_arg (fun p ↦ compHomMod.ofOrig p.1) h)
             (congr_arg (fun p ↦ compHomMod.ofOrig p.2) h) },
       { toFun := fun yq ↦ ⟨r (yq.1.toOrig, yq.2.toOrig)⟩
         map_add' := fun yq₁ yq₂ ↦ congr_arg compHomMod.ofOrig
           (r.map_add (yq₁.1.toOrig, yq₁.2.toOrig) (yq₂.1.toOrig, yq₂.2.toOrig))
         map_smul' := fun r₂ yq ↦ by
           rw [RingHom.id_apply]
           exact congr_arg compHomMod.ofOrig
             (r.map_smul (e.symm r₂) (yq.1.toOrig, yq.2.toOrig)) },
       LinearMap.ext fun ⟨x⟩ ↦ congr_arg compHomMod.ofOrig (LinearMap.congr_fun hsr x)⟩⟩

private lemma kdellMod_compHomMod {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    [IsSemiprimaryRing R₁ᵐᵒᵖ] [IsSemiprimaryRing R₂ᵐᵒᵖ]
    (e : R₁ ≃+* R₂) (k : ℕ) (M : Type v) [AddCommGroup M] [Module R₁ᵐᵒᵖ M] :
    kdellMod R₂ k (compHomMod e.op M) = kdellMod R₁ k M := by
  let eop : R₁ᵐᵒᵖ ≃+* R₂ᵐᵒᵖ := e.op
  rw [kdellMod_def, kdellMod_def]
  congr 1
  ext x
  constructor
  · rintro ⟨d, rfl, N, _, _, hN_fin, hsum⟩
    obtain ⟨φM⟩ := syzygy_compHomMod_nonempty_linearEquiv eop d M
    obtain ⟨φN⟩ := syzygy_compHomMod_nonempty_linearEquiv eop.symm (d + k) N
    let ψN : syzygy R₂ᵐᵒᵖ (d + k) N ≃ₗ[R₂ᵐᵒᵖ]
        compHomMod eop (syzygy R₁ᵐᵒᵖ (d + k) (compHomMod eop.symm N)) :=
      (compHomModSymmEquiv eop (syzygy R₂ᵐᵒᵖ (d + k) N)).symm.trans
        (linearEquivCompHomMod eop φN).symm
    have hsum₂ : IsStableDirectSummand R₂ᵐᵒᵖ
        (compHomMod eop (syzygy R₁ᵐᵒᵖ d M))
        (compHomMod eop (syzygy R₁ᵐᵒᵖ (d + k) (compHomMod eop.symm N))) :=
      IsStableDirectSummand.of_linearEquiv_left φM.symm (hsum.of_linearEquiv_right ψN)
    exact ⟨d, rfl, compHomMod eop.symm N, inferInstance, inferInstance,
      moduleFinite_compHomMod eop.symm N,
      (isStableDirectSummand_compHomMod_iff eop).mp hsum₂⟩
  · rintro ⟨d, rfl, N, _, _, hN_fin, hsum⟩
    obtain ⟨φM⟩ := syzygy_compHomMod_nonempty_linearEquiv eop d M
    obtain ⟨φN⟩ := syzygy_compHomMod_nonempty_linearEquiv eop (d + k) N
    have hsum₂ : IsStableDirectSummand R₂ᵐᵒᵖ
        (compHomMod eop (syzygy R₁ᵐᵒᵖ d M))
        (compHomMod eop (syzygy R₁ᵐᵒᵖ (d + k) N)) :=
      (isStableDirectSummand_compHomMod_iff eop).mpr hsum
    exact ⟨d, rfl, compHomMod eop N, inferInstance, inferInstance,
      moduleFinite_compHomMod eop N,
      (IsStableDirectSummand.of_linearEquiv_left φM hsum₂).of_linearEquiv_right φN.symm⟩

private noncomputable def mapExactResolutionChainCompHomMod {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) {k : ℕ} {X : Type u} [AddCommGroup X] [Module R₁ᵐᵒᵖ X]
    (ch : ExactResolutionChain R₁ X k) : ExactResolutionChain R₂ (compHomMod e.op X) k := by
  induction ch with
  | zero C₀ ec =>
    have _ : Module.Finite R₂ᵐᵒᵖ (compHomMod e.op C₀) := moduleFinite_compHomMod e.op C₀
    exact .zero (compHomMod e.op C₀) (linearEquivCompHomMod e.op ec)
  | succ C₀ π hπ tail ih =>
    have _ : Module.Finite R₂ᵐᵒᵖ (compHomMod e.op C₀) := moduleFinite_compHomMod e.op C₀
    let π₂ : compHomMod e.op C₀ →ₗ[R₂ᵐᵒᵖ] compHomMod e.op _ :=
      { toFun := fun c ↦ ⟨π c.toOrig⟩
        map_add' := fun c₁ c₂ ↦ congr_arg compHomMod.ofOrig (π.map_add c₁.toOrig c₂.toOrig)
        map_smul' := fun r c ↦ by
          rw [RingHom.id_apply]
          exact congr_arg compHomMod.ofOrig (π.map_smul (e.op.symm r) c.toOrig) }
    have hπ₂ : Function.Surjective π₂ := fun x ↦ by
      obtain ⟨c, hc⟩ := hπ x.toOrig
      exact ⟨⟨c⟩, congr_arg compHomMod.ofOrig hc⟩
    let eKer : compHomMod e.op (LinearMap.ker π) ≃ₗ[R₂ᵐᵒᵖ] LinearMap.ker π₂ :=
      { toFun := fun x ↦ ⟨⟨x.toOrig.1⟩, LinearMap.mem_ker.mpr
          (congr_arg compHomMod.ofOrig (LinearMap.mem_ker.mp x.toOrig.2))⟩
        invFun := fun z ↦ ⟨⟨z.1.toOrig, LinearMap.mem_ker.mpr
          (congr_arg compHomMod.toOrig (LinearMap.mem_ker.mp z.2))⟩⟩
        left_inv := fun ⟨⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    exact .succ (compHomMod e.op C₀) π₂ hπ₂ (exactResolutionChainCongr eKer ih)

private lemma mapExactResolutionChainCompHomMod_termPack {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) {k : ℕ} {X : Type u} [AddCommGroup X] [Module R₁ᵐᵒᵖ X]
    (c : ExactResolutionChain R₁ X k) (i : ℕ) (hi : i ≤ k) :
    (mapExactResolutionChainCompHomMod e c).termPack i hi =
      ⟨compHomMod e.op (c.term i hi), inferInstance, inferInstance,
        moduleFinite_compHomMod e.op (c.term i hi)⟩ := by
  induction c generalizing i with
  | zero C₀ _ =>
    cases i with
    | zero => rfl
    | succ j => exact absurd hi (Nat.not_succ_le_zero j)
  | succ C₀ _ _ tail ih =>
    cases i with
    | zero => rfl
    | succ j =>
      exact (exactResolutionChainCongr_termPack _ _ j (Nat.succ_le_succ_iff.mp hi)).trans
        (ih j (Nat.succ_le_succ_iff.mp hi))

private lemma ddellAlg_le_of_ringEquiv {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    [IsSemiprimaryRing R₁ᵐᵒᵖ] [IsSemiprimaryRing R₂ᵐᵒᵖ] (e : R₁ ≃+* R₂) :
    ddellAlg R₁ ≤ ddellAlg R₂ := by
  let eop : R₁ᵐᵒᵖ ≃+* R₂ᵐᵒᵖ := e.op
  refine iSup_le fun S₁ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hS₁ ↦ ?_
  have _ : Nontrivial S₁ := hS₁.nontrivial
  have _ : Nontrivial (compHomMod eop S₁) :=
    ⟨⟨⟨(exists_pair_ne S₁).choose⟩, ⟨(exists_pair_ne S₁).choose_spec.choose⟩,
      fun h ↦ (exists_pair_ne S₁).choose_spec.choose_spec (congr_arg compHomMod.toOrig h)⟩⟩
  have _ : Module.Finite R₂ᵐᵒᵖ (compHomMod eop S₁) := by
    have _ := moduleFinite_of_isSimpleModule R₁ᵐᵒᵖ S₁
    exact moduleFinite_compHomMod eop S₁
  have hS₂ : IsSimpleModule R₂ᵐᵒᵖ (compHomMod eop S₁) :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ by
        obtain ⟨A₀, B₀, hAB⟩ := hS₁.exists_pair_ne
        apply hAB
        have hzero : ∀ v : S₁, v = 0 := fun v ↦ by
          have hv : (⟨v⟩ : compHomMod eop S₁) ∈ (⊥ : Submodule R₂ᵐᵒᵖ (compHomMod eop S₁)) :=
            h ▸ trivial
          exact congr_arg compHomMod.toOrig hv
        exact Submodule.ext fun v ↦ by simp [hzero v]⟩
      eq_bot_or_eq_top := fun N ↦ by
        let N₁ : Submodule R₁ᵐᵒᵖ S₁ :=
          { carrier := { x | (⟨x⟩ : compHomMod eop S₁) ∈ N }
            add_mem' := fun ha hb ↦ N.add_mem ha hb
            zero_mem' := N.zero_mem
            smul_mem' := fun r {x} hx ↦ by
              have h := N.smul_mem (eop r) hx
              have heq : (eop r) • (⟨x⟩ : compHomMod eop S₁) = ⟨r • x⟩ :=
                congr_arg compHomMod.ofOrig (by rw [eop.symm_apply_apply])
              rwa [heq] at h }
        rcases hS₁.eq_bot_or_eq_top N₁ with hb | ht
        · left
          exact Submodule.ext fun ⟨x⟩ ↦ by
            have hx : x ∈ N₁ ↔ (⟨x⟩ : compHomMod eop S₁) ∈ N := Iff.rfl
            rw [← hx, hb, Submodule.mem_bot, Submodule.mem_bot]
            exact ⟨fun h0 ↦ congr_arg compHomMod.ofOrig h0, fun h0 ↦ congr_arg compHomMod.toOrig h0⟩
        · right
          exact Submodule.ext fun ⟨x⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
            have hx : x ∈ N₁ := ht ▸ trivial
            exact hx⟩ }
  have hle_mod : ddellMod R₁ S₁ ≤ ddellMod R₂ (compHomMod eop S₁) := by
    refine sInf_le_sInf ?_
    rintro x ⟨m, n, rfl, hnm, M₀, _, _, e₀, ch, hch⟩
    let e₁ : compHomMod eop.symm M₀ ≃ₗ[R₁ᵐᵒᵖ] S₁ :=
      (linearEquivCompHomMod eop.symm e₀).trans (compHomModSymmEquiv eop.symm S₁)
    refine ⟨m, n, rfl, hnm, compHomMod eop.symm M₀, inferInstance, inferInstance,
      e₁, mapExactResolutionChainCompHomMod e.symm ch, fun i hi ↦ ?_⟩
    have hp := mapExactResolutionChainCompHomMod_termPack e.symm ch i hi
    have heq_pack : ∀ (P₁ P₂ : FiniteRightModule R₁), P₁ = P₂ →
        @kdellMod R₁ _ _ (i + 1) P₁.carrier P₁.addCommGroup P₁.module =
        @kdellMod R₁ _ _ (i + 1) P₂.carrier P₂.addCommGroup P₂.module := by
      rintro P₁ _ rfl; rfl
    change @kdellMod R₁ _ _ (i + 1)
      ((mapExactResolutionChainCompHomMod e.symm ch).termPack i hi).carrier
      ((mapExactResolutionChainCompHomMod e.symm ch).termPack i hi).addCommGroup
      ((mapExactResolutionChainCompHomMod e.symm ch).termPack i hi).module ≤ _
    rw [heq_pack ((mapExactResolutionChainCompHomMod e.symm ch).termPack i hi) _ hp]
    dsimp only
    rw [kdellMod_compHomMod e.symm (i + 1) (ch.term i hi)]
    exact hch i hi
  refine (WithBot.coe_le_coe.mpr hle_mod).trans ?_
  exact le_iSup_of_le (f := fun S : Type u ↦
    ⨆ (_ : AddCommGroup S) (_ : Module R₂ᵐᵒᵖ S) (_ : IsSimpleModule R₂ᵐᵒᵖ S),
      (ddellMod R₂ S : WithBot ℕ∞)) (compHomMod eop S₁)
    (le_iSup_of_le (inferInstance : AddCommGroup (compHomMod eop S₁))
      (le_iSup_of_le (inferInstance : Module R₂ᵐᵒᵖ (compHomMod eop S₁))
        (le_iSup (fun _ : IsSimpleModule R₂ᵐᵒᵖ (compHomMod eop S₁) ↦
          (ddellMod R₂ (compHomMod eop S₁) : WithBot ℕ∞)) hS₂)))

private lemma ddellAlg_eq_of_ringEquiv {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    [IsSemiprimaryRing R₁ᵐᵒᵖ] [IsSemiprimaryRing R₂ᵐᵒᵖ] (e : R₁ ≃+* R₂) :
    ddellAlg R₁ = ddellAlg R₂ :=
  le_antisymm (ddellAlg_le_of_ringEquiv e) (ddellAlg_le_of_ringEquiv e.symm)

/-- Theorem 1.1 / Theorem 3.5 (`thm:main theorem in intro`, `thm:main theorem`,
`Submission_v3.tex:123-126, 418-427`): the derived delooping level is finite for all Artin
algebras if and only if for every Artin algebra `A` with `ddell A ≤ 0`, `ddell Aᵒᵖ < ∞`. -/
theorem derived_delooping_level_symmetry :
    (∀ (R : Type v) [CommRing R] [IsArtinianRing R]
      (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A],
      have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
      ddellAlg A < ⊤) ↔
    (∀ (R : Type v) [CommRing R] [IsArtinianRing R]
      (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A],
      have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
      have _ : IsSemiprimaryRing (Aᵐᵒᵖ)ᵐᵒᵖ :=
        (TauCeti.isSemiprimaryRing_mulOpposite_iff Aᵐᵒᵖ).mpr (isSemiprimaryRing_op_of_artinAlg R A)
      ddellAlg A ≤ 0 → ddellAlg Aᵐᵒᵖ < ⊤) := by
  refine ⟨fun h R _ _ A _ _ _ _ ↦ h R Aᵐᵒᵖ, fun h_impl R _ _ A _ _ _ ↦ ?_⟩
  have hA_sp : IsSemiprimaryRing A := isSemiprimaryRing_of_artinAlg R A
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have hΛ_sp : IsSemiprimaryRing (TriangularExtAlg A) := instIsSemiprimaryRingTriangularExtAlg A
  have _ : IsSemiprimaryRing (TriangularExtAlg A)ᵐᵒᵖ :=
    isSemiprimaryRing_triangularExtAlg_op_of_artinAlg R A
  have _ : IsSemiprimaryRing ((TriangularExtAlg A)ᵐᵒᵖ)ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff (TriangularExtAlg A)ᵐᵒᵖ).mpr inferInstance
  have _ : IsArtinianRing (TriangularExtAlg A)ᵐᵒᵖ := isArtinianRing_triangularExtAlg_op R A
  have _ : Module.Finite R (TriangularExtAlg A) := moduleFinite_triangularExtAlg R A
  have _ : Module.Finite R (TriangularExtAlg A)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  have hle0 : ddellAlg (TriangularExtAlg A)ᵐᵒᵖ ≤ 0 := ddellAlg_triangularExtAlg_op_le_zero R A
  have hlt_opop : ddellAlg ((TriangularExtAlg A)ᵐᵒᵖ)ᵐᵒᵖ < ⊤ :=
    h_impl R (TriangularExtAlg A)ᵐᵒᵖ hle0
  have heq_opop : ddellAlg ((TriangularExtAlg A)ᵐᵒᵖ)ᵐᵒᵖ = ddellAlg (TriangularExtAlg A) :=
    ddellAlg_eq_of_ringEquiv (RingEquiv.opOp (TriangularExtAlg A)).symm
  exact lt_of_le_of_lt ((ddellAlg_le_ddellAlg_triangularExtAlg R A).trans heq_opop.symm.le) hlt_opop

/-- Theorem 1.1 / Theorem 3.5 (`thm:main theorem in intro`, `thm:main theorem`,
`Submission_v3.tex:123-126, 418-427`) in literal `= 0` form: the derived delooping level is finite
for all Artin algebras if and only if for every Artin algebra `A` with `ddell A = 0`,
`ddell Aᵒᵖ < ∞`. -/
theorem derived_delooping_level_symmetry_eq_zero :
    (∀ (R : Type v) [CommRing R] [IsArtinianRing R]
      (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A],
      have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
      ddellAlg A < ⊤) ↔
    (∀ (R : Type v) [CommRing R] [IsArtinianRing R]
      (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A],
      have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
      have _ : IsSemiprimaryRing (Aᵐᵒᵖ)ᵐᵒᵖ :=
        (TauCeti.isSemiprimaryRing_mulOpposite_iff Aᵐᵒᵖ).mpr (isSemiprimaryRing_op_of_artinAlg R A)
      ddellAlg A = 0 → ddellAlg Aᵐᵒᵖ < ⊤) := by
  rw [derived_delooping_level_symmetry]
  refine ⟨fun h R _ _ A _ _ _ heq ↦ h R A heq.le, fun h R _ _ A _ _ _ hle ↦ ?_⟩
  have _ : IsSemiprimaryRing Aᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg R A
  have _ : IsSemiprimaryRing (Aᵐᵒᵖ)ᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff Aᵐᵒᵖ).mpr (isSemiprimaryRing_op_of_artinAlg R A)
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · have hsubOp : Subsingleton Aᵐᵒᵖ :=
      ⟨fun a b ↦ unop_injective (hsub.elim (unop a) (unop b))⟩
    have hsubOpOp : Subsingleton (Aᵐᵒᵖ)ᵐᵒᵖ :=
      ⟨fun a b ↦ unop_injective (hsubOp.elim (unop a) (unop b))⟩
    refine lt_of_le_of_lt (iSup_le fun S ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hS ↦ ?_)
      bot_lt_top
    have _ : Nontrivial S := hS.nontrivial
    have hntOpOp : Nontrivial (Aᵐᵒᵖ)ᵐᵒᵖ := Module.nontrivial (Aᵐᵒᵖ)ᵐᵒᵖ S
    exact False.elim (not_subsingleton_iff_nontrivial.mpr hntOpOp hsubOpOp)
  · have _ : Nontrivial Aᵐᵒᵖ := ⟨⟨op 0, op 1, fun h01 ↦ zero_ne_one (op_injective h01)⟩⟩
    obtain ⟨M₀, hM₀_max⟩ := Ideal.exists_maximal Aᵐᵒᵖ
    have hM₀_simple : IsSimpleModule Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ M₀) :=
      isSimpleModule_quotient_of_isMaximal Aᵐᵒᵖ M₀ hM₀_max
    have hzero_le : (0 : WithBot ℕ∞) ≤ ddellAlg A := by
      have hle0 : (0 : WithBot ℕ∞) ≤ (ddellMod A (Aᵐᵒᵖ ⧸ M₀) : WithBot ℕ∞) :=
        WithBot.coe_le_coe.mpr zero_le
      have hleS : (ddellMod A (Aᵐᵒᵖ ⧸ M₀) : WithBot ℕ∞) ≤ ddellAlg A :=
        le_iSup_of_le (Aᵐᵒᵖ ⧸ M₀) (le_iSup_of_le inferInstance
          (le_iSup_of_le inferInstance (le_iSup (fun _ : IsSimpleModule Aᵐᵒᵖ (Aᵐᵒᵖ ⧸ M₀) ↦
            (ddellMod A (Aᵐᵒᵖ ⧸ M₀) : WithBot ℕ∞)) hM₀_simple)))
      exact hle0.trans hleS
    exact h R A (le_antisymm hle hzero_le)

end MainTheorem

end Papers.arxiv_2406_00253
