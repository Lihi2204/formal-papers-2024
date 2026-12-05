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

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2406_00253.Corollary35
public import Papers.arxiv_2406_00253.TensorProduct

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.RingTheory.GlobalDimension

/-!
# Sharpness and Generality Witnesses for `arXiv:2406.00253v2`

This module provides explicit, machine-checked sharpness and hypothesis-necessity witnesses on
canonical Artin `ℚ`-algebras for Sections 3 and 4 of
`Submission_v3.tex` (`arXiv:2406.00253v2`):

* Section 3 (`ddell_A M ≤ ddell_Λ (M, 0, 0) ≤ ddell_A M + 1`), Lemma 3.2(1)–(2)
  (`Submission_v3.tex:333–339`), Proposition 3.3 (`Submission_v3.tex:372–375`), and Corollary 3.6
  (`Submission_v3.tex:431–434`): the `+ 1` upper-bound gap is sharp at `A = ℚ`, `M = ℚ`, `N = 0`
  (`0 < 1 = 0 + 1`).
* Lemma 3.2(1) proof (`Submission_v3.tex:344`): `B = T(top A)` is a direct sum of copies of
  `K[X]/(X^2)` when `top A ≅ K^r`; for `A = ℚ × ℚ`, `B ≅ (ℚ[X]/(X^2))^2` has `finrank ℚ B = 4 ≠ 2`,
  so it is a product of two copies rather than a single `ℚ[X]/(X^2)` (while `TrivExtSelfInjective`
  establishes infinite deloopability for arbitrary semiprimary rings, split or non-split).
* Section 4 (`Submission_v3.tex:494–496`): the `[IsAlgClosed K]` standing assumption for simple
  tensor splitting is necessary; for `K = ℚ` and `Λ₁ = Λ₂ = AdjoinRoot (X ^ 2 + 1)`, there is a
  2-dimensional simple `(Λ₁ ⊗[ℚ] Λ₂)`-module not of the form `S ⊗[ℚ] T`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00253

open CategoryTheory CategoryTheory.Abelian MulOpposite TensorProduct

/-! ### 1. Finite-Dimensional Fields Have Zero Dimensions and Delooping Levels -/

section FieldZero

private lemma field_gldimRight_eq_zero (F : Type) [Field F] :
    gldimRight.{0, 0} F = (0 : ℕ) := by
  have hle : gldimRight.{0, 0} F ≤ ((0 : ℕ) : WithBot ℕ∞) := by
    rw [gldimRight_def, TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE.{0} Fᵐᵒᵖ 0]
    intro M
    let _ : AddCommGroup (M : Type) := M.isAddCommGroup
    let _ : Module Fᵐᵒᵖ (M : Type) := M.isModule
    have _ : Module.Free Fᵐᵒᵖ (M : Type) := Module.Free.of_divisionRing Fᵐᵒᵖ (M : Type)
    have _ : Module.Projective Fᵐᵒᵖ (M : Type) := inferInstance
    have _ : Projective M := (IsProjective.iff_projective (M : Type)).mp inferInstance
    rw [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one]
    infer_instance
  have hne_bot : gldimRight.{0, 0} F ≠ ⊥ := by
    intro hbot
    rw [gldimRight_def, TauCeti.globalDimension_eq_bot_iff.{0} Fᵐᵒᵖ] at hbot
    have _ : Subsingleton Fᵐᵒᵖ := hbot
    exact false_of_nontrivial_of_subsingleton Fᵐᵒᵖ
  induction h : gldimRight.{0, 0} F using WithBot.recBotCoe with
  | bot => exact absurd h hne_bot
  | coe x =>
    cases x with
    | top =>
      rw [h] at hle
      exact absurd hle (by decide)
    | coe d =>
      have hd0 : d = 0 := by
        rw [h] at hle
        exact Nat.eq_zero_of_le_zero (ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hle))
      rw [hd0]
      rfl

private lemma finiteField_invariants_eq_zero (F : Type) [Field F] [Algebra ℚ F]
    [Module.Finite ℚ F] [IsSemiprimaryRing Fᵐᵒᵖ] :
    gldimRight.{0, 0} F = (0 : ℕ) ∧
      ddellAlg F = (0 : ℕ) ∧
      (∀ k : ℕ, 1 ≤ k → kdellAlg F k = (0 : ℕ)) ∧
      FindimLeft.{0, 0} F = (0 : ℕ) := by
  have _ : IsSemiprimaryRing F := isSemiprimaryRing_of_artinAlg ℚ F
  have _ : IsArtinianRing Fᵐᵒᵖ := isArtinianRing_op_of_artinAlg ℚ F
  have hg : gldimRight.{0, 0} F = (0 : ℕ) := field_gldimRight_eq_zero F
  have hlt : gldimRight.{0, 0} F < ⊤ := by
    rw [hg]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 0)
  have hall_1 := all_invariants_eq_of_gldimRight_lt_top (R := ℚ) F hlt (by omega : 1 ≤ 1)
  have hdd : ddellAlg F = (0 : ℕ) := (hall_1.2.2.2.1.trans hall_1.2.2.2.2).symm.trans hg
  have hkd : ∀ k : ℕ, 1 ≤ k → kdellAlg F k = (0 : ℕ) := fun k hk ↦ by
    have hall_k := all_invariants_eq_of_gldimRight_lt_top (R := ℚ) F hlt hk
    exact hall_k.2.2.2.1.symm.trans hg
  have hfin_le : FindimLeft.{0, 0} F ≤ (0 : ℕ) := hdd ▸ FindimLeft_le_ddellAlg F
  have hproj : Projective (ModuleCat.of Fᵐᵒᵖᵐᵒᵖ Fᵐᵒᵖᵐᵒᵖ) :=
    (IsProjective.iff_projective _).mp inferInstance
  have hpd : projectiveDimension (ModuleCat.of Fᵐᵒᵖᵐᵒᵖ Fᵐᵒᵖᵐᵒᵖ) = (0 : ℕ) :=
    (projectiveDimension_eq_zero_iff _).mpr ⟨hproj, fun hzero ↦ by
      have _ : Subsingleton Fᵐᵒᵖᵐᵒᵖ := ModuleCat.isZero_iff_subsingleton.mp hzero
      exact false_of_nontrivial_of_subsingleton Fᵐᵒᵖᵐᵒᵖ⟩
  have hne_top : projectiveDimension (ModuleCat.of Fᵐᵒᵖᵐᵒᵖ Fᵐᵒᵖᵐᵒᵖ) ≠ ⊤ := by
    rw [hpd]
    exact WithBot.coe_inj.ne.mpr ENat.zero_ne_top
  have hfin_ge : (0 : ℕ) ≤ FindimLeft.{0, 0} F := by
    rw [FindimLeft_def, FindimRight_def, ← hpd]
    exact le_iSup_of_le (ModuleCat.of Fᵐᵒᵖᵐᵒᵖ Fᵐᵒᵖᵐᵒᵖ) (le_iSup_of_le hne_top le_rfl)
  exact ⟨hg, hdd, hkd, le_antisymm hfin_le hfin_ge⟩

end FieldZero

/-! ### 2. Counterexamples over `A = ℚ` for Section 3 and Corollary 3.6 -/

section Sec3Counterexample

private lemma ring_jacobson_rat : Ring.jacobson ℚ = ⊥ :=
  IsSemisimpleRing.jacobson_eq_bot ℚ

private lemma moduleFinite_rat_op_self : Module.Finite ℚᵐᵒᵖ ℚ :=
  ⟨{1}, eq_top_iff.mpr fun q _ ↦ by
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨op q, by change (1 : ℚ) * q = q; exact one_mul q⟩⟩

private lemma isSimpleModule_rat_op_self : IsSimpleModule ℚᵐᵒᵖ ℚ :=
  { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
    eq_bot_or_eq_top := fun N ↦ by
      by_cases hne : ∃ x ∈ N, x ≠ (0 : ℚ)
      · rcases hne with ⟨x, hx, hx0⟩
        right
        rw [eq_top_iff]
        intro y _
        have : op (x⁻¹ * y) • x = y := by
          change x * (x⁻¹ * y) = y
          rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
        exact this ▸ N.smul_mem _ hx
      · left
        rw [eq_bot_iff]
        intro x hx
        by_contra hx0
        exact hne ⟨x, hx, hx0⟩ }

private lemma rat_kdellMod_eq_zero (k : ℕ) :
    kdellMod ℚ k ℚ = 0 := by
  have _ : Module.Free ℚᵐᵒᵖ ℚ := Module.Free.of_divisionRing ℚᵐᵒᵖ ℚ
  have _ : Module.Finite ℚᵐᵒᵖ ℚ := moduleFinite_rat_op_self
  have _ : Module.Projective ℚᵐᵒᵖ ℚ := inferInstance
  exact kdellMod_eq_zero_of_projective ℚ k ℚ

private lemma rat_ddellMod_eq_zero :
    ddellMod ℚ ℚ = 0 := by
  have _ : Module.Finite ℚᵐᵒᵖ ℚ := moduleFinite_rat_op_self
  rw [← nonpos_iff_eq_zero]
  exact (ddellMod_le_dellMod ℚ ℚ).trans (by rw [dellMod_def, rat_kdellMod_eq_zero 1])

private lemma offDiag_mul_idemLeft_ne_zero_rat (a : (TriangularExtAlg ℚ)ᵐᵒᵖ)
    (h : op (⟨0, 1, 0⟩ : TriangularExtAlg ℚ) * (op (⟨1, 0, 0⟩ : TriangularExtAlg ℚ) * a) = 0) :
    op (⟨1, 0, 0⟩ : TriangularExtAlg ℚ) * a = 0 := by
  have h1 : unop a * (⟨1, 0, 0⟩ : TriangularExtAlg ℚ) * ⟨0, 1, 0⟩ = 0 := by
    have h' := congr_arg MulOpposite.unop h
    simpa [mul_assoc] using h'
  have hoff : (unop a * (⟨1, 0, 0⟩ : TriangularExtAlg ℚ) * ⟨0, 1, 0⟩).offDiag =
      topAlgMkHom ℚ (unop a).fst := by
    simp only [FormalTriangular.mul_offDiag, FormalTriangular.mul_fst,
      mul_one, smul_zero, op_zero, zero_smul, add_zero]
    rw [smul_topAlg_left, mul_one]
  have htop : topAlgMkHom ℚ (unop a).fst = 0 := by
    have h0 := congr_arg FormalTriangular.offDiag h1
    simpa [hoff] using h0
  have ha0 : (unop a).fst = 0 := by
    rw [topAlgMkHom_eq_zero_iff, ring_jacobson_rat, Submodule.mem_bot] at htop
    exact htop
  apply unop_injective
  rw [unop_mul, unop_op, unop_zero]
  apply FormalTriangular.ext
  · change (unop a).fst * 1 = 0
    rw [ha0, zero_mul]
  · simp
  · exact mul_zero (unop a).snd

private lemma offDiag_smul_idemLeft_finsupp_eq_zero {ι : Type*}
    (f : ι →₀ (TriangularExtAlg ℚ)ᵐᵒᵖ)
    (h : op (⟨0, 1, 0⟩ : TriangularExtAlg ℚ) •
      (op (⟨1, 0, 0⟩ : TriangularExtAlg ℚ) • f) = 0) :
    op (⟨1, 0, 0⟩ : TriangularExtAlg ℚ) • f = 0 := by
  ext i
  have hi : op (⟨0, 1, 0⟩ : TriangularExtAlg ℚ) *
      (op (⟨1, 0, 0⟩ : TriangularExtAlg ℚ) * f i) = 0 := by
    have h0 := congr_fun (congr_arg DFunLike.coe h) i
    simpa [Finsupp.smul_apply, smul_eq_mul] using h0
  simpa [Finsupp.smul_apply, smul_eq_mul] using offDiag_mul_idemLeft_ne_zero_rat (f i) hi

private lemma offDiag_smul_idemLeft_projective_eq_zero {Q : Type*} [AddCommGroup Q]
    [Module (TriangularExtAlg ℚ)ᵐᵒᵖ Q] [hQ : Module.Projective (TriangularExtAlg ℚ)ᵐᵒᵖ Q]
    (q : Q)
    (h : op (⟨0, 1, 0⟩ : TriangularExtAlg ℚ) •
      (op (⟨1, 0, 0⟩ : TriangularExtAlg ℚ) • q) = 0) :
    op (⟨1, 0, 0⟩ : TriangularExtAlg ℚ) • q = 0 := by
  rw [Module.projective_def] at hQ
  obtain ⟨sQ, hsQ⟩ := hQ
  have hs0 : op (⟨0, 1, 0⟩ : TriangularExtAlg ℚ) •
      (op (⟨1, 0, 0⟩ : TriangularExtAlg ℚ) • sQ q) = 0 := by
    rw [← sQ.map_smul, ← sQ.map_smul, h, map_zero]
  have hs1 : sQ (op (⟨1, 0, 0⟩ : TriangularExtAlg ℚ) • q) = 0 := by
    rw [sQ.map_smul]
    exact offDiag_smul_idemLeft_finsupp_eq_zero (sQ q) hs0
  have hret := hsQ (op (⟨1, 0, 0⟩ : TriangularExtAlg ℚ) • q)
  rw [hs1, map_zero] at hret
  exact hret.symm

private lemma triangularExtAlg_rat_kdellMod_ne_zero
    (k : ℕ) (hk : 1 ≤ k) :
    kdellMod (TriangularExtAlg ℚ) k (zeroRightMod ℚ ℚ) ≠ 0 := by
  intro hzero
  have hlt : kdellMod (TriangularExtAlg ℚ) k (zeroRightMod ℚ ℚ) < ((1 : ℕ) : ℕ∞) := by
    rw [hzero]
    exact ENat.natCast_lt_natCast.mpr Nat.one_pos
  rcases sInf_lt_iff.mp hlt with ⟨_, ⟨n, rfl, N, _, _, _, hsum⟩, hn_lt⟩
  have hn0 : n = 0 := Nat.lt_one_iff.mp (ENat.natCast_lt_natCast.mp hn_lt)
  subst hn0
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk
  have hsyz0 := syzygyZeroEquiv (TriangularExtAlg ℚ)ᵐᵒᵖ (zeroRightMod ℚ ℚ)
  have hsyz1 := (syzygyEquivOfEq (TriangularExtAlg ℚ)ᵐᵒᵖ (by omega : 0 + k = k' + 1) N).trans
    (syzygySuccEquiv (TriangularExtAlg ℚ)ᵐᵒᵖ k' N)
  have hsum' : IsStableDirectSummand (TriangularExtAlg ℚ)ᵐᵒᵖ (zeroRightMod ℚ ℚ)
      (syzygy1 (TriangularExtAlg ℚ)ᵐᵒᵖ (syzygy (TriangularExtAlg ℚ)ᵐᵒᵖ k' N)) :=
    (hsum.of_linearEquiv_left hsyz0.symm).of_linearEquiv_right hsyz1
  rcases hsum' with ⟨P, _, _, _, hP_proj, s, r, hrs⟩
  let u : zeroRightMod ℚ ℚ := ⟨1, PUnit.unit⟩
  let e₁ : (TriangularExtAlg ℚ)ᵐᵒᵖ := op ⟨1, 0, 0⟩
  let x₁₂ : (TriangularExtAlg ℚ)ᵐᵒᵖ := op ⟨0, 1, 0⟩
  have he1_u : e₁ • u = u := by
    apply TriangularMod.ext
    · change op (1 : ℚ) • (1 : ℚ) = 1
      simp
    · rfl
  have hx12_u : x₁₂ • u = 0 := by
    apply TriangularMod.ext
    · change op (0 : ℚ) • (1 : ℚ) = 0
      simp
    · rfl
  have h_e1_z : e₁ • s u = s u := by rw [← s.map_smul, he1_u]
  have h_x12_z : x₁₂ • s u = 0 := by rw [← s.map_smul, hx12_u, map_zero]
  have h_z1 : (s u).1 = 0 := by
    have _ : Module.Projective (TriangularExtAlg ℚ)ᵐᵒᵖ
        (projCoverMod (TriangularExtAlg ℚ)ᵐᵒᵖ (syzygy (TriangularExtAlg ℚ)ᵐᵒᵖ k' N)) :=
      (isProjectiveCover_projCoverMap _ _).projective
    have h0 : x₁₂ • (e₁ • (s u).1.1) = 0 := by
      have hx : x₁₂ • (s u).1 = 0 := congr_arg Prod.fst h_x12_z
      have he : e₁ • (s u).1 = (s u).1 := congr_arg Prod.fst h_e1_z
      have hx' : x₁₂ • (e₁ • (s u).1) = 0 := by rw [he, hx]
      exact congr_arg Subtype.val hx'
    have h1 := offDiag_smul_idemLeft_projective_eq_zero (s u).1.1 h0
    apply Subtype.ext
    calc (s u).1.1 = (e₁ • (s u).1).1 := congr_arg Subtype.val (congr_arg Prod.fst h_e1_z).symm
      _ = e₁ • (s u).1.1 := rfl
      _ = 0 := h1
  have h_z2 : (s u).2 = 0 := by
    have h0 : x₁₂ • (e₁ • (s u).2) = 0 := by
      have hx : x₁₂ • (s u).2 = 0 := congr_arg Prod.snd h_x12_z
      have he : e₁ • (s u).2 = (s u).2 := congr_arg Prod.snd h_e1_z
      rwa [he]
    have h1 := offDiag_smul_idemLeft_projective_eq_zero (s u).2 h0
    calc (s u).2 = e₁ • (s u).2 := (congr_arg Prod.snd h_e1_z).symm
      _ = 0 := h1
  have hsz : s u = 0 := Prod.ext h_z1 h_z2
  have hu0 : u = 0 := by
    calc u = r (s u) := (LinearMap.congr_fun hrs u).symm
      _ = r 0 := by rw [hsz]
      _ = 0 := r.map_zero
  exact one_ne_zero (congr_arg TriangularMod.fst hu0)

/-- Sharpness witness for Lemma 3.2(1) (`k-dell_A M ≤ k-dell_Λ (M, N, f) ≤ k-dell_A M + 1`,
`Submission_v3.tex:336`): for `A = ℚ`, `M = ℚ`, `N = 0`, and every `k ≥ 1`,
`k-dell_Λ (ℚ, 0, 0) = 1 = k-dell_ℚ ℚ + 1` and `k-dell_ℚ ℚ = 0`. -/
theorem counterexample_lemma_3_2_mod (k : ℕ) (hk : 1 ≤ k) :
    kdellMod (TriangularExtAlg ℚ) k (zeroRightMod ℚ ℚ) = 1 ∧
      kdellMod ℚ k ℚ = 0 := by
  have _ : Module.Finite ℚᵐᵒᵖ ℚ := moduleFinite_rat_op_self
  have hup : kdellMod (TriangularExtAlg ℚ) k (zeroRightMod ℚ ℚ) ≤ 1 := by
    have hle : kdellMod (TriangularExtAlg ℚ) k (zeroRightMod ℚ ℚ) ≤ kdellMod ℚ k ℚ + 1 :=
      kdellMod_triangularMod_le_add_one ℚ ℚ k hk ℚ PUnit.{1} 0
    rwa [rat_kdellMod_eq_zero k, zero_add] at hle
  have hne := triangularExtAlg_rat_kdellMod_ne_zero k hk
  have hge : (1 : ℕ∞) ≤ kdellMod (TriangularExtAlg ℚ) k (zeroRightMod ℚ ℚ) := by
    cases hkval : kdellMod (TriangularExtAlg ℚ) k (zeroRightMod ℚ ℚ) with
    | top => exact le_top
    | coe d =>
      have hd0 : d ≠ 0 := fun h0 ↦ hne (by rw [hkval, h0]; rfl)
      exact ENat.natCast_le_natCast.mpr (Nat.pos_of_ne_zero hd0)
  exact ⟨le_antisymm hup hge, rat_kdellMod_eq_zero k⟩

/-- Sharpness witness for Proposition 3.3 embedding bounds
(`ddell_A M ≤ ddell_Λ (M, 0, 0) ≤ ddell_A M + 1`, `Submission_v3.tex:372-407`): for `A = ℚ` and
`M = ℚ`, `ddell_Λ (ℚ, 0, 0) = 1 = ddell_ℚ ℚ + 1` and `ddell_ℚ ℚ = 0`. -/
theorem counterexample_sec3_embedding_ddellMod :
    ddellMod (TriangularExtAlg ℚ) (zeroRightMod ℚ ℚ) = 1 ∧
      ddellMod ℚ ℚ = 0 := by
  have hup : ddellMod (TriangularExtAlg ℚ) (zeroRightMod ℚ ℚ) ≤ 1 := by
    have hle : ddellMod (TriangularExtAlg ℚ) (zeroRightMod ℚ ℚ) ≤ ddellMod ℚ ℚ + 1 :=
      ddellMod_zeroRightMod_le_add_one ℚ ℚ ℚ
    rwa [rat_ddellMod_eq_zero, zero_add] at hle
  have hge : (1 : ℕ∞) ≤ ddellMod (TriangularExtAlg ℚ) (zeroRightMod ℚ ℚ) := by
    by_contra hlt
    rw [not_le] at hlt
    rcases sInf_lt_iff.mp hlt with ⟨_, ⟨m, n, rfl, hnm, M₀, _, _, e₀, ch, hch⟩, hm_lt⟩
    have hm0 : m = 0 := ENat.natCast_lt_natCast.mp hm_lt |> Nat.lt_one_iff.mp
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (hm0 ▸ hnm)
    subst hm0 hn0
    cases ch with
    | zero C₀ ec =>
      have hkd0 : kdellMod (TriangularExtAlg ℚ) 1 C₀ = 0 := by
        have h := hch 0 le_rfl
        change kdellMod (TriangularExtAlg ℚ) 1 C₀ ≤ 0 at h
        exact nonpos_iff_eq_zero.mp h
      have hkdS : kdellMod (TriangularExtAlg ℚ) 1 (zeroRightMod ℚ ℚ) = 0 := by
        rw [← kdellMod_eq_of_linearEquiv (TriangularExtAlg ℚ) 1 (ec.trans e₀)]
        exact hkd0
      exact triangularExtAlg_rat_kdellMod_ne_zero 1 le_rfl hkdS
  exact ⟨le_antisymm hup hge, rat_ddellMod_eq_zero⟩

/-- Sharpness witness for Lemma 3.2(2) (`k-dell A ≤ k-dell Λ ≤ k-dell A + 1`,
`Submission_v3.tex:337`): for `A = ℚ` and every `k ≥ 1`,
`k-dell (TriangularExtAlg ℚ) = 1 = k-dell ℚ + 1` and `k-dell ℚ = 0`. -/
theorem counterexample_lemma_3_2_alg (k : ℕ) (hk : 1 ≤ k) :
    kdellAlg (TriangularExtAlg ℚ) k = (1 : ℕ) ∧
      kdellAlg ℚ k = (0 : ℕ) := by
  have ⟨_, _, hkdQ, _⟩ := finiteField_invariants_eq_zero ℚ
  have hup : kdellAlg (TriangularExtAlg ℚ) k ≤ (1 : ℕ) := by
    have hle : kdellAlg (TriangularExtAlg ℚ) k ≤ kdellAlg ℚ k + 1 :=
      kdellAlg_triangularExtAlg_le_add_one ℚ ℚ k hk
    rwa [hkdQ k hk, Nat.cast_zero, zero_add] at hle
  have _ : IsSimpleModule ℚᵐᵒᵖ ℚ := isSimpleModule_rat_op_self
  have hS₁_simple : IsSimpleModule (TriangularExtAlg ℚ)ᵐᵒᵖ (zeroRightMod ℚ ℚ) :=
    isSimpleModule_zeroRightMod ℚ ℚ
  have hmod : kdellMod (TriangularExtAlg ℚ) k (zeroRightMod ℚ ℚ) = 1 :=
    (counterexample_lemma_3_2_mod k hk).1
  have hge : ((1 : ℕ) : WithBot ℕ∞) ≤ kdellAlg (TriangularExtAlg ℚ) k := by
    calc ((1 : ℕ) : WithBot ℕ∞) = (kdellMod (TriangularExtAlg ℚ) k (zeroRightMod ℚ ℚ) : _) := by
          rw [hmod]
          rfl
      _ ≤ kdellAlg (TriangularExtAlg ℚ) k :=
        le_iSup_of_le (zeroRightMod ℚ ℚ) (le_iSup_of_le inferInstance
          (le_iSup_of_le inferInstance (le_iSup (fun _ : IsSimpleModule (TriangularExtAlg ℚ)ᵐᵒᵖ
            (zeroRightMod ℚ ℚ) ↦
            (kdellMod (TriangularExtAlg ℚ) k (zeroRightMod ℚ ℚ) : WithBot ℕ∞)) hS₁_simple)))
  exact ⟨le_antisymm hup hge, hkdQ k hk⟩

/-- Sharpness witness for Proposition 3.3 (`ddell A ≤ ddell Λ ≤ ddell A + 1`,
`Submission_v3.tex:372-375`): for `A = ℚ`,
`ddell (TriangularExtAlg ℚ) = 1 = ddell ℚ + 1` and `ddell ℚ = 0`. -/
theorem counterexample_prop_3_3 :
    ddellAlg (TriangularExtAlg ℚ) = (1 : ℕ) ∧
      ddellAlg ℚ = (0 : ℕ) := by
  have ⟨_, hddQ, _, _⟩ := finiteField_invariants_eq_zero ℚ
  have hup : ddellAlg (TriangularExtAlg ℚ) ≤ (1 : ℕ) := by
    have hle : ddellAlg (TriangularExtAlg ℚ) ≤ ddellAlg ℚ + 1 :=
      ddellAlg_triangularExtAlg_le_add_one ℚ ℚ
    rwa [hddQ, Nat.cast_zero, zero_add] at hle
  have _ : IsSimpleModule ℚᵐᵒᵖ ℚ := isSimpleModule_rat_op_self
  have hS₁_simple : IsSimpleModule (TriangularExtAlg ℚ)ᵐᵒᵖ (zeroRightMod ℚ ℚ) :=
    isSimpleModule_zeroRightMod ℚ ℚ
  have hmod : ddellMod (TriangularExtAlg ℚ) (zeroRightMod ℚ ℚ) = 1 :=
    counterexample_sec3_embedding_ddellMod.1
  have hge : ((1 : ℕ) : WithBot ℕ∞) ≤ ddellAlg (TriangularExtAlg ℚ) := by
    calc ((1 : ℕ) : WithBot ℕ∞) = (ddellMod (TriangularExtAlg ℚ) (zeroRightMod ℚ ℚ) : _) := by
          rw [hmod]
          rfl
      _ ≤ ddellAlg (TriangularExtAlg ℚ) :=
        le_iSup_of_le (zeroRightMod ℚ ℚ) (le_iSup_of_le inferInstance
          (le_iSup_of_le inferInstance (le_iSup (fun _ : IsSimpleModule (TriangularExtAlg ℚ)ᵐᵒᵖ
            (zeroRightMod ℚ ℚ) ↦
            (ddellMod (TriangularExtAlg ℚ) (zeroRightMod ℚ ℚ) : WithBot ℕ∞)) hS₁_simple)))
  exact ⟨le_antisymm hup hge, hddQ⟩

@[ext]
private structure LeftColE2 where
  m : TopAlg ℚ
  b : TrivExtTopAlg ℚ

private def LeftColE2.toΛ (x : LeftColE2) : TriangularExtAlg ℚ :=
  ⟨0, x.m, x.b⟩

private lemma LeftColE2.toΛ_smul (r : TriangularExtAlg ℚ) (x : LeftColE2) :
    (⟨(r * x.toΛ).offDiag, (r * x.toΛ).snd⟩ : LeftColE2).toΛ = r * x.toΛ :=
  FormalTriangular.ext (mul_zero r.fst).symm rfl rfl

private instance instAddCommGroupLeftColE2 : AddCommGroup LeftColE2 where
  add x y := ⟨x.m + y.m, x.b + y.b⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.m, -x.b⟩
  sub x y := ⟨x.m - y.m, x.b - y.b⟩
  nsmul n x := ⟨n • x.m, n • x.b⟩
  zsmul n x := ⟨n • x.m, n • x.b⟩
  add_assoc x y z := LeftColE2.ext (add_assoc x.m y.m z.m) (add_assoc x.b y.b z.b)
  zero_add x := LeftColE2.ext (zero_add x.m) (zero_add x.b)
  add_zero x := LeftColE2.ext (add_zero x.m) (add_zero x.b)
  nsmul_zero x := LeftColE2.ext (zero_nsmul x.m) (zero_nsmul x.b)
  nsmul_succ n x := LeftColE2.ext (succ_nsmul x.m n) (succ_nsmul x.b n)
  sub_eq_add_neg x y := LeftColE2.ext (sub_eq_add_neg x.m y.m) (sub_eq_add_neg x.b y.b)
  zsmul_zero' x := LeftColE2.ext (zero_zsmul x.m) (zero_zsmul x.b)
  zsmul_succ' n x :=
    LeftColE2.ext (SubNegMonoid.zsmul_succ' n x.m) (SubNegMonoid.zsmul_succ' n x.b)
  zsmul_neg' n x := LeftColE2.ext (SubNegMonoid.zsmul_neg' n x.m) (SubNegMonoid.zsmul_neg' n x.b)
  neg_add_cancel x := LeftColE2.ext (neg_add_cancel x.m) (neg_add_cancel x.b)
  add_comm x y := LeftColE2.ext (add_comm x.m y.m) (add_comm x.b y.b)

private instance instModuleLeftColE2 : Module (TriangularExtAlg ℚ) LeftColE2 where
  smul r x := ⟨(r * x.toΛ).offDiag, (r * x.toΛ).snd⟩
  one_smul x := by
    have h := one_mul x.toΛ
    exact LeftColE2.ext (congr_arg FormalTriangular.offDiag h) (congr_arg FormalTriangular.snd h)
  mul_smul r₁ r₂ x := by
    have h := (mul_assoc r₁ r₂ x.toΛ).trans (congr_arg (r₁ * ·) (LeftColE2.toΛ_smul r₂ x).symm)
    exact LeftColE2.ext (congr_arg FormalTriangular.offDiag h) (congr_arg FormalTriangular.snd h)
  smul_zero r := by
    have h := mul_zero r
    exact LeftColE2.ext (congr_arg FormalTriangular.offDiag h) (congr_arg FormalTriangular.snd h)
  smul_add r x y := by
    have hadd : (x + y).toΛ = x.toΛ + y.toΛ :=
      FormalTriangular.ext (add_zero 0).symm rfl rfl
    have h := mul_add r x.toΛ y.toΛ
    rw [← hadd] at h
    exact LeftColE2.ext (congr_arg FormalTriangular.offDiag h) (congr_arg FormalTriangular.snd h)
  add_smul r₁ r₂ x := by
    have h := add_mul r₁ r₂ x.toΛ
    exact LeftColE2.ext (congr_arg FormalTriangular.offDiag h) (congr_arg FormalTriangular.snd h)
  zero_smul x := by
    have h := zero_mul x.toΛ
    exact LeftColE2.ext (congr_arg FormalTriangular.offDiag h) (congr_arg FormalTriangular.snd h)

private lemma moduleProjective_leftColE2 :
    Module.Projective (TriangularExtAlg ℚ) LeftColE2 := by
  let i : LeftColE2 →ₗ[TriangularExtAlg ℚ] TriangularExtAlg ℚ :=
    { toFun := LeftColE2.toΛ
      map_add' := fun _ _ ↦ FormalTriangular.ext (add_zero 0).symm rfl rfl
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        exact LeftColE2.toΛ_smul r x }
  let ret : TriangularExtAlg ℚ →ₗ[TriangularExtAlg ℚ] LeftColE2 :=
    { toFun := fun r ↦ ⟨r.offDiag, r.snd⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r₁ r₂ ↦ by
        rw [RingHom.id_apply]
        apply LeftColE2.ext <;> rfl }
  exact Module.Projective.of_split i ret (LinearMap.ext fun _ ↦ rfl)

@[ext]
private structure BLeft where
  b : TrivExtTopAlg ℚ

private instance instAddCommGroupBLeft : AddCommGroup BLeft where
  add x y := ⟨x.b + y.b⟩
  zero := ⟨0⟩
  neg x := ⟨-x.b⟩
  sub x y := ⟨x.b - y.b⟩
  nsmul n x := ⟨n • x.b⟩
  zsmul n x := ⟨n • x.b⟩
  add_assoc x y z := BLeft.ext (add_assoc x.b y.b z.b)
  zero_add x := BLeft.ext (zero_add x.b)
  add_zero x := BLeft.ext (add_zero x.b)
  nsmul_zero x := BLeft.ext (zero_nsmul x.b)
  nsmul_succ n x := BLeft.ext (succ_nsmul x.b n)
  sub_eq_add_neg x y := BLeft.ext (sub_eq_add_neg x.b y.b)
  zsmul_zero' x := BLeft.ext (zero_zsmul x.b)
  zsmul_succ' n x := BLeft.ext (SubNegMonoid.zsmul_succ' n x.b)
  zsmul_neg' n x := BLeft.ext (SubNegMonoid.zsmul_neg' n x.b)
  neg_add_cancel x := BLeft.ext (neg_add_cancel x.b)
  add_comm x y := BLeft.ext (add_comm x.b y.b)

private instance instModuleBLeft : Module (TriangularExtAlg ℚ) BLeft where
  smul r x := ⟨r.snd * x.b⟩
  one_smul x := BLeft.ext (one_mul x.b)
  mul_smul r₁ r₂ x := BLeft.ext (mul_assoc r₁.snd r₂.snd x.b)
  smul_zero r := BLeft.ext (mul_zero r.snd)
  smul_add r x y := BLeft.ext (mul_add r.snd x.b y.b)
  add_smul r₁ r₂ x := BLeft.ext (add_mul r₁.snd r₂.snd x.b)
  zero_smul x := BLeft.ext (zero_mul x.b)

private lemma topAlg_rat_one_ne_zero : (1 : TopAlg ℚ) ≠ 0 := by
  intro h
  have hmem : (1 : ℚ) ∈ Ring.jacobson ℚ := (topAlgMkHom_eq_zero_iff ℚ).mp h
  rw [ring_jacobson_rat, Submodule.mem_bot] at hmem
  exact one_ne_zero hmem

private lemma FindimLeft_triangularExtAlg_rat_eq_one :
    FindimLeft.{0, 0} (TriangularExtAlg ℚ) = (1 : ℕ) := by
  have _ : IsSemiprimaryRing (TriangularExtAlg ℚ) := instIsSemiprimaryRingTriangularExtAlg ℚ
  have _ : IsArtinianRing (TriangularExtAlg ℚ)ᵐᵒᵖ := isArtinianRing_triangularExtAlg_op ℚ ℚ
  have hdd1 : ddellAlg (TriangularExtAlg ℚ) = (1 : ℕ) := counterexample_prop_3_3.1
  have hup : FindimLeft.{0, 0} (TriangularExtAlg ℚ) ≤ (1 : ℕ) := by
    calc FindimLeft.{0, 0} (TriangularExtAlg ℚ)
        ≤ ddellAlg (TriangularExtAlg ℚ) := FindimLeft_le_ddellAlg (TriangularExtAlg ℚ)
      _ = (1 : ℕ) := hdd1
  have _ : Module.Free ℚ (TopAlg ℚ) := Module.Free.of_divisionRing ℚ (TopAlg ℚ)
  have _ : Module.Projective ℚ (TopAlg ℚ) := inferInstance
  have _ : Module.Projective (TriangularExtAlg ℚ) (zeroBotLeftMod ℚ (TopAlg ℚ)) :=
    moduleProjective_zeroBotLeftMod ℚ (TopAlg ℚ)
  have _ : Module.Projective (TriangularExtAlg ℚ) LeftColE2 := moduleProjective_leftColE2
  let ι : zeroBotLeftMod ℚ (TopAlg ℚ) →ₗ[TriangularExtAlg ℚ] LeftColE2 :=
    { toFun := fun x ↦ ⟨x.toOrig, 0⟩
      map_add' := fun _ _ ↦ LeftColE2.ext rfl (add_zero 0).symm
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        apply LeftColE2.ext
        · change r.fst • x.toOrig = r.fst • x.toOrig + op (0 : TrivExtTopAlg ℚ) • r.offDiag
          simp
        · exact (mul_zero r.snd).symm }
  let π : LeftColE2 →ₗ[TriangularExtAlg ℚ] BLeft :=
    { toFun := fun x ↦ ⟨x.b⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι := fun x y hxy ↦
    congr_arg zeroBotLeftMod.ofOrig (congr_arg LeftColE2.m hxy)
  have hπ_surj : Function.Surjective π := fun x ↦ ⟨⟨0, x.b⟩, rfl⟩
  let SΛ : ShortComplex (ModuleCat.{0} (TriangularExtAlg ℚ)) :=
    ModuleCat.shortComplexOfCompEqZero ι π (LinearMap.ext fun _ ↦ rfl)
  have hSΛ : SΛ.ShortExact :=
    ModuleCat.shortComplex_shortExact SΛ
      (LinearMap.exact_iff.mpr (Submodule.ext fun x ↦ by
        simp only [LinearMap.mem_ker, LinearMap.mem_range]
        constructor
        · intro hx
          have hxb : x.b = 0 := congr_arg BLeft.b hx
          refine ⟨⟨x.m⟩, LeftColE2.ext rfl hxb.symm⟩
        · rintro ⟨y, rfl⟩
          rfl))
      hι_inj hπ_surj
  have _ : Projective SΛ.X₂ := (IsProjective.iff_projective LeftColE2).mp inferInstance
  have hX₁_proj : Projective SΛ.X₁ :=
    (IsProjective.iff_projective (zeroBotLeftMod ℚ (TopAlg ℚ))).mp inferInstance
  have hX₁_le : HasProjectiveDimensionLE SΛ.X₁ 0 := by
    rw [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one]
    exact hX₁_proj
  have hX₃_le : HasProjectiveDimensionLE SΛ.X₃ 1 :=
    (hSΛ.hasProjectiveDimensionLT_X₃_iff 0 inferInstance).mpr hX₁_le
  have hX₃_not_proj : ¬ Projective SΛ.X₃ := by
    intro hproj
    have _ : Module.Projective (TriangularExtAlg ℚ) BLeft :=
      (IsProjective.iff_projective BLeft).mpr hproj
    obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
    have hsb : (s ⟨1⟩).b = 1 := congr_arg BLeft.b (LinearMap.congr_fun hs ⟨1⟩)
    let x₁₂ : TriangularExtAlg ℚ := ⟨0, 1, 0⟩
    have hsmul0 : x₁₂ • (⟨1⟩ : BLeft) = 0 := BLeft.ext (zero_mul 1)
    have hs_zero : (s (x₁₂ • ⟨1⟩)).m = 0 := by rw [hsmul0, map_zero]; rfl
    have hs_one : (x₁₂ • s ⟨1⟩).m = 1 := by
      change (0 : ℚ) • (s ⟨1⟩).m + op (s ⟨1⟩).b • (1 : TopAlg ℚ) = 1
      rw [zero_smul, zero_add, hsb, smul_trivExtTopAlg_right, unop_op,
        TrivExtTopAlg.one_fst, one_mul]
    rw [s.map_smul, hs_one] at hs_zero
    exact topAlg_rat_one_ne_zero hs_zero
  let eOpOp : TriangularExtAlg ℚ ≃+* (TriangularExtAlg ℚ)ᵐᵒᵖᵐᵒᵖ :=
    RingEquiv.opOp (TriangularExtAlg ℚ)
  let Y : ModuleCat.{0} (TriangularExtAlg ℚ)ᵐᵒᵖᵐᵒᵖ :=
    ModuleCat.of (TriangularExtAlg ℚ)ᵐᵒᵖᵐᵒᵖ (compHomMod eOpOp BLeft)
  have hY_le : HasProjectiveDimensionLE Y 1 :=
    hasProjectiveDimensionLE_compHomMod eOpOp 1 SΛ.X₃
  have hY_not_le0 : ¬ HasProjectiveDimensionLE Y 0 := by
    intro hle0
    let X₃' : ModuleCat.{0} (TriangularExtAlg ℚ) :=
      ModuleCat.of (TriangularExtAlg ℚ) (compHomMod eOpOp.symm Y)
    have _ : HasProjectiveDimensionLE X₃' 0 :=
      hasProjectiveDimensionLE_compHomMod eOpOp.symm 0 Y
    have hX₃_le0 : HasProjectiveDimensionLE SΛ.X₃ 0 :=
      hasProjectiveDimensionLT_of_iso (X := X₃')
        (compHomModSymmEquiv eOpOp.symm BLeft).toModuleIso (0 + 1)
    rw [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one]
      at hX₃_le0
    exact hX₃_not_proj hX₃_le0
  have hY_nt : Nontrivial Y := ⟨⟨⟨⟨0⟩⟩, ⟨⟨1⟩⟩, fun h ↦
    topAlg_rat_one_ne_zero (congr_arg TrivExtTopAlg.fst (congr_arg BLeft.b
      (congr_arg compHomMod.toOrig h))).symm⟩⟩
  have hY_pd_le : projectiveDimension Y ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    (projectiveDimension_le_iff Y 1).mpr hY_le
  have hY_pd_eq : projectiveDimension Y = ((1 : ℕ) : WithBot ℕ∞) := by
    induction hpd : projectiveDimension Y using WithBot.recBotCoe with
    | bot =>
      have hsub := ModuleCat.isZero_iff_subsingleton.mp ((projectiveDimension_eq_bot_iff Y).mp hpd)
      exact absurd hsub (not_subsingleton_iff_nontrivial.mpr hY_nt)
    | coe x =>
      cases x with
      | top =>
        rw [hpd] at hY_pd_le
        exact absurd hY_pd_le (by decide)
      | coe d =>
        have hd_le : d ≤ 1 := by
          rw [hpd] at hY_pd_le
          exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hY_pd_le)
        have hd_ne0 : d ≠ 0 := fun hd0 ↦ by
          subst hd0
          exact hY_not_le0 ((projectiveDimension_le_iff Y 0).mp hpd.le)
        have hd1 : d = 1 := by omega
        subst hd1
        rfl
  have hY_ne_top : projectiveDimension Y ≠ ⊤ := by
    rw [hY_pd_eq]
    exact WithBot.coe_inj.ne.mpr (ENat.natCast_ne_top 1)
  have hge : ((1 : ℕ) : WithBot ℕ∞) ≤ FindimLeft.{0, 0} (TriangularExtAlg ℚ) := by
    rw [FindimLeft_def, FindimRight_def, ← hY_pd_eq]
    exact le_iSup_of_le Y (le_iSup_of_le hY_ne_top le_rfl)
  exact le_antisymm hup hge

/-- Sharpness witness for Corollary 3.6 (`cor:ddell stays the same after transformation`,
`Submission_v3.tex:431-434`): for `A = ℚ`, `ddell ℚ = Findim ℚᵒᵖ = 0`, whereas
`ddell (TriangularExtAlg ℚ) = Findim (TriangularExtAlg ℚ)ᵒᵖ = 1 = ddell ℚ + 1`. -/
theorem counterexample_cor_3_5 :
    ddellAlg ℚ = FindimLeft.{0, 0} ℚ ∧
      FindimLeft.{0, 0} ℚ = (0 : ℕ) ∧
      ddellAlg (TriangularExtAlg ℚ) = (1 : ℕ) ∧
      FindimLeft.{0, 0} (TriangularExtAlg ℚ) = (1 : ℕ) := by
  have ⟨_, hddQ, _, hfinQ⟩ := finiteField_invariants_eq_zero ℚ
  exact ⟨hddQ.trans hfinQ.symm, hfinQ, counterexample_prop_3_3.1,
    FindimLeft_triangularExtAlg_rat_eq_one⟩

end Sec3Counterexample

/-! ### 3. Witness for `dim_ℚ T(ℚ × ℚ) = 4 ≠ 2` (`Submission_v3.tex:344`) -/

section TrivExtPolyCounterexample

private lemma ring_jacobson_rat_prod : Ring.jacobson (ℚ × ℚ) = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨a, b⟩ hab
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at hab
  have ha0 : a = 0 := by
    by_contra ha
    obtain ⟨z, hz⟩ := hab (-a⁻¹, 0)
    rw [Submodule.mem_bot, sub_eq_zero] at hz
    have h1 := congr_arg Prod.fst hz
    simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_one] at h1
    rw [mul_assoc, neg_mul, inv_mul_cancel₀ ha, mul_neg_one, neg_add_cancel] at h1
    exact zero_ne_one h1
  have hb0 : b = 0 := by
    by_contra hb
    obtain ⟨z, hz⟩ := hab (0, -b⁻¹)
    rw [Submodule.mem_bot, sub_eq_zero] at hz
    have h2 := congr_arg Prod.snd hz
    simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_one] at h2
    rw [mul_assoc, neg_mul, inv_mul_cancel₀ hb, mul_neg_one, neg_add_cancel] at h2
    exact zero_ne_one h2
  rw [ha0, hb0]
  rfl

/-- Dimensional witness comparing `T(top (ℚ × ℚ))` with a single copy of `ℚ[X]/(X^2)`
(`Submission_v3.tex:344` writes `B` as a direct sum of copies of `K[X]/(X^2)` when
`top A ≅ K^r`): for `A = ℚ × ℚ`, `Module.finrank ℚ (TrivExtTopAlg (ℚ × ℚ)) = 4 ≠ 2`, so
`TrivExtTopAlg (ℚ × ℚ)` is a product of two copies rather than a single `ℚ[X]/(X^2)`. -/
theorem counterexample_trivExtTopAlg_not_poly_quot :
    let _ : Algebra ℚ (TrivExtTopAlg (ℚ × ℚ)) := trivExtTopAlgAlgebraOfAlgebra ℚ (ℚ × ℚ)
    Module.finrank ℚ (TrivExtTopAlg (ℚ × ℚ)) = 4 ∧
      IsEmpty (TrivExtTopAlg (ℚ × ℚ) ≃+*
        (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial ℚ)})) ∧
      IsEmpty (TrivExtTopAlg (ℚ × ℚ) ≃ₐ[ℚ]
        (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial ℚ)})) := by
  dsimp only
  let _ : Algebra ℚ (TopAlg (ℚ × ℚ)) := topAlgAlgebraOfAlgebra ℚ (ℚ × ℚ)
  let _ : Algebra ℚ (TrivExtTopAlg (ℚ × ℚ)) := trivExtTopAlgAlgebraOfAlgebra ℚ (ℚ × ℚ)
  let πTop : (ℚ × ℚ) →ₗ[ℚ] TopAlg (ℚ × ℚ) :=
    { toFun := topAlgMkHom (ℚ × ℚ)
      map_add' := map_add _
      map_smul' := fun q p ↦ by
        rw [RingHom.id_apply]
        change topAlgMkHom (ℚ × ℚ) (q • p) = q • topAlgMkHom (ℚ × ℚ) p
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        rfl }
  have hπTop_inj : Function.Injective πTop :=
    (injective_iff_map_eq_zero πTop).mpr fun p hp ↦ by
      have hp' : p ∈ Ring.jacobson (ℚ × ℚ) := (topAlgMkHom_eq_zero_iff (ℚ × ℚ)).mp hp
      rw [ring_jacobson_rat_prod, Submodule.mem_bot] at hp'
      exact hp'
  have eTop : (ℚ × ℚ) ≃ₗ[ℚ] TopAlg (ℚ × ℚ) :=
    LinearEquiv.ofBijective πTop ⟨hπTop_inj, topAlgMkHom_surjective (ℚ × ℚ)⟩
  have _ : Module.Finite ℚ (TopAlg (ℚ × ℚ)) := Module.Finite.equiv eTop
  have eTriv : TrivExtTopAlg (ℚ × ℚ) ≃ₗ[ℚ] TopAlg (ℚ × ℚ) × TopAlg (ℚ × ℚ) :=
    { toFun := fun b ↦ (b.fst, b.snd)
      invFun := fun p ↦ TrivExtTopAlg.inl p.1 + TrivExtTopAlg.inr p.2
      left_inv := fun _ ↦ by apply TrivExtTopAlg.ext' <;> simp
      right_inv := fun _ ↦ by apply Prod.ext <;> simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r b ↦ by
        rw [RingHom.id_apply]
        apply Prod.ext
        · change (algebraMap ℚ (TrivExtTopAlg (ℚ × ℚ)) r * b).fst = r • b.fst
          simp only [TrivExtTopAlg.mul_fst]
          exact (Algebra.smul_def r b.fst).symm
        · change (algebraMap ℚ (TrivExtTopAlg (ℚ × ℚ)) r * b).snd = r • b.snd
          simp only [TrivExtTopAlg.mul_snd]
          have h0 : (algebraMap ℚ (TrivExtTopAlg (ℚ × ℚ)) r).snd = 0 := rfl
          rw [h0, zero_mul, add_zero]
          exact (Algebra.smul_def r b.snd).symm }
  have hfinTop : Module.finrank ℚ (TopAlg (ℚ × ℚ)) = 2 := by
    rw [← eTop.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hfinTriv : Module.finrank ℚ (TrivExtTopAlg (ℚ × ℚ)) = 4 := by
    rw [eTriv.finrank_eq, Module.finrank_prod, hfinTop]
  have hfinPoly : Module.finrank ℚ
      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial ℚ)}) = 2 := by
    rw [finrank_quotient_span_eq_natDegree, Polynomial.natDegree_X_pow]
  have hnot_ring : IsEmpty (TrivExtTopAlg (ℚ × ℚ) ≃+*
      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial ℚ)})) :=
    ⟨fun e ↦ by
      have hmap : e.toRingHom.comp (algebraMap ℚ (TrivExtTopAlg (ℚ × ℚ))) =
          algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial ℚ)}) :=
        Subsingleton.elim _ _
      let eLin : TrivExtTopAlg (ℚ × ℚ) ≃ₗ[ℚ]
          (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial ℚ)}) :=
        { toFun := e
          invFun := e.symm
          left_inv := e.left_inv
          right_inv := e.right_inv
          map_add' := e.map_add
          map_smul' := fun q x ↦ by
            rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
            change e.toRingHom (algebraMap ℚ (TrivExtTopAlg (ℚ × ℚ)) q) * e x = _
            rw [← RingHom.comp_apply, hmap] }
      have heq := eLin.finrank_eq
      rw [hfinTriv, hfinPoly] at heq
      omega⟩
  exact ⟨hfinTriv, hnot_ring, ⟨fun e ↦ hnot_ring.false e.toRingEquiv⟩⟩

end TrivExtPolyCounterexample

/-! ### 4. Counterexample for Section 4 Simple Tensor Splitting (`Submission_v3.tex:494-496`) -/

section Sec4Counterexample

private structure QuadSimpleMod where
  val : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)

private noncomputable instance instAddCommGroupQuadSimpleMod : AddCommGroup QuadSimpleMod where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := congr_arg QuadSimpleMod.mk (add_assoc x.val y.val z.val)
  zero_add x := congr_arg QuadSimpleMod.mk (zero_add x.val)
  add_zero x := congr_arg QuadSimpleMod.mk (add_zero x.val)
  nsmul_zero x := congr_arg QuadSimpleMod.mk (zero_nsmul x.val)
  nsmul_succ n x := congr_arg QuadSimpleMod.mk (succ_nsmul x.val n)
  sub_eq_add_neg x y := congr_arg QuadSimpleMod.mk (sub_eq_add_neg x.val y.val)
  zsmul_zero' x := congr_arg QuadSimpleMod.mk (zero_zsmul x.val)
  zsmul_succ' n x := congr_arg QuadSimpleMod.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congr_arg QuadSimpleMod.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congr_arg QuadSimpleMod.mk (neg_add_cancel x.val)
  add_comm x y := congr_arg QuadSimpleMod.mk (add_comm x.val y.val)

private noncomputable instance instModuleQuadSimpleMod :
    let F := AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)
    Module (F ⊗[ℚ] F)ᵐᵒᵖ QuadSimpleMod where
  smul r x := ⟨x.val * Algebra.TensorProduct.lmul' ℚ (unop r)⟩
  one_smul x := congr_arg QuadSimpleMod.mk (by simp)
  mul_smul r₁ r₂ x := congr_arg QuadSimpleMod.mk (by
    change x.val * Algebra.TensorProduct.lmul' ℚ (unop (r₁ * r₂)) =
      (x.val * Algebra.TensorProduct.lmul' ℚ (unop r₂)) *
        Algebra.TensorProduct.lmul' ℚ (unop r₁)
    rw [unop_mul, map_mul, mul_assoc])
  smul_zero r := congr_arg QuadSimpleMod.mk (zero_mul _)
  smul_add r x y := congr_arg QuadSimpleMod.mk (add_mul _ _ _)
  add_smul r₁ r₂ x := congr_arg QuadSimpleMod.mk (by
    change x.val * Algebra.TensorProduct.lmul' ℚ (unop (r₁ + r₂)) =
      x.val * Algebra.TensorProduct.lmul' ℚ (unop r₁) +
        x.val * Algebra.TensorProduct.lmul' ℚ (unop r₂)
    rw [MulOpposite.unop_add, map_add, mul_add])
  zero_smul x := congr_arg QuadSimpleMod.mk (by simp)

private noncomputable instance instModuleRatQuadSimpleMod : Module ℚ QuadSimpleMod where
  smul q x := ⟨algebraMap ℚ (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) q * x.val⟩
  one_smul x := congr_arg QuadSimpleMod.mk (by rw [map_one, one_mul])
  mul_smul q₁ q₂ x := congr_arg QuadSimpleMod.mk (by
    change algebraMap ℚ (AdjoinRoot _) (q₁ * q₂) * x.val =
      algebraMap ℚ (AdjoinRoot _) q₁ * (algebraMap ℚ (AdjoinRoot _) q₂ * x.val)
    rw [map_mul, mul_assoc])
  smul_zero q := congr_arg QuadSimpleMod.mk (mul_zero _)
  smul_add q x y := congr_arg QuadSimpleMod.mk (mul_add _ _ _)
  add_smul q₁ q₂ x := congr_arg QuadSimpleMod.mk (by
    change algebraMap ℚ (AdjoinRoot _) (q₁ + q₂) * x.val =
      algebraMap ℚ (AdjoinRoot _) q₁ * x.val + algebraMap ℚ (AdjoinRoot _) q₂ * x.val
    rw [map_add, add_mul])
  zero_smul x := congr_arg QuadSimpleMod.mk (by rw [map_zero, zero_mul])

/-- Hypothesis-necessity witness for `[IsAlgClosed K]` in Section 4 simple tensor splitting
(`Submission_v3.tex:494-496`): for `K = ℚ` and
`F = AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)`, `F` is a finite-dimensional `ℚ`-field with
`Findim Fᵒᵖ = 0 < ∞` and `gldim F = 0 < ∞`, yet the 2-dimensional simple `(F ⊗[ℚ] F)ᵐᵒᵖ`-module
`F` cannot be `(F ⊗[ℚ] F)ᵐᵒᵖ`-linearly equivalent to `S ⊗[ℚ] T` for any simple `Fᵐᵒᵖ`-modules
`S` and `T` (every such `S ⊗[ℚ] T` has `ℚ`-dimension `4`). -/
theorem counterexample_tensor_simple_splitting :
    let p : Polynomial ℚ := Polynomial.X ^ 2 + 1
    let F := AdjoinRoot p
    Module.Finite ℚ F ∧
      FindimLeft.{0, 0} F = (0 : ℕ) ∧
      gldimRight.{0, 0} F = (0 : ℕ) ∧
      (∃ (W : Type) (_ : AddCommGroup W) (_ : Module (F ⊗[ℚ] F)ᵐᵒᵖ W)
        (_ : IsSimpleModule (F ⊗[ℚ] F)ᵐᵒᵖ W),
        ¬ ∃ (S : Type) (_ : AddCommGroup S) (_ : Module Fᵐᵒᵖ S) (_ : Module ℚ S)
          (_ : IsScalarTower ℚ Fᵐᵒᵖ S) (_ : IsSimpleModule Fᵐᵒᵖ S)
          (T : Type) (_ : AddCommGroup T) (_ : Module Fᵐᵒᵖ T) (_ : Module ℚ T)
          (_ : IsScalarTower ℚ Fᵐᵒᵖ T) (_ : IsSimpleModule Fᵐᵒᵖ T),
          Nonempty (let _ := moduleTensorRight ℚ F F S T
            W ≃ₗ[(F ⊗[ℚ] F)ᵐᵒᵖ] (S ⊗[ℚ] T))) := by
  let p : Polynomial ℚ := Polynomial.X ^ 2 + 1
  have hp_deg : p.natDegree = 2 := by
    have hlt : (1 : Polynomial ℚ).natDegree < (Polynomial.X ^ 2 : Polynomial ℚ).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      omega
    dsimp only [p]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hp_irr : Irreducible p :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      fun q hq ↦ by
        rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hq
        have hpos : (0 : ℚ) < q ^ 2 + 1 := by positivity
        exact hpos.ne' hq
  have : Fact (Irreducible p) := ⟨hp_irr⟩
  let F := AdjoinRoot p
  have hp_monic : p.Monic := by
    have hlt : (1 : Polynomial ℚ).degree < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      norm_num
    exact (Polynomial.monic_X_pow 2).add_of_left hlt
  have _ : Module.Finite ℚ F := hp_monic.finite_adjoinRoot
  have _ : IsSemiprimaryRing Fᵐᵒᵖ := isSemiprimaryRing_op_of_artinAlg ℚ F
  have ⟨hgF, _, _, hfinF⟩ := finiteField_invariants_eq_zero F
  have hF_finrank : Module.finrank ℚ F = 2 := by
    change Module.finrank ℚ (AdjoinRoot p) = 2
    rw [show Module.finrank ℚ (AdjoinRoot p) = p.natDegree from
      (AdjoinRoot.powerBasis hp_irr.ne_zero).finrank]
    exact hp_deg
  have hW_simple : IsSimpleModule (F ⊗[ℚ] F)ᵐᵒᵖ QuadSimpleMod :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ by
        have h1 : (⟨1⟩ : QuadSimpleMod) ∈ (⊥ : Submodule (F ⊗[ℚ] F)ᵐᵒᵖ QuadSimpleMod) :=
          h ▸ trivial
        exact one_ne_zero (congr_arg QuadSimpleMod.val ((Submodule.mem_bot _).mp h1))⟩
      eq_bot_or_eq_top := fun N ↦ by
        by_cases hne : ∃ w ∈ N, w ≠ (0 : QuadSimpleMod)
        · rcases hne with ⟨w, hw, hw0⟩
          right
          rw [eq_top_iff]
          intro y _
          have hwval : w.val ≠ 0 := fun h ↦ hw0 (congr_arg QuadSimpleMod.mk h)
          have hact : (op ((1 : F) ⊗ₜ[ℚ] (w.val⁻¹ * y.val)) : (F ⊗[ℚ] F)ᵐᵒᵖ) • w = y := by
            apply congr_arg QuadSimpleMod.mk
            change w.val * Algebra.TensorProduct.lmul' ℚ ((1 : F) ⊗ₜ[ℚ] (w.val⁻¹ * y.val)) = y.val
            rw [Algebra.TensorProduct.lmul'_apply_tmul, one_mul, ← mul_assoc,
              mul_inv_cancel₀ hwval, one_mul]
          exact hact ▸ N.smul_mem _ hw
        · left
          rw [eq_bot_iff]
          intro w hw
          by_contra hw0
          exact hne ⟨w, hw, hw0⟩ }
  have hsimple_finrank : ∀ (S : Type) [AddCommGroup S] [Module Fᵐᵒᵖ S] [Module ℚ S]
      [IsScalarTower ℚ Fᵐᵒᵖ S] [IsSimpleModule Fᵐᵒᵖ S], Module.finrank ℚ S = 2 := by
    intro S _ _ _ _ hS_simple
    have _ : Nontrivial S := hS_simple.nontrivial
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
    let f : Fᵐᵒᵖ →ₗ[Fᵐᵒᵖ] S :=
      { toFun := fun x ↦ x • s₀
        map_add' := fun x y ↦ add_smul x y s₀
        map_smul' := fun r x ↦ mul_smul r x s₀ }
    have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
      by_contra hx0
      have hs0' : s₀ = 0 := by
        calc s₀ = (1 : Fᵐᵒᵖ) • s₀ := (one_smul Fᵐᵒᵖ s₀).symm
          _ = (x⁻¹ * x) • s₀ := by rw [inv_mul_cancel₀ hx0]
          _ = x⁻¹ • (x • s₀) := mul_smul x⁻¹ x s₀
          _ = x⁻¹ • f x := rfl
          _ = x⁻¹ • 0 := by rw [hx]
          _ = 0 := smul_zero x⁻¹
      exact hs₀ hs0'
    have hf_range : LinearMap.range f = ⊤ :=
      (hS_simple.eq_bot_or_eq_top (LinearMap.range f)).resolve_left fun hbot ↦ hs₀ (by
        have hmem : s₀ ∈ (⊥ : Submodule Fᵐᵒᵖ S) := hbot ▸ ⟨1, one_smul Fᵐᵒᵖ s₀⟩
        exact (Submodule.mem_bot _).mp hmem)
    let eFS : Fᵐᵒᵖ ≃ₗ[Fᵐᵒᵖ] S := LinearEquiv.ofBijective f
      ⟨hf_inj, LinearMap.range_eq_top.mp hf_range⟩
    let eQS : F ≃ₗ[ℚ] S :=
      { toFun := fun x ↦ eFS (op x)
        invFun := fun s ↦ unop (eFS.symm s)
        left_inv := fun x ↦ by
          change unop (eFS.symm (eFS (op x))) = x
          rw [eFS.symm_apply_apply]
          rfl
        right_inv := fun s ↦ eFS.apply_symm_apply s
        map_add' := fun x y ↦ by rw [MulOpposite.op_add, eFS.map_add]
        map_smul' := fun q x ↦ by
          rw [RingHom.id_apply]
          change ((op (q • x) : Fᵐᵒᵖ)) • s₀ = q • ((op x : Fᵐᵒᵖ) • s₀)
          rw [MulOpposite.op_smul, smul_assoc] }
    rw [← eQS.finrank_eq, hF_finrank]
  refine ⟨inferInstance, hfinF, hgF, QuadSimpleMod, inferInstance, inferInstance, hW_simple, ?_⟩
  rintro ⟨S, _, _, _, _, hS_simp, T, _, _, _, _, hT_simp, ⟨φ⟩⟩
  let _ : Module (F ⊗[ℚ] F)ᵐᵒᵖ (S ⊗[ℚ] T) := moduleTensorRight ℚ F F S T
  have eWF : QuadSimpleMod ≃ₗ[ℚ] F :=
    { toFun := QuadSimpleMod.val
      invFun := QuadSimpleMod.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun q x ↦ by
        rw [RingHom.id_apply]
        exact (Algebra.smul_def q x.val).symm }
  have hfinW : Module.finrank ℚ QuadSimpleMod = 2 := by
    rw [eWF.finrank_eq, hF_finrank]
  have hsmul_W : ∀ (q : ℚ) (w : QuadSimpleMod),
      q • w = (op (algebraMap ℚ (F ⊗[ℚ] F) q) : (F ⊗[ℚ] F)ᵐᵒᵖ) • w := fun q w ↦ by
    apply congr_arg QuadSimpleMod.mk
    change algebraMap ℚ F q * w.val =
      w.val * Algebra.TensorProduct.lmul' ℚ (unop (op (algebraMap ℚ (F ⊗[ℚ] F) q)))
    rw [unop_op, Algebra.algebraMap_eq_smul_one (A := F ⊗[ℚ] F), map_smul, map_one,
      ← Algebra.algebraMap_eq_smul_one, mul_comm]
  have hsmul_ST : ∀ (q : ℚ) (z : S ⊗[ℚ] T),
      (op (algebraMap ℚ (F ⊗[ℚ] F) q) : (F ⊗[ℚ] F)ᵐᵒᵖ) • z = q • z := fun q z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul s t =>
      rw [Algebra.algebraMap_eq_smul_one, show (1 : F ⊗[ℚ] F) = (1 : F) ⊗ₜ[ℚ] (1 : F) from rfl,
        TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one,
        moduleTensorRight_smul_tmul, op_one, one_smul, Algebra.algebraMap_eq_smul_one,
        op_smul, op_one, smul_assoc, one_smul, TensorProduct.smul_tmul']
    | add z₁ z₂ ih₁ ih₂ => rw [smul_add, ih₁, ih₂, smul_add]
  let eWST : QuadSimpleMod ≃ₗ[ℚ] (S ⊗[ℚ] T) :=
    { toFun := φ
      invFun := φ.symm
      left_inv := φ.left_inv
      right_inv := φ.right_inv
      map_add' := φ.map_add
      map_smul' := fun q w ↦ by
        rw [RingHom.id_apply, hsmul_W q w, φ.map_smul, hsmul_ST q (φ w)] }
  have hfinST : Module.finrank ℚ (S ⊗[ℚ] T) = 4 := by
    rw [Module.finrank_tensorProduct, hsimple_finrank S, hsimple_finrank T]
  have heq := eWST.finrank_eq
  rw [hfinW, hfinST] at heq
  omega

end Sec4Counterexample

end Papers.arxiv_2406_00253
