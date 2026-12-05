module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Ana-Maria Radu,
   "Lagrangian extensions and left symmetric structures on the four-dimensional real Lie
   superalgebras", arXiv:2410.01520, https://arxiv.org/abs/2410.01520. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.LagrangianExtension
public import Papers.arxiv_2410_01520.QuasiFrobenius22
public import Papers.arxiv_2410_01520.QuasiFrobenius3113
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiled Source Discrepancy Counterexamples (`arXiv:2410.01520`)

This module formalizes explicit counterexamples and corrections for the eleven compiled source
discrepancies identified in `main2.tex` of Bouarroudj–Radu
(`arXiv:2410.01520`):

1. Section 2.2 (`main2.tex:324`): sign in the quasi-Frobenius-to-LSSA formula.
2. Section 3.2 (`main2.tex:449–469`): omission of the torsion-free hypothesis in Lemma
   `condalphabeta` and Theorem `Tstar`.
3. Section 3.2 (`main2.tex:476`): swapped arguments in the quotient connection Eq. (5.5).
4. Table `tab:NLQF` (`main2.tex:830`): listing of `D^6` among algebras without Lagrangian ideals.
5. Table 1 & Section 4 (`main2.tex:566, 1558, 1649`): `D^9_{0, q}` and `D^7_{p, -1}` loci.
6. Table 2 (`main2.tex:1750`) & Section 4 (`main2.tex:644`): sign in the even form of
   `(D^{10}_0)^2`.
7. Table 3 (`main2.tex:1838`) & Section 4 (`main2.tex:690`): printed bracket and parameter for
   `D^2_{-1}` versus `D^2_1`.
8. Table 4 (`main2.tex:1912`) vs Section 4 (`main2.tex:702`) and `tab:NHQF` (`main2.tex:814`):
   `D^{12}`.
9. Table 4 (`main2.tex:1937`) & Section 4 (`main2.tex:708`): `D^{14}_{p, 0}` locus.
10. Table 5 (`main2.tex:1988`): `e₄* ∧ e₄*` coefficient in the form for `(D^3_{-1/2, -1/2})`.
11. Appendix Table 8 (`main2.tex:2112, 2125, 2149, 2153`): degenerate printed forms for
    `C^1_{1/2} ⊕ ℝ^{0|1}` and `C^2_{-1} ⊕ ℝ^{1|0}`, and quasi-Frobenius forms for
    `C^5_0 ⊕ ℝ^{1|0}` and `C^5_0 ⊕ ℝ^{0|1}`.

Every counterexample is constructed on genuine domain Lie superalgebras under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra

/-! ### Private super-wedge and subspace helpers -/

private theorem koszulSign_zsmul_real_err (i j : ZMod 2) (r : ℝ) :
    (koszulSign i j • r : ℝ) = ((koszulSign i j : ℤ) : ℝ) * r := by
  rw [koszulSign_smul_eq_ite, coe_koszulSign]; split_ifs <;> simp

private theorem isHomogeneousDual_proj_err (p : Fin 4 → ZMod 2) (i : Fin 4) :
    LieSuperalgebra.IsHomogeneousDual (coordGrading p) (p i)
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) :=
  LieSuperalgebra.isHomogeneousDual_iff.mpr fun _ _ hx hne ↦
    (mem_coordGrading_iff.mp hx) i hne.symm

private def wErr (p : Fin 4 → ZMod 2) (i j : Fin 4) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  LieSuperalgebra.superWedge (coordGrading p) (p i) (p j)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j)

private theorem wErr_apply (p : Fin 4 → ZMod 2) (i j : Fin 4) (x y : Fin 4 → ℝ) :
    wErr p i j x y = ((koszulSign (p i) (p j) : ℤ) : ℝ) * (x i * y j) - x j * y i := by
  rw [wErr, LieSuperalgebra.superWedge_apply_of_isHomogeneousDual _
    (isHomogeneousDual_proj_err p i) (isHomogeneousDual_proj_err p j),
    LinearMap.proj_apply, LinearMap.proj_apply, LinearMap.proj_apply, LinearMap.proj_apply,
    koszulSign_zsmul_real_err]

private theorem mem_span_pair_iff {u w : Fin 4 → ℝ} {a b : Fin 4}
    (hu : u a = 0 ∧ u b = 0) (hw : w a = 0 ∧ w b = 0)
    (hgen : ∀ v : Fin 4 → ℝ, v a = 0 → v b = 0 → ∃ r s : ℝ, v = r • u + s • w)
    (v : Fin 4 → ℝ) :
    v ∈ Submodule.span ℝ ({u, w} : Set (Fin 4 → ℝ)) ↔ v a = 0 ∧ v b = 0 := by
  constructor
  · intro hv
    refine Submodule.span_induction
      (p := fun x _ ↦ x a = 0 ∧ x b = 0)
      (fun _ hx ↦ by
        rcases hx with rfl | rfl
        · exact hu
        · exact hw) ⟨rfl, rfl⟩
      (fun x y _ _ hx hy ↦ ⟨by rw [add4_apply, hx.1, hy.1, add_zero],
        by rw [add4_apply, hx.2, hy.2, add_zero]⟩)
      (fun r x _ hx ↦ ⟨by rw [smul4_apply, hx.1, mul_zero],
        by rw [smul4_apply, hx.2, mul_zero]⟩) hv
  · rintro ⟨ha, hb⟩
    obtain ⟨r, s, rfl⟩ := hgen v ha hb
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem mem_span_e2_e3_iff (v : Fin 4 → ℝ) :
    v ∈ Submodule.span ℝ ({e2, e3} : Set (Fin 4 → ℝ)) ↔ v 0 = 0 ∧ v 3 = 0 :=
  mem_span_pair_iff ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ (fun w h0 h3 ↦
    ⟨w 1, w 2, funext fun k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp [e2_apply, e3_apply, h0, h3]⟩) v

private theorem mem_span_e1_e4_iff (v : Fin 4 → ℝ) :
    v ∈ Submodule.span ℝ ({e1, e4} : Set (Fin 4 → ℝ)) ↔ v 1 = 0 ∧ v 2 = 0 :=
  mem_span_pair_iff ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ (fun w h1 h2 ↦
    ⟨w 0, w 3, funext fun k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp [e1_apply, e4_apply, h1, h2]⟩) v

private theorem mem_span_e3_e4_iff (v : Fin 4 → ℝ) :
    v ∈ Submodule.span ℝ ({e3, e4} : Set (Fin 4 → ℝ)) ↔ v 0 = 0 ∧ v 1 = 0 :=
  mem_span_pair_iff ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ (fun w h0 h1 ↦
    ⟨w 2, w 3, funext fun k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp [e3_apply, e4_apply, h0, h1]⟩) v

private theorem isStrongPolarization_D5 :
    let _ := lsaD5
    LieSuperalgebra.IsStrongPolarization grading22 omegaD5
      (Submodule.span ℝ ({e2, e3} : Set (Fin 4 → ℝ)))
      (Submodule.span ℝ ({e1, e4} : Set (Fin 4 → ℝ))) := by
  let _ := lsaD5
  rw [LieSuperalgebra.isStrongPolarization_iff, LieSuperalgebra.isLagrangianIdeal_iff,
    LieSuperalgebra.isGradedIdeal_iff', LieSuperalgebra.isLagrangianSubmodule_iff,
    LieSuperalgebra.isLagrangianSubmodule_iff]
  refine ⟨⟨⟨fun i v hv ↦ ?_, fun x a ha ↦ ?_⟩, ?_⟩, fun i v hv ↦ ?_, ?_, ?_⟩
  · rw [mem_span_e2_e3_iff] at hv ⊢
    simp only [proj_coordGrading_apply, par22_zero, par22_three, hv.1, hv.2, ite_self, and_self]
  · rw [mem_span_e2_e3_iff] at ha ⊢
    simp only [lsaD5_bracket_apply, vec4_zero, vec4_three, ha.1, ha.2, mul_zero,
      sub_self, and_self]
  · ext v
    rw [LieSuperalgebra.mem_superOrtho_iff, mem_span_e2_e3_iff]
    constructor
    · intro hv
      have h2 := hv e2 (Submodule.subset_span (Set.mem_insert _ _))
      have h3 := hv e3 (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      simp only [omegaD5_apply, e2_apply, e3_apply] at h2 h3
      norm_num at h2 h3
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h3⟩ x hx
      obtain ⟨hx0, hx3⟩ := (mem_span_e2_e3_iff x).mp hx
      simp only [omegaD5_apply, h0, h3, hx0, hx3]
      ring
  · rw [mem_span_e1_e4_iff] at hv ⊢
    simp only [proj_coordGrading_apply, par22_one, par22_two, hv.1, hv.2, ite_self, and_self]
  · ext v
    rw [LieSuperalgebra.mem_superOrtho_iff, mem_span_e1_e4_iff]
    constructor
    · intro hv
      have h1 := hv e1 (Submodule.subset_span (Set.mem_insert _ _))
      have h4 := hv e4 (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      simp only [omegaD5_apply, e1_apply, e4_apply] at h1 h4
      norm_num at h1 h4
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩ x hx
      obtain ⟨hx1, hx2⟩ := (mem_span_e1_e4_iff x).mp hx
      simp only [omegaD5_apply, h1, h2, hx1, hx2]
      ring
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · ext v
      simp only [Submodule.mem_inf, mem_span_e2_e3_iff, mem_span_e1_e4_iff, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨h0, h3⟩, ⟨h1, h2⟩⟩
        funext k
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;> assumption
      · rintro rfl; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · ext v
      simp only [Submodule.mem_sup, mem_span_e2_e3_iff, mem_span_e1_e4_iff, Submodule.mem_top,
        iff_true]
      refine ⟨vec4 0 (v 1) (v 2) 0, ⟨rfl, rfl⟩, vec4 (v 0) 0 0 (v 3), ⟨rfl, rfl⟩, ?_⟩
      funext k
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp [vec4_zero, vec4_one, vec4_two, vec4_three]

/-! ### Erratum 1: Quasi-Frobenius to LSSA sign (`main2.tex:324`, Section 2.2) -/

/-- Counterexample to the sign in the quasi-Frobenius-to-LSSA formula (`main2.tex:324`,
Section 2.2): on the periplectic quasi-Frobenius Lie superalgebra `(D^5, omegaD5)`, the product
`mul = -(qfConnection grading22 omegaD5 ...)` satisfies the printed relation
`ω(x · y, z) = +(-1)^{|x||y|} ω(y, [x, z])` for all homogeneous `x, y` and all `z`, yet its
supercommutator is `-[x, y]` rather than `[x, y]`, so `mul` is not a compatible LSSA structure on
`D^5`. -/
theorem erratum_qf_lssa_sign_fails :
    let _ := lsaD5
    let mul :=
      -(LieSuperalgebra.qfConnection grading22 omegaD5
        isPeriplecticQF_D5.isPeriplectic.nondegenerate)
    (∀ (i j : ZMod 2) (x y z : Fin 4 → ℝ),
      x ∈ grading22 i → y ∈ grading22 j →
        omegaD5 (mul x y) z = koszulSign i j • omegaD5 y (lsaD5.bracket x z)) ∧
      ¬ IsCompatibleLSSA grading22 mul := by
  let _ := lsaD5
  let qf := LieSuperalgebra.qfConnection grading22 omegaD5
    isPeriplecticQF_D5.isPeriplectic.nondegenerate
  let mul := -qf
  refine ⟨fun i j x y z hx hy ↦ ?_, fun hcompat ↦ ?_⟩
  · have hneg : mul x y = -(qf x y) := rfl
    rw [hneg, map_neg, LinearMap.neg_apply,
      LieSuperalgebra.apply_qfConnection_of_mem grading22 omegaD5
        isPeriplecticQF_D5.isPeriplectic.nondegenerate z hx hy, neg_neg]
  · have htf_mul := (LieSuperalgebra.isTorsionFree_iff grading22).mp
      ((LieSuperalgebra.isTorsionFreeFlat_iff_isCompatibleLSSA grading22).mpr
        hcompat).isTorsionFree 0 1 e1 e3 e1_mem_grading22 e3_mem_grading22
    have htf_qf := (LieSuperalgebra.isTorsionFree_iff grading22).mp
      (LieSuperalgebra.isTorsionFree_qfConnection grading22 isPeriplecticQF_D5.isQuasiFrobenius)
      0 1 e1 e3 e1_mem_grading22 e3_mem_grading22
    have h1 : mul e1 e3 = -(qf e1 e3) := rfl
    have h2 : mul e3 e1 = -(qf e3 e1) := rfl
    rw [h1, h2, koszulSign_zero_left, one_smul] at htf_mul
    rw [koszulSign_zero_left, one_smul] at htf_qf
    have hbr : -(lsaD5.bracket e1 e3) = lsaD5.bracket e1 e3 := by
      calc -(lsaD5.bracket e1 e3) = -(qf e1 e3 - qf e3 e1) := by rw [htf_qf]
        _ = -qf e1 e3 - -qf e3 e1 := by abel
        _ = lsaD5.bracket e1 e3 := htf_mul
    have hcoord := congrFun hbr 2
    simp only [neg4_apply, lsaD5_bracket_apply, vec4_two, e1_apply, e3_apply] at hcoord
    norm_num at hcoord

/-! ### Erratum 2: Missing torsion-free hypothesis in Theorem `Tstar` (`main2.tex:468`) -/

/-- Counterexample showing that Lemma `condalphabeta` (`main2.tex:449`) and Theorem `Tstar`
(`main2.tex:468`) require the connection `∇` to be torsion-free as well as flat: on the
two-dimensional non-abelian real Lie algebra `Al` (`ℝ × ℝ` with `affineLieRing ℝ`), the zero
connection `conn = 0` is a flat connection (not torsion-free) and `α = 0` is a cyclic `2`-cocycle,
yet the canonical even form `tStarForm` on the resulting `T*`-extension is not closed. -/
theorem erratum_tStar_requires_torsion_free :
    let _ := LieSuperalgebra.affineLieRing ℝ
    let _ := LieSuperalgebra.affineLieAlgebra ℝ
    let _ := LieSuperalgebra.ofLieAlgebra ℝ (ℝ × ℝ)
    let ℋ := purelyEvenGrading ℝ (ℝ × ℝ)
    let conn : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := 0
    let α : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] Module.Dual ℝ (ℝ × ℝ) := 0
    ∃ (hconn : LieSuperalgebra.IsConnection ℋ conn)
      (hflat : LieSuperalgebra.IsFlat ℋ conn)
      (hcoc : LieSuperalgebra.IsSuperTwoCocycle ℋ (LieSuperalgebra.dualGrading ℋ)
        (LieSuperalgebra.dualConnRep ℋ conn) α),
      ¬ LieSuperalgebra.IsTorsionFree ℋ conn ∧
        LieSuperalgebra.IsCyclicTwoCocycle ℋ α ∧
        ¬ (let _ := LieSuperalgebra.tStarLieSuperalgebra ℋ conn α hconn hflat hcoc
          LieSuperalgebra.IsClosedSuperForm (LieSuperalgebra.tStarGrading ℋ)
            (LieSuperalgebra.tStarForm ℋ)) := by
  let _ := LieSuperalgebra.affineLieRing ℝ
  let _ := LieSuperalgebra.affineLieAlgebra ℝ
  let _ := LieSuperalgebra.ofLieAlgebra ℝ (ℝ × ℝ)
  let ℋ := purelyEvenGrading ℝ (ℝ × ℝ)
  let conn : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := 0
  let α : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] Module.Dual ℝ (ℝ × ℝ) := 0
  have hconn : LieSuperalgebra.IsConnection ℋ conn := LieSuperalgebra.IsConnection.zero ℋ
  have hflat : LieSuperalgebra.IsFlat ℋ conn :=
    (LieSuperalgebra.isFlat_iff ℋ).mpr fun _ _ _ _ _ _ _ ↦ by simp [conn]
  have hcoc : LieSuperalgebra.IsSuperTwoCocycle ℋ (LieSuperalgebra.dualGrading ℋ)
      (LieSuperalgebra.dualConnRep ℋ conn) α :=
    LieSuperalgebra.isSuperTwoCocycle_zero ℋ (LieSuperalgebra.dualGrading ℋ)
      (LieSuperalgebra.dualConnRep ℋ conn)
  refine ⟨hconn, hflat, hcoc, ?_, LieSuperalgebra.isCyclicTwoCocycle_zero ℋ, ?_⟩
  · intro htf
    have h0 := (LieSuperalgebra.isTorsionFree_iff ℋ).mp htf 0 0 (1, 0) (0, 1)
      (mem_purelyEvenGrading_zero ℝ (ℝ × ℝ) (1, 0))
      (mem_purelyEvenGrading_zero ℝ (ℝ × ℝ) (0, 1))
    have hsnd := congrArg Prod.snd h0
    simp only [LinearMap.zero_apply, smul_zero, sub_self, Prod.snd_zero] at hsnd
    change (0 : ℝ) = (1 : ℝ) * 1 - 0 * 0 at hsnd
    norm_num at hsnd
  · let _ := LieSuperalgebra.tStarLieSuperalgebra ℋ conn α hconn hflat hcoc
    intro hcl
    let ξ : Module.Dual ℝ (ℝ × ℝ) := LinearMap.snd ℝ ℝ ℝ
    have hξ : ξ ∈ LieSuperalgebra.dualGrading ℋ 0 :=
      LieSuperalgebra.mem_dualGrading_iff.mpr <|
        LieSuperalgebra.isHomogeneousDual_iff.mpr fun j v hv hne ↦ by
          rcases eq_zero_or_eq_one j with rfl | rfl
          · exact absurd rfl hne
          · rw [(mem_purelyEvenGrading_one_iff ℝ (ℝ × ℝ)).mp hv, map_zero]
    let x : (ℝ × ℝ) × Module.Dual ℝ (ℝ × ℝ) := ((0, 0), ξ)
    let y : (ℝ × ℝ) × Module.Dual ℝ (ℝ × ℝ) := ((1, 0), 0)
    let z : (ℝ × ℝ) × Module.Dual ℝ (ℝ × ℝ) := ((0, 1), 0)
    have hx : x ∈ LieSuperalgebra.tStarGrading ℋ 0 :=
      LieSuperalgebra.mem_tStarGrading_iff.mpr ⟨mem_purelyEvenGrading_zero ℝ (ℝ × ℝ) (0, 0), hξ⟩
    have hy : y ∈ LieSuperalgebra.tStarGrading ℋ 0 :=
      LieSuperalgebra.mem_tStarGrading_iff.mpr
        ⟨mem_purelyEvenGrading_zero ℝ (ℝ × ℝ) (1, 0), zero_mem _⟩
    have hz : z ∈ LieSuperalgebra.tStarGrading ℋ 0 :=
      LieSuperalgebra.mem_tStarGrading_iff.mpr
        ⟨mem_purelyEvenGrading_zero ℝ (ℝ × ℝ) (0, 1), zero_mem _⟩
    have heval := (LieSuperalgebra.isClosedSuperForm_iff _).mp hcl 0 0 0 x y z hx hy hz
    have hbr_yz :
        (LieSuperalgebra.tStarLieSuperalgebra ℋ conn α hconn hflat hcoc).bracket y z =
          ((0, 1), 0) := by
      rw [LieSuperalgebra.tStarLieSuperalgebra_bracket_apply_of_mem ℋ conn α hconn hflat hcoc hy hz]
      refine Prod.ext (Prod.ext (by change (0 : ℝ) = 0; rfl)
        (by change (1 : ℝ) * 1 - 0 * 0 = 1; norm_num)) ?_
      simp [y, z, α]
    have hbr_xy :
        (LieSuperalgebra.tStarLieSuperalgebra ℋ conn α hconn hflat hcoc).bracket x y =
          ((0, 0), 0) := by
      rw [LieSuperalgebra.tStarLieSuperalgebra_bracket_apply_of_mem ℋ conn α hconn hflat hcoc hx hy]
      refine Prod.ext (Prod.ext (by change (0 : ℝ) = 0; rfl)
        (by change (0 : ℝ) * 0 - 0 * 1 = 0; norm_num)) ?_
      refine LinearMap.ext fun v ↦ ?_
      simp only [x, y, α, map_zero, LinearMap.zero_apply, zero_sub, add_zero,
        koszulSign_zero_left, one_smul, LinearMap.neg_apply]
      rw [LieSuperalgebra.dualConnRep_apply_of_mem ℋ conn v
        (mem_purelyEvenGrading_zero ℝ (ℝ × ℝ) (1, 0)) hξ]
      simp [conn]
    have hbr_zx :
        (LieSuperalgebra.tStarLieSuperalgebra ℋ conn α hconn hflat hcoc).bracket z x =
          ((0, 0), 0) := by
      rw [LieSuperalgebra.tStarLieSuperalgebra_bracket_apply_of_mem ℋ conn α hconn hflat hcoc hz hx]
      refine Prod.ext (Prod.ext (by change (0 : ℝ) = 0; rfl)
        (by change (0 : ℝ) * 0 - 1 * 0 = 0; norm_num)) ?_
      refine LinearMap.ext fun v ↦ ?_
      simp only [x, z, α, map_zero, LinearMap.zero_apply, smul_zero, sub_zero, add_zero]
      rw [LieSuperalgebra.dualConnRep_apply_of_mem ℋ conn v
        (mem_purelyEvenGrading_zero ℝ (ℝ × ℝ) (0, 1)) hξ]
      simp [conn]
    change koszulSign 0 0 •
        LieSuperalgebra.tStarForm ℋ x
          ((LieSuperalgebra.tStarLieSuperalgebra ℋ conn α hconn hflat hcoc).bracket y z) +
      koszulSign 0 0 •
        LieSuperalgebra.tStarForm ℋ z
          ((LieSuperalgebra.tStarLieSuperalgebra ℋ conn α hconn hflat hcoc).bracket x y) +
      koszulSign 0 0 •
        LieSuperalgebra.tStarForm ℋ y
          ((LieSuperalgebra.tStarLieSuperalgebra ℋ conn α hconn hflat hcoc).bracket z x) = 0
      at heval
    rw [hbr_yz, hbr_xy, hbr_zx, koszulSign_zero_left, one_smul] at heval
    simp [x, y, z, ξ] at heval

/-! ### Erratum 3: Argument swap in quotient connection Eq. (5.5) (`main2.tex:476`) -/

/-- Counterexample to the argument order in Eq. (5.5) (`main2.tex:476`, Section 3.2): on the
strongly polarized periplectic quasi-Frobenius Lie superalgebra `(D^5, omegaD5)` with Lagrangian
ideal `A = Span{e₂, e₃}` and complementary Lagrangian subspace `N = Span{e₁, e₄}`, the bilinear
map `swapped = (quotConnection ...).flip` satisfies the printed formula
`ω_h(∇_u v, a) = -(-1)^{|u||v|} ω_g(u~, [v~, a])`, gives `∇_{e₁} e₄ = -e₄` and `∇_{e₄} e₁ = 0` in
the quotient `D^5 ⧸ A`, and has nonzero torsion `-2 e₄ ≠ 0` (failing torsion-freeness). -/
theorem erratum_quotient_connection_swap_fails :
    let _ := lsaD5
    let A : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ ({e2, e3} : Set (Fin 4 → ℝ))
    let N : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ ({e1, e4} : Set (Fin 4 → ℝ))
    ∃ (hpol : LieSuperalgebra.IsStrongPolarization grading22 omegaD5 A N),
      let hA := hpol.isLagrangianIdeal_left
      let _ := LieSuperalgebra.decompositionQuotGrading grading22
        hA.isGradedIdeal.isGradedSubmodule
      let _ := LieSuperalgebra.quotLieSuperalgebra grading22 hA.isGradedIdeal
      let swapped :=
        (LieSuperalgebra.quotConnection grading22 omegaD5
          isPeriplecticQF_D5.isQuasiFrobenius hA).flip
      (∀ (i j : ZMod 2) (x y : Fin 4 → ℝ) (a : ↥A),
        x ∈ grading22 i → y ∈ grading22 j →
          LieSuperalgebra.quotPairing omegaD5 hA.isLagrangianSubmodule
            (swapped (A.mkQ x) (A.mkQ y)) a =
            -(koszulSign i j • omegaD5 x (lsaD5.bracket y a.1))) ∧
        swapped (A.mkQ e1) (A.mkQ e4) = -(A.mkQ e4) ∧
        swapped (A.mkQ e4) (A.mkQ e1) = 0 ∧
        ¬ LieSuperalgebra.IsTorsionFree (LieSuperalgebra.quotGrading grading22 A) swapped := by
  let _ := lsaD5
  let A : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ ({e2, e3} : Set (Fin 4 → ℝ))
  let N : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ ({e1, e4} : Set (Fin 4 → ℝ))
  refine ⟨isStrongPolarization_D5, ?_⟩
  let hA := isStrongPolarization_D5.isLagrangianIdeal_left
  let _ := LieSuperalgebra.decompositionQuotGrading grading22 hA.isGradedIdeal.isGradedSubmodule
  let _ := LieSuperalgebra.quotLieSuperalgebra grading22 hA.isGradedIdeal
  let qconn :=
    LieSuperalgebra.quotConnection grading22 omegaD5 isPeriplecticQF_D5.isQuasiFrobenius hA
  let swapped := qconn.flip
  have hformula : ∀ (i j : ZMod 2) (x y : Fin 4 → ℝ) (a : ↥A),
      x ∈ grading22 i → y ∈ grading22 j →
        LieSuperalgebra.quotPairing omegaD5 hA.isLagrangianSubmodule
          (swapped (A.mkQ x) (A.mkQ y)) a =
          -(koszulSign i j • omegaD5 x (lsaD5.bracket y a.1)) := by
    intro i j x y a hx hy
    change LieSuperalgebra.quotPairing omegaD5 hA.isLagrangianSubmodule
      (qconn (A.mkQ y) (A.mkQ x)) a = _
    rw [LieSuperalgebra.quotPairing_quotConnection_mkQ grading22 omegaD5
      isPeriplecticQF_D5.isQuasiFrobenius hA a hy hx, koszulSign_comm j i]
  have hqinj : ∀ u v : (Fin 4 → ℝ) ⧸ A,
      (∀ a : ↥A, LieSuperalgebra.quotPairing omegaD5 hA.isLagrangianSubmodule u a =
        LieSuperalgebra.quotPairing omegaD5 hA.isLagrangianSubmodule v a) → u = v := by
    intro u v huv
    rcases A.mkQ_surjective u with ⟨x, rfl⟩
    rcases A.mkQ_surjective v with ⟨y, rfl⟩
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hmem : x - y ∈ LieSuperalgebra.superOrtho omegaD5 A :=
      LieSuperalgebra.mem_superOrtho_iff.mpr fun a ha ↦ by
        have h1 := huv ⟨a, ha⟩
        rw [LieSuperalgebra.quotPairing_mkQ, LieSuperalgebra.quotPairing_mkQ] at h1
        rw [map_sub, LinearMap.sub_apply, h1, sub_self]
    rwa [LieSuperalgebra.isLagrangianSubmodule_iff.mp hA.isLagrangianSubmodule] at hmem
  have h14 : swapped (A.mkQ e1) (A.mkQ e4) = -(A.mkQ e4) := by
    apply hqinj
    intro a
    rw [hformula 0 1 e1 e4 a e1_mem_grading22 e4_mem_grading22, ← map_neg,
      LieSuperalgebra.quotPairing_mkQ, koszulSign_zero_left, one_smul]
    obtain ⟨ha0, ha3⟩ := (mem_span_e2_e3_iff a.1).mp a.2
    simp only [omegaD5_apply, lsaD5_bracket_apply, neg4_apply, e1_apply, e4_apply,
      vec4_zero, vec4_one, vec4_two, vec4_three, ha0, ha3]
    norm_num
  have h41 : swapped (A.mkQ e4) (A.mkQ e1) = 0 := by
    apply hqinj
    intro a
    rw [hformula 1 0 e4 e1 a e4_mem_grading22 e1_mem_grading22, map_zero, LinearMap.zero_apply,
      koszulSign_zero_right, one_smul]
    obtain ⟨ha0, ha3⟩ := (mem_span_e2_e3_iff a.1).mp a.2
    simp only [omegaD5_apply, lsaD5_bracket_apply, e1_apply, e4_apply,
      vec4_zero, vec4_one, vec4_two, vec4_three, ha0, ha3]
    norm_num
  refine ⟨hformula, h14, h41, fun htf ↦ ?_⟩
  have htf14 := (LieSuperalgebra.isTorsionFree_iff (LieSuperalgebra.quotGrading grading22 A)).mp
    htf 0 1 (A.mkQ e1) (A.mkQ e4)
    (LieSuperalgebra.mem_quotGrading_iff.mpr ⟨e1, e1_mem_grading22, rfl⟩)
    (LieSuperalgebra.mem_quotGrading_iff.mpr ⟨e4, e4_mem_grading22, rfl⟩)
  rw [show LieSuperalgebra.bracket (LieSuperalgebra.quotGrading grading22 A) (A.mkQ e1) (A.mkQ e4) =
      A.mkQ (lsaD5.bracket e1 e4) from
    LieSuperalgebra.quotLieSuperalgebra_bracket_mkQ grading22 hA.isGradedIdeal e1 e4] at htf14
  have hbr14 : lsaD5.bracket e1 e4 = e4 := by
    funext k
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [lsaD5_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three, e1_apply, e4_apply]
  rw [h14, h41, hbr14, smul_zero, sub_zero] at htf14
  have h2e4 : A.mkQ ((2 : ℝ) • e4) = 0 := by
    rw [map_smul, show (2 : ℝ) • A.mkQ e4 = A.mkQ e4 + A.mkQ e4 by rw [two_smul]]
    calc A.mkQ e4 + A.mkQ e4 = -(A.mkQ e4) + A.mkQ e4 := by rw [htf14]
      _ = 0 := neg_add_cancel _
  have hmem : (2 : ℝ) • e4 ∈ A := by
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using h2e4
  have h3 := ((mem_span_e2_e3_iff _).mp hmem).2
  simp only [smul4_apply, e4_apply] at h3
  norm_num at h3

/-! ### Erratum 4: `D^6` admits a Lagrangian ideal (`main2.tex:830`, Table `tab:NLQF`) -/

/-- Counterexample to listing `D^6` in Table `tab:NLQF` (`main2.tex:830`, which classifies `D^6`
as not being a Lagrangian extension): `Span{e₃, e₄}` is a graded Lagrangian ideal of
`(D^6, omegaD6)`, matching the explicit construction in Section 4 item 2 (`main2.tex:503–512`). -/
theorem erratum_D6_admits_lagrangian_ideal :
    let _ := lsaD6
    LieSuperalgebra.IsLagrangianIdeal grading22 omegaD6
      (Submodule.span ℝ ({e3, e4} : Set (Fin 4 → ℝ))) := by
  let _ := lsaD6
  rw [LieSuperalgebra.isLagrangianIdeal_iff, LieSuperalgebra.isGradedIdeal_iff',
    LieSuperalgebra.isLagrangianSubmodule_iff]
  refine ⟨⟨fun i v hv ↦ ?_, fun x a ha ↦ ?_⟩, ?_⟩
  · rw [mem_span_e3_e4_iff] at hv ⊢
    simp only [proj_coordGrading_apply, par22_zero, par22_one, hv.1, hv.2, ite_self, and_self]
  · rw [mem_span_e3_e4_iff]
    simp only [lsaD6_bracket_apply, vec4_zero, vec4_one, and_self]
  · ext v
    rw [LieSuperalgebra.mem_superOrtho_iff, mem_span_e3_e4_iff]
    constructor
    · intro hv
      have h3 := hv e3 (Submodule.subset_span (Set.mem_insert _ _))
      have h4 := hv e4 (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      simp only [omegaD6_apply, e3_apply, e4_apply] at h3 h4
      norm_num at h3 h4
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩ x hx
      obtain ⟨hx0, hx1⟩ := (mem_span_e3_e4_iff x).mp hx
      simp only [omegaD6_apply, h0, h1, hx0, hx1]
      ring

/-! ### Erratum 5: Table 1 & Section 4 loci for `D^9_{0, q}` and `D^7_{p, -1}` -/

/-- Counterexample to the unrestricted "None" entry for `D^9_{p, q}` (`q > 0`) in Table 1
(`main2.tex:1637–1649`) and Section 4 item 8 (`main2.tex:566`): when `p = 0`, `D^9_{0, q}` admits
the orthosymplectic quasi-Frobenius form `omegaD9Zero = e₁* ∧ e₂* + e₃* ∧ e₃* + e₄* ∧ e₄*` for
every `q : ℝ`. -/
theorem erratum_D9_zero_is_orthosymplectic_qf (q : ℝ) :
    let _ := lsaD9 0 q
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 omegaD9Zero :=
  isOrthosymplecticQF_D9_zero q

/-- Counterexample to the omission of `D^7_{p, -1}` (`p > -1`, `p ≠ 1`) from the quasi-Frobenius
rows of Table 1 (`main2.tex:1543–1612`): `D^7_{p, -1}` admits the periplectic quasi-Frobenius form
`omegaD7Neg1Right = e₃* ∧ e₁* + e₄* ∧ e₂*` for every `p : ℝ`. -/
theorem erratum_D7_p_neg1_is_periplectic_qf (p : ℝ) :
    let _ := lsaD7 p (-1)
    LieSuperalgebra.IsPeriplecticQuasiFrobenius grading22 omegaD7Neg1Right :=
  isPeriplecticQF_D7_neg1_right p

/-! ### Erratum 6: Printed even form of `(D^{10}_0)^2` (`main2.tex:1750`, Table 2) -/

/-- Counterexample to the sign of the printed even form `2 e₂* ∧ e₁* - e₃* ∧ e₄*`
(`omegaD10Zero1Even`) for `(D^{10}_0)^2` in Table 2 (`main2.tex:1750`): on `lsaD10Zero2`, the
closedness sum on `(e₁, e₃, e₄)` evaluates to `-2 ≠ 0`, so `omegaD10Zero1Even` is not closed (the
repaired form `omegaD10Zero2Even = 2 e₁* ∧ e₂* - e₃* ∧ e₄*` is verified in
`isOrthosymplecticQF_D10Zero2`). -/
theorem erratum_D10Zero2_printed_even_not_closed :
    ¬ (let _ := lsaD10Zero2; LieSuperalgebra.IsClosedSuperForm grading22 omegaD10Zero1Even) := by
  let _ := lsaD10Zero2
  intro hcl
  have h := (LieSuperalgebra.isClosedSuperForm_iff _).mp hcl 0 1 1 e1 e3 e4
    e1_mem_grading22 e3_mem_grading22 e4_mem_grading22
  simp only [koszulSign_zsmul_real_err, coe_koszulSign, omegaD10Zero1Even_apply,
    lsaD10Zero2_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
    e1_apply, e3_apply, e4_apply] at h
  norm_num at h

/-! ### Erratum 7: Printed bracket and parameter of `D^2_{-1}` (`main2.tex:1838`, Table 3) -/

/-- The bilinear map defined by the bracket relations printed in the `D^2_{-1}` row of Table 3
(`main2.tex:1838`): `[e₁, e₂] = e₁`, `[e₂, e₃] = e₁ + e₂`, `[e₃, e₄] = -e₄`. -/
def printedBracketD2Neg1 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable (skewTable par31 (mkUpper31 e1 0 0 (e1 + e2) 0 (-e4) 0))

/-- Closed-form coordinate evaluation of `printedBracketD2Neg1`. -/
@[simp] theorem printedBracketD2Neg1_apply (x y : Fin 4 → ℝ) :
    printedBracketD2Neg1 x y =
      vec4 ((x 0 * y 1 - x 1 * y 0) + (x 1 * y 2 - x 2 * y 1))
        (x 1 * y 2 - x 2 * y 1) 0 (-(x 2 * y 3 - x 3 * y 2)) := by
  funext k
  rw [printedBracketD2Neg1, bilinOfTable_skewTable_mkUpper31]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, neg4_apply, e1_apply, e2_apply, e4_apply]

/-- Counterexample showing that the bracket printed in the `D^2_{-1}` row of Table 3
(`main2.tex:1838`) fails the Jacobi identity on `(e₁, e₂, e₃)` (yielding `e₁ ≠ 0`), and therefore
does not define any `LieSuperalgebra ℝ grading31`. -/
theorem erratum_D2_neg1_printed_bracket_fails_jacobi :
    printedBracketD2Neg1 e1 (printedBracketD2Neg1 e2 e3) ≠
      printedBracketD2Neg1 (printedBracketD2Neg1 e1 e2) e3 +
        koszulSign 0 0 • printedBracketD2Neg1 e2 (printedBracketD2Neg1 e1 e3) ∧
      ¬ ∃ L : LieSuperalgebra ℝ grading31, L.bracket = printedBracketD2Neg1 := by
  have hjac : printedBracketD2Neg1 e1 (printedBracketD2Neg1 e2 e3) ≠
      printedBracketD2Neg1 (printedBracketD2Neg1 e1 e2) e3 +
        koszulSign 0 0 • printedBracketD2Neg1 e2 (printedBracketD2Neg1 e1 e3) := by
    intro h
    have h0 := congrFun h 0
    simp only [printedBracketD2Neg1_apply, koszulSign_zero_left, one_smul, add4_apply,
      vec4_zero, vec4_one, vec4_two, vec4_three, e1_apply, e2_apply, e3_apply] at h0
    norm_num at h0
  refine ⟨hjac, ?_⟩
  rintro ⟨L, hL⟩
  apply hjac
  have h := L.bracket_jacobi e3 e1_mem_grading31 e2_mem_grading31
  rwa [hL] at h

/-- With Backhouse's genuine `D^2_q` bracket (`[e₁, e₃] = e₁`, `[e₂, e₃] = e₁ + e₂`,
`[e₃, e₄] = q e₄`), `D^2_{-1}` (`q = -1`) admits no quasi-Frobenius form, whereas `D^2_1`
(`q = 1`) admits the non-homogeneous quasi-Frobenius form `omegaD2One 1 0 1 0` (Table 3,
`main2.tex:1827–1845`, Section 4 item 29 `main2.tex:690`, and `tab:NHQF` `main2.tex:815`). -/
theorem erratum_D2_neg1_corrected_not_qf :
    (∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD2 (-1); LieSuperalgebra.IsQuasiFrobenius grading31 ω)) ∧
      (let _ := lsaD2 1; LieSuperalgebra.IsQuasiFrobenius grading31 (omegaD2One 1 0 1 0)) :=
  ⟨not_isQuasiFrobenius_D2 (by norm_num), isQuasiFrobenius_D2_one (by norm_num)⟩

/-! ### Erratum 8: `D^{12}` admits no quasi-Frobenius form (`main2.tex:702, 814`) -/

/-- Counterexample to listing `D^{12}` in `tab:NHQF` (`main2.tex:814`) and Section 4 item 28
(`main2.tex:702`): `D^{12}` admits no quasi-Frobenius form, confirming Table 4
(`main2.tex:1912`). -/
theorem erratum_D12_not_qf :
    ∀ ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ),
      ¬ (let _ := lsaD12; LieSuperalgebra.IsQuasiFrobenius grading13 ω) :=
  not_isQuasiFrobenius_D12

/-! ### Erratum 9: `D^{14}_{p, 0}` admits a quasi-Frobenius form (`main2.tex:708, 1937`) -/

/-- Counterexample to the unrestricted "None" entry for `D^{14}_{p, q}` (`p ≠ 0, q ≥ 0`) in
Table 4 (`main2.tex:1937`) and Section 4 item 31 (`main2.tex:708`): when `q = 0`, `D^{14}_{p, 0}`
admits the non-homogeneous quasi-Frobenius form `omegaD14Zero` for every `p : ℝ`. -/
theorem erratum_D14_zero_is_qf (p : ℝ) :
    let _ := lsaD14 p 0
    LieSuperalgebra.IsQuasiFrobenius grading13 omegaD14Zero :=
  isQuasiFrobenius_D14_zero p

/-! ### Erratum 10: Printed form for `(D^3_{-1/2, -1/2})` (`main2.tex:1988`, Table 5) -/

/-- The bilinear form printed in Table 5 (`main2.tex:1988–1990`) for `(D^3_{-1/2, -1/2})`:
`(λ/2) e₁* ∧ e₂* + μ e₁* ∧ e₃* + ν e₁* ∧ e₄* + γ e₃* ∧ e₄* + (λ/2) e₄* ∧ e₄*`. -/
def printedOmegaD3NegHalf (lam μ ν γ : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  (lam / 2) • wErr par31 0 1 + μ • wErr par31 0 2 + ν • wErr par31 0 3 +
    γ • wErr par31 2 3 + (lam / 2) • wErr par31 3 3

/-- Evaluation of `printedOmegaD3NegHalf lam μ ν γ`. -/
@[simp] theorem printedOmegaD3NegHalf_apply (lam μ ν γ : ℝ) (x y : Fin 4 → ℝ) :
    printedOmegaD3NegHalf lam μ ν γ x y =
      (lam / 2) * (x 0 * y 1 - x 1 * y 0) + μ * (x 0 * y 2 - x 2 * y 0) +
        ν * (x 0 * y 3 - x 3 * y 0) + γ * (x 2 * y 3 - x 3 * y 2) -
        lam * (x 3 * y 3) := by
  simp only [printedOmegaD3NegHalf, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    wErr_apply, par31_zero, par31_one, par31_two, par31_three, coe_koszulSign]
  norm_num; ring

/-- Counterexample to the `e₄* ∧ e₄*` coefficient in Table 5 (`main2.tex:1988–1990`) for
`(D^3_{-1/2, -1/2})`: whenever `lam ≠ 0`, `printedOmegaD3NegHalf lam μ ν γ` fails closedness on
`(e₁, e₄, e₄)` (yielding `(3 / 2) * lam ≠ 0`). The repaired form `omegaD3NegHalf` with
`-(lam / 4) e₄* ∧ e₄*` is verified in `isQuasiFrobenius_D3NegHalf`. -/
theorem erratum_D3NegHalf_printed_form_not_closed {lam μ ν γ : ℝ} (hlam : lam ≠ 0) :
    ¬ (let _ := lsaD3PMinusHalf (-(1 / 2))
      LieSuperalgebra.IsClosedSuperForm grading31 (printedOmegaD3NegHalf lam μ ν γ)) := by
  let _ := lsaD3PMinusHalf (-(1 / 2))
  intro hcl
  have h := (LieSuperalgebra.isClosedSuperForm_iff _).mp hcl 0 1 1 e1 e4 e4
    e1_mem_grading31 e4_mem_grading31 e4_mem_grading31
  simp only [koszulSign_zsmul_real_err, coe_koszulSign, printedOmegaD3NegHalf_apply,
    lsaD3PMinusHalf_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
    e1_apply, e4_apply] at h
  norm_num at h
  exact hlam (by linarith)

/-! ### Erratum 11: Appendix Table 8 (`main2.tex:2112, 2125, 2149, 2153`) -/

/-- The bilinear form `e₃* ∧ e₃* + X* ∧ X*` printed in Appendix Table 8 (`main2.tex:2112`) for
`C^1_{1/2} ⊕ ℝ^{0|1}` (basis `e₁, e₂ | e₃, X`, grading `grading22`). -/
def printedOmegaC1HalfR01 : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  wErr par22 2 2 + wErr par22 3 3

/-- Evaluation of `printedOmegaC1HalfR01`. -/
@[simp] theorem printedOmegaC1HalfR01_apply (x y : Fin 4 → ℝ) :
    printedOmegaC1HalfR01 x y = -2 * (x 2 * y 2) - 2 * (x 3 * y 3) := by
  simp only [printedOmegaC1HalfR01, LinearMap.add_apply, wErr_apply, par22_two, par22_three,
    coe_koszulSign]
  norm_num; ring

/-- Counterexample to Appendix Table 8 (`main2.tex:2112`): the printed form `e₃* ∧ e₃* + X* ∧ X*`
on `C^1_{1/2} ⊕ ℝ^{0|1}` is degenerate, since `e₁` lies in its radical (missing the `e₁* ∧ e₂*`
term). -/
theorem erratum_table8_C1Half_R01_printed_degenerate :
    ¬ printedOmegaC1HalfR01.Nondegenerate := fun hnd ↦ by
  have he1 : e1 = 0 := hnd.1 e1 fun y ↦ by
    simp only [printedOmegaC1HalfR01_apply, e1_apply]
    norm_num
  have h0 := congrFun he1 0
  simp only [e1_apply, zero4_apply] at h0
  norm_num at h0

/-- Parity profile for `C^2_{-1} ⊕ ℝ^{1|0}` in the Appendix Table 8 basis ordering
`e₁ = 0` (even), `e₃ = 1` (odd), `e₄ = 2` (odd), `X = 3` (even). -/
def parC2R10 : Fin 4 → ZMod 2 := ![0, 1, 1, 0]

/-- The bilinear form `e₁* ∧ e₄* + X* ∧ e₄*` printed in Appendix Table 8 (`main2.tex:2125`) for
`C^2_{-1} ⊕ ℝ^{1|0}` in the basis ordering `e₁ = 0, e₃ = 1, e₄ = 2, X = 3`. -/
def printedOmegaC2Neg1R10 : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  wErr parC2R10 0 2 + wErr parC2R10 3 2

/-- Evaluation of `printedOmegaC2Neg1R10`. -/
@[simp] theorem printedOmegaC2Neg1R10_apply (x y : Fin 4 → ℝ) :
    printedOmegaC2Neg1R10 x y = (x 0 * y 2 - x 2 * y 0) + (x 3 * y 2 - x 2 * y 3) := by
  have h0 : parC2R10 0 = 0 := rfl
  have h2 : parC2R10 2 = 1 := rfl
  have h3 : parC2R10 3 = 0 := rfl
  simp only [printedOmegaC2Neg1R10, LinearMap.add_apply, wErr_apply, h0, h2, h3, coe_koszulSign]
  norm_num

/-- Counterexample to Appendix Table 8 (`main2.tex:2125`): the printed form `e₁* ∧ e₄* + X* ∧ e₄*`
on `C^2_{-1} ⊕ ℝ^{1|0}` is degenerate, since `e₃` (coordinate `1`, i.e., `e2`) lies in its
radical. Indeed, `C^2_{-1} ⊕ ℝ^{1|0}` admits no odd quasi-Frobenius form at all
(`not_isPeriplecticQF_C2Neg1_R10`), while it admits the even (orthosymplectic) quasi-Frobenius form
`e₁* ∧ X* + e₃* ∧ e₄*` (`isOrthosymplecticQF_C2Neg1_oplus_R10`). -/
theorem erratum_table8_C2Neg1_R10_printed_degenerate :
    ¬ printedOmegaC2Neg1R10.Nondegenerate := fun hnd ↦ by
  have he2 : e2 = 0 := hnd.1 e2 fun y ↦ by
    simp only [printedOmegaC2Neg1R10_apply, e2_apply]
    norm_num
  have h1 := congrFun he2 1
  simp only [e2_apply, zero4_apply] at h1
  norm_num at h1

/-- Decomposable Lie superalgebra `C^5_0 ⊕ ℝ^{1|0}` (Appendix Table 8, sdim `2|2`, basis
`e₁, X | e₃, e₄` with `X = e₂`): `[e₁, e₃] = -e₄`, `[e₁, e₄] = e₃`. -/
@[instance_reducible]
def lsaC5ZeroR10 : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 0 (-e4) e3 0 0 0 0 0)
    (fun x y ↦ vec4 0 0 (x 0 * y 3 - x 3 * y 0) (-(x 0 * y 2 - x 2 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, neg4_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaC5ZeroR10` (`C^5_0 ⊕ ℝ^{1|0}`). -/
@[simp] theorem lsaC5ZeroR10_bracket_apply (x y : Fin 4 → ℝ) :
    lsaC5ZeroR10.bracket x y = vec4 0 0 (x 0 * y 3 - x 3 * y 0) (-(x 0 * y 2 - x 2 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Counterexample to Appendix Table 8 (`main2.tex:2149`): the `p = 0` specialization
`C^5_0 ⊕ ℝ^{1|0}` is listed under "None" (`p ≥ 0`), but admits the orthosymplectic quasi-Frobenius
form `omegaD9Zero = e₁* ∧ X* + e₃* ∧ e₃* + e₄* ∧ e₄*`. -/
theorem erratum_table8_C5Zero_R10_is_orthosymplectic_qf :
    let _ := lsaC5ZeroR10
    LieSuperalgebra.IsOrthosymplecticQuasiFrobenius grading22 omegaD9Zero := by
  have hD9 : LieSuperalgebra.IsOrthosymplecticForm grading22 omegaD9Zero := by
    let _ := lsaD9 0 1
    exact (isOrthosymplecticQF_D9_zero 1).isOrthosymplectic
  let _ := lsaC5ZeroR10
  rw [LieSuperalgebra.isOrthosymplecticQuasiFrobenius_iff]
  refine ⟨hD9, (LieSuperalgebra.isClosedSuperForm_iff _).mpr ?_⟩
  intro i j k x y z hx hy hz
  simp only [koszulSign_zsmul_real_err]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy hz <;>
    simp only [omegaD9Zero_apply, lsaC5ZeroR10_bracket_apply, vec4_zero, vec4_one, vec4_two,
      vec4_three, coe_koszulSign] <;> grind

/-- Counterexample to Appendix Table 8 (`main2.tex:2153`): the `p = 0` specialization
`C^5_0 ⊕ ℝ^{0|1}` (which coincides with `lsaD14 0 0` in the basis `e₁ | X, e₃, e₄` with `X = e₂`)
is listed under "None" (`p ≥ 0`), but admits the non-homogeneous quasi-Frobenius form
`omegaD14Zero = e₁* ∧ X* + e₃* ∧ e₃* + e₄* ∧ e₄*`. -/
theorem erratum_table8_C5Zero_R01_is_qf :
    let _ := lsaD14 0 0
    LieSuperalgebra.IsQuasiFrobenius grading13 omegaD14Zero :=
  isQuasiFrobenius_D14_zero 0

end Papers.arxiv_2410_01520
