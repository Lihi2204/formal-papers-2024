module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Peter Schlosser,
   "Interpolation between domains of powers of operators in quaternionic Banach spaces",
   arXiv:2402.10383, https://arxiv.org/abs/2402.10383, DOI: https://doi.org/10.1090/proc/17020.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2402_10383.Foundations

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Quaternionic Banach Spaces of Bounded Continuously Differentiable Functions

This module constructs the right quaternionic Banach spaces $C^k_b(\mathbb{R}^n, \mathbb{H})$ of
$k$-times continuously differentiable functions with bounded derivatives, their compatible couple
$(C^0_b, C^2_b)$, and membership of $C^1_b(\mathbb{R}^n, \mathbb{H})$ in $J_{1/2}(C^0_b, C^2_b)$
from Section 2, Example 2.10 of Colombo and Schlosser (`arXiv:2402.10383v1`), under standard Lean
axioms:

1. **Right quaternionic Banach spaces $C^k_b(\mathbb{R}^n, \mathbb{H})$**: `BoundedContDiffQuat n k`
   with norm `∑ j ∈ Finset.range (k + 1), ⨆ x, ‖iteratedFDeriv ℝ j f x‖`, right `ℍ`-action
   `(f <• s) x = f x * s` satisfying `‖f <• s‖ = ‖f‖ * ‖s‖`, and `CompleteSpace` for all `n k : ℕ`.
2. **Compatible couple $(C^0_b, C^2_b)$ and intermediate embeddings**: `ckQuatCouple n`,
   `ckLeInclusion`, `c2ToC1CLM`, `c1ToSumCLM`, and `ckQuatCouple_isQuatIntermediate`.
3. **Class $J_{1/2}(C^0_b, C^2_b)$ membership**: `boundedContDiffQuat_one_inClassJ`, proved via the
   second-order Landau–Kolmogorov Taylor remainder estimate on $\mathbb{R}^n$.

## Main declarations

- `Papers.arxiv_2402_10383.BoundedContDiffQuat`,
  `Papers.arxiv_2402_10383.BoundedContDiffQuat.instCompleteSpaceBoundedContDiffQuat`
- `Papers.arxiv_2402_10383.BoundedContDiffQuat.ofContinuousBounded`,
  `Papers.arxiv_2402_10383.BoundedContDiffQuat.ofContDiffOneBounded`,
  `Papers.arxiv_2402_10383.BoundedContDiffQuat.ofContDiffTwoBounded`
- `Papers.arxiv_2402_10383.ckLeInclusion`, `Papers.arxiv_2402_10383.ckToAmbientCLM`,
  `Papers.arxiv_2402_10383.ckQuatCouple`, `Papers.arxiv_2402_10383.c2ToC1CLM`,
  `Papers.arxiv_2402_10383.c1ToSumCLM`,
  `Papers.arxiv_2402_10383.ckQuatCouple_isQuatIntermediate`
- `Papers.arxiv_2402_10383.boundedContDiffQuat_one_inClassJ`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10383v1`), Section 2,
Example 2.10 (lines 259–268): spaces $C^k(\mathbb{R}^n)$ with bounded derivatives, couple
$(C(\mathbb{R}^n), C^2(\mathbb{R}^n))$, and $C^1(\mathbb{R}^n) \in J_{1/2}(C, C^2)$.
-/

public noncomputable section
open Filter Set Topology
open scoped Quaternion RightActions ContDiff BoundedContinuousFunction Papers.arxiv_2402_10383

namespace Papers.arxiv_2402_10383

/-! ### 1. Banach Spaces of Bounded Continuously Differentiable Functions -/

section AuxBCk
private theorem ciSup_nonneg_of_nonneg {α : Type*} [Nonempty α] {g : α → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) : 0 ≤ ⨆ x, g x := by
  by_cases h : BddAbove (Set.range g)
  · obtain ⟨x₀⟩ := ‹Nonempty α›; exact (hg0 x₀).trans (le_ciSup h x₀)
  · simp [ciSup_of_not_bddAbove h]

private theorem ciSup_add_le_aux {α : Type*} [Nonempty α] {g₁ g₂ : α → ℝ}
    (hb₁ : BddAbove (Set.range g₁)) (hb₂ : BddAbove (Set.range g₂)) :
    (⨆ x, (g₁ x + g₂ x)) ≤ (⨆ x, g₁ x) + ⨆ x, g₂ x :=
  ciSup_le fun x ↦ add_le_add (le_ciSup hb₁ x) (le_ciSup hb₂ x)

private theorem ciSup_const_mul_nonneg {α : Type*} [Nonempty α] {c : ℝ} (hc : 0 ≤ c)
    {g : α → ℝ} (hb : BddAbove (Set.range g)) : (⨆ x, c * g x) = c * ⨆ x, g x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hbc : BddAbove (Set.range fun x ↦ c * g x) := by
      obtain ⟨M, hM⟩ := hb
      exact ⟨c * M, by rintro _ ⟨x, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨x, rfl⟩) hc⟩
    refine le_antisymm (ciSup_le fun x ↦ mul_le_mul_of_nonneg_left (le_ciSup hb x) hc) ?_
    exact (le_div_iff₀' hc_pos).mp
      (ciSup_le fun x ↦ (le_div_iff₀' hc_pos).mpr (le_ciSup hbc x))

private theorem bdd_add_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f g : E → F}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (hbf : ∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j f x‖))
    (hbg : ∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j g x‖)) :
    ∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j (f + g) x‖) := by
  intro j hj; obtain ⟨Mf, hMf⟩ := hbf j hj; obtain ⟨Mg, hMg⟩ := hbg j hj
  refine ⟨Mf + Mg, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
  have hcd : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  rw [iteratedFDeriv_add_apply (hf.of_le hcd).contDiffAt (hg.of_le hcd).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩))

private theorem bdd_neg_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E → F}
    (hbf : ∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j f x‖)) :
    ∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j (-f) x‖) := by
  intro j hj; obtain ⟨M, hM⟩ := hbf j hj; refine ⟨M, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
  rw [iteratedFDeriv_neg_apply, norm_neg]; exact hM ⟨x, rfl⟩

private theorem bdd_smul_real_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (c : ℝ) {f : E → F} (hf : ContDiff ℝ k f)
    (hbf : ∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j f x‖)) :
    ∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j (c • f) x‖) := by
  intro j hj; obtain ⟨Mf, hMf⟩ := hbf j hj; refine ⟨‖c‖ * Mf, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
  have hcd : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  rw [iteratedFDeriv_const_smul_apply (hf.of_le hcd).contDiffAt, norm_smul]
  exact mul_le_mul_of_nonneg_left (hMf ⟨x, rfl⟩) (norm_nonneg c)

private def quatOpMulCLM (q : ℍᵐᵒᵖ) : ℍ →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun y := q • y, map_add' := smul_add q
      map_smul' r y := by rw [RingHom.id_apply]; exact smul_comm q r y }
    ‖q‖ (fun y ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, le_rfl])

private theorem norm_quatOpMulCLM_le (q : ℍᵐᵒᵖ) : ‖quatOpMulCLM q‖ ≤ ‖q‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg q) _

private theorem norm_iteratedFDeriv_quatOp_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (q : ℍᵐᵒᵖ) {f : E → ℍ} (hf : ContDiff ℝ k f)
    {j : ℕ} (hj : j ≤ k) (x : E) :
    ‖iteratedFDeriv ℝ j (q • f) x‖ ≤ ‖q‖ * ‖iteratedFDeriv ℝ j f x‖ := by
  have hcomp : q • f = ⇑(quatOpMulCLM q) ∘ f := rfl
  have hcd : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  rw [hcomp, (quatOpMulCLM q).iteratedFDeriv_comp_left (hf.of_le hcd).contDiffAt le_rfl]
  exact ((quatOpMulCLM q).norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_right (norm_quatOpMulCLM_le q) (norm_nonneg _))

private theorem bdd_smul_quatOp_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (q : ℍᵐᵒᵖ) {f : E → ℍ} (hf : ContDiff ℝ k f)
    (hbf : ∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j f x‖)) :
    ∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j (q • f) x‖) := by
  intro j hj; obtain ⟨Mf, hMf⟩ := hbf j hj; refine ⟨‖q‖ * Mf, ?_⟩; rintro _ ⟨x, rfl⟩
  exact (norm_iteratedFDeriv_quatOp_smul_le q hf hj x).trans
    (mul_le_mul_of_nonneg_left (hMf ⟨x, rfl⟩) (norm_nonneg q))

@[ext] private structure BCk (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) where
  toFun : E → F
  contDiff' : ContDiff ℝ k toFun
  bddAbove' : ∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j toFun x‖)

namespace BCk
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

private theorem toFun_injective : Function.Injective (toFun : BCk E F k → (E → F)) :=
  fun _ _ h ↦ ext h
private instance instZero : Zero (BCk E F k) :=
  ⟨⟨0, contDiff_const, fun _ _ ↦ ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩⟩⟩
private instance instAdd : Add (BCk E F k) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, f.contDiff'.add g.contDiff',
    bdd_add_iteratedFDeriv f.contDiff' g.contDiff' f.bddAbove' g.bddAbove'⟩⟩
private instance instNeg : Neg (BCk E F k) :=
  ⟨fun f ↦ ⟨-f.toFun, f.contDiff'.neg, bdd_neg_iteratedFDeriv f.bddAbove'⟩⟩
private instance instSub : Sub (BCk E F k) :=
  ⟨fun f g ↦ ⟨f.toFun - g.toFun, f.contDiff'.sub g.contDiff', by
    rw [sub_eq_add_neg]
    exact bdd_add_iteratedFDeriv f.contDiff' g.contDiff'.neg f.bddAbove'
      (bdd_neg_iteratedFDeriv g.bddAbove')⟩⟩
private instance instSMulNat : SMul ℕ (BCk E F k) :=
  ⟨fun m f ↦ ⟨m • f.toFun, by
    rw [← Nat.cast_smul_eq_nsmul ℝ m f.toFun]; exact f.contDiff'.const_smul (m : ℝ), by
    rw [← Nat.cast_smul_eq_nsmul ℝ m f.toFun]
    exact bdd_smul_real_iteratedFDeriv (m : ℝ) f.contDiff' f.bddAbove'⟩⟩
private instance instSMulInt : SMul ℤ (BCk E F k) :=
  ⟨fun m f ↦ ⟨m • f.toFun, by
    rw [← Int.cast_smul_eq_zsmul ℝ m f.toFun]; exact f.contDiff'.const_smul (m : ℝ), by
    rw [← Int.cast_smul_eq_zsmul ℝ m f.toFun]
    exact bdd_smul_real_iteratedFDeriv (m : ℝ) f.contDiff' f.bddAbove'⟩⟩
private instance instSMulReal : SMul ℝ (BCk E F k) :=
  ⟨fun c f ↦ ⟨c • f.toFun, f.contDiff'.const_smul c,
    bdd_smul_real_iteratedFDeriv c f.contDiff' f.bddAbove'⟩⟩

@[simp] private theorem toFun_zero : (0 : BCk E F k).toFun = 0 := rfl
@[simp] private theorem toFun_add (f g : BCk E F k) : (f + g).toFun = f.toFun + g.toFun := rfl
@[simp] private theorem toFun_neg (f : BCk E F k) : (-f).toFun = -f.toFun := rfl
@[simp] private theorem toFun_sub (f g : BCk E F k) : (f - g).toFun = f.toFun - g.toFun := rfl
@[simp] private theorem toFun_smul (c : ℝ) (f : BCk E F k) : (c • f).toFun = c • f.toFun := rfl

private instance instAddCommGroup : AddCommGroup (BCk E F k) :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance instNormedAddCommGroup : NormedAddCommGroup (BCk E F k) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun f := ∑ j ∈ Finset.range (k + 1), ⨆ x : E, ‖iteratedFDeriv ℝ j f.toFun x‖
      map_zero' := by simp
      add_le' f g := by
        simp only [toFun_add]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcd : (j : ℕ∞ω) ≤ k := by exact_mod_cast hjk
        refine (ciSup_mono ?_ fun x ↦ ?_).trans
          (ciSup_add_le_aux (f.bddAbove' j hjk) (g.bddAbove' j hjk))
        · obtain ⟨Mf, hMf⟩ := f.bddAbove' j hjk; obtain ⟨Mg, hMg⟩ := g.bddAbove' j hjk
          exact ⟨Mf + Mg, by rintro _ ⟨x, rfl⟩; exact add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩)⟩
        · rw [iteratedFDeriv_add_apply (f.contDiff'.of_le hcd).contDiffAt
            (g.contDiff'.of_le hcd).contDiffAt]; exact norm_add_le _ _
      neg' f := by
        simp only [toFun_neg]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [iteratedFDeriv_neg_apply, norm_neg]
      eq_zero_of_map_eq_zero' f hf := by
        have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
        have hnonneg : ∀ j ∈ Finset.range (k + 1),
            0 ≤ ⨆ x : E, ‖iteratedFDeriv ℝ j f.toFun x‖ :=
          fun j _ ↦ ciSup_nonneg_of_nonneg fun _ ↦ norm_nonneg _
        have hsup0 : (⨆ x : E, ‖iteratedFDeriv ℝ 0 f.toFun x‖) = 0 :=
          le_antisymm ((Finset.single_le_sum hnonneg h0_mem).trans hf.le) (hnonneg 0 h0_mem)
        ext x; rw [toFun_zero, Pi.zero_apply]
        have hx : ‖f.toFun x‖ ≤ 0 := by
          rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), ← hsup0]
          exact le_ciSup (f.bddAbove' 0 (Nat.zero_le k)) x
        exact norm_le_zero_iff.mp hx }

private theorem norm_eq (f : BCk E F k) :
    ‖f‖ = ∑ j ∈ Finset.range (k + 1), ⨆ x : E, ‖iteratedFDeriv ℝ j f.toFun x‖ := rfl
private instance instModuleReal : Module ℝ (BCk E F k) :=
  toFun_injective.module ℝ ⟨⟨toFun, toFun_zero⟩, toFun_add⟩ toFun_smul
private instance instNormedSpace : NormedSpace ℝ (BCk E F k) where
  norm_smul_le c f := by
    rw [norm_eq, norm_eq, toFun_smul, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcd : (j : ℕ∞ω) ≤ k := by exact_mod_cast hjk
    have heq : (fun x : E ↦ ‖iteratedFDeriv ℝ j (c • f.toFun) x‖) =
        fun x : E ↦ ‖c‖ * ‖iteratedFDeriv ℝ j f.toFun x‖ := funext fun x ↦ by
      rw [iteratedFDeriv_const_smul_apply (f.contDiff'.of_le hcd).contDiffAt, norm_smul]
    rw [heq, ciSup_const_mul_nonneg (norm_nonneg c) (f.bddAbove' j hjk)]

private theorem norm_apply_le (f : BCk E F k) (x : E) : ‖f.toFun x‖ ≤ ‖f‖ := by
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  calc ‖f.toFun x‖ = ‖iteratedFDeriv ℝ 0 f.toFun x‖ := (norm_iteratedFDeriv_zero (𝕜 := ℝ)).symm
    _ ≤ ⨆ y : E, ‖iteratedFDeriv ℝ 0 f.toFun y‖ := le_ciSup (f.bddAbove' 0 (Nat.zero_le k)) x
    _ ≤ ∑ j ∈ Finset.range (k + 1), ⨆ y : E, ‖iteratedFDeriv ℝ j f.toFun y‖ :=
        Finset.single_le_sum (fun _ _ ↦ ciSup_nonneg_of_nonneg fun _ ↦ norm_nonneg _) h0_mem

private def toBCF (f : BCk E F k) : E →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup f.toFun f.contDiff'.continuous ‖f‖ f.norm_apply_le
@[simp] private theorem toBCF_apply (f : BCk E F k) (x : E) : f.toBCF x = f.toFun x := rfl

private theorem norm_toBCF_eq (f : BCk E F k) :
    ‖f.toBCF‖ = ⨆ x : E, ‖iteratedFDeriv ℝ 0 f.toFun x‖ := by
  have hb0 : BddAbove (Set.range fun x : E ↦ ‖f.toFun x‖) := by
    simpa [norm_iteratedFDeriv_zero] using f.bddAbove' 0 (Nat.zero_le k)
  simp_rw [norm_iteratedFDeriv_zero]
  refine le_antisymm ?_ (ciSup_le fun x ↦ f.toBCF.norm_coe_le_norm x)
  exact (BoundedContinuousFunction.norm_le (ciSup_nonneg_of_nonneg fun _ ↦ norm_nonneg _)).mpr
    fun x ↦ le_ciSup hb0 x

private def zeroEquivBCF : BCk E F 0 ≃ₗᵢ[ℝ] (E →ᵇ F) where
  toFun := toBCF; map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp
  invFun g := { toFun := g, contDiff' := contDiff_zero.mpr g.continuous
                bddAbove' := fun j hj ↦ by
                  obtain rfl : j = 0 := Nat.le_zero.mp hj
                  exact ⟨‖g‖, by rintro _ ⟨x, rfl⟩; simpa using g.norm_coe_le_norm x⟩ }
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl
  norm_map' f := by change ‖toBCF f‖ = ‖f‖; rw [norm_toBCF_eq, norm_eq, Finset.sum_range_one]

private def fderivBCk (f : BCk E F (k + 1)) : BCk E (E →L[ℝ] F) k where
  toFun := fderiv ℝ f.toFun
  contDiff' := by
    obtain ⟨f', hf'cd, hf'has⟩ := contDiff_succ_iff_hasFDerivAt.mp f.contDiff'
    exact (funext fun x ↦ (hf'has x).fderiv : fderiv ℝ f.toFun = f') ▸ hf'cd
  bddAbove' j hj := by
    obtain ⟨M, hM⟩ := f.bddAbove' (j + 1) (Nat.add_le_add_right hj 1)
    refine ⟨M, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
    rw [norm_iteratedFDeriv_fderiv]; exact hM ⟨x, rfl⟩
@[simp] private theorem fderivBCk_toFun (f : BCk E F (k + 1)) :
    f.fderivBCk.toFun = fderiv ℝ f.toFun := rfl

private def succJetIsometry :
    BCk E F (k + 1) →ₗᵢ[ℝ] WithLp 1 ((E →ᵇ F) × BCk E (E →L[ℝ] F) k) where
  toFun f := WithLp.toLp 1 (toBCF f, fderivBCk f)
  map_add' f g := by
    have hd : fderiv ℝ (f.toFun + g.toFun) = fderiv ℝ f.toFun + fderiv ℝ g.toFun := funext fun x ↦
      fderiv_add ((f.contDiff'.differentiable (by simp)).differentiableAt)
        ((g.contDiff'.differentiable (by simp)).differentiableAt)
    exact (WithLp.ofLp_injective 1) (Prod.ext (by ext x; simp) (BCk.ext (by simpa using hd)))
  map_smul' c f := by
    have hd : fderiv ℝ (c • f.toFun) = c • fderiv ℝ f.toFun := funext fun x ↦
      fderiv_const_smul ((f.contDiff'.differentiable (by simp)).differentiableAt) c
    exact (WithLp.ofLp_injective 1) (Prod.ext (by ext x; simp) (BCk.ext (by simpa using hd)))
  norm_map' f := by
    change ‖WithLp.toLp 1 (toBCF f, fderivBCk f)‖ = ‖f‖
    rw [WithLp.prod_norm_eq_of_L1]; dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [norm_toBCF_eq, norm_eq f, Finset.sum_range_succ', add_comm, norm_eq f.fderivBCk]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [fderivBCk_toFun, norm_iteratedFDeriv_fderiv]

private theorem range_succJetIsometry :
    Set.range (succJetIsometry (E := E) (F := F) (k := k)) =
      {p | ∀ x : E, HasFDerivAt (WithLp.ofLp p).1 ((WithLp.ofLp p).2.toFun x) x} := by
  ext p; rw [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨f, hf⟩ x ↦ ?_, fun hp ↦ ?_⟩
  · subst hf; exact ((f.contDiff'.differentiable (by simp)).differentiableAt).hasFDerivAt
  · set g := (WithLp.ofLp p).1; set h := (WithLp.ofLp p).2
    have hfg_eq : fderiv ℝ (g : E → F) = h.toFun := funext fun x ↦ (hp x).fderiv
    have hcd : ContDiff ℝ (k + 1) (g : E → F) :=
      contDiff_succ_iff_hasFDerivAt.mpr ⟨h.toFun, h.contDiff', hp⟩
    have hbdd : ∀ j ≤ k + 1, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j (g : E → F) x‖) := by
      intro j hj; cases j with
      | zero => exact ⟨‖g‖, by rintro _ ⟨x, rfl⟩; simpa using g.norm_coe_le_norm x⟩
      | succ j =>
        obtain ⟨M, hM⟩ := h.bddAbove' j (Nat.le_of_succ_le_succ hj)
        refine ⟨M, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
        rw [← norm_iteratedFDeriv_fderiv, hfg_eq]; exact hM ⟨x, rfl⟩
    exact ⟨⟨g, hcd, hbdd⟩, (WithLp.ofLp_injective 1) (Prod.ext (by ext x; rfl) (BCk.ext hfg_eq))⟩

private instance instCompleteSpace [CompleteSpace F] : CompleteSpace (BCk E F k) := by
  induction k generalizing F with
  | zero =>
    rw [completeSpace_iff_isComplete_range zeroEquivBCF.isometry.isUniformInducing,
      zeroEquivBCF.surjective.range_eq]
    exact isComplete_univ
  | succ k ih =>
    let _ : CompleteSpace (BCk E (E →L[ℝ] F) k) := ih
    rw [completeSpace_iff_isComplete_range succJetIsometry.isometry.isUniformInducing]
    refine IsClosed.isComplete ?_
    rw [range_succJetIsometry, ← isSeqClosed_iff_isClosed]; intro seq p hmem hlim x
    have hlim_prod : Tendsto (fun m ↦ WithLp.ofLp (seq m)) atTop (𝓝 (WithLp.ofLp p)) :=
      (WithLp.prodContinuousLinearEquiv 1 ℝ (E →ᵇ F) (BCk E (E →L[ℝ] F) k)).continuous.tendsto _
        |>.comp hlim
    have hlim_fst : Tendsto (fun m ↦ (WithLp.ofLp (seq m)).1) atTop (𝓝 (WithLp.ofLp p).1) :=
      continuous_fst.tendsto _ |>.comp hlim_prod
    have hlim_snd : Tendsto (fun m ↦ (WithLp.ofLp (seq m)).2) atTop (𝓝 (WithLp.ofLp p).2) :=
      continuous_snd.tendsto _ |>.comp hlim_prod
    have hpt : ∀ y : E, Tendsto (fun m ↦ (WithLp.ofLp (seq m)).1 y) atTop
        (𝓝 ((WithLp.ofLp p).1 y)) :=
      fun y ↦ (BoundedContinuousFunction.evalCLM ℝ y).continuous.tendsto _ |>.comp hlim_fst
    have hunif : TendstoUniformly (fun m y ↦ (WithLp.ofLp (seq m)).2.toFun y)
        (WithLp.ofLp p).2.toFun atTop := by
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hlim_snd) ε hε] with m hm y
      rw [dist_eq_norm]; rw [dist_eq_norm, norm_sub_rev] at hm
      have hsub : (WithLp.ofLp p).2.toFun y - (WithLp.ofLp (seq m)).2.toFun y =
          ((WithLp.ofLp p).2 - (WithLp.ofLp (seq m)).2).toFun y := rfl
      rw [hsub]; exact (norm_apply_le ((WithLp.ofLp p).2 - (WithLp.ofLp (seq m)).2) y).trans_lt hm
    exact hasFDerivAt_of_tendstoUniformly hunif hmem hpt x
end BCk
end AuxBCk

/-- The right quaternionic Banach space $C^k_b(\mathbb{R}^n, \mathbb{H})$ of $k$-times continuously
differentiable maps `EuclideanSpace ℝ (Fin n) → ℍ` whose iterated Fréchet derivatives up to order
$k$ are bounded on $\mathbb{R}^n$, equipped with the norm
`∑ j ∈ Finset.range (k + 1), ⨆ x, ‖iteratedFDeriv ℝ j f x‖` and pointwise right quaternion scalar
multiplication `(f <• s) x = f x * s`. -/
@[ext] structure BoundedContDiffQuat (n k : ℕ) where
  /-- Underlying function `EuclideanSpace ℝ (Fin n) → ℍ`. -/
  toFun : EuclideanSpace ℝ (Fin n) → ℍ
  /-- Continuous differentiability of order `k` over `ℝ`. -/
  contDiff' : ContDiff ℝ k toFun
  /-- Boundedness on `ℝ^n` of all iterated Fréchet derivatives of order `j ≤ k`. -/
  bddAbove' : ∀ j ≤ k, BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j toFun x‖)

namespace BoundedContDiffQuat
variable {n k : ℕ}

instance instFunLike : FunLike (BoundedContDiffQuat n k) (EuclideanSpace ℝ (Fin n)) ℍ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Coercion of `BoundedContDiffQuat.mk` to a function. -/
@[simp, grind =] theorem coe_mk (f : EuclideanSpace ℝ (Fin n) → ℍ) (hc hb) :
    ⇑(mk f hc hb : BoundedContDiffQuat n k) = f := by rfl
/-- Agreement of `toFun` and `DFunLike` coercion. -/
@[simp, grind =] theorem toFun_eq_coe (f : BoundedContDiffQuat n k) : f.toFun = ⇑f := by rfl
/-- Every `f : BoundedContDiffQuat n k` is `k`-times continuously differentiable. -/
theorem contDiff (f : BoundedContDiffQuat n k) : ContDiff ℝ k f := f.contDiff'
/-- Every `f : BoundedContDiffQuat n k` is continuous. -/
theorem continuous (f : BoundedContDiffQuat n k) : Continuous f := f.contDiff.continuous
/-- Every `f : BoundedContDiffQuat n k` is differentiable when `1 ≤ k`. -/
theorem differentiable (f : BoundedContDiffQuat n k) (hk : 1 ≤ k) : Differentiable ℝ f :=
  f.contDiff.differentiable (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hk)
/-- Boundedness of the `j`-th iterated Fréchet derivative of `f` for `j ≤ k`. -/
theorem bddAbove_iteratedFDeriv (f : BoundedContDiffQuat n k) {j : ℕ} (hj : j ≤ k) :
    BddAbove (Set.range fun x ↦ ‖iteratedFDeriv ℝ j f x‖) := f.bddAbove' j hj

instance instZero : Zero (BoundedContDiffQuat n k) :=
  ⟨⟨0, by exact contDiff_const, fun _ _ ↦ by exact ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩⟩⟩
instance instAdd : Add (BoundedContDiffQuat n k) :=
  ⟨fun f g ↦ ⟨⇑f + ⇑g, by exact f.contDiff.add g.contDiff,
    by exact bdd_add_iteratedFDeriv f.contDiff g.contDiff f.bddAbove' g.bddAbove'⟩⟩
instance instNeg : Neg (BoundedContDiffQuat n k) :=
  ⟨fun f ↦ ⟨-⇑f, by exact f.contDiff.neg, by exact bdd_neg_iteratedFDeriv f.bddAbove'⟩⟩
instance instSub : Sub (BoundedContDiffQuat n k) :=
  ⟨fun f g ↦ ⟨⇑f - ⇑g, by exact f.contDiff.sub g.contDiff, by
    rw [sub_eq_add_neg]
    exact bdd_add_iteratedFDeriv f.contDiff g.contDiff.neg f.bddAbove'
      (bdd_neg_iteratedFDeriv g.bddAbove')⟩⟩
instance instSMulNat : SMul ℕ (BoundedContDiffQuat n k) :=
  ⟨fun m f ↦ ⟨m • ⇑f, by
    rw [← Nat.cast_smul_eq_nsmul ℝ m ⇑f]; exact f.contDiff.const_smul (m : ℝ), by
    rw [← Nat.cast_smul_eq_nsmul ℝ m ⇑f]
    exact bdd_smul_real_iteratedFDeriv (m : ℝ) f.contDiff f.bddAbove'⟩⟩
instance instSMulInt : SMul ℤ (BoundedContDiffQuat n k) :=
  ⟨fun m f ↦ ⟨m • ⇑f, by
    rw [← Int.cast_smul_eq_zsmul ℝ m ⇑f]; exact f.contDiff.const_smul (m : ℝ), by
    rw [← Int.cast_smul_eq_zsmul ℝ m ⇑f]
    exact bdd_smul_real_iteratedFDeriv (m : ℝ) f.contDiff f.bddAbove'⟩⟩
instance instSMulReal : SMul ℝ (BoundedContDiffQuat n k) :=
  ⟨fun c f ↦ ⟨c • ⇑f, by exact f.contDiff.const_smul c,
    by exact bdd_smul_real_iteratedFDeriv c f.contDiff f.bddAbove'⟩⟩
instance instSMulQuatOp : SMul ℍᵐᵒᵖ (BoundedContDiffQuat n k) :=
  ⟨fun q f ↦ ⟨q • ⇑f, by exact (quatOpMulCLM q).contDiff.comp f.contDiff,
    by exact bdd_smul_quatOp_iteratedFDeriv q f.contDiff f.bddAbove'⟩⟩

/-- Function coercion of `0` in `BoundedContDiffQuat n k`. -/
@[simp, grind =] theorem coe_zero : ⇑(0 : BoundedContDiffQuat n k) = 0 := by rfl
/-- Function coercion of addition in `BoundedContDiffQuat n k`. -/
@[simp, grind =] theorem coe_add (f g : BoundedContDiffQuat n k) : ⇑(f + g) = ⇑f + ⇑g := by rfl
/-- Function coercion of negation in `BoundedContDiffQuat n k`. -/
@[simp, grind =] theorem coe_neg (f : BoundedContDiffQuat n k) : ⇑(-f) = -⇑f := by rfl
/-- Function coercion of subtraction in `BoundedContDiffQuat n k`. -/
@[simp, grind =] theorem coe_sub (f g : BoundedContDiffQuat n k) : ⇑(f - g) = ⇑f - ⇑g := by rfl
/-- Function coercion of real scalar multiplication in `BoundedContDiffQuat n k`. -/
@[simp, grind =] theorem coe_smul_real (c : ℝ) (f : BoundedContDiffQuat n k) :
    ⇑(c • f) = c • ⇑f := by rfl
/-- Function coercion of `ℍᵐᵒᵖ`-scalar multiplication in `BoundedContDiffQuat n k`. -/
@[simp, grind =] theorem coe_smul_quatOp (q : ℍᵐᵒᵖ) (f : BoundedContDiffQuat n k) :
    ⇑(q • f) = q • ⇑f := by rfl
/-- Function coercion of right quaternion scalar multiplication `f <• s`. -/
@[grind =] theorem coe_op_smul (f : BoundedContDiffQuat n k) (s : ℍ) :
    ⇑(f <• s) = fun x ↦ f x <• s := by rfl
/-- Pointwise evaluation of `0` in `BoundedContDiffQuat n k`. -/
@[simp, grind =] theorem zero_apply (x : EuclideanSpace ℝ (Fin n)) :
    (0 : BoundedContDiffQuat n k) x = 0 := by rfl
/-- Pointwise evaluation of addition in `BoundedContDiffQuat n k`. -/
@[simp, grind =] theorem add_apply (f g : BoundedContDiffQuat n k) (x : EuclideanSpace ℝ (Fin n)) :
    (f + g) x = f x + g x := by rfl
/-- Pointwise evaluation of negation in `BoundedContDiffQuat n k`. -/
@[simp, grind =] theorem neg_apply (f : BoundedContDiffQuat n k) (x : EuclideanSpace ℝ (Fin n)) :
    (-f) x = -f x := by rfl
/-- Pointwise evaluation of subtraction in `BoundedContDiffQuat n k`. -/
@[simp, grind =] theorem sub_apply (f g : BoundedContDiffQuat n k) (x : EuclideanSpace ℝ (Fin n)) :
    (f - g) x = f x - g x := by rfl
/-- Pointwise evaluation of real scalar multiplication in `BoundedContDiffQuat n k`. -/
@[simp, grind =] theorem smul_real_apply (c : ℝ) (f : BoundedContDiffQuat n k)
    (x : EuclideanSpace ℝ (Fin n)) : (c • f) x = c • f x := by rfl
/-- Pointwise evaluation of right quaternion scalar multiplication `(f <• s) x = f x * s`. -/
@[simp, grind =] theorem op_smul_apply (f : BoundedContDiffQuat n k) (s : ℍ)
    (x : EuclideanSpace ℝ (Fin n)) : (f <• s) x = f x * s := by rfl

instance instAddCommGroup : AddCommGroup (BoundedContDiffQuat n k) :=
  DFunLike.coe_injective.addCommGroup (fun f ↦ ⇑f) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def toBCk (f : BoundedContDiffQuat n k) : BCk (EuclideanSpace ℝ (Fin n)) ℍ k :=
  ⟨f.toFun, f.contDiff', f.bddAbove'⟩
private def ofBCk (f : BCk (EuclideanSpace ℝ (Fin n)) ℍ k) : BoundedContDiffQuat n k :=
  ⟨f.toFun, f.contDiff', f.bddAbove'⟩

instance instNormedAddCommGroup : NormedAddCommGroup (BoundedContDiffQuat n k) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun f :=
        ∑ j ∈ Finset.range (k + 1), ⨆ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ j f x‖
      map_zero' := by exact norm_zero (E := BCk (EuclideanSpace ℝ (Fin n)) ℍ k)
      add_le' f g := by exact norm_add_le (toBCk f) (toBCk g)
      neg' f := by exact norm_neg (toBCk f)
      eq_zero_of_map_eq_zero' f hf := by
        have heq : toBCk f = 0 := norm_eq_zero.mp hf
        exact DFunLike.coe_injective (congrArg BCk.toFun heq) }

/-- Norm formula on $C^k_b(\mathbb{R}^n, \mathbb{H})$ as the sum of suprema of iterated Fréchet
derivatives up to order $k$. -/
theorem norm_def (f : BoundedContDiffQuat n k) :
    ‖f‖ = ∑ j ∈ Finset.range (k + 1),
      ⨆ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ j f x‖ := by rfl

instance instModuleReal : Module ℝ (BoundedContDiffQuat n k) :=
  DFunLike.coe_injective.module ℝ ⟨⟨fun f ↦ ⇑f, coe_zero⟩, coe_add⟩ coe_smul_real
instance instNormedSpaceReal : NormedSpace ℝ (BoundedContDiffQuat n k) where
  norm_smul_le c f := by exact norm_smul_le c (toBCk f)
instance instModuleQuatOp : Module ℍᵐᵒᵖ (BoundedContDiffQuat n k) :=
  DFunLike.coe_injective.module ℍᵐᵒᵖ ⟨⟨fun f ↦ ⇑f, coe_zero⟩, coe_add⟩ coe_smul_quatOp
instance instIsScalarTowerRealQuatOp : IsScalarTower ℝ ℍᵐᵒᵖ (BoundedContDiffQuat n k) where
  smul_assoc r q f := by exact DFunLike.coe_injective (smul_assoc r q ⇑f)

private theorem norm_smul_quatOp_le (q : ℍᵐᵒᵖ) (f : BoundedContDiffQuat n k) :
    ‖q • f‖ ≤ ‖q‖ * ‖f‖ := by
  rw [norm_def, norm_def, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← ciSup_const_mul_nonneg (norm_nonneg q) (f.bddAbove_iteratedFDeriv hjk)]
  refine ciSup_le fun x ↦ ?_
  have hb : BddAbove (Set.range fun y ↦ ‖q‖ * ‖iteratedFDeriv ℝ j f y‖) := by
    obtain ⟨M, hM⟩ := f.bddAbove_iteratedFDeriv hjk
    exact ⟨‖q‖ * M, by rintro _ ⟨y, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨y, rfl⟩) (by simp)⟩
  rw [coe_smul_quatOp]
  exact (norm_iteratedFDeriv_quatOp_smul_le q f.contDiff hjk x).trans (le_ciSup hb x)

instance instNormSMulClassQuatOp : NormSMulClass ℍᵐᵒᵖ (BoundedContDiffQuat n k) where
  norm_smul q f := by
    refine le_antisymm (norm_smul_quatOp_le q f) ?_
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      calc ‖q‖ * ‖f‖ = ‖q‖ * ‖q⁻¹ • (q • f)‖ := by rw [inv_smul_smul₀ hq]
        _ ≤ ‖q‖ * (‖q⁻¹‖ * ‖q • f‖) :=
            mul_le_mul_of_nonneg_left (norm_smul_quatOp_le q⁻¹ (q • f)) hq_pos.le
        _ = ‖q • f‖ := by rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul]

private def equivBCk : BoundedContDiffQuat n k ≃ₗᵢ[ℝ] BCk (EuclideanSpace ℝ (Fin n)) ℍ k where
  toFun := toBCk; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := ofBCk; left_inv _ := rfl; right_inv _ := rfl; norm_map' _ := rfl

instance instCompleteSpaceBoundedContDiffQuat : CompleteSpace (BoundedContDiffQuat n k) := by
  rw [completeSpace_iff_isComplete_range equivBCk.isometry.isUniformInducing,
    equivBCk.surjective.range_eq]
  exact isComplete_univ

/-- Each iterated Fréchet derivative of order `j ≤ k` is bounded pointwise by `‖f‖`. -/
theorem norm_iteratedFDeriv_le_norm (f : BoundedContDiffQuat n k) {j : ℕ} (hj : j ≤ k)
    (x : EuclideanSpace ℝ (Fin n)) : ‖iteratedFDeriv ℝ j f x‖ ≤ ‖f‖ := by
  rw [norm_def]
  have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (le_ciSup (f.bddAbove_iteratedFDeriv hj) x).trans
    (Finset.single_le_sum (fun _ _ ↦ ciSup_nonneg_of_nonneg fun _ ↦ norm_nonneg _) hmem)

/-- Pointwise evaluation bound `‖f x‖ ≤ ‖f‖` on `BoundedContDiffQuat n k`. -/
theorem norm_apply_le (f : BoundedContDiffQuat n k) (x : EuclideanSpace ℝ (Fin n)) :
    ‖f x‖ ≤ ‖f‖ := by simpa using f.norm_iteratedFDeriv_le_norm (Nat.zero_le k) x

/-- Pointwise first Fréchet derivative bound `‖fderiv ℝ f x‖ ≤ ‖f‖` when `1 ≤ k`. -/
theorem norm_fderiv_le_norm (f : BoundedContDiffQuat n k) (hk : 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ f x‖ ≤ ‖f‖ := by
  simpa [norm_iteratedFDeriv_one] using f.norm_iteratedFDeriv_le_norm hk x

/-- Pointwise second Fréchet derivative bound `‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖f‖` when `2 ≤ k`. -/
theorem norm_fderiv_fderiv_le_norm (f : BoundedContDiffQuat n k) (hk : 2 ≤ k)
    (x : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖f‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
  exact f.norm_iteratedFDeriv_le_norm hk x

/-- Explicit norm bound criterion for `BoundedContDiffQuat n k` from uniform bounds on each
iterated Fréchet derivative. -/
theorem norm_le_of_forall_iteratedFDeriv_le (f : BoundedContDiffQuat n k) {B : ℕ → ℝ}
    (hB : ∀ j ≤ k, ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ j f x‖ ≤ B j) :
    ‖f‖ ≤ ∑ j ∈ Finset.range (k + 1), B j := by
  rw [norm_def]
  exact Finset.sum_le_sum fun j hj ↦ ciSup_le (hB j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- Constructs an element of $C^0_b(\mathbb{R}^n, \mathbb{H})$ from a bounded continuous map. -/
def ofContinuousBounded (f : EuclideanSpace ℝ (Fin n) → ℍ) (hf : Continuous f)
    (M : ℝ) (hM : ∀ x, ‖f x‖ ≤ M) : BoundedContDiffQuat n 0 where
  toFun := f; contDiff' := contDiff_zero.mpr hf
  bddAbove' j hj := by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact ⟨M, by rintro _ ⟨x, rfl⟩; simpa [norm_iteratedFDeriv_zero] using hM x⟩
/-- Coercion of `ofContinuousBounded` to the underlying function. -/
@[simp, grind =] theorem coe_ofContinuousBounded (f : EuclideanSpace ℝ (Fin n) → ℍ)
    (hf : Continuous f) (M : ℝ) (hM : ∀ x, ‖f x‖ ≤ M) :
    ⇑(ofContinuousBounded f hf M hM) = f := by rfl
/-- Norm bound `‖ofContinuousBounded f hf M hM‖ ≤ M`. -/
theorem norm_ofContinuousBounded_le (f : EuclideanSpace ℝ (Fin n) → ℍ) (hf : Continuous f)
    (M : ℝ) (hM : ∀ x, ‖f x‖ ≤ M) : ‖ofContinuousBounded f hf M hM‖ ≤ M := by
  refine (norm_le_of_forall_iteratedFDeriv_le _ (B := fun _ ↦ M) fun j hj x ↦ ?_).trans_eq (by simp)
  obtain rfl : j = 0 := Nat.le_zero.mp hj; simpa [norm_iteratedFDeriv_zero] using hM x

/-- Constructs an element of $C^1_b(\mathbb{R}^n, \mathbb{H})$ from a $C^1$ map with bounded value
and first Fréchet derivative. -/
def ofContDiffOneBounded (f : EuclideanSpace ℝ (Fin n) → ℍ) (hf : ContDiff ℝ 1 f)
    (M₀ M₁ : ℝ) (h₀ : ∀ x, ‖f x‖ ≤ M₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) :
    BoundedContDiffQuat n 1 where
  toFun := f; contDiff' := hf
  bddAbove' j hj := by
    interval_cases j
    · exact ⟨M₀, by rintro _ ⟨x, rfl⟩; simpa [norm_iteratedFDeriv_zero] using h₀ x⟩
    · exact ⟨M₁, by rintro _ ⟨x, rfl⟩; simpa [norm_iteratedFDeriv_one] using h₁ x⟩
/-- Coercion of `ofContDiffOneBounded` to the underlying function. -/
@[simp, grind =] theorem coe_ofContDiffOneBounded (f : EuclideanSpace ℝ (Fin n) → ℍ)
    (hf : ContDiff ℝ 1 f) (M₀ M₁ : ℝ) (h₀ : ∀ x, ‖f x‖ ≤ M₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) :
    ⇑(ofContDiffOneBounded f hf M₀ M₁ h₀ h₁) = f := by rfl
/-- Norm bound `‖ofContDiffOneBounded f hf M₀ M₁ h₀ h₁‖ ≤ M₀ + M₁`. -/
theorem norm_ofContDiffOneBounded_le (f : EuclideanSpace ℝ (Fin n) → ℍ) (hf : ContDiff ℝ 1 f)
    (M₀ M₁ : ℝ) (h₀ : ∀ x, ‖f x‖ ≤ M₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) :
    ‖ofContDiffOneBounded f hf M₀ M₁ h₀ h₁‖ ≤ M₀ + M₁ := by
  refine (norm_le_of_forall_iteratedFDeriv_le _
    (B := fun j ↦ if j = 0 then M₀ else M₁) fun j hj x ↦ ?_).trans_eq ?_
  · interval_cases j
    · simpa [norm_iteratedFDeriv_zero] using h₀ x
    · simpa [norm_iteratedFDeriv_one] using h₁ x
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- Constructs an element of $C^2_b(\mathbb{R}^n, \mathbb{H})$ from a $C^2$ map with bounded value
and first two Fréchet derivatives. -/
def ofContDiffTwoBounded (f : EuclideanSpace ℝ (Fin n) → ℍ) (hf : ContDiff ℝ 2 f)
    (M₀ M₁ M₂ : ℝ) (h₀ : ∀ x, ‖f x‖ ≤ M₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂) : BoundedContDiffQuat n 2 where
  toFun := f; contDiff' := hf
  bddAbove' j hj := by
    interval_cases j
    · exact ⟨M₀, by rintro _ ⟨x, rfl⟩; simpa [norm_iteratedFDeriv_zero] using h₀ x⟩
    · exact ⟨M₁, by rintro _ ⟨x, rfl⟩; simpa [norm_iteratedFDeriv_one] using h₁ x⟩
    · refine ⟨M₂, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]; exact h₂ x
/-- Coercion of `ofContDiffTwoBounded` to the underlying function. -/
@[simp, grind =] theorem coe_ofContDiffTwoBounded (f : EuclideanSpace ℝ (Fin n) → ℍ)
    (hf : ContDiff ℝ 2 f) (M₀ M₁ M₂ : ℝ) (h₀ : ∀ x, ‖f x‖ ≤ M₀)
    (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂) :
    ⇑(ofContDiffTwoBounded f hf M₀ M₁ M₂ h₀ h₁ h₂) = f := by rfl
/-- Norm bound `‖ofContDiffTwoBounded f hf M₀ M₁ M₂ h₀ h₁ h₂‖ ≤ M₀ + M₁ + M₂`. -/
theorem norm_ofContDiffTwoBounded_le (f : EuclideanSpace ℝ (Fin n) → ℍ) (hf : ContDiff ℝ 2 f)
    (M₀ M₁ M₂ : ℝ) (h₀ : ∀ x, ‖f x‖ ≤ M₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂) :
    ‖ofContDiffTwoBounded f hf M₀ M₁ M₂ h₀ h₁ h₂‖ ≤ M₀ + M₁ + M₂ := by
  refine (norm_le_of_forall_iteratedFDeriv_le _
    (B := fun j ↦ if j = 0 then M₀ else if j = 1 then M₁ else M₂) fun j hj x ↦ ?_).trans_eq ?_
  · interval_cases j
    · simpa [norm_iteratedFDeriv_zero] using h₀ x
    · simpa [norm_iteratedFDeriv_one] using h₁ x
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, coe_ofContDiffTwoBounded]
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]; exact h₂ x
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp

end BoundedContDiffQuat

/-! ### 2. Compatible Couple $(C^0_b, C^2_b)$ and Intermediate Embeddings -/

/-- Continuous right $\mathbb{H}$-linear inclusion $C^l_b(\mathbb{R}^n, \mathbb{H}) \hookrightarrow
C^k_b(\mathbb{R}^n, \mathbb{H})$ for $k \le l$, of norm at most $1$. -/
def ckLeInclusion (n : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    BoundedContDiffQuat n l →L[ℍᵐᵒᵖ] BoundedContDiffQuat n k :=
  let toK : BoundedContDiffQuat n l → BoundedContDiffQuat n k := fun f ↦
    { toFun := ⇑f, contDiff' := by exact f.contDiff.of_le (by exact_mod_cast hkl)
      bddAbove' := fun j hj ↦ by exact f.bddAbove_iteratedFDeriv (hj.trans hkl) }
  mkQuatCLM (LinearMap.mkContinuous
    { toFun := toK, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      rw [one_mul, BoundedContDiffQuat.norm_def, BoundedContDiffQuat.norm_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hkl 1))
        fun _ _ _ ↦ ciSup_nonneg_of_nonneg fun _ ↦ norm_nonneg _)) (fun _ _ ↦ rfl)
/-- Pointwise evaluation of `ckLeInclusion`. -/
@[simp, grind =] theorem ckLeInclusion_apply (n : ℕ) {k l : ℕ} (hkl : k ≤ l)
    (f : BoundedContDiffQuat n l) (x : EuclideanSpace ℝ (Fin n)) :
    ckLeInclusion n hkl f x = f x := by rfl
/-- Function coercion of `ckLeInclusion`. -/
@[simp, grind =] theorem coe_ckLeInclusion (n : ℕ) {k l : ℕ} (hkl : k ≤ l)
    (f : BoundedContDiffQuat n l) : ⇑(ckLeInclusion n hkl f) = ⇑f := by rfl
/-- Injectivity of the order-lowering inclusion `ckLeInclusion`. -/
theorem ckLeInclusion_injective (n : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    Function.Injective (ckLeInclusion n hkl) :=
  fun _ _ h ↦ DFunLike.coe_injective
    (by simpa using congrArg (fun u : BoundedContDiffQuat n k ↦ ⇑u) h)
/-- Norm contractivity `‖ckLeInclusion n hkl f‖ ≤ ‖f‖`. -/
theorem norm_ckLeInclusion_le (n : ℕ) {k l : ℕ} (hkl : k ≤ l) (f : BoundedContDiffQuat n l) :
    ‖ckLeInclusion n hkl f‖ ≤ ‖f‖ := by
  rw [BoundedContDiffQuat.norm_def, BoundedContDiffQuat.norm_def, coe_ckLeInclusion]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hkl 1))
    fun _ _ _ ↦ ciSup_nonneg_of_nonneg fun _ ↦ norm_nonneg _

/-- Continuous right $\mathbb{H}$-linear inclusion of $C^k_b(\mathbb{R}^n, \mathbb{H})$ into the
ambient space $\mathbb{R}^n \to \mathbb{H}$ equipped with the topology of pointwise convergence. -/
def ckToAmbientCLM (n k : ℕ) :
    BoundedContDiffQuat n k →L[ℍᵐᵒᵖ] (EuclideanSpace ℝ (Fin n) → ℍ) where
  toLinearMap := { toFun := fun f ↦ ⇑f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  cont := continuous_pi fun x ↦ by
    let evₗ : BoundedContDiffQuat n k →ₗ[ℝ] ℍ :=
      { toFun := fun f ↦ f x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (evₗ.mkContinuous 1 fun f ↦ by rw [one_mul]; exact f.norm_apply_le x).continuous
/-- Application of `ckToAmbientCLM` returns the underlying function. -/
@[simp, grind =] theorem ckToAmbientCLM_apply (n k : ℕ) (f : BoundedContDiffQuat n k) :
    ckToAmbientCLM n k f = ⇑f := by rfl
/-- Injectivity of `ckToAmbientCLM`. -/
theorem ckToAmbientCLM_injective (n k : ℕ) : Function.Injective (ckToAmbientCLM n k) :=
  fun _ _ h ↦ DFunLike.coe_injective h

/-- The quaternionic compatible couple $\big(C^0_b(\mathbb{R}^n, \mathbb{H}),
C^2_b(\mathbb{R}^n, \mathbb{H})\big)$ inside the Hausdorff ambient space
$\mathbb{R}^n \to \mathbb{H}$. -/
def ckQuatCouple (n : ℕ) :
    QuatCompatibleCouple (BoundedContDiffQuat n 0) (BoundedContDiffQuat n 2)
      (EuclideanSpace ℝ (Fin n) → ℍ) :=
  QuatCompatibleCouple.ofCLM (ckToAmbientCLM n 0) (ckToAmbientCLM n 2)
    (ckToAmbientCLM_injective n 0) (ckToAmbientCLM_injective n 2)
/-- First `ℝ`-couple embedding of `ckQuatCouple` into `EuclideanSpace ℝ (Fin n) → ℍ`. -/
@[simp, grind =] theorem ckQuatCouple_realCouple_embed₀ (n : ℕ) (f : BoundedContDiffQuat n 0) :
    (ckQuatCouple n).realCouple.embed₀ f = ⇑f := by rfl
/-- Second `ℝ`-couple embedding of `ckQuatCouple` into `EuclideanSpace ℝ (Fin n) → ℍ`. -/
@[simp, grind =] theorem ckQuatCouple_realCouple_embed₁ (n : ℕ) (f : BoundedContDiffQuat n 2) :
    (ckQuatCouple n).realCouple.embed₁ f = ⇑f := by rfl
/-- First endpoint embedding of `ckQuatCouple` into `EuclideanSpace ℝ (Fin n) → ℍ`. -/
@[grind =] theorem ckQuatCouple_embed₀ (n : ℕ) (f : BoundedContDiffQuat n 0) :
    (ckQuatCouple n).embed₀ f = ⇑f := by rfl
/-- Second endpoint embedding of `ckQuatCouple` into `EuclideanSpace ℝ (Fin n) → ℍ`. -/
@[grind =] theorem ckQuatCouple_embed₁ (n : ℕ) (f : BoundedContDiffQuat n 2) :
    (ckQuatCouple n).embed₁ f = ⇑f := by rfl

/-- Continuous right $\mathbb{H}$-linear embedding $(C^0_b \cap C^2_b)(\mathbb{R}^n, \mathbb{H})
\hookrightarrow C^1_b(\mathbb{R}^n, \mathbb{H})$. -/
def c2ToC1CLM (n : ℕ) : (ckQuatCouple n).InterSpace →L[ℍᵐᵒᵖ] BoundedContDiffQuat n 1 :=
  (ckLeInclusion n (Nat.le_succ 1)).comp (ckQuatCouple n).interSnd
/-- Function coercion of `c2ToC1CLM`. -/
@[simp, grind =] theorem coe_c2ToC1CLM (n : ℕ) (x : (ckQuatCouple n).InterSpace) :
    ⇑(c2ToC1CLM n x) = ⇑((ckQuatCouple n).interSnd x) := by rfl

/-- Continuous right $\mathbb{H}$-linear embedding $C^1_b(\mathbb{R}^n, \mathbb{H}) \hookrightarrow
(C^0_b + C^2_b)(\mathbb{R}^n, \mathbb{H})$. -/
def c1ToSumCLM (n : ℕ) : BoundedContDiffQuat n 1 →L[ℍᵐᵒᵖ] (ckQuatCouple n).SumSpace :=
  (ckQuatCouple n).fstToSum.comp (ckLeInclusion n (Nat.zero_le 1))
/-- Unfolding formula for `c1ToSumCLM`. -/
@[simp, grind =] theorem c1ToSumCLM_apply (n : ℕ) (f : BoundedContDiffQuat n 1) :
    c1ToSumCLM n f = (ckQuatCouple n).fstToSum (ckLeInclusion n (Nat.zero_le 1) f) := by rfl
/-- Injectivity of `c1ToSumCLM`. -/
theorem c1ToSumCLM_injective (n : ℕ) : Function.Injective (c1ToSumCLM n) :=
  (ckQuatCouple n).realCouple.fstToSum_injective.comp (ckLeInclusion_injective n (Nat.zero_le 1))
/-- Ambient function image of `c1ToSumCLM n f`. -/
@[grind =] theorem sumSpaceEmbed_c1ToSumCLM (n : ℕ) (f : BoundedContDiffQuat n 1) :
    (ckQuatCouple n).sumSpaceEmbed (c1ToSumCLM n f) = ⇑f := by
  rw [c1ToSumCLM_apply, QuatCompatibleCouple.sumSpaceEmbed_fstToSum]; rfl

/-- $C^1_b(\mathbb{R}^n, \mathbb{H})$ is an intermediate right quaternionic Banach space between
$C^0_b(\mathbb{R}^n, \mathbb{H})$ and $C^2_b(\mathbb{R}^n, \mathbb{H})$. -/
theorem ckQuatCouple_isQuatIntermediate (n : ℕ) :
    (ckQuatCouple n).IsQuatIntermediate (c2ToC1CLM n) (c1ToSumCLM n) := by
  refine ⟨c1ToSumCLM_injective n, fun x ↦ ?_⟩
  rw [c1ToSumCLM_apply]; congr 1; apply DFunLike.coe_injective
  exact ((ckQuatCouple n).embed₀_interFst x :
    ⇑((ckQuatCouple n).interFst x) = ⇑((ckQuatCouple n).interSnd x)).symm

/-! ### 3. Membership of $C^1_b(\mathbb{R}^n, \mathbb{H})$ in $J_{1/2}(C^0_b, C^2_b)$ -/

private theorem norm_fderiv_le_landau (n : ℕ) (u : BoundedContDiffQuat n 2)
    (u₀ : BoundedContDiffQuat n 0) (hu : ⇑u₀ = ⇑u) {h : ℝ} (hh : 0 < h)
    (y : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ u y‖ ≤ (2 / h) * ‖u₀‖ + h * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    set w := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
    suffices hunit : ‖fderiv ℝ u y w‖ ≤ (2 / h) * ‖u₀‖ + h * ‖u‖ by
      have hv_eq : v = ‖v‖ • w := by rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      calc ‖fderiv ℝ u y v‖ = ‖fderiv ℝ u y (‖v‖ • w)‖ := by rw [← hv_eq]
        _ = ‖v‖ * ‖fderiv ℝ u y w‖ := by rw [map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le]
        _ ≤ ((2 / h) * ‖u₀‖ + h * ‖u‖) * ‖v‖ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hunit hv_pos.le
    obtain ⟨u', hu'cd, hu'has⟩ := contDiff_succ_iff_hasFDerivAt.mp u.contDiff
    have hdiff_u' : Differentiable ℝ (fderiv ℝ ⇑u) :=
      (funext fun z ↦ (hu'has z).fderiv : fderiv ℝ ⇑u = u') ▸ hu'cd.differentiable (by positivity)
    have hball_mem : y + h • w ∈ Metric.closedBall y h := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hw_norm, mul_one,
        Real.norm_of_nonneg hh.le]
    have hdiff_on : ∀ z ∈ Metric.closedBall y h, ‖fderiv ℝ ⇑u z - fderiv ℝ ⇑u y‖ ≤ ‖u‖ * h := by
      intro z hz; have hzy : ‖z - y‖ ≤ h := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
      exact (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun a _ ↦ hdiff_u' a)
        (fun a _ ↦ u.norm_fderiv_fderiv_le_norm le_rfl a) (mem_univ y) (mem_univ z)).trans
        (mul_le_mul_of_nonneg_left hzy (norm_nonneg u))
    have htaylor : ‖u (y + h • w) - u y - fderiv ℝ ⇑u y (h • w)‖ ≤ (‖u‖ * h) * h := by
      calc ‖u (y + h • w) - u y - fderiv ℝ ⇑u y (h • w)‖
          = ‖u (y + h • w) - u y - fderiv ℝ ⇑u y ((y + h • w) - y)‖ := by rw [add_sub_cancel_left]
        _ ≤ (‖u‖ * h) * ‖(y + h • w) - y‖ :=
            (convex_closedBall y h).norm_image_sub_le_of_norm_fderiv_le'
              (fun z _ ↦ (hu'has z).differentiableAt) hdiff_on
              (Metric.mem_closedBall_self hh.le) hball_mem
        _ = (‖u‖ * h) * h := by
            rw [add_sub_cancel_left, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg hh.le]
    have hu_le (z : EuclideanSpace ℝ (Fin n)) : ‖u z‖ ≤ ‖u₀‖ := by
      rw [← hu]; exact u₀.norm_apply_le z
    have hmul : h * ‖fderiv ℝ ⇑u y w‖ ≤ 2 * ‖u₀‖ + ‖u‖ * h ^ 2 := by
      have hsmul : ‖fderiv ℝ ⇑u y (h • w)‖ = h * ‖fderiv ℝ ⇑u y w‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg hh.le]
      have hid : fderiv ℝ ⇑u y (h • w) =
          (u (y + h • w) - u y) - (u (y + h • w) - u y - fderiv ℝ ⇑u y (h • w)) := by abel
      have h1 : ‖fderiv ℝ ⇑u y (h • w)‖ ≤
          ‖u (y + h • w) - u y‖ + ‖u (y + h • w) - u y - fderiv ℝ ⇑u y (h • w)‖ := by
        simpa [← hid] using norm_sub_le (u (y + h • w) - u y)
          (u (y + h • w) - u y - fderiv ℝ ⇑u y (h • w))
      have h2 : ‖u (y + h • w) - u y‖ ≤ ‖u (y + h • w)‖ + ‖u y‖ := norm_sub_le _ _
      linarith [hu_le (y + h • w), hu_le y]
    exact ((le_div_iff₀' hh).mpr hmul).trans_eq (by have := hh.ne'; field_simp)

/-- **Class $J_{1/2}$ property for $C^1_b(\mathbb{R}^n, \mathbb{H})$**:
$C^1_b(\mathbb{R}^n, \mathbb{H}) \in J_{1/2}\big(C^0_b(\mathbb{R}^n, \mathbb{H}),
C^2_b(\mathbb{R}^n, \mathbb{H})\big)$ for every $n \in \mathbb{N}$. -/
theorem boundedContDiffQuat_one_inClassJ (n : ℕ) :
    (ckQuatCouple n).InClassJ (1 / 2) (c2ToC1CLM n) (c1ToSumCLM n) := by
  refine ⟨ckQuatCouple_isQuatIntermediate n, 4, by positivity, fun x ↦ ?_⟩
  set u₀ := (ckQuatCouple n).interFst x; set u := (ckQuatCouple n).interSnd x
  have hu_eq : ⇑u₀ = ⇑u := (ckQuatCouple n).embed₀_interFst x
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rcases eq_or_lt_of_le (norm_nonneg u₀) with hu0 | hu0_pos
  · have hu₀_zero : u₀ = 0 := norm_eq_zero.mp hu0.symm
    have hu_zero : u = 0 := DFunLike.coe_injective (by rw [← hu_eq, hu₀_zero]; rfl)
    have hx_zero : c2ToC1CLM n x = 0 := DFunLike.coe_injective (by simp [u, hu_zero])
    rw [hx_zero, norm_zero]; positivity
  · have hu0_le_u : ‖u₀‖ ≤ ‖u‖ := by
      rw [← (DFunLike.coe_injective hu_eq.symm : ckLeInclusion n (Nat.zero_le 2) u = u₀)]
      exact norm_ckLeInclusion_le n (Nat.zero_le 2) u
    have hu_pos : 0 < ‖u‖ := hu0_pos.trans_le hu0_le_u
    set a := ‖u₀‖ ^ (1 / 2 : ℝ); set b := ‖u‖ ^ (1 / 2 : ℝ)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hu0_pos _
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hu_pos _
    have ha_sq : a * a = ‖u₀‖ := by rw [← Real.rpow_add hu0_pos]; norm_num
    have hb_sq : b * b = ‖u‖ := by rw [← Real.rpow_add hu_pos]; norm_num
    have hab_le : a ≤ b := Real.rpow_le_rpow hu0_pos.le hu0_le_u (by positivity)
    have hlandau (y : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ u y‖ ≤ 3 * a * b := by
      refine (norm_fderiv_le_landau n u u₀ hu_eq (div_pos ha_pos hb_pos) y).trans_eq ?_
      rw [← ha_sq, ← hb_sq]; have := ha_pos.ne'; have := hb_pos.ne'; field_simp; ring
    refine (BoundedContDiffQuat.norm_le_of_forall_iteratedFDeriv_le (c2ToC1CLM n x)
      (B := fun j ↦ if j = 0 then a * b else 3 * a * b) ?_).trans_eq ?_
    · intro j hj y; interval_cases j
      · simp only [↓reduceIte, norm_iteratedFDeriv_zero, coe_c2ToC1CLM]
        calc ‖u y‖ = ‖u₀ y‖ := by rw [hu_eq]
          _ ≤ ‖u₀‖ := u₀.norm_apply_le y
          _ = a * a := ha_sq.symm
          _ ≤ a * b := mul_le_mul_of_nonneg_left hab_le ha_pos.le
      · simp only [one_ne_zero, ↓reduceIte, norm_iteratedFDeriv_one, coe_c2ToC1CLM]
        exact hlandau y
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp only [↓reduceIte, one_ne_zero]; ring

end Papers.arxiv_2402_10383
