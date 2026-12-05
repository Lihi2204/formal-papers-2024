module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "Wiener
   pairs of Banach algebras of operator-valued matrices", arXiv:2407.16416 (v1),
   https://arxiv.org/abs/2407.16416, DOI: https://doi.org/10.1016/j.jmaa.2025.129525. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16416.Common

import PaperLib.Analysis.BanachAlgebra.BeurlingWiener
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# The Baskakov–Gohberg–Sjöstrand Algebra for arXiv:2407.16416

Formalization of Section 5 of Köhldorfer and Balazs, *Wiener pairs of Banach algebras of
operator-valued matrices* (`arXiv:2407.16416`), establishing the `B(H)`-valued weighted
Baskakov–Gohberg–Sjöstrand algebra `C_ν(ℤ^d; B(H))`, its boundedness on `ℓ^p_m(ℤ^d; H)`, its
unital Banach `⋆`-algebra structure, and Baskakov's Wiener-pair and symmetry theorem under the
GRS condition via modulation unitaries and the noncommutative Bochner–Phillips theorem, proved
purely under standard Lean axioms.

## Main declarations

* `diagSup`, `BaskakovMatrix`, `sideDiagOp`, `norm_sideDiagOp_eq_diagSup`: side-diagonal
  suprema `d_M(l) = ⨆ k, ‖M_{k, k - l}‖`, Banach space `C_ν`, and side-diagonal operators.
* `baskakovActionCLM`, `norm_baskakovActionCLM_le`, `toOpOfOneLe`: bounded action on
  `ℓ^p_m(ℤ^d; H)` for `ν`-moderate weights `m` and `1 ≤ p ≤ ∞` (Proposition 5.1).
* `BaskakovMatrix.instNormedRing`, `BaskakovMatrix.instStarRing`, `BaskakovMatrix.toOp`,
  `BaskakovMatrix.toOpStarAlgHom`, `BaskakovMatrix.baskakovSolidMatrixAlgebra`: unital Banach
  `⋆`-algebra and solid matrix embedding into `B(ℓ²(ℤ^d; H))` (Proposition 5.2).
* `modOp`, `modOpTorus`, `toWeightedConv`, `evalTorus_toWeightedConv`,
  `tsum_exp_I_inner_intVec_smul_eq_zero`, `baskakov_isWienerPair`,
  `baskakov_isSymmetricStarAlgebra`: torus modulations, Fourier uniqueness, and Baskakov's
  Wiener-pair and symmetry theorem under GRS (Theorem 5.3).
-/

public section

noncomputable section

open Filter Topology PaperLib
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

/-! ### 1. Side-Diagonal Suprema, Baskakov–Gohberg–Sjöstrand Space, and Side Diagonals -/

section DiagSupSection

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The `l`-th side-diagonal supremum `d_M(l) = ⨆ k : ℤ^d, ‖M_{k, k - l}‖`. -/
def diagSup (M : OpMatrix (Fin d → ℤ) H) (l : Fin d → ℤ) : ℝ :=
  ⨆ k : Fin d → ℤ, ‖M k (k - l)‖

/-- Definitional unfolding of `diagSup`. -/
theorem diagSup_def (M : OpMatrix (Fin d → ℤ) H) (l : Fin d → ℤ) :
    diagSup M l = ⨆ k : Fin d → ℤ, ‖M k (k - l)‖ := by rw [diagSup]

theorem diagSup_nonneg (M : OpMatrix (Fin d → ℤ) H) (l : Fin d → ℤ) : 0 ≤ diagSup M l := by
  rw [diagSup_def]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _

theorem ofReal_diagSup_eq_baskakovDiagENorm {M : OpMatrix (Fin d → ℤ) H} {l : Fin d → ℤ}
    (hM : baskakovDiagENorm M l < ⊤) : ENNReal.ofReal (diagSup M l) = baskakovDiagENorm M l := by
  rw [diagSup_def, baskakovDiagENorm_def]
  have hle (k : Fin d → ℤ) : ‖M k (k - l)‖ ≤ (baskakovDiagENorm M l).toReal := by
    have hk : ENNReal.ofReal ‖M k (k - l)‖ ≤ baskakovDiagENorm M l := by
      rw [baskakovDiagENorm_def]; exact le_iSup (fun m ↦ ENNReal.ofReal ‖M m (m - l)‖) k
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hM.ne hk
  refine le_antisymm ((ENNReal.ofReal_le_ofReal (ciSup_le hle)).trans_eq ?_)
    (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (le_ciSup ⟨_, Set.forall_mem_range.mpr hle⟩ k))
  rw [ENNReal.ofReal_toReal hM.ne, baskakovDiagENorm_def]

theorem norm_entry_le_diagSup {M : OpMatrix (Fin d → ℤ) H} {l : Fin d → ℤ}
    (hM : baskakovDiagENorm M l < ⊤) (k : Fin d → ℤ) : ‖M k (k - l)‖ ≤ diagSup M l := by
  rw [← ENNReal.ofReal_le_ofReal_iff (diagSup_nonneg M l), ofReal_diagSup_eq_baskakovDiagENorm hM,
    baskakovDiagENorm_def]
  exact le_iSup (fun m ↦ ENNReal.ofReal ‖M m (m - l)‖) k

theorem norm_le_diagSup_sub {M : OpMatrix (Fin d → ℤ) H} {k l : Fin d → ℤ}
    (hM : baskakovDiagENorm M (k - l) < ⊤) : ‖M k l‖ ≤ diagSup M (k - l) := by
  simpa only [sub_sub_cancel] using norm_entry_le_diagSup hM k

theorem diagSup_le_of_forall_le {M : OpMatrix (Fin d → ℤ) H} {l : Fin d → ℤ} {C : ℝ}
    (hM : ∀ k, ‖M k (k - l)‖ ≤ C) : diagSup M l ≤ C := by rw [diagSup_def]; exact ciSup_le hM

@[simp, grind =] theorem diagSup_zero (l : Fin d → ℤ) :
    diagSup (0 : OpMatrix (Fin d → ℤ) H) l = 0 := by simp [diagSup_def]

@[simp, grind =] theorem diagSup_neg (M : OpMatrix (Fin d → ℤ) H) (l : Fin d → ℤ) :
    diagSup (-M) l = diagSup M l := by simp [diagSup_def]

@[simp, grind =] theorem diagSup_opMatrixStar [CompleteSpace H] (M : OpMatrix (Fin d → ℤ) H)
    (l : Fin d → ℤ) : diagSup (opMatrixStar M) l = diagSup M (-l) := by
  simp only [diagSup_def, norm_opMatrixStar_apply]
  exact (Equiv.subRight l).iSup_congr fun k ↦ by simp [show k - l - -l = k by abel]

end DiagSupSection

/-- The weighted Baskakov–Gohberg–Sjöstrand space `C_ν(ℤ^d; B(H))` of `B(H)`-valued operator
matrices `M` with finite extended norm `baskakovENorm ν M < ⊤`. -/
structure BaskakovMatrix {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ where
  /-- Package a raw operator matrix with finite `baskakovENorm` as a `BaskakovMatrix`. -/
  ofMatrix ::
  /-- The underlying `B(H)`-valued matrix indexed by `(Fin d → ℤ) × (Fin d → ℤ)`. -/
  toMatrix : OpMatrix (Fin d → ℤ) H
  /-- Finiteness of the weighted Baskakov–Gohberg–Sjöstrand extended norm. -/
  baskakovENorm_lt_top : baskakovENorm ν toMatrix < ⊤

namespace BaskakovMatrix
section BanachSpace

variable {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[ext] theorem ext {A B : BaskakovMatrix ν H} (h : ∀ k l, A.toMatrix k l = B.toMatrix k l) :
    A = B := by cases A; cases B; congr 1; exact funext₂ h
@[simp] theorem toMatrix_ofMatrix (M : OpMatrix (Fin d → ℤ) H) (hM : baskakovENorm ν M < ⊤) :
    (ofMatrix M hM : BaskakovMatrix ν H).toMatrix = M := rfl
@[simp] theorem ofMatrix_toMatrix (A : BaskakovMatrix ν H) :
    ofMatrix A.toMatrix A.baskakovENorm_lt_top = A := rfl
theorem toMatrix_injective :
    Function.Injective (toMatrix : BaskakovMatrix ν H → OpMatrix (Fin d → ℤ) H) :=
  fun _ _ h ↦ ext fun k l ↦ by rw [h]

theorem baskakovDiagENorm_lt_top [Fact (∀ x, 0 < ν x)] (A : BaskakovMatrix ν H)
    (l : Fin d → ℤ) : baskakovDiagENorm A.toMatrix l < ⊤ := by
  have hle := (le_tsum (fun m ↦ baskakovDiagENorm A.toMatrix m *
      ENNReal.ofReal (ν (DiscreteConvolution.intVec m))) l).trans_lt <| by
    rw [← baskakovENorm_def]; exact A.baskakovENorm_lt_top
  by_contra htop; rw [not_lt_top_iff] at htop
  rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr ((Fact.out : ∀ x, 0 < ν x) _)).ne'] at hle
  exact lt_irrefl ⊤ hle

lemma baskakovENorm_smul_le (c : ℂ) (M : OpMatrix (Fin d → ℤ) H) :
    baskakovENorm ν (c • M) ≤ ENNReal.ofReal ‖c‖ * baskakovENorm ν M := by
  rw [baskakovENorm_def, baskakovENorm_def, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun l ↦ ?_; rw [← mul_assoc]; refine mul_le_mul_left ?_ _
  rw [baskakovDiagENorm_def, baskakovDiagENorm_def, ENNReal.mul_iSup]
  exact iSup_mono fun k ↦ (ENNReal.ofReal_le_ofReal (norm_smul_le c (M k (k - l)))).trans_eq
    (ENNReal.ofReal_mul (norm_nonneg c))

instance instZero : Zero (BaskakovMatrix ν H) :=
  ⟨ofMatrix 0 (by simp [baskakovENorm_def, baskakovDiagENorm_def])⟩
@[simp, grind =] theorem toMatrix_zero (k l : Fin d → ℤ) :
    (0 : BaskakovMatrix ν H).toMatrix k l = 0 := rfl
instance instNeg : Neg (BaskakovMatrix ν H) :=
  ⟨fun A ↦ ofMatrix (-A.toMatrix) (by
    simpa only [baskakovENorm_def, baskakovDiagENorm_def, Pi.neg_apply, norm_neg] using
      A.baskakovENorm_lt_top)⟩
@[simp, grind =] theorem toMatrix_neg (A : BaskakovMatrix ν H) (k l : Fin d → ℤ) :
    (-A).toMatrix k l = -A.toMatrix k l := rfl
instance instAdd : Add (BaskakovMatrix ν H) :=
  ⟨fun A B ↦ ofMatrix (A.toMatrix + B.toMatrix) ((baskakovENorm_add_le ν _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨A.baskakovENorm_lt_top, B.baskakovENorm_lt_top⟩))⟩
@[simp, grind =] theorem toMatrix_add (A B : BaskakovMatrix ν H) (k l : Fin d → ℤ) :
    (A + B).toMatrix k l = A.toMatrix k l + B.toMatrix k l := rfl
instance instSub : Sub (BaskakovMatrix ν H) :=
  ⟨fun A B ↦ ofMatrix (A.toMatrix - B.toMatrix) (by
    rw [show A.toMatrix - B.toMatrix = fun k m ↦ A.toMatrix k m + (-B.toMatrix) k m from
      funext₂ fun _ _ ↦ sub_eq_add_neg _ _]
    exact (baskakovENorm_add_le ν A.toMatrix (-B.toMatrix)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨A.baskakovENorm_lt_top, (-B).baskakovENorm_lt_top⟩))⟩
@[simp, grind =] theorem toMatrix_sub (A B : BaskakovMatrix ν H) (k l : Fin d → ℤ) :
    (A - B).toMatrix k l = A.toMatrix k l - B.toMatrix k l := rfl
instance instSMulNat : SMul ℕ (BaskakovMatrix ν H) :=
  ⟨fun n A ↦ ofMatrix (n • A.toMatrix) (by
    rw [show n • A.toMatrix = (n : ℂ) • A.toMatrix from
      funext₂ fun _ _ ↦ (Nat.cast_smul_eq_nsmul ℂ n _).symm]
    exact (baskakovENorm_smul_le (n : ℂ) _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top A.baskakovENorm_lt_top))⟩
instance instSMulInt : SMul ℤ (BaskakovMatrix ν H) :=
  ⟨fun n A ↦ ofMatrix (n • A.toMatrix) (by
    rw [show n • A.toMatrix = (n : ℂ) • A.toMatrix from
      funext₂ fun _ _ ↦ (Int.cast_smul_eq_zsmul ℂ n _).symm]
    exact (baskakovENorm_smul_le (n : ℂ) _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top A.baskakovENorm_lt_top))⟩
instance instAddCommGroup : AddCommGroup (BaskakovMatrix ν H) :=
  Function.Injective.addCommGroup toMatrix toMatrix_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instSMul : SMul ℂ (BaskakovMatrix ν H) :=
  ⟨fun c A ↦ ofMatrix (c • A.toMatrix) ((baskakovENorm_smul_le c A.toMatrix).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top A.baskakovENorm_lt_top))⟩
@[simp, grind =] theorem toMatrix_smul (c : ℂ) (A : BaskakovMatrix ν H) (k l : Fin d → ℤ) :
    (c • A).toMatrix k l = c • A.toMatrix k l := rfl
instance instModule : Module ℂ (BaskakovMatrix ν H) :=
  Function.Injective.module ℂ ⟨⟨toMatrix, rfl⟩, fun _ _ ↦ rfl⟩ toMatrix_injective fun _ _ ↦ rfl

/-- Norm on `BaskakovMatrix ν H`, given by `(baskakovENorm ν A.toMatrix).toReal`. -/
instance instNorm : Norm (BaskakovMatrix ν H) := ⟨fun A ↦ (baskakovENorm ν A.toMatrix).toReal⟩
theorem norm_def (A : BaskakovMatrix ν H) : ‖A‖ = (baskakovENorm ν A.toMatrix).toReal := rfl
theorem ofReal_norm_eq_baskakovENorm (A : BaskakovMatrix ν H) :
    ENNReal.ofReal ‖A‖ = baskakovENorm ν A.toMatrix := by
  rw [norm_def, ENNReal.ofReal_toReal A.baskakovENorm_lt_top.ne]

instance instNormedAddCommGroup [Fact (∀ x, 0 < ν x)] : NormedAddCommGroup (BaskakovMatrix ν H) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by simp [norm_def, baskakovENorm_def, baskakovDiagENorm_def]
      neg' := fun A ↦ by simp [norm_def, baskakovENorm_def, baskakovDiagENorm_def]
      add_le' := fun A B ↦ by
        have hnn : ∀ X : BaskakovMatrix ν H, 0 ≤ ‖X‖ := fun _ ↦ ENNReal.toReal_nonneg
        rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnn A) (hnn B)),
          ofReal_norm_eq_baskakovENorm, ENNReal.ofReal_add (hnn A) (hnn B),
          ofReal_norm_eq_baskakovENorm, ofReal_norm_eq_baskakovENorm]
        exact baskakovENorm_add_le ν A.toMatrix B.toMatrix
      eq_zero_of_map_eq_zero' := fun A hA ↦ by
        have h0 : baskakovENorm ν A.toMatrix = 0 := by
          rw [← ofReal_norm_eq_baskakovENorm, hA, ENNReal.ofReal_zero]
        ext k l
        have hmul := le_antisymm
          ((ofReal_norm_mul_weight_le_baskakovENorm ν A.toMatrix k l).trans_eq h0) bot_le
        have hpos : ENNReal.ofReal (ν (DiscreteConvolution.intVec (k - l))) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr ((Fact.out : ∀ x, 0 < ν x) _)).ne'
        rw [norm_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp
          ((mul_eq_zero.mp hmul).resolve_right hpos)) (norm_nonneg _)), toMatrix_zero] }

instance instIsBoundedSMul [Fact (∀ x, 0 < ν x)] : IsBoundedSMul ℂ (BaskakovMatrix ν H) :=
  IsBoundedSMul.of_norm_smul_le fun c A ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg c) (norm_nonneg A)),
      ofReal_norm_eq_baskakovENorm, ENNReal.ofReal_mul (norm_nonneg c),
      ofReal_norm_eq_baskakovENorm]
    exact baskakovENorm_smul_le c A.toMatrix
instance instNormedSpace [Fact (∀ x, 0 < ν x)] : NormedSpace ℂ (BaskakovMatrix ν H) where
  norm_smul_le := norm_smul_le

private def diagLp [Fact (∀ x, 0 < ν x)] (A : BaskakovMatrix ν H) (l : Fin d → ℤ) :
    lp (fun _ : Fin d → ℤ ↦ (H →L[ℂ] H)) ∞ :=
  ⟨fun k ↦ A.toMatrix k (k - l), memℓp_infty ⟨diagSup A.toMatrix l, by
    rintro _ ⟨k, rfl⟩; exact norm_entry_le_diagSup (A.baskakovDiagENorm_lt_top l) k⟩⟩

private lemma norm_diagLp [Fact (∀ x, 0 < ν x)] (A : BaskakovMatrix ν H) (l : Fin d → ℤ) :
    ‖diagLp A l‖ = diagSup A.toMatrix l := by rw [lp.norm_eq_ciSup]; rfl

private lemma diagLp_mem [Fact (∀ x, 0 < ν x)] (A : BaskakovMatrix ν H) :
    Memℓp (fun l ↦ (ν ∘ DiscreteConvolution.intVec) l * ‖diagLp A l‖) 1 :=
  (lpENorm_lt_top_iff_memℓp one_ne_zero fun _ ↦ mul_nonneg
    ((Fact.out : ∀ x, 0 < ν x) _).le (norm_nonneg _)).mp <| by
    rw [lpENorm_one]; refine (tsum_congr fun l ↦ ?_).trans_lt <| by
      rw [← baskakovENorm_def ν A.toMatrix]; exact A.baskakovENorm_lt_top
    change ENNReal.ofReal (ν (DiscreteConvolution.intVec l) * ‖diagLp A l‖) =
      baskakovDiagENorm A.toMatrix l * ENNReal.ofReal (ν (DiscreteConvolution.intVec l))
    rw [norm_diagLp, mul_comm, ENNReal.ofReal_mul (diagSup_nonneg _ _),
      ofReal_diagSup_eq_baskakovDiagENorm (A.baskakovDiagENorm_lt_top l)]

/-- Canonical `ℂ`-linear isometric equivalence between `BaskakovMatrix ν H` and
`ℓ¹_{ν ∘ intVec}(ℤ^d; ℓ^∞(ℤ^d; B(H)))`. -/
def weightedLpEquiv [Fact (∀ x, 0 < ν x)]
    [Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k)] :
    BaskakovMatrix ν H ≃ₗᵢ[ℂ] SequenceSpace.WeightedLp 1 (ν ∘ DiscreteConvolution.intVec)
      Fact.out (lp (fun _ : Fin d → ℤ ↦ (H →L[ℂ] H)) ∞) where
  toFun A := SequenceSpace.WeightedLp.ofMemℓp (diagLp A) (diagLp_mem A)
  invFun f := ofMatrix (fun k l ↦ (f (k - l)) k) <| by
    have hbd : baskakovENorm ν (fun k l ↦ (f (k - l)) k) ≤
        lpENorm 1 (fun l ↦ ENNReal.ofReal ((ν ∘ DiscreteConvolution.intVec) l * ‖f l‖)) := by
      rw [baskakovENorm_def, lpENorm_one]; refine tsum_le_tsum fun l ↦ ?_
      have hdiag : baskakovDiagENorm (fun k m ↦ (f (k - m)) k) l ≤ ENNReal.ofReal ‖f l‖ := by
        rw [baskakovDiagENorm_def]
        exact iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (by
          simpa only [sub_sub_cancel] using lp.norm_apply_le_norm ENNReal.top_ne_zero (f l) k)
      rw [Function.comp_apply, mul_comm (ν _), ENNReal.ofReal_mul (norm_nonneg _)]
      exact mul_le_mul_left hdiag _
    exact hbd.trans_lt (by rw [lpENorm_eq_ofReal_weightedLp_norm]; exact ENNReal.ofReal_lt_top)
  left_inv A := by ext k l; simp [diagLp]
  right_inv f := by ext l k; simp [diagLp]
  map_add' _ _ := SequenceSpace.WeightedLp.ext fun _ ↦ lp.ext <| funext fun _ ↦ rfl
  map_smul' _ _ := SequenceSpace.WeightedLp.ext fun _ ↦ lp.ext <| funext fun _ ↦ rfl
  norm_map' A := by
    let y : SequenceSpace.WeightedLp 1 (ν ∘ DiscreteConvolution.intVec) Fact.out
        (lp (fun _ : Fin d → ℤ ↦ (H →L[ℂ] H)) ∞) :=
      SequenceSpace.WeightedLp.ofMemℓp (diagLp A) (diagLp_mem A)
    refine (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg y) (norm_nonneg A)).mp ?_
    change ENNReal.ofReal ‖y‖ = ENNReal.ofReal ‖A‖
    rw [← lpENorm_eq_ofReal_weightedLp_norm y, lpENorm_one, ofReal_norm_eq_baskakovENorm,
      baskakovENorm_def]
    refine tsum_congr fun l ↦ ?_
    change ENNReal.ofReal (ν (DiscreteConvolution.intVec l) * ‖diagLp A l‖) = _
    rw [mul_comm, ENNReal.ofReal_mul (norm_nonneg _), norm_diagLp,
      ofReal_diagSup_eq_baskakovDiagENorm (A.baskakovDiagENorm_lt_top l)]

@[simp, grind =] theorem weightedLpEquiv_apply [Fact (∀ x, 0 < ν x)]
    [Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k)]
    (A : BaskakovMatrix ν H) (l k : Fin d → ℤ) :
    (weightedLpEquiv A l) k = A.toMatrix k (k - l) := by rw [weightedLpEquiv]; rfl
@[simp, grind =] theorem weightedLpEquiv_symm_apply [Fact (∀ x, 0 < ν x)]
    [Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k)]
    (f : SequenceSpace.WeightedLp 1 (ν ∘ DiscreteConvolution.intVec) Fact.out
      (lp (fun _ : Fin d → ℤ ↦ (H →L[ℂ] H)) ∞)) (k l : Fin d → ℤ) :
    (weightedLpEquiv.symm f).toMatrix k l = (f (k - l)) k := by rw [weightedLpEquiv]; rfl

instance instCompleteSpace [CompleteSpace H] [Fact (∀ x, 0 < ν x)] :
    CompleteSpace (BaskakovMatrix ν H) :=
  have : Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k) :=
    ⟨fun _ ↦ (Fact.out : ∀ x, 0 < ν x) _⟩
  (weightedLpEquiv (d := d) (ν := ν)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

theorem hasSum_diagSup_mul_weight [Fact (∀ x, 0 < ν x)] (A : BaskakovMatrix ν H) :
    HasSum (fun l : Fin d → ℤ ↦ diagSup A.toMatrix l * ν (DiscreteConvolution.intVec l)) ‖A‖ := by
  have : Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k) :=
    ⟨fun _ ↦ (Fact.out : ∀ x, 0 < ν x) _⟩
  have hs := SequenceSpace.WeightedLp.hasSum_mul_norm_one (weightedLpEquiv A)
  have hs' : HasSum (fun l : Fin d → ℤ ↦ diagSup A.toMatrix l * ν (DiscreteConvolution.intVec l))
      ‖weightedLpEquiv A‖ := hs.congr_fun fun l ↦ by
    rw [Function.comp_apply, mul_comm, ← norm_diagLp A l]
    exact congrArg (ν (DiscreteConvolution.intVec l) * norm ·)
      (lp.ext <| funext fun k ↦ (weightedLpEquiv_apply A l k).symm)
  rwa [weightedLpEquiv.norm_map A] at hs'

theorem summable_diagSup_mul_weight [Fact (∀ x, 0 < ν x)] (A : BaskakovMatrix ν H) :
    Summable fun l : Fin d → ℤ ↦ diagSup A.toMatrix l * ν (DiscreteConvolution.intVec l) :=
  A.hasSum_diagSup_mul_weight.summable
theorem norm_eq_tsum_diagSup [Fact (∀ x, 0 < ν x)] (A : BaskakovMatrix ν H) :
    ‖A‖ = ∑' l : Fin d → ℤ, diagSup A.toMatrix l * ν (DiscreteConvolution.intVec l) :=
  A.hasSum_diagSup_mul_weight.tsum_eq.symm

end BanachSpace
end BaskakovMatrix

section SideDiagonal

variable {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ} [Fact (∀ x, 0 < ν x)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The `n`-th side-diagonal bounded operator `D_A(n)` on `ℓ²(ℤ^d; H)`. -/
def sideDiagOp (A : BaskakovMatrix ν H) (n : Fin d → ℤ) :
    BoundedHilbertSeqOp (Fin d → ℤ) H :=
  let C : ℝ := diagSup A.toMatrix n
  have hbd (k : Fin d → ℤ) : ‖A.toMatrix k (k - n)‖ ≤ C :=
    norm_entry_le_diagSup (A.baskakovDiagENorm_lt_top n) k
  let T : HilbertSeq (Fin d → ℤ) H →ₗ[ℂ] HilbertSeq (Fin d → ℤ) H :=
    { toFun := fun f ↦ ⟨fun k ↦ A.toMatrix k (k - n) (f (k - n)), memℓp_gen <| by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
          (((Equiv.subRight n).summable_iff.2
            ((lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))).mul_left (C ^ 2))
        simpa only [Function.comp_apply, Equiv.subRight_apply, ENNReal.toReal_ofNat,
          Real.rpow_two, ← mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
            ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hbd k)
              (norm_nonneg _))) 2⟩
      map_add' := fun f g ↦ lp.ext <| funext fun k ↦ by
        change A.toMatrix k (k - n) ((f + g) (k - n)) = _
        rw [lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply, map_add]
      map_smul' := fun c f ↦ lp.ext <| funext fun k ↦ by
        change A.toMatrix k (k - n) ((c • f) (k - n)) = _
        rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, map_smul]; rfl }
  T.mkContinuous C fun f ↦ lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (mul_nonneg (diagSup_nonneg _ _) (norm_nonneg f)) fun s ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      calc ∑ k ∈ s, ‖T f k‖ ^ 2
          ≤ ∑ k ∈ s, (C * ‖f (k - n)‖) ^ 2 := Finset.sum_le_sum fun k _ ↦
            pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hbd k) (norm_nonneg _))) 2
        _ = C ^ 2 * ∑ l ∈ s.map (Equiv.subRight n).toEmbedding, ‖f l‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum, Finset.sum_map, Equiv.toEmbedding_apply,
              Equiv.subRight_apply]
        _ ≤ (C * ‖f‖) ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by
              simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
                lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f _) (sq_nonneg C)

theorem sideDiagOp_def (A : BaskakovMatrix ν H) (n : Fin d → ℤ)
    (f : HilbertSeq (Fin d → ℤ) H) (k : Fin d → ℤ) :
    sideDiagOp A n f k = A.toMatrix k (k - n) (f (k - n)) := by rw [sideDiagOp]; rfl
@[simp, grind =] theorem sideDiagOp_apply_apply (A : BaskakovMatrix ν H) (n : Fin d → ℤ)
    (f : HilbertSeq (Fin d → ℤ) H) (k : Fin d → ℤ) :
    sideDiagOp A n f k = A.toMatrix k (k - n) (f (k - n)) := sideDiagOp_def A n f k
@[simp] theorem sideDiagOp_add (A B : BaskakovMatrix ν H) (n : Fin d → ℤ) :
    sideDiagOp (A + B) n = sideDiagOp A n + sideDiagOp B n := by
  ext f k; simp [sideDiagOp_apply_apply]
@[simp] theorem sideDiagOp_smul (c : ℂ) (A : BaskakovMatrix ν H) (n : Fin d → ℤ) :
    sideDiagOp (c • A) n = c • sideDiagOp A n := by
  ext f k; simp [sideDiagOp_apply_apply]

@[simp, grind =] theorem opMatrix_sideDiagOp (A : BaskakovMatrix ν H) (n k l : Fin d → ℤ) :
    InnerProductSpace.opMatrix (sideDiagOp A n) k l =
      if l = k - n then A.toMatrix k l else 0 := by
  ext v; rw [InnerProductSpace.opMatrix_apply, sideDiagOp_apply_apply]
  by_cases h : l = k - n
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h,
      InnerProductSpace.singleLpCLM_apply_ne (Ne.symm h), map_zero, zero_apply]

/-- Exact operator-norm identity `‖sideDiagOp A n‖ = diagSup A.toMatrix n`. -/
@[simp, grind =] theorem norm_sideDiagOp_eq_diagSup (A : BaskakovMatrix ν H) (n : Fin d → ℤ) :
    ‖sideDiagOp A n‖ = diagSup A.toMatrix n := by
  refine le_antisymm ?_ (diagSup_le_of_forall_le fun k ↦ by
    simpa only [opMatrix_sideDiagOp, ite_true] using
      InnerProductSpace.norm_opMatrix_le (sideDiagOp A n) k (k - n))
  rw [sideDiagOp]; exact LinearMap.mkContinuous_norm_le _ (diagSup_nonneg A.toMatrix n) _

omit [Fact (∀ x, 0 < ν x)] in
private def evalEntryCLM (k l : Fin d → ℤ) :
    BoundedHilbertSeqOp (Fin d → ℤ) H →L[ℂ] (H →L[ℂ] H) :=
  { toFun := fun T ↦ InnerProductSpace.opMatrix T k l
    map_add' := fun _ _ ↦ InnerProductSpace.opMatrix_add _ _ k l
    map_smul' := fun _ T ↦ InnerProductSpace.opMatrix_smul _ T k l
    cont := AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun T : BoundedHilbertSeqOp (Fin d → ℤ) H ↦ InnerProductSpace.opMatrix T k l
         map_add' := fun _ _ ↦ InnerProductSpace.opMatrix_add _ _ k l
         map_smul' := fun _ T ↦ InnerProductSpace.opMatrix_smul _ T k l } :
        BoundedHilbertSeqOp (Fin d → ℤ) H →ₗ[ℂ] (H →L[ℂ] H))
      1 fun T ↦ (InnerProductSpace.norm_opMatrix_le T k l).trans_eq (one_mul _).symm }
omit [Fact (∀ x, 0 < ν x)] in
private lemma evalEntryCLM_apply (k l : Fin d → ℤ) (T : BoundedHilbertSeqOp (Fin d → ℤ) H) :
    evalEntryCLM k l T = InnerProductSpace.opMatrix T k l := rfl

end SideDiagonal

/-! ### 2. Bounded Action on `ℓ^p_m(ℤ^d; H)` (Proposition 5.1) -/

section BoundedAction

variable {d : ℕ} {ν m : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma weightedLp_norm_le_of_norm_apply_le {ι B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedAddCommGroup B₂] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : ι → ℝ} {hw : ∀ i, 0 < w i} (u : SequenceSpace.WeightedLp p w hw B₁)
    (v : SequenceSpace.WeightedLp p w hw B₂) (h : ∀ i, ‖u i‖ ≤ ‖v i‖) : ‖u‖ ≤ ‖v‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact SequenceSpace.WeightedLp.norm_le_of_forall_mul_le u (norm_nonneg v)
      fun i ↦ (mul_le_mul_of_nonneg_left (h i) (hw i).le).trans
        (SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero v i)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    refine SequenceSpace.WeightedLp.norm_le_of_forall_sum_le hp_pos
      (norm_nonneg v) fun s ↦ (Finset.sum_le_sum fun i _ ↦
        Real.rpow_le_rpow (mul_nonneg (hw i).le (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (h i) (hw i).le) hp_pos.le).trans
          (SequenceSpace.WeightedLp.sum_rpow_le_norm_rpow hp_pos v s)

variable [CompleteSpace H] [Fact (∀ x, 0 < ν x)]

private lemma baskakovAction_mem [Fact (∀ k : Fin d → ℤ, 0 < (m ∘ DiscreteConvolution.intVec) k)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} (hC : 0 < C)
    (hmνC : ∀ x y : EuclideanSpace ℝ (Fin d), m (x + y) ≤ C * m x * ν y)
    (A : BaskakovMatrix ν H)
    (g : SequenceSpace.WeightedLp p (m ∘ DiscreteConvolution.intVec) Fact.out H) :
    (∀ k : Fin d → ℤ, Summable fun l : Fin d → ℤ ↦ A.toMatrix k l (g l)) ∧
      ∃ maj : SequenceSpace.WeightedLp p (m ∘ DiscreteConvolution.intVec) Fact.out ℝ,
        ‖maj‖ ≤ C * ‖A‖ * ‖g‖ ∧
        ∀ k : Fin d → ℤ, ‖∑' l : Fin d → ℤ, A.toMatrix k l (g l)‖ ≤ ‖maj k‖ := by
  have hmν : ∀ x y : Fin d → ℤ, (m ∘ DiscreteConvolution.intVec) (x + y) ≤
      C * (m ∘ DiscreteConvolution.intVec) x * (ν ∘ DiscreteConvolution.intVec) y := fun x y ↦ by
    simp only [Function.comp_apply, DiscreteConvolution.intVec_add]; exact hmνC _ _
  let dA : SequenceSpace.WeightedLp 1 (ν ∘ DiscreteConvolution.intVec)
      (fun _ ↦ (Fact.out : ∀ x, 0 < ν x) _) ℝ :=
    SequenceSpace.WeightedLp.ofMemℓp (diagSup A.toMatrix) (memℓp_gen <| by
      simp only [ENNReal.toReal_one, Real.rpow_one]
      exact A.summable_diagSup_mul_weight.congr fun l ↦ by
        rw [Function.comp_apply, Real.norm_of_nonneg (diagSup_nonneg _ _),
          Real.norm_of_nonneg (mul_nonneg ((Fact.out : ∀ x, 0 < ν x) _).le (diagSup_nonneg _ _)),
          mul_comm])
  have hdA_norm : ‖dA‖ = ‖A‖ := (SequenceSpace.WeightedLp.hasSum_mul_norm_one dA).unique
    (A.hasSum_diagSup_mul_weight.congr_fun fun l ↦ by
      change ν (DiscreteConvolution.intVec l) * ‖dA l‖ = _
      rw [mul_comm, SequenceSpace.WeightedLp.coe_ofMemℓp,
        Real.norm_of_nonneg (diagSup_nonneg _ _)])
  let c : SequenceSpace.WeightedLp p (m ∘ DiscreteConvolution.intVec) Fact.out ℝ :=
    SequenceSpace.WeightedLp.ofMemℓp (fun l ↦ ‖g l‖) (by
      simpa only [Real.norm_eq_abs, abs_norm] using g.memℓp_weighted)
  have hc_norm : ‖c‖ = ‖g‖ := le_antisymm
    (weightedLp_norm_le_of_norm_apply_le c g fun l ↦ by simp [c])
    (weightedLp_norm_le_of_norm_apply_le g c fun l ↦ by simp [c])
  have hsum_maj (k : Fin d → ℤ) :
      Summable fun l : Fin d → ℤ ↦ diagSup A.toMatrix (k - l) * ‖g l‖ :=
    (BanachAlgebra.summable_norm_weightedConv_apply hmν dA c k).congr fun l ↦ by
      simp only [smul_eq_mul, norm_mul, dA, c, SequenceSpace.WeightedLp.coe_ofMemℓp,
        Real.norm_of_nonneg (diagSup_nonneg _ _), Real.norm_of_nonneg (norm_nonneg _)]
  have hsum_norm (k : Fin d → ℤ) : Summable fun l : Fin d → ℤ ↦ ‖A.toMatrix k l (g l)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_le_diagSup_sub (A.baskakovDiagENorm_lt_top (k - l))) (norm_nonneg _))) (hsum_maj k)
  refine ⟨fun k ↦ (hsum_norm k).of_norm, BanachAlgebra.weightedConv hC hmν dA c,
    (BanachAlgebra.norm_weightedConv_le hC hmν dA c).trans_eq (by rw [hdA_norm, hc_norm]),
    fun k ↦ ?_⟩
  rw [BanachAlgebra.weightedConv_apply]
  refine ((norm_tsum_le_tsum_norm (hsum_norm k)).trans <|
    (hsum_norm k).tsum_le_tsum (fun l ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_le_diagSup_sub (A.baskakovDiagENorm_lt_top (k - l)))
        (norm_nonneg _))) (hsum_maj k)).trans ((Real.le_norm_self _).trans' ?_)
  exact le_of_eq <| tsum_congr fun l ↦ by
    change diagSup A.toMatrix (k - l) * ‖g l‖ = dA (k - l) • c l; simp [dA, c]

/-- Bounded action of `A : BaskakovMatrix ν H` on `ℓ^p_{m ∘ intVec}(ℤ^d; H)` for any
`ν`-moderate weight `m` and `1 ≤ p ≤ ∞` (Proposition 5.1). -/
def baskakovActionCLM [Fact (∀ k : Fin d → ℤ, 0 < (m ∘ DiscreteConvolution.intVec) k)]
    (hmν : WeightSpace.IsModerateWeight m ν) (A : BaskakovMatrix ν H)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SequenceSpace.WeightedLp p (m ∘ DiscreteConvolution.intVec) Fact.out H →L[ℂ]
      SequenceSpace.WeightedLp p (m ∘ DiscreteConvolution.intVec) Fact.out H :=
  let C := hmν.choose; have hC := hmν.choose_spec.1; have hmνC := hmν.choose_spec.2
  LinearMap.mkContinuous
    { toFun := fun g ↦ SequenceSpace.WeightedLp.ofMemℓp
        (fun k ↦ ∑' l : Fin d → ℤ, A.toMatrix k l (g l)) (by
          obtain ⟨_, maj, _, hmaj⟩ := baskakovAction_mem hC hmνC A g
          refine maj.memℓp_weighted.mono fun k ↦ ?_
          have hmk := ((Fact.out : ∀ j, 0 < (m ∘ DiscreteConvolution.intVec) j) k).le
          simp only [Real.norm_of_nonneg (mul_nonneg hmk (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hmaj k) hmk)
      map_add' := fun g₁ g₂ ↦ by
        ext k; simp only [SequenceSpace.WeightedLp.coe_ofMemℓp,
          SequenceSpace.WeightedLp.add_apply, map_add]
        exact ((baskakovAction_mem hC hmνC A g₁).1 k).tsum_add
          ((baskakovAction_mem hC hmνC A g₂).1 k)
      map_smul' := fun c g ↦ by
        ext k; simp only [SequenceSpace.WeightedLp.coe_ofMemℓp,
          SequenceSpace.WeightedLp.smul_apply, map_smul, RingHom.id_apply]
        exact ((baskakovAction_mem hC hmνC A g).1 k).tsum_const_smul c }
    (C * ‖A‖) fun g ↦ by
      obtain ⟨_, maj, hnorm, hmaj⟩ := baskakovAction_mem hC hmνC A g
      exact (weightedLp_norm_le_of_norm_apply_le _ maj hmaj).trans hnorm

theorem baskakovActionCLM_def [Fact (∀ k : Fin d → ℤ, 0 < (m ∘ DiscreteConvolution.intVec) k)]
    (hmν : WeightSpace.IsModerateWeight m ν) (A : BaskakovMatrix ν H)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : SequenceSpace.WeightedLp p (m ∘ DiscreteConvolution.intVec) Fact.out H)
    (k : Fin d → ℤ) :
    baskakovActionCLM hmν A p g k = ∑' l : Fin d → ℤ, A.toMatrix k l (g l) := by
  rw [baskakovActionCLM]; rfl

@[simp, grind =] theorem baskakovActionCLM_apply_apply
    [Fact (∀ k : Fin d → ℤ, 0 < (m ∘ DiscreteConvolution.intVec) k)]
    (hmν : WeightSpace.IsModerateWeight m ν) (A : BaskakovMatrix ν H)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : SequenceSpace.WeightedLp p (m ∘ DiscreteConvolution.intVec) Fact.out H)
    (k : Fin d → ℤ) :
    baskakovActionCLM hmν A p g k = ∑' l : Fin d → ℤ, A.toMatrix k l (g l) :=
  baskakovActionCLM_def hmν A p g k

theorem norm_baskakovActionCLM_le
    [Fact (∀ k : Fin d → ℤ, 0 < (m ∘ DiscreteConvolution.intVec) k)]
    (hmν : WeightSpace.IsModerateWeight m ν) {C : ℝ} (hC : 0 < C)
    (hmνC : ∀ x y : EuclideanSpace ℝ (Fin d), m (x + y) ≤ C * m x * ν y)
    (A : BaskakovMatrix ν H) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖baskakovActionCLM hmν A p‖ ≤ C * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le (norm_nonneg A)) fun g ↦ ?_
  obtain ⟨_, maj, hnorm, hmaj⟩ := baskakovAction_mem hC hmνC A g
  exact (weightedLp_norm_le_of_norm_apply_le _ maj fun k ↦ by
    simpa only [baskakovActionCLM_apply_apply] using hmaj k).trans hnorm

theorem exists_norm_baskakovActionCLM_le
    [Fact (∀ k : Fin d → ℤ, 0 < (m ∘ DiscreteConvolution.intVec) k)]
    (hmν : WeightSpace.IsModerateWeight m ν) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C > 0, ∀ A : BaskakovMatrix ν H, ‖baskakovActionCLM hmν A p‖ ≤ C * ‖A‖ := by
  have ⟨C, hC, hmνC⟩ := hmν; exact ⟨C, hC, fun A ↦ norm_baskakovActionCLM_le hmν hC hmνC A p⟩

omit [CompleteSpace H] in
private lemma summable_norm_sideDiagOp (hν1 : ∀ k : Fin d → ℤ, 1 ≤ ν (DiscreteConvolution.intVec k))
    (A : BaskakovMatrix ν H) : Summable fun n : Fin d → ℤ ↦ ‖sideDiagOp A n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ (norm_sideDiagOp_eq_diagSup A n).le.trans
      (le_mul_of_one_le_right (diagSup_nonneg _ _) (hν1 n)))
    A.summable_diagSup_mul_weight

private lemma summable_sideDiagOp (hν1 : ∀ k : Fin d → ℤ, 1 ≤ ν (DiscreteConvolution.intVec k))
    (A : BaskakovMatrix ν H) : Summable (sideDiagOp A) :=
  (summable_norm_sideDiagOp hν1 A).of_norm

/-- Specialization of Proposition 5.1 at `m = 1, p = 2` for weights satisfying `1 ≤ ν(intVec k)`,
giving a contractive linear embedding `BaskakovMatrix ν H →L[ℂ] B(ℓ²(ℤ^d; H))`. -/
def toOpOfOneLe (hν1 : ∀ k : Fin d → ℤ, 1 ≤ ν (DiscreteConvolution.intVec k)) :
    BaskakovMatrix ν H →L[ℂ] BoundedHilbertSeqOp (Fin d → ℤ) H :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ ∑' n : Fin d → ℤ, sideDiagOp A n
      map_add' := fun A B ↦ by
        simp only [sideDiagOp_add]
        exact (summable_sideDiagOp hν1 A).tsum_add (summable_sideDiagOp hν1 B)
      map_smul' := fun c A ↦ by
        simp only [sideDiagOp_smul, RingHom.id_apply]
        exact ((summable_sideDiagOp hν1 A).hasSum.const_smul c).tsum_eq }
    1 fun A ↦ by
      rw [one_mul]
      refine (norm_tsum_le_tsum_norm (summable_norm_sideDiagOp hν1 A)).trans ?_
      exact ((summable_norm_sideDiagOp hν1 A).tsum_le_tsum
        (fun n ↦ (norm_sideDiagOp_eq_diagSup A n).le.trans
          (le_mul_of_one_le_right (diagSup_nonneg _ _) (hν1 n)))
        A.summable_diagSup_mul_weight).trans_eq A.norm_eq_tsum_diagSup.symm

theorem toOpOfOneLe_def (hν1 : ∀ k : Fin d → ℤ, 1 ≤ ν (DiscreteConvolution.intVec k))
    (A : BaskakovMatrix ν H) :
    toOpOfOneLe hν1 A = ∑' n : Fin d → ℤ, sideDiagOp A n := by rw [toOpOfOneLe]; rfl

@[simp, grind =] theorem toOpOfOneLe_apply_apply
    (hν1 : ∀ k : Fin d → ℤ, 1 ≤ ν (DiscreteConvolution.intVec k))
    (A : BaskakovMatrix ν H) (f : HilbertSeq (Fin d → ℤ) H) (k : Fin d → ℤ) :
    toOpOfOneLe hν1 A f k = ∑' l : Fin d → ℤ, A.toMatrix k l (f l) := by
  let ev : BoundedHilbertSeqOp (Fin d → ℤ) H →+ H :=
    { toFun := fun T ↦ (T f) k
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  have hev : Continuous ev := AddMonoidHomClass.continuous_of_bound ev ‖f‖ fun T ↦
    (lp.norm_apply_le_norm (p := 2) (by norm_num) (T f) k).trans
      (mul_comm ‖T‖ ‖f‖ ▸ T.le_opNorm f)
  have hsum := ((summable_sideDiagOp hν1 A).hasSum.map ev hev).tsum_eq
  rw [show (toOpOfOneLe hν1 A f) k = ev (toOpOfOneLe hν1 A) from rfl, toOpOfOneLe_def, ← hsum,
    show (∑' b : Fin d → ℤ, (⇑ev ∘ sideDiagOp A) b) =
      ∑' b : Fin d → ℤ, A.toMatrix k (k - b) (f (k - b)) from
      tsum_congr fun n ↦ sideDiagOp_apply_apply A n f k]
  exact (Equiv.subLeft k).tsum_eq fun l ↦ A.toMatrix k l (f l)

@[simp, grind =] theorem opMatrix_toOpOfOneLe
    (hν1 : ∀ k : Fin d → ℤ, 1 ≤ ν (DiscreteConvolution.intVec k)) (A : BaskakovMatrix ν H) :
    InnerProductSpace.opMatrix (toOpOfOneLe hν1 A) = A.toMatrix := by
  ext k l v
  have hsum := ((summable_sideDiagOp hν1 A).hasSum.map (evalEntryCLM k l).toAddMonoidHom
    (evalEntryCLM k l).continuous).tsum_eq
  rw [show (InnerProductSpace.opMatrix (toOpOfOneLe hν1 A) k l) v =
      ((evalEntryCLM k l).toAddMonoidHom (toOpOfOneLe hν1 A)) v from rfl,
    toOpOfOneLe_def, ← hsum, tsum_eq_single (k - l)]
  · simp [evalEntryCLM_apply]
  · intro n hn; simp [evalEntryCLM_apply, ite_eq_right_iff.mpr fun (h : l = k - n) ↦ absurd (by
      simpa only [sub_sub_cancel] using congrArg (k - ·) h.symm) hn]

theorem norm_toOpOfOneLe_le (hν1 : ∀ k : Fin d → ℤ, 1 ≤ ν (DiscreteConvolution.intVec k))
    (A : BaskakovMatrix ν H) : ‖toOpOfOneLe hν1 A‖ ≤ ‖A‖ := by
  have h := (toOpOfOneLe hν1).le_opNorm A
  have h1 : ‖toOpOfOneLe (d := d) (ν := ν) (H := H) hν1‖ ≤ 1 := by
    rw [toOpOfOneLe]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact h.trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg A)).trans_eq (one_mul _))

theorem toOpOfOneLe_injective (hν1 : ∀ k : Fin d → ℤ, 1 ≤ ν (DiscreteConvolution.intVec k)) :
    Function.Injective (toOpOfOneLe hν1 : BaskakovMatrix ν H → BoundedHilbertSeqOp (Fin d → ℤ) H) :=
  fun A B h ↦ BaskakovMatrix.toMatrix_injective <| by
    rw [← opMatrix_toOpOfOneLe hν1 A, ← opMatrix_toOpOfOneLe hν1 B, h]

end BoundedAction


end Papers.arxiv_2407_16416
