module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "Discrete Zak Transform and
   Multi-window Gabor Systems on Discrete Periodic Sets", arXiv:2409.03423,
   https://arxiv.org/abs/2409.03423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.GCD.Basic

/-!
# Discrete Periodic Sets, Multi-window Gabor Systems, and Index Projections

Foundational definitions and number-theoretic lemmas for multi-window discrete Gabor systems on
$N\mathbb{Z}$-periodic subsets $\mathbb{S} \subseteq \mathbb{Z}$:

- $N\mathbb{Z}$-periodic subsets $\mathbb{S} \subseteq \mathbb{Z}$ (`IsPeriodicSet`), finite period
  sections $\mathbb{S}_K = \mathbb{S} \cap \{0, \dots, K-1\}$ (`periodSection`), and the closed
  Hilbert subspace $\ell^2(\mathbb{S}) \subseteq \ell^2(\mathbb{Z})$ (`l2Subspace`).
- Unitary modulation $E_{m/M}$ (`modulateOp`, `modulateSubspace`), translation $T_{nN}$
  (`translateOp`, `translateSubspace`), and multi-window discrete Gabor systems
  $\mathcal{G}(g, L, M, N)$ (`gaborSystem`, `gaborSystemAmbient`).
- Index subsets $\mathcal{K}_j = \{k \in \mathbb{N}_p : j + kM \in \mathbb{S}\}$ (`indexSetK`) and
  orthogonal projection matrices $\mathcal{K}(j)$ (`projMatrixK`, Lemma 9).
- $K\mathbb{Z}$-congruence (`IsCongruentMod`, Lemma 2) and Euclidean/Bézout decompositions
  (Lemmas 4 and 5).

## Main declarations

- `IsPeriodicSet`, `periodSection`, `l2Subspace`, `l2Subspace_isClosed`.
- `modulateOp`, `translateOp`, `modulateSubspace`, `translateSubspace`, `gaborSystem`,
  `gaborSystemAmbient`.
- `indexSetK`, `projMatrixK`, `projMatrixK_mul_self`, `conjTranspose_projMatrixK`.
- `IsCongruentMod`, `existsUnique_bezout_quot_rem`, `existsUnique_decomp_param`,
  `isCongruentMod_delta_Ico`, `card_indexSetK_eq_tsum`, `card_indexSetK_periodic`,
  `forall_card_indexSetK_iff_fin`.

## Source correspondence

From `khachiaa.tex`:
- Section 1 (lines 138–143): `IsPeriodicSet`, `periodSection`, `l2Subspace`, `modulateOp`,
  `translateOp`, `gaborSystem`, `indexSetK`, `projMatrixK`.
- Section 2, `IsCongruentMod` & Lemma 2 (unlabelled, lines 159–163): `IsCongruentMod`,
  `isCongruentMod_delta_Ico`.
- Section 2, Lemma 4 / `\label{lem1.4}` (lines 179–181): `existsUnique_bezout_quot_rem`.
- Section 2, Lemma 5 / `\label{lem2.5}` (lines 182–186): `existsUnique_decomp_param`.
- Section 2, Lemma 9 / `\label{lem2.9}` (lines 238–254): `projMatrixK_mul_self`,
  `conjTranspose_projMatrixK`.
- Section 3, Remark 1 / `\label{rem1}` (lines 318–326): `card_indexSetK_eq_tsum`,
  `card_indexSetK_periodic`, `forall_card_indexSetK_iff_fin`.
-/

@[expose] public section
noncomputable section

open Complex Filter Function Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Matrix lp

namespace Papers.arxiv_2409_03423

/-! ### Unimodular exponential helpers -/

/-- The unimodular phase factor `exp(2πi x)` on `ℝ`. -/
def unitExp (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

theorem unitExp_def (x : ℝ) :
    unitExp x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := rfl

@[simp] theorem norm_unitExp (x : ℝ) : ‖unitExp x‖ = 1 := by
  rw [unitExp_def, show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

@[simp] theorem unitExp_ne_zero (x : ℝ) : unitExp x ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem unitExp_zero : unitExp 0 = 1 := by simp [unitExp_def]

theorem unitExp_add (x y : ℝ) : unitExp (x + y) = unitExp x * unitExp y := by
  simp only [unitExp_def, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem unitExp_neg (x : ℝ) : unitExp (-x) = star (unitExp x) := by
  rw [unitExp_def, unitExp_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

theorem unitExp_sub (x y : ℝ) : unitExp (x - y) = unitExp x * star (unitExp y) := by
  rw [sub_eq_add_neg, unitExp_add, unitExp_neg]

@[simp] theorem unitExp_int (n : ℤ) : unitExp (n : ℝ) = 1 := by
  rw [unitExp_def]
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast; ring

@[simp] theorem unitExp_add_int (x : ℝ) (n : ℤ) : unitExp (x + n) = unitExp x := by
  rw [unitExp_add, unitExp_int, mul_one]

@[simp] theorem unitExp_sub_int (x : ℝ) (n : ℤ) : unitExp (x - n) = unitExp x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, unitExp_add_int]

/-! ### Periodic subsets of `ℤ`, sections `𝕊_K`, and `ℓ²(𝕊)` -/

/-- A subset `S ⊆ ℤ` is `Nℤ`-periodic if it is nonempty and invariant under shifts by `n * N` for
every `n : ℤ`. -/
def IsPeriodicSet (N : ℕ) (S : Set ℤ) : Prop :=
  S.Nonempty ∧ ∀ j ∈ S, ∀ n : ℤ, j + n * (N : ℤ) ∈ S

theorem isPeriodicSet_def (N : ℕ) (S : Set ℤ) :
    IsPeriodicSet N S = (S.Nonempty ∧ ∀ j ∈ S, ∀ n : ℤ, j + n * (N : ℤ) ∈ S) := rfl

@[simp, grind =] theorem isPeriodicSet_iff {N : ℕ} {S : Set ℤ} :
    IsPeriodicSet N S ↔ S.Nonempty ∧ ∀ j ∈ S, ∀ n : ℤ, j + n * (N : ℤ) ∈ S := Iff.rfl

theorem IsPeriodicSet.add_int_mul {N : ℕ} {S : Set ℤ} (hS : IsPeriodicSet N S)
    {j : ℤ} (hj : j ∈ S) (n : ℤ) : j + n * (N : ℤ) ∈ S :=
  hS.2 j hj n

theorem IsPeriodicSet.sub_int_mul {N : ℕ} {S : Set ℤ} (hS : IsPeriodicSet N S)
    {j : ℤ} (hj : j ∈ S) (n : ℤ) : j - n * (N : ℤ) ∈ S := by
  simpa [sub_eq_add_neg, neg_mul] using hS.add_int_mul hj (-n)

theorem IsPeriodicSet.mem_add_int_mul_iff {N : ℕ} {S : Set ℤ} (hS : IsPeriodicSet N S)
    (j n : ℤ) : j + n * (N : ℤ) ∈ S ↔ j ∈ S :=
  ⟨fun h ↦ by simpa using hS.sub_int_mul h n, fun h ↦ hS.add_int_mul h n⟩

theorem IsPeriodicSet.mem_sub_int_mul_iff {N : ℕ} {S : Set ℤ} (hS : IsPeriodicSet N S)
    (j n : ℤ) : j - n * (N : ℤ) ∈ S ↔ j ∈ S := by
  simpa [sub_eq_add_neg, neg_mul] using hS.mem_add_int_mul_iff j (-n)

theorem IsPeriodicSet.of_dvd {N K : ℕ} (hNK : N ∣ K) {S : Set ℤ} (hS : IsPeriodicSet N S) :
    IsPeriodicSet K S := by
  obtain ⟨m, rfl⟩ := hNK
  refine ⟨hS.1, fun j hj n ↦ ?_⟩
  convert hS.add_int_mul hj (n * (m : ℤ)) using 1
  push_cast; ring

/-- The finite period section `𝕊_K = 𝕊 ∩ {0, …, K - 1}` represented inside `Fin K`. -/
def periodSection (K : ℕ) (S : Set ℤ) : Finset (Fin K) := by
  classical
  exact Finset.univ.filter fun k : Fin K ↦ (k : ℤ) ∈ S

@[simp] theorem mem_periodSection_iff {K : ℕ} {S : Set ℤ} {k : Fin K} :
    k ∈ periodSection K S ↔ (k : ℤ) ∈ S := by
  simp [periodSection]

/-- The closed subspace `ℓ²(𝕊) = {f ∈ ℓ²(ℤ) : ∀ j ∉ 𝕊, f j = 0}` inside `lp (fun _ : ℤ ↦ ℂ) 2`. -/
def l2Subspace (S : Set ℤ) : Submodule ℂ (lp (fun _ : ℤ ↦ ℂ) 2) where
  carrier := {f | ∀ j : ℤ, j ∉ S → f j = 0}
  add_mem' hf hg j hj := by simp [hf j hj, hg j hj]
  zero_mem' j _ := by simp
  smul_mem' c {f} hf j hj := by simp [hf j hj]

@[simp] theorem mem_l2Subspace_iff {S : Set ℤ} {f : lp (fun _ : ℤ ↦ ℂ) 2} :
    f ∈ l2Subspace S ↔ ∀ j : ℤ, j ∉ S → f j = 0 := Iff.rfl

private lemma continuous_lp_eval (j : ℤ) :
    Continuous (fun f : lp (fun _ : ℤ ↦ ℂ) 2 ↦ f j) := by
  refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {g} hfg ↦ ?_⟩
  rw [dist_eq_norm] at hfg ⊢
  exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (g - f) j).trans_lt hfg

theorem l2Subspace_isClosed (S : Set ℤ) :
    IsClosed (l2Subspace S : Set (lp (fun _ : ℤ ↦ ℂ) 2)) := by
  have heq : (l2Subspace S : Set (lp (fun _ : ℤ ↦ ℂ) 2)) =
      ⋂ j : {j : ℤ // j ∉ S}, {f : lp (fun _ : ℤ ↦ ℂ) 2 | f j.1 = 0} := by
    ext f; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_eq (continuous_lp_eval j.1) continuous_const

instance instCompleteSpaceL2Subspace (S : Set ℤ) : CompleteSpace (l2Subspace S) :=
  (l2Subspace_isClosed S).completeSpace_coe

/-- Canonical embedding of a finitely supported function `F : Finset ℤ` with values `c : ℤ → ℂ`
into `lp (fun _ : ℤ ↦ ℂ) 2`. -/
def finsetToLp (s : Finset ℤ) (c : ℤ → ℂ) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨fun j ↦ if j ∈ s then c j else 0, by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_
    rw [h2]
    refine summable_of_ne_finset_zero (s := s) fun j hj ↦ by simp [hj]⟩

@[simp] theorem finsetToLp_apply (s : Finset ℤ) (c : ℤ → ℂ) (j : ℤ) :
    finsetToLp s c j = if j ∈ s then c j else 0 := rfl

theorem finsetToLp_mem_l2Subspace {S : Set ℤ} {s : Finset ℤ} (hs : ∀ j ∈ s, j ∈ S)
    (c : ℤ → ℂ) : finsetToLp s c ∈ l2Subspace S := by
  intro j hj
  have hjs : j ∉ s := fun h ↦ hj (hs j h)
  simp [hjs]

/-! ### Modulation, translation, and multi-window Gabor systems -/

/-- Membership in `ℓ²(ℤ)` of a modulated `ℓ²(ℤ)` sequence. -/
theorem modulate_memℓp (M : ℕ) (m : ℤ) (f : lp (fun _ : ℤ ↦ ℂ) 2) :
    Memℓp (fun j : ℤ ↦ unitExp ((m : ℝ) * (j : ℝ) / (M : ℝ)) * f j) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  have hsum := (lp.memℓp f).summable (by rw [h2]; positivity)
  rw [h2] at hsum ⊢
  simpa [norm_mul] using hsum

/-- Membership in `ℓ²(ℤ)` of a translated `ℓ²(ℤ)` sequence. -/
theorem translate_memℓp (N : ℕ) (n : ℤ) (f : lp (fun _ : ℤ ↦ ℂ) 2) :
    Memℓp (fun j : ℤ ↦ f (j - n * (N : ℤ))) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  have hsum := (lp.memℓp f).summable (by rw [h2]; positivity)
  rw [h2] at hsum ⊢
  exact (Equiv.subRight (n * (N : ℤ))).summable_iff.mpr hsum

/-- Modulation operator `E_{m/M}` on `ℓ²(ℤ)`: `(E_{m/M} f)(j) = exp(2πi m j / M) f(j)`. -/
def modulateOp (M : ℕ) (m : ℤ) : lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  { toLinearEquiv :=
      { toFun := fun f ↦ ⟨fun j ↦ unitExp ((m : ℝ) * (j : ℝ) / (M : ℝ)) * f j,
          modulate_memℓp M m f⟩
        invFun := fun f ↦ ⟨fun j ↦ unitExp (-((m : ℝ) * (j : ℝ) / (M : ℝ))) * f j,
          suffices h : (fun j : ℤ ↦ unitExp (-((m : ℝ) * (j : ℝ) / (M : ℝ))) * f j) =
              (fun j : ℤ ↦ unitExp (((-m : ℤ) : ℝ) * (j : ℝ) / (M : ℝ)) * f j) from
            h ▸ modulate_memℓp M (-m) f
          by ext j; congr 1; simp [neg_div, neg_mul]⟩
        left_inv := fun f ↦ by
          ext j
          dsimp only
          change unitExp (-((m : ℝ) * (j : ℝ) / (M : ℝ))) *
            (unitExp ((m : ℝ) * (j : ℝ) / (M : ℝ)) * f j) = f j
          rw [← mul_assoc, ← unitExp_add, neg_add_cancel, unitExp_zero, one_mul]
        right_inv := fun f ↦ by
          ext j
          dsimp only
          change unitExp ((m : ℝ) * (j : ℝ) / (M : ℝ)) *
            (unitExp (-((m : ℝ) * (j : ℝ) / (M : ℝ))) * f j) = f j
          rw [← mul_assoc, ← unitExp_add, add_neg_cancel, unitExp_zero, one_mul]
        map_add' := fun f g ↦ by
          ext j; change _ * (f j + g j) = _ * f j + _ * g j; ring
        map_smul' := fun c f ↦ by
          ext j
          change unitExp ((m : ℝ) * (j : ℝ) / (M : ℝ)) * (c * f j) =
            c * (unitExp ((m : ℝ) * (j : ℝ) / (M : ℝ)) * f j)
          ring }
    norm_map' := fun f ↦ by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      let g : lp (fun _ : ℤ ↦ ℂ) 2 :=
        ⟨fun j ↦ unitExp ((m : ℝ) * (j : ℝ) / (M : ℝ)) * f j, modulate_memℓp M m f⟩
      change ‖g‖ = ‖f‖
      refine le_antisymm ?_ ?_ <;>
        refine lp.norm_le_of_forall_sum_le (by rw [h2]; positivity) (norm_nonneg _) fun s ↦ ?_
      · have hb := lp.sum_rpow_le_norm_rpow (by rw [h2]; positivity) f s
        rw [h2] at hb ⊢
        simpa [g, norm_mul] using hb
      · have hb := lp.sum_rpow_le_norm_rpow (by rw [h2]; positivity) g s
        rw [h2] at hb ⊢
        simpa [g, norm_mul] using hb }

@[simp] theorem modulateOp_apply (M : ℕ) (m : ℤ) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    modulateOp M m f j = unitExp ((m : ℝ) * (j : ℝ) / (M : ℝ)) * f j := by
  simp [modulateOp]

@[simp] theorem modulateOp_symm_apply (M : ℕ) (m : ℤ) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    (modulateOp M m).symm f j = unitExp (-((m : ℝ) * (j : ℝ) / (M : ℝ))) * f j := by
  have h : (modulateOp M m ((modulateOp M m).symm f)) j = f j := by
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [modulateOp_apply] at h
  calc (modulateOp M m).symm f j
      = 1 * ((modulateOp M m).symm f j) := (one_mul _).symm
    _ = (unitExp (-((m : ℝ) * (j : ℝ) / (M : ℝ))) * unitExp ((m : ℝ) * (j : ℝ) / (M : ℝ))) *
          ((modulateOp M m).symm f j) := by
        rw [← unitExp_add, neg_add_cancel, unitExp_zero]
    _ = unitExp (-((m : ℝ) * (j : ℝ) / (M : ℝ))) *
          (unitExp ((m : ℝ) * (j : ℝ) / (M : ℝ)) * (modulateOp M m).symm f j) := by ring
    _ = unitExp (-((m : ℝ) * (j : ℝ) / (M : ℝ))) * f j := by rw [h]

/-- Translation operator `T_{nN}` on `ℓ²(ℤ)`: `(T_{nN} f)(j) = f(j - nN)`. -/
def translateOp (N : ℕ) (n : ℤ) : lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  { toLinearEquiv :=
      { toFun := fun f ↦ ⟨fun j ↦ f (j - n * (N : ℤ)), translate_memℓp N n f⟩
        invFun := fun f ↦ ⟨fun j ↦ f (j + n * (N : ℤ)),
          suffices h : (fun j : ℤ ↦ f (j + n * (N : ℤ))) =
              (fun j : ℤ ↦ f (j - (-n) * (N : ℤ))) from
            h ▸ translate_memℓp N (-n) f
          by ext j; simp [sub_eq_add_neg, neg_mul]⟩
        left_inv := fun f ↦ by
          ext j
          dsimp only
          simp
        right_inv := fun f ↦ by
          ext j
          dsimp only
          simp
        map_add' := fun f g ↦ by ext j; rfl
        map_smul' := fun c f ↦ by ext j; rfl }
    norm_map' := fun f ↦ by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      let g : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨fun j ↦ f (j - n * (N : ℤ)), translate_memℓp N n f⟩
      change ‖g‖ = ‖f‖
      have h1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) g
      have h2' := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f
      rw [h2] at h1 h2'
      have htsum : (∑' i : ℤ, ‖g i‖ ^ (2 : ℝ)) = ∑' i : ℤ, ‖f i‖ ^ (2 : ℝ) :=
        (Equiv.subRight (n * (N : ℤ))).tsum_eq fun i ↦ ‖f i‖ ^ (2 : ℝ)
      rw [htsum, ← h2'] at h1
      exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h1 }

@[simp] theorem translateOp_apply (N : ℕ) (n : ℤ) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    translateOp N n f j = f (j - n * (N : ℤ)) := by
  simp [translateOp]

@[simp] theorem translateOp_symm_apply (N : ℕ) (n : ℤ) (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    (translateOp N n).symm f j = f (j + n * (N : ℤ)) := by
  have h : (translateOp N n ((translateOp N n).symm f)) (j + n * (N : ℤ)) =
      f (j + n * (N : ℤ)) := by
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [translateOp_apply] at h
  simpa using h

/-- Restriction of `E_{m/M}` as a unitary operator on `ℓ²(𝕊)`. -/
def modulateSubspace (M : ℕ) (S : Set ℤ) (m : ℤ) : l2Subspace S ≃ₗᵢ[ℂ] l2Subspace S where
  toFun f := ⟨modulateOp M m f.1, fun j hj ↦ by simp [f.2 j hj]⟩
  invFun f := ⟨(modulateOp M m).symm f.1, fun j hj ↦ by simp [f.2 j hj]⟩
  left_inv f := Subtype.ext ((modulateOp M m).left_inv f.1)
  right_inv f := Subtype.ext ((modulateOp M m).right_inv f.1)
  map_add' f g := Subtype.ext ((modulateOp M m).map_add f.1 g.1)
  map_smul' c f := Subtype.ext ((modulateOp M m).map_smul c f.1)
  norm_map' f := (modulateOp M m).norm_map f.1

@[simp] theorem coe_modulateSubspace_apply (M : ℕ) (S : Set ℤ) (m : ℤ) (f : l2Subspace S) :
    ((modulateSubspace M S m f : l2Subspace S) : lp (fun _ : ℤ ↦ ℂ) 2) =
      modulateOp M m f.1 := rfl

/-- Restriction of `T_{nN}` as a unitary operator on `ℓ²(𝕊)` when `𝕊` is `Nℤ`-periodic. -/
def translateSubspace (N : ℕ) {S : Set ℤ} (hS : IsPeriodicSet N S) (n : ℤ) :
    l2Subspace S ≃ₗᵢ[ℂ] l2Subspace S where
  toFun f := ⟨translateOp N n f.1, fun j hj ↦ by
    simp only [translateOp_apply]
    exact f.2 (j - n * (N : ℤ)) (fun h ↦ hj ((hS.mem_sub_int_mul_iff j n).mp h))⟩
  invFun f := ⟨(translateOp N n).symm f.1, fun j hj ↦ by
    simp only [translateOp_symm_apply]
    exact f.2 (j + n * (N : ℤ)) (fun h ↦ hj ((hS.mem_add_int_mul_iff j n).mp h))⟩
  left_inv f := Subtype.ext ((translateOp N n).left_inv f.1)
  right_inv f := Subtype.ext ((translateOp N n).right_inv f.1)
  map_add' f g := Subtype.ext ((translateOp N n).map_add f.1 g.1)
  map_smul' c f := Subtype.ext ((translateOp N n).map_smul c f.1)
  norm_map' f := (translateOp N n).norm_map f.1

@[simp] theorem coe_translateSubspace_apply (N : ℕ) {S : Set ℤ} (hS : IsPeriodicSet N S)
    (n : ℤ) (f : l2Subspace S) :
    ((translateSubspace N hS n f : l2Subspace S) : lp (fun _ : ℤ ↦ ℂ) 2) =
      translateOp N n f.1 := rfl

/-- The multi-window discrete Gabor system `𝒢(g, L, M, N) = {E_{m/M} T_{nN} g_l}` in `ℓ²(𝕊)`. -/
def gaborSystem {L : ℕ} {S : Set ℤ} (g : Fin L → l2Subspace S) (M N : ℕ)
    (hS : IsPeriodicSet N S) : Fin M × ℤ × Fin L → l2Subspace S :=
  fun ⟨m, n, l⟩ ↦ modulateSubspace M S m (translateSubspace N hS n (g l))

/-- The multi-window discrete Gabor system `𝒢(g, L, M, N)` in ambient `ℓ²(ℤ)`. -/
def gaborSystemAmbient {L : ℕ} (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2) (M N : ℕ) :
    Fin M × ℤ × Fin L → lp (fun _ : ℤ ↦ ℂ) 2 :=
  fun ⟨m, n, l⟩ ↦ modulateOp M m (translateOp N n (g l))

@[simp] theorem gaborSystem_apply {L : ℕ} {S : Set ℤ} (g : Fin L → l2Subspace S) (M N : ℕ)
    (hS : IsPeriodicSet N S) (m : Fin M) (n : ℤ) (l : Fin L) :
    gaborSystem g M N hS (m, n, l) =
      modulateSubspace M S m (translateSubspace N hS n (g l)) := rfl

@[simp] theorem gaborSystemAmbient_apply {L : ℕ} (g : Fin L → lp (fun _ : ℤ ↦ ℂ) 2)
    (M N : ℕ) (m : Fin M) (n : ℤ) (l : Fin L) :
    gaborSystemAmbient g M N (m, n, l) = modulateOp M m (translateOp N n (g l)) := rfl

@[simp] theorem coe_gaborSystem_apply {L : ℕ} {S : Set ℤ} (g : Fin L → l2Subspace S)
    (M N : ℕ) (hS : IsPeriodicSet N S) (idx : Fin M × ℤ × Fin L) :
    (gaborSystem g M N hS idx : lp (fun _ : ℤ ↦ ℂ) 2) =
      gaborSystemAmbient (fun l ↦ (g l).1) M N idx := rfl

/-! ### Index subsets `𝒦_j` and orthogonal projection matrices `𝒦(j)` -/

/-- The finite index set `𝒦_j = {k ∈ Fin p : j + kM ∈ 𝕊}`. -/
def indexSetK (S : Set ℤ) (M p : ℕ) (j : ℤ) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter fun k : Fin p ↦ j + (k : ℤ) * (M : ℤ) ∈ S

@[simp] theorem mem_indexSetK_iff {S : Set ℤ} {M p : ℕ} {j : ℤ} {k : Fin p} :
    k ∈ indexSetK S M p j ↔ j + (k : ℤ) * (M : ℤ) ∈ S := by
  simp [indexSetK]

/-- The diagonal orthogonal projection matrix `𝒦(j) = diag(χ_{𝒦_j}(0), …, χ_{𝒦_j}(p-1))`. -/
def projMatrixK (S : Set ℤ) (M p : ℕ) (j : ℤ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal fun k : Fin p ↦ if k ∈ indexSetK S M p j then (1 : ℂ) else 0

@[simp] theorem projMatrixK_apply (S : Set ℤ) (M p : ℕ) (j : ℤ) (r k : Fin p) :
    projMatrixK S M p j r k =
      if r = k then (if k ∈ indexSetK S M p j then 1 else 0) else 0 := by
  simp only [projMatrixK, Matrix.diagonal_apply]
  by_cases h : r = k
  · subst h; simp
  · simp [h]

/-- Lemma 9 (1) (`\label{lem2.9}`): `𝒦(j)^2 = 𝒦(j)`. -/
theorem projMatrixK_mul_self (S : Set ℤ) (M p : ℕ) (j : ℤ) :
    projMatrixK S M p j * projMatrixK S M p j = projMatrixK S M p j := by
  rw [projMatrixK, Matrix.diagonal_mul_diagonal]
  congr 1; ext k; split_ifs <;> simp

/-- Lemma 9 (2) (`\label{lem2.9}`): `𝒦(j)^* = 𝒦(j)`. -/
theorem conjTranspose_projMatrixK (S : Set ℤ) (M p : ℕ) (j : ℤ) :
    (projMatrixK S M p j)ᴴ = projMatrixK S M p j := by
  ext r k
  simp only [Matrix.conjTranspose_apply, projMatrixK_apply]
  by_cases hrk : r = k
  · subst hrk; by_cases hk : r ∈ indexSetK S M p j <;> simp [hk]
  · simp [hrk, Ne.symm hrk]

theorem projMatrixK_isHermitian (S : Set ℤ) (M p : ℕ) (j : ℤ) :
    (projMatrixK S M p j).IsHermitian :=
  conjTranspose_projMatrixK S M p j

theorem re_dotProduct_star_projMatrixK_self (S : Set ℤ) (M p : ℕ) (j : ℤ) (x : Fin p → ℂ) :
    (star x ⬝ᵥ (projMatrixK S M p j).mulVec x).re =
      ∑ k ∈ indexSetK S M p j, ‖x k‖ ^ 2 := by
  have hdot : star x ⬝ᵥ (projMatrixK S M p j).mulVec x =
      ∑ k : Fin p, if k ∈ indexSetK S M p j then ((‖x k‖ ^ 2 : ℝ) : ℂ) else 0 := by
    simp only [dotProduct, Matrix.mulVec, projMatrixK_apply, ite_mul, zero_mul,
      Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ indexSetK S M p j <;>
      simp [hk, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hdot, Complex.re_sum]
  have hre : ∀ k : Fin p,
      (if k ∈ indexSetK S M p j then ((‖x k‖ ^ 2 : ℝ) : ℂ) else 0).re =
        if k ∈ indexSetK S M p j then ‖x k‖ ^ 2 else 0 := fun k ↦ by
    by_cases hk : k ∈ indexSetK S M p j
    · simp only [hk, ↓reduceIte, Complex.ofReal_re]
    · simp only [hk, ↓reduceIte, Complex.zero_re]
  simp_rw [hre]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl

/-! ### `Kℤ`-congruence and Euclidean / Bézout decompositions -/

/-- `A ⊆ ℤ` is `Kℤ`-congruent to `B ⊆ ℤ` if there exists a partition `{A_k}_{k ∈ ℤ}` of `A`
such that `{A_k + kK}_{k ∈ ℤ}` is a partition of `B`. -/
def IsCongruentMod (K : ℕ) (A B : Set ℤ) : Prop :=
  ∃ P : ℤ → Set ℤ,
    Pairwise (Disjoint on P) ∧
    (⋃ k : ℤ, P k) = A ∧
    Pairwise (Disjoint on fun k : ℤ ↦ (· + (k : ℤ) * (K : ℤ)) '' P k) ∧
    (⋃ k : ℤ, (· + (k : ℤ) * (K : ℤ)) '' P k) = B

/-- Characterization of `Kℤ`-congruence to a subset of `{0, …, K - 1}` via injectivity of
remainder modulo `K`. -/
theorem isCongruentMod_subset_Ico_iff {K : ℕ} (hK : 0 < K) (A : Set ℤ) :
    (∃ B ⊆ Set.Ico (0 : ℤ) K, IsCongruentMod K A B) ↔
      ∀ a ∈ A, ∀ b ∈ A, a % (K : ℤ) = b % (K : ℤ) → a = b := by
  have hK0 : (K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hKpos : (0 : ℤ) < (K : ℤ) := Nat.cast_pos.mpr hK
  constructor
  · rintro ⟨B, hB, P, _, hPunion, hQdisj, hQunion⟩ a ha b hb hmod
    have haU : a ∈ ⋃ k : ℤ, P k := hPunion.symm ▸ ha
    have hbU : b ∈ ⋃ k : ℤ, P k := hPunion.symm ▸ hb
    obtain ⟨ka, hka⟩ := Set.mem_iUnion.mp haU
    obtain ⟨kb, hkb⟩ := Set.mem_iUnion.mp hbU
    have haB : a + ka * (K : ℤ) ∈ B := hQunion ▸ Set.mem_iUnion.mpr ⟨ka, ⟨a, hka, rfl⟩⟩
    have hbB : b + kb * (K : ℤ) ∈ B := hQunion ▸ Set.mem_iUnion.mpr ⟨kb, ⟨b, hkb, rfl⟩⟩
    have ha_ico := hB haB
    have hb_ico := hB hbB
    have hmod_a : (a + ka * (K : ℤ)) % (K : ℤ) = a + ka * (K : ℤ) :=
      Int.emod_eq_of_lt ha_ico.1 ha_ico.2
    have hmod_b : (b + kb * (K : ℤ)) % (K : ℤ) = b + kb * (K : ℤ) :=
      Int.emod_eq_of_lt hb_ico.1 hb_ico.2
    rw [Int.add_mul_emod_self_right] at hmod_a hmod_b
    have heq_shift : a + ka * (K : ℤ) = b + kb * (K : ℤ) := by linarith
    have hk_eq : ka = kb := by
      by_contra hne
      have hdisj := hQdisj hne
      rw [Function.onFun, Set.disjoint_left] at hdisj
      exact hdisj ⟨a, hka, rfl⟩ ⟨b, hkb, heq_shift.symm⟩
    subst hk_eq; linarith
  · intro hinj
    let P : ℤ → Set ℤ := fun k ↦ {a ∈ A | a / (K : ℤ) = -k}
    let B : Set ℤ := ⋃ k : ℤ, (· + (k : ℤ) * (K : ℤ)) '' P k
    refine ⟨B, ?_, P, ?_, ?_, ?_, rfl⟩
    · rintro x hx
      obtain ⟨k, a, ⟨_, hdiv⟩, rfl⟩ := Set.mem_iUnion.mp hx
      have hdiv_eq : a = (K : ℤ) * (-k) + a % (K : ℤ) := by
        rw [← hdiv]; exact (Int.mul_ediv_add_emod a (K : ℤ)).symm
      have hxa : (fun y ↦ y + k * (K : ℤ)) a = a % (K : ℤ) := by dsimp only; linarith
      rw [hxa]
      exact ⟨Int.emod_nonneg a hK0, Int.emod_lt_of_pos a hKpos⟩
    · intro k₁ k₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]; intro a ⟨_, h1⟩ ⟨_, h2⟩; exact hne (by omega)
    · ext a; simp only [P, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ ⟨-(a / (K : ℤ)), ha, by simp⟩⟩
    · intro k₁ k₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro x ⟨a, ⟨ha, hdiva⟩, rfl⟩ ⟨b, ⟨hb, hdivb⟩, heq⟩
      have hmoda : a + k₁ * (K : ℤ) = a % (K : ℤ) := by
        have h1 := Int.mul_ediv_add_emod a (K : ℤ); rw [hdiva] at h1; linarith
      have hmodb : b + k₂ * (K : ℤ) = b % (K : ℤ) := by
        have h2 := Int.mul_ediv_add_emod b (K : ℤ); rw [hdivb] at h2; linarith
      have hab : a = b := hinj a ha b hb (by linarith)
      subst hab; exact hne (by omega)

/-- Lemma 4 (`\label{lem1.4}`): For coprime positive integers `p, q`, every `j : ℤ` has a unique
representation `j = k₀ * q + (m₀ * q + r₀) * p` with `0 ≤ k₀ < p`, `m₀ : ℤ`, and `0 ≤ r₀ < q`. -/
theorem existsUnique_bezout_quot_rem {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (j : ℤ) :
    ∃! t : Fin p × ℤ × Fin q,
      j = (t.1 : ℤ) * (q : ℤ) + (t.2.1 * (q : ℤ) + (t.2.2 : ℤ)) * (p : ℤ) := by
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hppos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  have hqpos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  let u : ℤ := Nat.gcdA p q
  let v : ℤ := Nat.gcdB p q
  have hbez : (p : ℤ) * u + (q : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab p q
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  let k0_nat : ℕ := ((j * v) % (p : ℤ)).toNat
  have hk0_lt : k0_nat < p := by
    have h1 := Int.emod_lt_of_pos (j * v) hppos
    have h2 := Int.emod_nonneg (j * v) hp0
    omega
  let k0 : Fin p := ⟨k0_nat, hk0_lt⟩
  have hk0_eq : (k0 : ℤ) = (j * v) % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (j * v) hp0)
  have hp_dvd : (p : ℤ) ∣ j - (k0 : ℤ) * (q : ℤ) := by
    refine ⟨j * u + ((j * v) / (p : ℤ)) * (q : ℤ), ?_⟩
    have hdiv := Int.mul_ediv_add_emod (j * v) (p : ℤ)
    rw [← hk0_eq] at hdiv
    calc j - (k0 : ℤ) * (q : ℤ)
        = j * ((p : ℤ) * u + (q : ℤ) * v) - (k0 : ℤ) * (q : ℤ) := by rw [hbez, mul_one]
      _ = (p : ℤ) * (j * u) + (j * v - (k0 : ℤ)) * (q : ℤ) := by ring
      _ = (p : ℤ) * (j * u) + ((p : ℤ) * ((j * v) / (p : ℤ))) * (q : ℤ) := by
          congr 2; linarith
      _ = (p : ℤ) * (j * u + (j * v) / (p : ℤ) * (q : ℤ)) := by ring
  obtain ⟨l0, hl0⟩ := hp_dvd
  let m0 : ℤ := l0 / (q : ℤ)
  let r0_nat : ℕ := (l0 % (q : ℤ)).toNat
  have hr0_lt : r0_nat < q := by
    have h1 := Int.emod_lt_of_pos l0 hqpos
    have h2 := Int.emod_nonneg l0 hq0
    omega
  let r0 : Fin q := ⟨r0_nat, hr0_lt⟩
  have hr0_eq : (r0 : ℤ) = l0 % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg l0 hq0)
  refine ⟨⟨k0, m0, r0⟩, ?_, ?_⟩
  · dsimp only
    have hl0_decomp : l0 = m0 * (q : ℤ) + (r0 : ℤ) := by
      have h := Int.mul_ediv_add_emod l0 (q : ℤ)
      rw [← hr0_eq] at h; linarith
    calc j = (k0 : ℤ) * (q : ℤ) + (p : ℤ) * l0 := by linarith
      _ = (k0 : ℤ) * (q : ℤ) + (m0 * (q : ℤ) + (r0 : ℤ)) * (p : ℤ) := by rw [hl0_decomp]; ring
  · rintro ⟨k', m', r'⟩ hj'
    dsimp only at hj'
    have hdvd_p : (p : ℤ) ∣ ((k' : ℤ) - (k0 : ℤ)) * (q : ℤ) := by
      refine ⟨(m0 * (q : ℤ) + (r0 : ℤ)) - (m' * (q : ℤ) + (r' : ℤ)), ?_⟩
      calc ((k' : ℤ) - (k0 : ℤ)) * (q : ℤ)
          = (j - (k0 : ℤ) * (q : ℤ)) - (j - (k' : ℤ) * (q : ℤ)) := by ring
        _ = (p : ℤ) * l0 - (m' * (q : ℤ) + (r' : ℤ)) * (p : ℤ) := by rw [hl0, hj']; ring
        _ = (p : ℤ) * ((m0 * (q : ℤ) + (r0 : ℤ)) - (m' * (q : ℤ) + (r' : ℤ))) := by
            have hl0_decomp : l0 = m0 * (q : ℤ) + (r0 : ℤ) := by
              have h := Int.mul_ediv_add_emod l0 (q : ℤ)
              rw [← hr0_eq] at h; linarith
            rw [hl0_decomp]; ring
    have hcop_int : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hp_dvd_k : (p : ℤ) ∣ (k' : ℤ) - (k0 : ℤ) :=
      hcop_int.dvd_of_dvd_mul_right hdvd_p
    have hk_eq : k' = k0 := by
      ext; obtain ⟨c, hc⟩ := hp_dvd_k
      have hk1 := k'.isLt; have hk2 := k0.isLt
      have : c = 0 := by nlinarith
      subst this; omega
    subst hk_eq
    have hl_eq : m' * (q : ℤ) + (r' : ℤ) = m0 * (q : ℤ) + (r0 : ℤ) := by
      have hl0_decomp : l0 = m0 * (q : ℤ) + (r0 : ℤ) := by
        have h := Int.mul_ediv_add_emod l0 (q : ℤ)
        rw [← hr0_eq] at h; linarith
      have hmul : ((m' * (q : ℤ) + (r' : ℤ)) - (m0 * (q : ℤ) + (r0 : ℤ))) * (p : ℤ) = 0 := by
        calc ((m' * (q : ℤ) + (r' : ℤ)) - (m0 * (q : ℤ) + (r0 : ℤ))) * (p : ℤ)
            = ((k0 : ℤ) * (q : ℤ) + (m' * (q : ℤ) + (r' : ℤ)) * (p : ℤ)) -
              ((k0 : ℤ) * (q : ℤ) + (p : ℤ) * (m0 * (q : ℤ) + (r0 : ℤ))) := by ring
          _ = j - ((k0 : ℤ) * (q : ℤ) + (p : ℤ) * l0) := by rw [← hj', ← hl0_decomp]
          _ = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hp0)
    have hr1 := r'.isLt; have hr2 := r0.isLt
    have hm_eq : m' = m0 := by nlinarith
    subst hm_eq
    have hr_eq : r' = r0 := by ext; omega
    subst hr_eq; rfl

/-- Lemma 5 (`\label{lem2.5}`): For `N / M = p / q` (`N * q = p * M`) with `gcd(p, q) = 1`, every
`m : ℤ` has a unique representation `m = j + k * M - r * N + ℓ * q * N` with `j ∈ Fin (M / q)`,
`r ∈ Fin q`, `k ∈ Fin p`, and `ℓ : ℤ`. -/
theorem existsUnique_decomp_param {M N p q : ℕ} (hM : 0 < M) (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hratio : N * q = p * M) (m : ℤ) :
    ∃! t : Fin (M / q) × Fin q × Fin p × ℤ,
      m = (t.1 : ℤ) + (t.2.2.1 : ℤ) * (M : ℤ) - (t.2.1 : ℤ) * (N : ℤ) +
        t.2.2.2 * (q : ℤ) * (N : ℤ) := by
  have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
  obtain ⟨s, hs⟩ := hq_dvd_M
  have hs_eq : M / q = s := by rw [hs]; exact Nat.mul_div_cancel_left s hq
  have hs_pos : 0 < s := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hs; omega
  have hN_eq : N = s * p := by
    have : N * q = (s * p) * q := by
      calc N * q = p * M := hratio
        _ = p * (q * s) := by rw [hs]
        _ = (s * p) * q := by ring
    exact Nat.eq_of_mul_eq_mul_right hq this
  have hs0 : (s : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
  have hspos : (0 : ℤ) < (s : ℤ) := Nat.cast_pos.mpr hs_pos
  let j0_nat : ℕ := (m % (s : ℤ)).toNat
  have hj0_lt : j0_nat < M / q := by
    rw [hs_eq]
    have h1 := Int.emod_lt_of_pos m hspos
    have h2 := Int.emod_nonneg m hs0
    omega
  let j0 : Fin (M / q) := ⟨j0_nat, hj0_lt⟩
  have hj0_eq : (j0 : ℤ) = m % (s : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hs0)
  let u : ℤ := m / (s : ℤ) + ((q : ℤ) - 1) * (p : ℤ)
  obtain ⟨⟨k0, m0, r'⟩, hu, hu_uniq⟩ := existsUnique_bezout_quot_rem hp hq hcop u
  dsimp only at hu
  let r0 : Fin q := ⟨q - 1 - r'.1, by omega⟩
  have hr0_eq : (r0 : ℤ) = (q : ℤ) - 1 - (r' : ℤ) := by
    have := r'.isLt; simp only [r0]; omega
  refine ⟨⟨j0, r0, k0, m0⟩, ?_, ?_⟩
  · dsimp only
    have hm_div := Int.mul_ediv_add_emod m (s : ℤ)
    rw [← hj0_eq] at hm_div
    have hM_z : (M : ℤ) = (q : ℤ) * (s : ℤ) := by exact_mod_cast hs
    have hN_z : (N : ℤ) = (s : ℤ) * (p : ℤ) := by exact_mod_cast hN_eq
    have hu_sub : m / (s : ℤ) = (k0 : ℤ) * (q : ℤ) + m0 * (q : ℤ) * (p : ℤ) -
        (r0 : ℤ) * (p : ℤ) := by
      have : (r' : ℤ) = (q : ℤ) - 1 - (r0 : ℤ) := by linarith
      rw [this] at hu
      calc m / (s : ℤ) = u - ((q : ℤ) - 1) * (p : ℤ) := by dsimp only [u]; ring
        _ = (k0 : ℤ) * (q : ℤ) + (m0 * (q : ℤ) + ((q : ℤ) - 1 - (r0 : ℤ))) * (p : ℤ) -
            ((q : ℤ) - 1) * (p : ℤ) := by rw [hu]
        _ = (k0 : ℤ) * (q : ℤ) + m0 * (q : ℤ) * (p : ℤ) - (r0 : ℤ) * (p : ℤ) := by ring
    calc m = (s : ℤ) * (m / (s : ℤ)) + (j0 : ℤ) := hm_div.symm
      _ = (j0 : ℤ) + (k0 : ℤ) * ((q : ℤ) * (s : ℤ)) - (r0 : ℤ) * ((s : ℤ) * (p : ℤ)) +
          m0 * (q : ℤ) * ((s : ℤ) * (p : ℤ)) := by rw [hu_sub]; ring
      _ = (j0 : ℤ) + (k0 : ℤ) * (M : ℤ) - (r0 : ℤ) * (N : ℤ) +
          m0 * (q : ℤ) * (N : ℤ) := by rw [← hM_z, ← hN_z]
  · rintro ⟨j1, r1, k1, l1⟩ hm1
    dsimp only at hm1
    have hM_z : (M : ℤ) = (q : ℤ) * (s : ℤ) := by exact_mod_cast hs
    have hN_z : (N : ℤ) = (s : ℤ) * (p : ℤ) := by exact_mod_cast hN_eq
    have hm1' : m = (j1 : ℤ) + (s : ℤ) * ((k1 : ℤ) * (q : ℤ) - (r1 : ℤ) * (p : ℤ) +
        l1 * (q : ℤ) * (p : ℤ)) := by
      rw [hm1, hM_z, hN_z]; ring
    have hj1_lt_s : (j1 : ℤ) < (s : ℤ) := by
      have hj1_nat : j1.1 < s := hs_eq ▸ j1.isLt
      exact_mod_cast hj1_nat
    have hj1_nonneg : (0 : ℤ) ≤ (j1 : ℤ) := Nat.cast_nonneg _
    have hj_eq : j1 = j0 := by
      ext
      have hmod : m % (s : ℤ) = (j1 : ℤ) := by
        rw [hm1', add_comm, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hj1_nonneg hj1_lt_s]
      linarith [hj0_eq, hmod]
    subst hj_eq
    have hdiv_eq : m / (s : ℤ) = (k1 : ℤ) * (q : ℤ) - (r1 : ℤ) * (p : ℤ) +
        l1 * (q : ℤ) * (p : ℤ) := by
      have hmul : (s : ℤ) * (m / (s : ℤ)) = (s : ℤ) * ((k1 : ℤ) * (q : ℤ) -
          (r1 : ℤ) * (p : ℤ) + l1 * (q : ℤ) * (p : ℤ)) := by
        have hm_div := Int.mul_ediv_add_emod m (s : ℤ)
        rw [← hj0_eq] at hm_div
        linarith [hm_div, hm1']
      exact mul_left_cancel₀ hs0 hmul
    let r1' : Fin q := ⟨q - 1 - r1.1, by omega⟩
    have hr1'_eq : (r1' : ℤ) = (q : ℤ) - 1 - (r1 : ℤ) := by
      have := r1.isLt; simp only [r1']; omega
    have hu1 : u = (k1 : ℤ) * (q : ℤ) + (l1 * (q : ℤ) + (r1' : ℤ)) * (p : ℤ) := by
      calc u = m / (s : ℤ) + ((q : ℤ) - 1) * (p : ℤ) := rfl
        _ = ((k1 : ℤ) * (q : ℤ) - (r1 : ℤ) * (p : ℤ) + l1 * (q : ℤ) * (p : ℤ)) +
            ((q : ℤ) - 1) * (p : ℤ) := by rw [hdiv_eq]
        _ = (k1 : ℤ) * (q : ℤ) + (l1 * (q : ℤ) + ((q : ℤ) - 1 - (r1 : ℤ))) * (p : ℤ) := by ring
        _ = (k1 : ℤ) * (q : ℤ) + (l1 * (q : ℤ) + (r1' : ℤ)) * (p : ℤ) := by rw [← hr1'_eq]
    have huniq := hu_uniq ⟨k1, l1, r1'⟩ hu1
    have hk_eq : k1 = k0 := congrArg Prod.fst huniq
    have hl_eq : l1 = m0 := congrArg (fun x ↦ x.2.1) huniq
    have hr'_eq : r1' = r' := congrArg (fun x ↦ x.2.2) huniq
    have hr_eq : r1 = r0 := by
      ext
      have h1 : (r1' : ℤ) = (r' : ℤ) := congrArg (fun x : Fin q ↦ (x : ℤ)) hr'_eq
      linarith [hr0_eq, hr1'_eq, h1]
    subst hk_eq hl_eq hr_eq; rfl

/-- Lemma 2 (Section 2, unlabelled, line 160):
`Δ = {j + kM - rN : j ∈ ℕ_{M/q}, k ∈ ℕ_p, r ∈ ℕ_q}` is `qN`-congruent to `ℕ_{pM}`. -/
theorem isCongruentMod_delta_Ico {M N p q : ℕ} (hM : 0 < M) (hN : 0 < N) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hratio : N * q = p * M) :
    IsCongruentMod (q * N)
      {m : ℤ | ∃ (j : Fin (M / q)) (k : Fin p) (r : Fin q),
        m = (j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)}
      (Set.Ico (0 : ℤ) ((p * M : ℕ) : ℤ)) := by
  have hp_pos : 0 < p := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hratio; omega
  have hqN_pos : 0 < q * N := Nat.mul_pos hq hN
  have hpM_eq_qN : ((p * M : ℕ) : ℤ) = ((q * N : ℕ) : ℤ) := by
    exact_mod_cast (show p * M = q * N by linarith)
  let Δ : Set ℤ := {m : ℤ | ∃ (j : Fin (M / q)) (k : Fin p) (r : Fin q),
    m = (j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)}
  have hinj : ∀ a ∈ Δ, ∀ b ∈ Δ, a % ((q * N : ℕ) : ℤ) = b % ((q * N : ℕ) : ℤ) → a = b := by
    rintro a ⟨ja, ka, ra, rfl⟩ b ⟨jb, kb, rb, rfl⟩ hmod
    obtain ⟨ℓ, hℓ⟩ : ((q * N : ℕ) : ℤ) ∣
        ((ja : ℤ) + (ka : ℤ) * (M : ℤ) - (ra : ℤ) * (N : ℤ)) -
        ((jb : ℤ) + (kb : ℤ) * (M : ℤ) - (rb : ℤ) * (N : ℤ)) :=
      Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    let m0 : ℤ := (ja : ℤ) + (ka : ℤ) * (M : ℤ) - (ra : ℤ) * (N : ℤ)
    let t₁ : Fin (M / q) × Fin q × Fin p × ℤ := ⟨ja, ra, ka, 0⟩
    let t₂ : Fin (M / q) × Fin q × Fin p × ℤ := ⟨jb, rb, kb, ℓ⟩
    have h1 : m0 = (t₁.1 : ℤ) + (t₁.2.2.1 : ℤ) * (M : ℤ) - (t₁.2.1 : ℤ) * (N : ℤ) +
        t₁.2.2.2 * (q : ℤ) * (N : ℤ) := by dsimp only [m0, t₁]; ring
    have h2 : m0 = (t₂.1 : ℤ) + (t₂.2.2.1 : ℤ) * (M : ℤ) - (t₂.2.1 : ℤ) * (N : ℤ) +
        t₂.2.2.2 * (q : ℤ) * (N : ℤ) := by
      push_cast at hℓ; dsimp only [m0, t₂]
      calc (ja : ℤ) + (ka : ℤ) * (M : ℤ) - (ra : ℤ) * (N : ℤ)
          = (jb : ℤ) + (kb : ℤ) * (M : ℤ) - (rb : ℤ) * (N : ℤ) +
            (((ja : ℤ) + (ka : ℤ) * (M : ℤ) - (ra : ℤ) * (N : ℤ)) -
              ((jb : ℤ) + (kb : ℤ) * (M : ℤ) - (rb : ℤ) * (N : ℤ))) := by ring
        _ = (jb : ℤ) + (kb : ℤ) * (M : ℤ) - (rb : ℤ) * (N : ℤ) + ℓ * (q : ℤ) * (N : ℤ) := by
            rw [hℓ]; ring
    have huniq := ExistsUnique.unique (existsUnique_decomp_param hM hp_pos hq hcop hratio m0) h1 h2
    have hj_eq : ja = jb := congrArg Prod.fst huniq
    have hr_eq : ra = rb := congrArg (fun x ↦ x.2.1) huniq
    have hk_eq : ka = kb := congrArg (fun x ↦ x.2.2.1) huniq
    subst hj_eq hr_eq hk_eq; rfl
  obtain ⟨B, hBsub, P, hPdisj, hPunion, hQdisj, hQunion⟩ :=
    (isCongruentMod_subset_Ico_iff hqN_pos Δ).mpr hinj
  have hB_eq : B = Set.Ico (0 : ℤ) ((p * M : ℕ) : ℤ) := by
    rw [hpM_eq_qN]
    refine Set.Subset.antisymm hBsub fun x hx ↦ ?_
    obtain ⟨⟨j, r, k, ℓ⟩, hx_eq, _⟩ := existsUnique_decomp_param hM hp_pos hq hcop hratio x
    dsimp only at hx_eq
    let a : ℤ := (j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)
    have ha : a ∈ Δ := ⟨j, k, r, rfl⟩
    have haU : a ∈ ⋃ k' : ℤ, P k' := hPunion.symm ▸ ha
    obtain ⟨k', hk'⟩ := Set.mem_iUnion.mp haU
    have hyB : a + k' * ((q * N : ℕ) : ℤ) ∈ B :=
      hQunion ▸ Set.mem_iUnion.mpr ⟨k', ⟨a, hk', rfl⟩⟩
    have hy_ico := hBsub hyB
    have hqN_pos_z : (0 : ℤ) < ((q * N : ℕ) : ℤ) := Nat.cast_pos.mpr hqN_pos
    have hdiff : ((q * N : ℕ) : ℤ) ∣ x - (a + k' * ((q * N : ℕ) : ℤ)) := by
      refine ⟨ℓ - k', ?_⟩; push_cast; dsimp only [a]; linarith [hx_eq]
    obtain ⟨c, hc⟩ := hdiff
    have hc0 : c = 0 := by nlinarith [hx.1, hx.2, hy_ico.1, hy_ico.2]
    subst hc0; rw [mul_zero, sub_eq_zero] at hc; rwa [hc]
  rw [← hB_eq]
  exact ⟨P, hPdisj, hPunion, hQdisj, hQunion⟩

/-! ### Remark 1: Cardinality formula and periodicity of `card(𝒦_j)` -/

/-- Remark 1 (part 1): For every `j : ℤ`, `card(𝒦_j)` equals the number of `n : ℤ` such that
`j + (M / q) * n ∈ 𝕊_N`. -/
theorem card_indexSetK_eq_tsum {M N p q : ℕ} (hM : 0 < M) (hN : 0 < N) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hratio : N * q = p * M) {S : Set ℤ}
    (hS : IsPeriodicSet N S) (j : ℤ) :
    (indexSetK S M p j).card =
      by classical
         exact ∑' n : ℤ, if 0 ≤ j + ((M / q : ℕ) : ℤ) * n ∧
           j + ((M / q : ℕ) : ℤ) * n < (N : ℤ) ∧
           j + ((M / q : ℕ) : ℤ) * n ∈ S then (1 : ℕ) else 0 := by
  classical
  have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
  obtain ⟨s, hs⟩ := hq_dvd_M
  have hs_eq : M / q = s := by rw [hs]; exact Nat.mul_div_cancel_left s hq
  have hp_pos : 0 < p := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hratio; omega
  have hN_eq : N = s * p := by
    have : N * q = (s * p) * q := by
      calc N * q = p * M := hratio
        _ = p * (q * s) := by rw [hs]
        _ = (s * p) * q := by ring
    exact Nat.eq_of_mul_eq_mul_right hq this
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hNpos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  rw [hs_eq]
  let P (n : ℤ) : Prop :=
    0 ≤ j + (s : ℤ) * n ∧ j + (s : ℤ) * n < (N : ℤ) ∧ j + (s : ℤ) * n ∈ S
  have hfin : {n : ℤ | P n}.Finite := by
    refine (Set.finite_Icc (-|j| - (N : ℤ)) (|j| + (N : ℤ))).subset fun n hn ↦ ?_
    rcases hn with ⟨h1, h2, _⟩
    have hs1 : (1 : ℤ) ≤ (s : ℤ) := by
      have : 0 < s := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hN_eq; omega
      exact_mod_cast this
    simp only [Set.mem_Icc]
    constructor <;> nlinarith [neg_abs_le j, le_abs_self j]
  let φ : indexSetK S M p j → hfin.toFinset := fun k ↦
    ⟨-((j + (k.1 : ℤ) * (M : ℤ)) / (N : ℤ)) * (p : ℤ) + (k.1 : ℤ) * (q : ℤ), by
      rw [hfin.mem_toFinset]
      let m0 : ℤ := (j + (k.1 : ℤ) * (M : ℤ)) / (N : ℤ)
      have harg : j + (s : ℤ) * (-m0 * (p : ℤ) + (k.1 : ℤ) * (q : ℤ)) =
          (j + (k.1 : ℤ) * (M : ℤ)) % (N : ℤ) := by
        have hdiv := Int.mul_ediv_add_emod (j + (k.1 : ℤ) * (M : ℤ)) (N : ℤ)
        have hM_z : (M : ℤ) = (q : ℤ) * (s : ℤ) := by exact_mod_cast hs
        have hN_z : (N : ℤ) = (s : ℤ) * (p : ℤ) := by exact_mod_cast hN_eq
        dsimp only [m0] at hdiv ⊢
        calc j + (s : ℤ) * (-((j + (k.1 : ℤ) * (M : ℤ)) / (N : ℤ)) * (p : ℤ) +
              (k.1 : ℤ) * (q : ℤ))
            = j + (k.1 : ℤ) * ((q : ℤ) * (s : ℤ)) -
              ((s : ℤ) * (p : ℤ)) * ((j + (k.1 : ℤ) * (M : ℤ)) / (N : ℤ)) := by ring
          _ = j + (k.1 : ℤ) * (M : ℤ) -
              (N : ℤ) * ((j + (k.1 : ℤ) * (M : ℤ)) / (N : ℤ)) := by rw [← hM_z, ← hN_z]
          _ = (j + (k.1 : ℤ) * (M : ℤ)) % (N : ℤ) := by linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [harg]; exact Int.emod_nonneg _ hN0
      · rw [harg]; exact Int.emod_lt_of_pos _ hNpos
      · rw [harg]
        have hkS : j + (k.1 : ℤ) * (M : ℤ) ∈ S := mem_indexSetK_iff.mp k.2
        have hmod_eq : (j + (k.1 : ℤ) * (M : ℤ)) % (N : ℤ) =
            (j + (k.1 : ℤ) * (M : ℤ)) - m0 * (N : ℤ) := by
          have hdiv := Int.mul_ediv_add_emod (j + (k.1 : ℤ) * (M : ℤ)) (N : ℤ)
          dsimp only [m0] at hdiv ⊢; linarith
        rw [hmod_eq]; exact hS.sub_int_mul hkS m0⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have hval : (-((j + (a.1 : ℤ) * (M : ℤ)) / (N : ℤ)) * (p : ℤ) + (a.1 : ℤ) * (q : ℤ)) =
          (-((j + (b.1 : ℤ) * (M : ℤ)) / (N : ℤ)) * (p : ℤ) + (b.1 : ℤ) * (q : ℤ)) :=
        congrArg Subtype.val hab
      have hdvd : (p : ℤ) ∣ ((a.1 : ℤ) - (b.1 : ℤ)) * (q : ℤ) := by
        refine ⟨((j + (a.1 : ℤ) * (M : ℤ)) / (N : ℤ)) -
          ((j + (b.1 : ℤ) * (M : ℤ)) / (N : ℤ)), ?_⟩
        linarith
      have hcop_int : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hp_dvd : (p : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ) := hcop_int.dvd_of_dvd_mul_right hdvd
      obtain ⟨c, hc⟩ := hp_dvd
      have ha1 := a.1.isLt; have hb1 := b.1.isLt
      have hc0 : c = 0 := by nlinarith
      subst hc0; ext; omega
    · rintro ⟨n, hn⟩
      rw [hfin.mem_toFinset] at hn
      obtain ⟨h1, h2, h3⟩ := hn
      obtain ⟨⟨k0, m0, r0⟩, hn_eq, _⟩ := existsUnique_bezout_quot_rem hp_pos hq hcop n
      dsimp only at hn_eq
      let l0 : ℤ := m0 * (q : ℤ) + (r0 : ℤ)
      have hn_eq' : n = (k0 : ℤ) * (q : ℤ) + l0 * (p : ℤ) := by dsimp only [l0]; exact hn_eq
      have harg : j + (s : ℤ) * n = (j + (k0 : ℤ) * (M : ℤ)) + l0 * (N : ℤ) := by
        have hM_z : (M : ℤ) = (q : ℤ) * (s : ℤ) := by exact_mod_cast hs
        have hN_z : (N : ℤ) = (s : ℤ) * (p : ℤ) := by exact_mod_cast hN_eq
        rw [hn_eq', hM_z, hN_z]; ring
      have hk0_mem : k0 ∈ indexSetK S M p j := by
        rw [mem_indexSetK_iff]
        have h3' := h3; rw [harg] at h3'
        exact (hS.mem_add_int_mul_iff _ l0).mp h3'
      refine ⟨⟨k0, hk0_mem⟩, Subtype.ext ?_⟩
      dsimp only [φ]
      have hdiv_eq : (j + (k0 : ℤ) * (M : ℤ)) / (N : ℤ) = -l0 := by
        have hmod : ((j + (k0 : ℤ) * (M : ℤ)) + l0 * (N : ℤ)) % (N : ℤ) =
            (j + (k0 : ℤ) * (M : ℤ)) + l0 * (N : ℤ) :=
          Int.emod_eq_of_lt (harg ▸ h1) (harg ▸ h2)
        rw [Int.add_mul_emod_self_right] at hmod
        have hdiv := Int.mul_ediv_add_emod (j + (k0 : ℤ) * (M : ℤ)) (N : ℤ)
        have hmul : (N : ℤ) * ((j + (k0 : ℤ) * (M : ℤ)) / (N : ℤ)) = (N : ℤ) * (-l0) := by
          linarith
        exact mul_left_cancel₀ hN0 hmul
      rw [hdiv_eq, hn_eq']; ring
  have hcard : (indexSetK S M p j).card = hfin.toFinset.card := by
    simpa only [Fintype.card_coe] using Fintype.card_of_bijective hbij
  rw [hcard, Finset.card_eq_sum_ones,
    tsum_eq_sum (s := hfin.toFinset) (f := fun n : ℤ ↦ if P n then (1 : ℕ) else 0)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' : P n := hfin.mem_toFinset.mp hn
    simp [hn']
  · intro n hn
    have hn' : ¬ P n := fun h ↦ hn (hfin.mem_toFinset.mpr h)
    simp [hn']

/-- Remark 1 (part 2): `j ↦ card(𝒦_j)` is `(M / q)`-periodic on `ℤ`. -/
theorem card_indexSetK_periodic {M N p q : ℕ} (hM : 0 < M) (hN : 0 < N) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hratio : N * q = p * M) {S : Set ℤ}
    (hS : IsPeriodicSet N S) (j m : ℤ) :
    (indexSetK S M p (j + ((M / q : ℕ) : ℤ) * m)).card = (indexSetK S M p j).card := by
  classical
  rw [card_indexSetK_eq_tsum hM hN hq hcop hratio hS,
    card_indexSetK_eq_tsum hM hN hq hcop hratio hS]
  have hshift : ∀ n : ℤ,
      j + ((M / q : ℕ) : ℤ) * m + ((M / q : ℕ) : ℤ) * n =
        j + ((M / q : ℕ) : ℤ) * (m + n) := fun n ↦ by ring
  simp_rw [hshift]
  exact (Equiv.addLeft m).tsum_eq fun n ↦
    if 0 ≤ j + ((M / q : ℕ) : ℤ) * n ∧ j + ((M / q : ℕ) : ℤ) * n < (N : ℤ) ∧
      j + ((M / q : ℕ) : ℤ) * n ∈ S then 1 else 0

/-- Remark 1 (part 3): Any property `Q (card(𝒦_j))` holds for all `j : ℤ` iff it holds for all
`j ∈ Fin (M / q)`. -/
theorem forall_card_indexSetK_iff_fin {M N p q : ℕ} (hM : 0 < M) (hN : 0 < N) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (hratio : N * q = p * M) {S : Set ℤ}
    (hS : IsPeriodicSet N S) (Q : ℕ → Prop) :
    (∀ j : ℤ, Q (indexSetK S M p j).card) ↔
      ∀ j : Fin (M / q), Q (indexSetK S M p j).card := by
  refine ⟨fun h j ↦ h j, fun h j ↦ ?_⟩
  have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
  have hs_pos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd hM hq_dvd_M) hq
  have hs0 : ((M / q : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
  have hspos : (0 : ℤ) < ((M / q : ℕ) : ℤ) := Nat.cast_pos.mpr hs_pos
  let r : Fin (M / q) := ⟨(j % ((M / q : ℕ) : ℤ)).toNat, by
    have h1 := Int.emod_lt_of_pos j hspos
    have h2 := Int.emod_nonneg j hs0
    omega⟩
  have hr_eq : (r : ℤ) = j % ((M / q : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg j hs0)
  have hj_decomp : j = (r : ℤ) + ((M / q : ℕ) : ℤ) * (j / ((M / q : ℕ) : ℤ)) := by
    have h := Int.mul_ediv_add_emod j ((M / q : ℕ) : ℤ)
    rw [← hr_eq] at h; linarith
  rw [hj_decomp, card_indexSetK_periodic hM hN hq hcop hratio hS]
  exact h r

end Papers.arxiv_2409_03423
