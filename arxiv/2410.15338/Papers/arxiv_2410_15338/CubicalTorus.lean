module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Lorenzo Giambagli,
   Riccardo Muolo, Ginestra Bianconi, "Global Topological Dirac Synchronization",
   arXiv:2410.15338 (v2), https://arxiv.org/abs/2410.15338, DOI:
   https://doi.org/10.1088/2632-072X/add0fe. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2410_15338.DiracComplex

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.FiniteStability
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Arbitrary-`K` Cubical Torus Complexes and Discrete `2`-Torus Fourier Eigenbasis

This module formalizes the arbitrary-`K` periodic cubical torus complex and discrete `2`-torus
Fourier eigenbasis machinery for Carletti–Giambagli–Muolo–Bianconi, *Global Topological Dirac
Synchronization* (`arXiv:2410.15338v2`), under standard Lean axioms.

## Main declarations

- **Arbitrary `K`-dimensional cubical torus**: `CubicalTorusCell`, `cubicalTorusEraseDir`,
  `cubicalTorusFrontFace`, `cubicalTorusBackFace`, `cubicalTorusBoundary`,
  `cubicalTorusBoundary_mul_cubicalTorusBoundary` (`∂² = 0`),
  `cubicalTorusBoundary_transpose_mulVec_one` (`B_kᵀ *ᵥ 1 = 0`),
  `cubicalTorusBoundary_mulVec_one` (`B_k *ᵥ 1 = 0`), `cubicalTorusLaplacian`,
  `cubicalTorusLaplacian_mulVec_one`, `cubicalTorus_diracOp_mulVec_one`, and
  `cubicalTorus_all_deg_dirac_mulVec_one` (simultaneous homogeneous GTDS across all degrees `k`).
- **Discrete `2`-torus Fourier basis and difference-incidence operators**: `torusWaveNumber`,
  `torusFourierMode`, shift multipliers (`torusFourierMode_shift_x_add`,
  `torusFourierMode_shift_x_sub`, `torusFourierMode_shift_y_add`, `torusFourierMode_shift_y_sub`,
  `torusFourierMode_shift_diag_add`, `torusFourierMode_shift_diag_sub`),
  `torusFourierMode_orthonormal`, `torusEdgeBoundary` (with `_def`, `_apply`, `_mulVec`,
  `_transpose_mulVec`, `sum_torusEdgeBoundary_right`, `sum_torusEdgeBoundary_left`,
  `torusEdgeBoundary_comm_transpose`, `torusEdgeBoundary_comm`),
  `torusEdgeLaplacian_mulVec_torusFourierMode`, and `eigenvalue_iff_of_orthonormal_eigenbasis`.

## Source correspondence

- `Global_Dirac_resubmission_final.tex` (`arXiv:2410.15338v2`):
  Sec. 1 (`\label{sec:sccomplexes}`, L88–89), Sec. 4.1 (`\label{eq:Bk}`, L148–165),
  Sec. 6.2 (`\label{sec:cond}`, L366–378), Sec. 7.3 (`\label{sec:w2sc}`, L694–696),
  Conclusions (L738–740), and App. E (`k_x, k_y`, L981–999).
-/

public section
noncomputable section
open Matrix

namespace Papers.arxiv_2410_15338

/-! ### 1. Arbitrary `K`-dimensional periodic cubical torus and GTDS existence -/

/-- `k`-dimensional cubical cells of the periodic hypercube tessellation of the `K`-torus of
side length `L`, indexed by a `k`-subset `S ⊆ Fin K` and base coordinate `x : Fin K → ZMod L`. -/
abbrev CubicalTorusCell (K L k : ℕ) : Type :=
  { S : Finset (Fin K) // S.card = k } × (Fin K → ZMod L)

/-- Deletes the `r`-th active coordinate direction (in increasing order) from `S ⊆ Fin K`. -/
def cubicalTorusEraseDir {K k : ℕ} (S : { S : Finset (Fin K) // S.card = k + 1 })
    (r : Fin (k + 1)) : { T : Finset (Fin K) // T.card = k } :=
  ⟨S.1.erase (S.1.orderEmbOfFin S.2 r), by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S.1 S.2 r), S.2, Nat.add_sub_cancel]⟩
theorem cubicalTorusEraseDir_def {K k : ℕ} (S : { S : Finset (Fin K) // S.card = k + 1 })
    (r : Fin (k + 1)) :
    (cubicalTorusEraseDir S r).1 = S.1.erase (S.1.orderEmbOfFin S.2 r) := by rfl
@[simp, grind =] theorem cubicalTorusEraseDir_val {K k : ℕ}
    (S : { S : Finset (Fin K) // S.card = k + 1 }) (r : Fin (k + 1)) :
    (cubicalTorusEraseDir S r).1 = S.1.erase (S.1.orderEmbOfFin S.2 r) := by rfl

private theorem orderEmbOfFin_cubicalTorusEraseDir {K k : ℕ}
    (S : { S : Finset (Fin K) // S.card = k + 2 }) (r : Fin (k + 2)) :
    ⇑((cubicalTorusEraseDir S r).1.orderEmbOfFin (cubicalTorusEraseDir S r).2) =
      ⇑(S.1.orderEmbOfFin S.2) ∘ r.succAbove := by
  symm; refine Finset.orderEmbOfFin_unique (cubicalTorusEraseDir S r).2 (fun i ↦ ?_)
    ((S.1.orderEmbOfFin S.2).strictMono.comp (Fin.strictMono_succAbove r))
  rw [cubicalTorusEraseDir_val, Finset.mem_erase]
  exact ⟨fun h ↦ r.succAbove_ne i ((S.1.orderEmbOfFin S.2).injective h),
    Finset.orderEmbOfFin_mem S.1 S.2 (r.succAbove i)⟩

private theorem cubicalTorusEraseDir_comm {K k : ℕ}
    (S : { S : Finset (Fin K) // S.card = k + 2 }) {i j : Fin (k + 1)} (hij : i ≤ j) :
    cubicalTorusEraseDir (cubicalTorusEraseDir S j.succ) i =
      cubicalTorusEraseDir (cubicalTorusEraseDir S i.castSucc) j := by
  apply Subtype.ext
  have h1 := congrFun (orderEmbOfFin_cubicalTorusEraseDir S j.succ) i
  have h2 := congrFun (orderEmbOfFin_cubicalTorusEraseDir S i.castSucc) j
  have hja := Fin.succAbove_of_castSucc_lt j.succ i (Fin.castSucc_lt_succ_iff.mpr hij)
  have hia := Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)
  change (cubicalTorusEraseDir S j.succ).1.erase _ =
    (cubicalTorusEraseDir S i.castSucc).1.erase _
  rw [h1, h2, cubicalTorusEraseDir_val, cubicalTorusEraseDir_val]
  simp only [Function.comp_apply, hja, hia]; exact Finset.erase_right_comm

/-- Front `k`-face of a `(k + 1)`-cube `c = (S, x)` in the `r`-th active direction. -/
def cubicalTorusFrontFace {K L k : ℕ} (c : CubicalTorusCell K L (k + 1)) (r : Fin (k + 1)) :
    CubicalTorusCell K L k :=
  (cubicalTorusEraseDir c.1 r,
    Function.update c.2 (c.1.1.orderEmbOfFin c.1.2 r)
      (c.2 (c.1.1.orderEmbOfFin c.1.2 r) + 1))
theorem cubicalTorusFrontFace_def {K L k : ℕ} (c : CubicalTorusCell K L (k + 1))
    (r : Fin (k + 1)) : cubicalTorusFrontFace c r = (cubicalTorusEraseDir c.1 r,
      Function.update c.2 (c.1.1.orderEmbOfFin c.1.2 r)
        (c.2 (c.1.1.orderEmbOfFin c.1.2 r) + 1)) := by rfl
@[simp, grind =] theorem cubicalTorusFrontFace_fst {K L k : ℕ}
    (c : CubicalTorusCell K L (k + 1)) (r : Fin (k + 1)) :
    (cubicalTorusFrontFace c r).1 = cubicalTorusEraseDir c.1 r := by rfl
@[simp, grind =] theorem cubicalTorusFrontFace_snd {K L k : ℕ}
    (c : CubicalTorusCell K L (k + 1)) (r : Fin (k + 1)) :
    (cubicalTorusFrontFace c r).2 =
      Function.update c.2 (c.1.1.orderEmbOfFin c.1.2 r)
        (c.2 (c.1.1.orderEmbOfFin c.1.2 r) + 1) := by rfl

/-- Back `k`-face of a `(k + 1)`-cube `c = (S, x)` in the `r`-th active direction. -/
def cubicalTorusBackFace {K L k : ℕ} (c : CubicalTorusCell K L (k + 1)) (r : Fin (k + 1)) :
    CubicalTorusCell K L k := (cubicalTorusEraseDir c.1 r, c.2)
theorem cubicalTorusBackFace_def {K L k : ℕ} (c : CubicalTorusCell K L (k + 1))
    (r : Fin (k + 1)) : cubicalTorusBackFace c r = (cubicalTorusEraseDir c.1 r, c.2) := by rfl
@[simp, grind =] theorem cubicalTorusBackFace_fst {K L k : ℕ}
    (c : CubicalTorusCell K L (k + 1)) (r : Fin (k + 1)) :
    (cubicalTorusBackFace c r).1 = cubicalTorusEraseDir c.1 r := by rfl
@[simp, grind =] theorem cubicalTorusBackFace_snd {K L k : ℕ}
    (c : CubicalTorusCell K L (k + 1)) (r : Fin (k + 1)) :
    (cubicalTorusBackFace c r).2 = c.2 := by rfl

/-- Oriented unweighted cubical boundary matrix `B_{k+1}^{(U)}` on `(Fin K → ZMod L)`. -/
def cubicalTorusBoundary (K L k : ℕ) :
    Matrix (CubicalTorusCell K L k) (CubicalTorusCell K L (k + 1)) ℝ :=
  Matrix.of fun d c ↦ ∑ r : Fin (k + 1), (-1 : ℝ) ^ (r : ℕ) *
    ((if d = cubicalTorusFrontFace c r then 1 else 0) -
      (if d = cubicalTorusBackFace c r then 1 else 0))
theorem cubicalTorusBoundary_def (K L k : ℕ) :
    cubicalTorusBoundary K L k = Matrix.of fun d c ↦ ∑ r : Fin (k + 1), (-1 : ℝ) ^ (r : ℕ) *
      ((if d = cubicalTorusFrontFace c r then 1 else 0) -
        (if d = cubicalTorusBackFace c r then 1 else 0)) := by rfl
@[simp, grind =] theorem cubicalTorusBoundary_apply (K L k : ℕ) (d : CubicalTorusCell K L k)
    (c : CubicalTorusCell K L (k + 1)) :
    cubicalTorusBoundary K L k d c = ∑ r : Fin (k + 1), (-1 : ℝ) ^ (r : ℕ) *
      ((if d = cubicalTorusFrontFace c r then 1 else 0) -
        (if d = cubicalTorusBackFace c r then 1 else 0)) := by rfl

theorem cubicalTorusBoundary_transpose_mulVec (K L k : ℕ) [NeZero L]
    (f : CubicalTorusCell K L k → ℝ) (c : CubicalTorusCell K L (k + 1)) :
    ((cubicalTorusBoundary K L k)ᵀ *ᵥ f) c = ∑ r : Fin (k + 1), (-1 : ℝ) ^ (r : ℕ) *
        (f (cubicalTorusFrontFace c r) - f (cubicalTorusBackFace c r)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cubicalTorusBoundary_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]; simp

private theorem sum_alternating_cubical_pairs {m : ℕ} (F : Fin (m + 2) → Fin (m + 1) → ℝ)
    (hF : ∀ i j : Fin (m + 1), i ≤ j → F j.succ i = F i.castSucc j) :
    ∑ i : Fin (m + 2), (-1 : ℝ) ^ (i : ℕ) *
      ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j : ℕ) * F i j = 0 := by
  simp only [Finset.mul_sum, ← mul_assoc, ← pow_add, ← Finset.sum_product']
  let S : Finset (Fin (m + 2) × Fin (m + 1)) := {ij | (ij.1 : ℕ) ≤ ij.2}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun ij hij ↦ (ij.2.succ, ij.1.castLT
      (lt_of_le_of_lt (Finset.mem_filter.1 hij).2 ij.2.is_lt))) ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢; omega
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h; simp only [Prod.mk.injEq, Fin.succ_inj] at h
    ext; · simpa using congrArg Fin.val h.2
    · exact congrArg Fin.val h.1
  · rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(Fin.castSucc j', i'.pred fun h ↦ by simp [h] at hij'), ?_, by simp⟩
    simp only [S, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]; omega
  · rintro ⟨i, j⟩ hij
    have hij_nat : (i : ℕ) ≤ j := (Finset.mem_filter.1 hij).2
    let i' : Fin (m + 1) := i.castLT (lt_of_le_of_lt hij_nat j.is_lt)
    dsimp only; rw [hF i' j (by simpa [i', Fin.le_def] using hij_nat), Fin.castSucc_castLT,
      Fin.val_succ, Fin.val_castLT]; ring

/-- Chain-complex identity `cubicalTorusBoundary K L k * cubicalTorusBoundary K L (k + 1) = 0`.
-/
theorem cubicalTorusBoundary_mul_cubicalTorusBoundary (K L k : ℕ) [NeZero L] :
    cubicalTorusBoundary K L k * cubicalTorusBoundary K L (k + 1) = 0 := by
  ext d c; rw [Matrix.zero_apply]
  let g : CubicalTorusCell K L k → ℝ := Pi.single d 1
  have hmul : (cubicalTorusBoundary K L k * cubicalTorusBoundary K L (k + 1)) d c =
      ((cubicalTorusBoundary K L (k + 1))ᵀ *ᵥ ((cubicalTorusBoundary K L k)ᵀ *ᵥ g)) c := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
    simp [g, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmul, cubicalTorusBoundary_transpose_mulVec]
  have hsub : ∀ i : Fin (k + 2),
      (-1 : ℝ) ^ (i : ℕ) * (((cubicalTorusBoundary K L k)ᵀ *ᵥ g) (cubicalTorusFrontFace c i) -
          ((cubicalTorusBoundary K L k)ᵀ *ᵥ g) (cubicalTorusBackFace c i)) =
      (-1 : ℝ) ^ (i : ℕ) * ∑ r : Fin (k + 1), (-1 : ℝ) ^ (r : ℕ) *
        (g (cubicalTorusFrontFace (cubicalTorusFrontFace c i) r) -
          g (cubicalTorusBackFace (cubicalTorusFrontFace c i) r) -
          g (cubicalTorusFrontFace (cubicalTorusBackFace c i) r) +
          g (cubicalTorusBackFace (cubicalTorusBackFace c i) r)) := fun i ↦ by
    rw [cubicalTorusBoundary_transpose_mulVec, cubicalTorusBoundary_transpose_mulVec,
      ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hsub]; apply sum_alternating_cubical_pairs; intro i j hij
  have hE := cubicalTorusEraseDir_comm c.1 hij
  have hja := Fin.succAbove_of_castSucc_lt j.succ i (Fin.castSucc_lt_succ_iff.mpr hij)
  have hia := Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)
  set a := c.1.1.orderEmbOfFin c.1.2 j.succ; set b := c.1.1.orderEmbOfFin c.1.2 i.castSucc
  have hdir1 : (cubicalTorusEraseDir c.1 j.succ).1.orderEmbOfFin
      (cubicalTorusEraseDir c.1 j.succ).2 i = b := by
    simpa [Function.comp_apply, hja] using
      congrFun (orderEmbOfFin_cubicalTorusEraseDir c.1 j.succ) i
  have hdir2 : (cubicalTorusEraseDir c.1 i.castSucc).1.orderEmbOfFin
      (cubicalTorusEraseDir c.1 i.castSucc).2 j = a := by
    simpa [Function.comp_apply, hia] using
      congrFun (orderEmbOfFin_cubicalTorusEraseDir c.1 i.castSucc) j
  have hab : b ≠ a := fun heq ↦ (Nat.lt_succ_of_le hij).ne
    (congrArg Fin.val ((c.1.1.orderEmbOfFin c.1.2).injective heq))
  have hff : cubicalTorusFrontFace (cubicalTorusFrontFace c j.succ) i =
      cubicalTorusFrontFace (cubicalTorusFrontFace c i.castSucc) j := Prod.ext hE <| by
    simp only [cubicalTorusFrontFace_snd, cubicalTorusFrontFace_fst, hdir1, hdir2]
    change Function.update (Function.update c.2 a (c.2 a + 1)) b
        (Function.update c.2 a (c.2 a + 1) b + 1) =
      Function.update (Function.update c.2 b (c.2 b + 1)) a
        (Function.update c.2 b (c.2 b + 1) a + 1)
    rw [Function.update_of_ne hab, Function.update_of_ne hab.symm]
    exact Function.update_comm hab.symm _ _ c.2
  have hbf : cubicalTorusBackFace (cubicalTorusFrontFace c j.succ) i =
      cubicalTorusFrontFace (cubicalTorusBackFace c i.castSucc) j :=
    Prod.ext hE (by simp only [cubicalTorusBackFace_snd, cubicalTorusFrontFace_snd,
      cubicalTorusBackFace_fst, hdir2]; rfl)
  have hfb : cubicalTorusFrontFace (cubicalTorusBackFace c j.succ) i =
      cubicalTorusBackFace (cubicalTorusFrontFace c i.castSucc) j :=
    Prod.ext hE (by simp only [cubicalTorusFrontFace_snd, cubicalTorusBackFace_snd,
      cubicalTorusBackFace_fst, hdir1]; rfl)
  rw [hff, hbf, hfb, show cubicalTorusBackFace (cubicalTorusBackFace c j.succ) i =
      cubicalTorusBackFace (cubicalTorusBackFace c i.castSucc) j from Prod.ext hE rfl]; ring

theorem cubicalTorusBoundary_transpose_mulVec_one (K L k : ℕ) [NeZero L] :
    (cubicalTorusBoundary K L k)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext c; rw [cubicalTorusBoundary_transpose_mulVec, Pi.zero_apply]; simp

private def zmodCoordShiftEquiv (K L : ℕ) (j : Fin K) : (Fin K → ZMod L) ≃ (Fin K → ZMod L) :=
  ⟨fun x ↦ Function.update x j (x j + 1), fun x ↦ Function.update x j (x j - 1),
    fun x ↦ by simp [Function.update_idem], fun x ↦ by simp [Function.update_idem]⟩

theorem cubicalTorusBoundary_mulVec_one (K L k : ℕ) [NeZero L] :
    cubicalTorusBoundary K L k *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext d; simp only [Matrix.mulVec, dotProduct, cubicalTorusBoundary_apply, mul_one, Pi.zero_apply]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  simp only [← Finset.mul_sum, Fintype.sum_prod_type]
  suffices h : ∑ S : { S : Finset (Fin K) // S.card = k + 1 }, ∑ x : Fin K → ZMod L,
      ((if d = cubicalTorusFrontFace (S, x) r then (1 : ℝ) else 0) -
        (if d = cubicalTorusBackFace (S, x) r then (1 : ℝ) else 0)) = 0 by rw [h, mul_zero]
  refine Finset.sum_eq_zero fun S _ ↦ ?_; rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (zmodCoordShiftEquiv K L (S.1.orderEmbOfFin S.2 r))
    fun y ↦ if d = (cubicalTorusEraseDir S r, y) then (1 : ℝ) else 0

/-- Unweighted `k`-th Hodge Laplacian on the `K`-dimensional cubical torus. -/
def cubicalTorusLaplacian (K L : ℕ) [NeZero L] :
    (k : ℕ) → Matrix (CubicalTorusCell K L k) (CubicalTorusCell K L k) ℝ
  | 0 => cubicalTorusBoundary K L 0 * (cubicalTorusBoundary K L 0)ᵀ
  | k + 1 => cubicalTorusBoundary K L (k + 1) * (cubicalTorusBoundary K L (k + 1))ᵀ +
      (cubicalTorusBoundary K L k)ᵀ * cubicalTorusBoundary K L k
@[simp, grind =] theorem cubicalTorusLaplacian_zero (K L : ℕ) [NeZero L] :
    cubicalTorusLaplacian K L 0 =
      cubicalTorusBoundary K L 0 * (cubicalTorusBoundary K L 0)ᵀ := by rfl
@[simp, grind =] theorem cubicalTorusLaplacian_succ (K L k : ℕ) [NeZero L] :
    cubicalTorusLaplacian K L (k + 1) =
      cubicalTorusBoundary K L (k + 1) * (cubicalTorusBoundary K L (k + 1))ᵀ +
        (cubicalTorusBoundary K L k)ᵀ * cubicalTorusBoundary K L k := by rfl

theorem isEmpty_cubicalTorusCell_of_gt {K L k : ℕ} (hk : K < k) :
    IsEmpty (CubicalTorusCell K L k) :=
  ⟨fun c ↦ by have := Finset.card_le_univ c.1.1; simp [c.1.2] at this; omega⟩

theorem nonempty_cubicalTorusCell {K L k : ℕ} (hk : k ≤ K) :
    Nonempty (CubicalTorusCell K L k) :=
  ⟨(⟨(Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk), by simp⟩, fun _ ↦ 0)⟩

theorem cubicalTorusBoundary_mem_sign {K L k : ℕ} (hL : 2 ≤ L)
    (d : CubicalTorusCell K L k) (c : CubicalTorusCell K L (k + 1)) :
    cubicalTorusBoundary K L k d c ∈ ({-1, 0, 1} : Set ℝ) := by
  have : NeZero L := ⟨by omega⟩
  have hone : (1 : ZMod L) ≠ 0 := fun h0 ↦ by
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval; exact one_ne_zero hval
  have hinj_erase : Function.Injective (cubicalTorusEraseDir c.1) := fun r s hrs ↦
    (c.1.1.orderEmbOfFin c.1.2).injective
      ((Finset.erase_inj c.1.1 (Finset.orderEmbOfFin_mem c.1.1 c.1.2 r)).mp
        (congrArg Subtype.val hrs))
  by_cases hex : ∃ r : Fin (k + 1), d.1 = cubicalTorusEraseDir c.1 r
  · obtain ⟨r₀, hr₀⟩ := hex; rw [cubicalTorusBoundary_apply, Finset.sum_eq_single r₀]
    · have hfb : cubicalTorusFrontFace c r₀ ≠ cubicalTorusBackFace c r₀ := fun heq ↦ hone <| by
        simpa [cubicalTorusFrontFace_snd, cubicalTorusBackFace_snd] using
          congrFun (congrArg Prod.snd heq) (c.1.1.orderEmbOfFin c.1.2 r₀)
      rcases Nat.even_or_odd (r₀ : ℕ) with h | h <;>
        [rw [h.neg_one_pow]; rw [h.neg_one_pow]] <;>
        (by_cases h1 : d = cubicalTorusFrontFace c r₀ <;>
          by_cases h2 : d = cubicalTorusBackFace c r₀ <;> simp_all)
    · intro r _ hne
      have hd1 : d.1 ≠ cubicalTorusEraseDir c.1 r :=
        fun h ↦ hne (hinj_erase (h.symm.trans hr₀))
      simp [show d ≠ cubicalTorusFrontFace c r from fun h ↦ hd1 (congrArg Prod.fst h),
        show d ≠ cubicalTorusBackFace c r from fun h ↦ hd1 (congrArg Prod.fst h)]
    · simp
  · push Not at hex
    rw [cubicalTorusBoundary_apply, Finset.sum_eq_zero (fun r _ ↦ by
      simp [show d ≠ cubicalTorusFrontFace c r from fun h ↦ hex r (congrArg Prod.fst h),
        show d ≠ cubicalTorusBackFace c r from fun h ↦ hex r (congrArg Prod.fst h)])]; simp

/-- For every `K` and `k`, `cubicalTorusLaplacian K L k` annihilates the all-ones vector. -/
theorem cubicalTorusLaplacian_mulVec_one (K L k : ℕ) [NeZero L] :
    cubicalTorusLaplacian K L k *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  cases k with
  | zero => rw [cubicalTorusLaplacian_zero, ← Matrix.mulVec_mulVec,
      cubicalTorusBoundary_transpose_mulVec_one, Matrix.mulVec_zero]
  | succ m => rw [cubicalTorusLaplacian_succ, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, cubicalTorusBoundary_transpose_mulVec_one,
      cubicalTorusBoundary_mulVec_one, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

/-- Any consecutive triple `(k, k + 1, k + 2)` on the `K`-torus admits the all-ones GTDS
spinor. -/
theorem cubicalTorus_diracOp_mulVec_one (K L k : ℕ) [NeZero L] :
    diracOp (cubicalTorusBoundary K L k) (cubicalTorusBoundary K L (k + 1)) *ᵥ
        spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 ∧
      diracLaplacian (cubicalTorusBoundary K L k) (cubicalTorusBoundary K L (k + 1)) *ᵥ
        spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 := by
  have hd : diracOp (cubicalTorusBoundary K L k) (cubicalTorusBoundary K L (k + 1)) *ᵥ
      spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [diracOp_eq_spinorFromBlocks, spinorFromBlocks_mulVec, cubicalTorusBoundary_mulVec_one,
      cubicalTorusBoundary_transpose_mulVec_one, cubicalTorusBoundary_mulVec_one,
      cubicalTorusBoundary_transpose_mulVec_one]; simp
  exact ⟨hd, (diracOp_mulVec_eq_zero_iff_laplacian
    (cubicalTorusBoundary_mul_cubicalTorusBoundary K L k) _).mp hd⟩

/-- Simultaneous homogeneous GTDS across all degrees `k : ℕ` on the `K`-dimensional cubical
torus: on the all-ones graded spinor `X^{(k)} ≡ 1`, the full graded Dirac operator vanishes at
degree `0` (`B₁ *ᵥ 1 = 0`) and at every degree `k + 1` (`B_{k+1}ᵀ *ᵥ 1 + B_{k+2} *ᵥ 1 = 0`,
with each boundary/coboundary block vanishing individually), every Hodge Laplacian `L_k` vanishes
on `1`, and every consecutive triple `(k, k + 1, k + 2)` satisfies the `3`-block GTDS kernel
condition. -/
theorem cubicalTorus_all_deg_dirac_mulVec_one (K L : ℕ) [NeZero L] :
    (∀ k : ℕ,
      (match k with
        | 0 => cubicalTorusBoundary K L 0 *ᵥ (fun _ ↦ (1 : ℝ))
        | m + 1 => (cubicalTorusBoundary K L m)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) +
            cubicalTorusBoundary K L (m + 1) *ᵥ (fun _ ↦ (1 : ℝ)) :
          CubicalTorusCell K L k → ℝ) = 0) ∧
      (∀ k : ℕ, (cubicalTorusBoundary K L k)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
        cubicalTorusBoundary K L k *ᵥ (fun _ ↦ (1 : ℝ)) = 0) ∧
      (∀ k : ℕ, cubicalTorusLaplacian K L k *ᵥ (fun _ ↦ (1 : ℝ)) = 0) ∧
      (∀ k : ℕ,
        diracOp (cubicalTorusBoundary K L k) (cubicalTorusBoundary K L (k + 1)) *ᵥ
          spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 ∧
        diracLaplacian (cubicalTorusBoundary K L k) (cubicalTorusBoundary K L (k + 1)) *ᵥ
          spinorVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0) := by
  refine ⟨fun k ↦ ?_,
    fun k ↦ ⟨cubicalTorusBoundary_transpose_mulVec_one K L k,
      cubicalTorusBoundary_mulVec_one K L k⟩,
    fun k ↦ cubicalTorusLaplacian_mulVec_one K L k,
    fun k ↦ cubicalTorus_diracOp_mulVec_one K L k⟩
  cases k with
  | zero => exact cubicalTorusBoundary_mulVec_one K L 0
  | succ m =>
    simp [cubicalTorusBoundary_transpose_mulVec_one, cubicalTorusBoundary_mulVec_one]

/-! ### 2. Discrete `2`-torus Fourier modes and complete real-eigenvalue criterion -/

/-- Discrete torus wave number `k_n = 2π n / L` for `n : Fin L`. -/
def torusWaveNumber (L : ℕ) (n : Fin L) : ℝ := 2 * Real.pi * (n : ℝ) / (L : ℝ)
theorem torusWaveNumber_def (L : ℕ) (n : Fin L) :
    torusWaveNumber L n = 2 * Real.pi * (n : ℝ) / (L : ℝ) := by rfl
@[simp, grind =] theorem torusWaveNumber_zero (L : ℕ) [NeZero L] :
    torusWaveNumber L 0 = 0 := by
  simp [torusWaveNumber_def]
theorem torusWaveNumber_div_two (L : ℕ) (n : Fin L) :
    torusWaveNumber L n / 2 = Real.pi * (n : ℝ) / (L : ℝ) := by rw [torusWaveNumber_def]; ring

private def torusChar1D (L : ℕ) (n : Fin L) (x : ZMod L) : ℂ :=
  Complex.exp (Complex.I * ((torusWaveNumber L n * (x.val : ℝ) : ℝ) : ℂ))
private theorem torusChar1D_zero (L : ℕ) (n : Fin L) : torusChar1D L n 0 = 1 := by
  simp [torusChar1D]

private theorem torusChar1D_add (L : ℕ) [NeZero L] (n : Fin L) (x y : ZMod L) :
    torusChar1D L n (x + y) = torusChar1D L n x * torusChar1D L n y := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hmodC : ((x.val : ℂ) + (y.val : ℂ)) =
      (L : ℂ) * (((x.val + y.val) / L : ℕ) : ℂ) + ((x + y).val : ℂ) := by
    exact_mod_cast (by rw [ZMod.val_add, Nat.div_add_mod] :
      L * ((x.val + y.val) / L) + (x + y).val = x.val + y.val).symm
  let q : ℤ := ((n : ℕ) : ℤ) * (((x.val + y.val) / L : ℕ) : ℤ)
  have harg1 : Complex.I * ((torusWaveNumber L n * ((x + y).val : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (((n : ℂ) * ((x + y).val : ℂ)) / (L : ℂ)) := by
    simp only [torusWaveNumber_def, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast]; ring
  have hqC : (q : ℂ) = (n : ℂ) * (((x.val + y.val) / L : ℕ) : ℂ) := by
    simp only [q, Int.cast_mul, Int.cast_natCast]
  have harg2 : Complex.I * ((torusWaveNumber L n * (x.val : ℝ) : ℝ) : ℂ) +
        Complex.I * ((torusWaveNumber L n * (y.val : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * ((((n : ℂ) * ((x + y).val : ℂ)) / (L : ℂ)) + (q : ℂ)) := by
    simp only [torusWaveNumber_def, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast, hqC]
    rw [show Complex.I * (2 * ↑Real.pi * ↑↑n / ↑L * ↑x.val) +
        Complex.I * (2 * ↑Real.pi * ↑↑n / ↑L * ↑y.val) =
        2 * ↑Real.pi * Complex.I * (↑↑n * ((x.val : ℂ) + (y.val : ℂ)) / ↑L) by ring, hmodC]
    field_simp [hL0]; ring
  rw [torusChar1D, torusChar1D, torusChar1D, ← Complex.exp_add, harg1, harg2,
    Complex.exp_two_pi_mul_I_mul_add_intCast]

private theorem torusChar1D_sub (L : ℕ) [NeZero L] (n : Fin L) (x y : ZMod L) :
    torusChar1D L n (x - y) = torusChar1D L n x * star (torusChar1D L n y) := by
  have hmul : torusChar1D L n y * star (torusChar1D L n y) = 1 := by
    simp [torusChar1D, ← Complex.exp_conj, ← Complex.exp_add]
  have hadd := torusChar1D_add L n (x - y) y; rw [sub_add_cancel] at hadd
  rw [← mul_one (torusChar1D L n (x - y)), ← hmul, ← mul_assoc, ← hadd]
private theorem torusChar1D_one (L : ℕ) [NeZero L] (n : Fin L) :
    torusChar1D L n 1 = Complex.exp (Complex.I * (torusWaveNumber L n : ℂ)) := by
  by_cases hL : L = 1
  · subst hL; simp [torusChar1D, torusWaveNumber_def, Subsingleton.elim n 0]
  · have h0 : L ≠ 0 := NeZero.ne L; simp [torusChar1D, ZMod.val_one'' (by omega)]

private theorem sum_torusChar1D_conj_mul (L : ℕ) [NeZero L] (m n : Fin L) :
    ∑ x : ZMod L, star (torusChar1D L m x) * torusChar1D L n x =
      if m = n then (L : ℂ) else 0 := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) / (L : ℂ))
  have hterm : ∀ x : ZMod L,
      star (torusChar1D L m x) * torusChar1D L n x = ζ ^ x.val := fun x ↦ by
    rw [show star (torusChar1D L m x) =
        Complex.exp (-(Complex.I * ((torusWaveNumber L m * (x.val : ℝ) : ℝ) : ℂ))) by
      simp [torusChar1D, ← Complex.exp_conj], torusChar1D, ← Complex.exp_add,
      ← Complex.exp_nat_mul]
    congr 1; simp only [torusWaveNumber_def, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast, Int.cast_sub, Int.cast_natCast]; ring
  simp_rw [hterm]
  have hsum : ∑ x : ZMod L, ζ ^ x.val = ∑ k ∈ Finset.range L, ζ ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_bij (fun x _ ↦ ⟨x.val, ZMod.val_lt x⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ y _ h ↦ ZMod.val_injective L (congrArg Fin.val h))
      (fun k _ ↦ ⟨(k : ZMod L), Finset.mem_univ _, Fin.ext (ZMod.val_natCast_of_lt k.isLt)⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]; by_cases hmn : m = n
  · subst hmn; simp [ζ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
    have hpow : ζ ^ L = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul, show (L : ℂ) *
          (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) / (L : ℂ)) =
          (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hL0]]
      exact Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - (m : ℤ))
    have hne1 : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv := mul_left_cancel₀ hpi (by linear_combination hq :
        (2 * Real.pi * Complex.I) * ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) / (L : ℂ)) =
          (2 * Real.pi * Complex.I) * (q : ℂ))
      have hmulZ : (n : ℤ) - (m : ℤ) = q * (L : ℤ) :=
        by exact_mod_cast (div_eq_iff hL0).mp hdiv
      have hlt1 : -(L : ℤ) < (n : ℤ) - (m : ℤ) := by have := m.isLt; omega
      have hlt2 : (n : ℤ) - (m : ℤ) < (L : ℤ) := by have := n.isLt; omega
      have hLpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
      have hq0 : q = 0 := by
        rcases lt_trichotomy q 0 with hqn | rfl | hqp
        · have : q ≤ -1 := by omega
          nlinarith
        · rfl
        · have : 1 ≤ q := by omega
          nlinarith
      rw [hq0, zero_mul] at hmulZ
      exact hmn (Fin.ext (Int.ofNat.inj (by omega : (m : ℤ) = (n : ℤ))))
    have hgeom := geom_sum_mul ζ L; rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)

/-- Normalized discrete Fourier plane-wave mode on `ZMod L × ZMod L → ℂ` at wave-index `p`. -/
def torusFourierMode (L : ℕ) (p : Fin L × Fin L) (v : ZMod L × ZMod L) : ℂ :=
  (L : ℂ)⁻¹ * Complex.exp (Complex.I *
    (((torusWaveNumber L p.1 * (v.1.val : ℝ) +
      torusWaveNumber L p.2 * (v.2.val : ℝ)) : ℝ) : ℂ))
theorem torusFourierMode_def (L : ℕ) (p : Fin L × Fin L) :
    torusFourierMode L p = fun v ↦ (L : ℂ)⁻¹ * Complex.exp (Complex.I *
      (((torusWaveNumber L p.1 * (v.1.val : ℝ) +
        torusWaveNumber L p.2 * (v.2.val : ℝ)) : ℝ) : ℂ)) := by rfl
@[simp, grind =] theorem torusFourierMode_apply (L : ℕ) (p : Fin L × Fin L)
    (v : ZMod L × ZMod L) :
    torusFourierMode L p v = (L : ℂ)⁻¹ * Complex.exp (Complex.I *
      (((torusWaveNumber L p.1 * (v.1.val : ℝ) +
        torusWaveNumber L p.2 * (v.2.val : ℝ)) : ℝ) : ℂ)) := by rfl

private theorem torusFourierMode_eq_char1D (L : ℕ) (p : Fin L × Fin L) (v : ZMod L × ZMod L) :
    torusFourierMode L p v = (L : ℂ)⁻¹ * torusChar1D L p.1 v.1 * torusChar1D L p.2 v.2 := by
  rw [torusFourierMode_apply, torusChar1D, torusChar1D, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring
private theorem torusFourierMode_add (L : ℕ) [NeZero L] (p : Fin L × Fin L)
    (v d : ZMod L × ZMod L) : torusFourierMode L p (v.1 + d.1, v.2 + d.2) =
      (torusChar1D L p.1 d.1 * torusChar1D L p.2 d.2) * torusFourierMode L p v := by
  simp only [torusFourierMode_eq_char1D, torusChar1D_add]; ring
private theorem torusChar1D_neg_one (L : ℕ) [NeZero L] (n : Fin L) :
    torusChar1D L n (-1) = Complex.exp (-(Complex.I * (torusWaveNumber L n : ℂ))) := by
  simpa [torusChar1D_zero, torusChar1D_one, ← Complex.exp_conj] using torusChar1D_sub L n 0 1

theorem torusFourierMode_shift_x_add (L : ℕ) [NeZero L] (p : Fin L × Fin L)
    (v : ZMod L × ZMod L) : torusFourierMode L p (v.1 + 1, v.2) =
      Complex.exp (Complex.I * (torusWaveNumber L p.1 : ℂ)) * torusFourierMode L p v := by
  simpa [torusChar1D_one, torusChar1D_zero] using torusFourierMode_add L p v (1, 0)
theorem torusFourierMode_shift_x_sub (L : ℕ) [NeZero L] (p : Fin L × Fin L)
    (v : ZMod L × ZMod L) : torusFourierMode L p (v.1 - 1, v.2) =
      Complex.exp (-(Complex.I * (torusWaveNumber L p.1 : ℂ))) * torusFourierMode L p v := by
  simpa [← sub_eq_add_neg, torusChar1D_neg_one, torusChar1D_zero] using
    torusFourierMode_add L p v (-1, 0)
theorem torusFourierMode_shift_y_add (L : ℕ) [NeZero L] (p : Fin L × Fin L)
    (v : ZMod L × ZMod L) : torusFourierMode L p (v.1, v.2 + 1) =
      Complex.exp (Complex.I * (torusWaveNumber L p.2 : ℂ)) * torusFourierMode L p v := by
  simpa [torusChar1D_one, torusChar1D_zero] using torusFourierMode_add L p v (0, 1)
theorem torusFourierMode_shift_y_sub (L : ℕ) [NeZero L] (p : Fin L × Fin L)
    (v : ZMod L × ZMod L) : torusFourierMode L p (v.1, v.2 - 1) =
      Complex.exp (-(Complex.I * (torusWaveNumber L p.2 : ℂ))) * torusFourierMode L p v := by
  simpa [← sub_eq_add_neg, torusChar1D_neg_one, torusChar1D_zero] using
    torusFourierMode_add L p v (0, -1)
theorem torusFourierMode_shift_diag_add (L : ℕ) [NeZero L] (p : Fin L × Fin L)
    (v : ZMod L × ZMod L) : torusFourierMode L p (v.1 + 1, v.2 + 1) =
      Complex.exp (Complex.I * ((torusWaveNumber L p.1 + torusWaveNumber L p.2 : ℝ) : ℂ)) *
        torusFourierMode L p v := by
  rw [torusFourierMode_add L p v (1, 1), torusChar1D_one, torusChar1D_one, ← Complex.exp_add]
  congr 2; push_cast; ring
theorem torusFourierMode_shift_diag_sub (L : ℕ) [NeZero L] (p : Fin L × Fin L)
    (v : ZMod L × ZMod L) : torusFourierMode L p (v.1 - 1, v.2 - 1) =
      Complex.exp (-(Complex.I * ((torusWaveNumber L p.1 + torusWaveNumber L p.2 : ℝ) : ℂ))) *
        torusFourierMode L p v := by
  rw [sub_eq_add_neg, sub_eq_add_neg, torusFourierMode_add L p v (-1, -1),
    torusChar1D_neg_one, torusChar1D_neg_one, ← Complex.exp_add]
  congr 2; push_cast; ring

private theorem two_sub_exp_I_sub_exp_neg_I (θ : ℝ) :
    (2 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
      ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  have hcos : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * Complex.cos (θ : ℂ) := by
    rw [Complex.cos, mul_comm (θ : ℂ) Complex.I, show -(θ : ℂ) * Complex.I =
      -(Complex.I * (θ : ℂ)) by ring]; ring
  rw [show (2 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
    2 - 2 * Complex.cos (θ : ℂ) by linear_combination -hcos, ← Complex.ofReal_cos]
  exact_mod_cast (by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
    linear_combination -2 * Real.sin_sq_add_cos_sq (θ / 2) :
      2 - 2 * Real.cos θ = 4 * Real.sin (θ / 2) ^ 2)

/-- Orthonormality of the `L²` Fourier modes `torusFourierMode L` on `ZMod L × ZMod L → ℂ`. -/
theorem torusFourierMode_orthonormal (L : ℕ) [NeZero L] (p q : Fin L × Fin L) :
    dotProduct (star (torusFourierMode L p)) (torusFourierMode L q) =
      if p = q then 1 else 0 := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hsum : dotProduct (star (torusFourierMode L p)) (torusFourierMode L q) =
      ((L : ℂ)⁻¹ * (L : ℂ)⁻¹) * (∑ x, star (torusChar1D L p.1 x) * torusChar1D L q.1 x) *
        (∑ y, star (torusChar1D L p.2 y) * torusChar1D L q.2 y) := by
    rw [dotProduct, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum,
      Fintype.sum_prod_type (fun v ↦ star (torusFourierMode L p) v * torusFourierMode L q v)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Pi.star_apply, torusFourierMode_eq_char1D, star_mul, star_inv₀,
      Complex.star_def, Complex.conj_natCast]; ring
  rw [hsum, sum_torusChar1D_conj_mul, sum_torusChar1D_conj_mul]
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  by_cases hp1 : p1 = q1
  · subst hp1; by_cases hp2 : p2 = q2
    · subst hp2; simp only [↓reduceIte]; field_simp [hL0]
    · simp [hp2]
  · simp [hp1]

/-- Complete real eigenvalue characterization via an orthonormal complex eigenbasis of a symmetric
real matrix. -/
theorem eigenvalue_iff_of_orthonormal_eigenbasis
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {A : Matrix V V ℝ} (hSymm : A.IsSymm) (hcard : Fintype.card ι = Fintype.card V)
    (ψ : ι → V → ℂ) (eig : ι → ℝ)
    (hortho : ∀ i j : ι, dotProduct (star (ψ i)) (ψ j) = if i = j then 1 else 0)
    (heig : ∀ i : ι, A.map (algebraMap ℝ ℂ) *ᵥ ψ i = (eig i : ℂ) • ψ i) (μ : ℝ) :
    (∃ v : V → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v) ↔ ∃ i : ι, μ = eig i := by
  classical
  refine ⟨fun ⟨v, hv0, hv⟩ ↦ ?_, fun ⟨i, hμ⟩ ↦ ?_⟩
  · let vC : V → ℂ := fun x ↦ (v x : ℂ)
    have hvC0 : vC ≠ 0 :=
      fun h0 ↦ hv0 (funext fun x ↦ Complex.ofReal_eq_zero.mp (congrFun h0 x))
    let U : Matrix V ι ℂ := Matrix.of fun x i ↦ ψ i x
    have hUHU : Uᴴ * U = 1 := by
      ext i j; simpa [U, Matrix.mul_apply, Matrix.one_apply, dotProduct] using hortho i j
    have hUUH : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_card_eq ι V ℂ hcard).mp hUHU
    have hex : ∃ i : ι, dotProduct (star (ψ i)) vC ≠ 0 := by
      by_contra hall; push Not at hall
      have hUHv : Uᴴ *ᵥ vC = 0 :=
        funext fun i ↦ by simpa [U, Matrix.mulVec, dotProduct] using hall i
      have hv1 : vC = (U * Uᴴ) *ᵥ vC := by rw [hUUH, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, hUHv, Matrix.mulVec_zero] at hv1; exact hvC0 hv1
    obtain ⟨i, hi⟩ := hex; refine ⟨i, ?_⟩
    have hvCeig : A.map (algebraMap ℝ ℂ) *ᵥ vC = (μ : ℂ) • vC := funext fun x ↦ by
      simpa [Matrix.mulVec, dotProduct, vC] using congrArg Complex.ofReal (congrFun hv x)
    have h1 : dotProduct (star (ψ i)) (A.map (algebraMap ℝ ℂ) *ᵥ vC) =
        (μ : ℂ) * dotProduct (star (ψ i)) vC := by rw [hvCeig, dotProduct_smul, smul_eq_mul]
    have hAconj : (A.map (algebraMap ℝ ℂ))ᴴ = A.map (algebraMap ℝ ℂ) := by
      ext x y; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.coe_algebraMap,
        Complex.star_def, Complex.conj_ofReal]
      exact congrArg Complex.ofReal (Matrix.IsSymm.apply hSymm x y)
    have h2 : dotProduct (star (ψ i)) (A.map (algebraMap ℝ ℂ) *ᵥ vC) =
        (eig i : ℂ) * dotProduct (star (ψ i)) vC := by
      rw [Matrix.dotProduct_mulVec, show star (ψ i) ᵥ* A.map (algebraMap ℝ ℂ) =
        star (A.map (algebraMap ℝ ℂ) *ᵥ ψ i) by
          conv_lhs => rw [← hAconj]
          exact (Matrix.star_mulVec (A.map (algebraMap ℝ ℂ)) (ψ i)).symm,
        heig i, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
    exact Complex.ofReal_inj.mp (mul_right_cancel₀ hi (h1.symm.trans h2))
  · subst hμ; have hnorm := hortho i i; simp only [↓reduceIte] at hnorm
    have hψ0 : ψ i ≠ 0 := fun h0 ↦ by
      rw [h0, star_zero, zero_dotProduct] at hnorm; exact zero_ne_one hnorm
    let vre : V → ℝ := fun x ↦ (ψ i x).re; let vim : V → ℝ := fun x ↦ (ψ i x).im
    have hre : A *ᵥ vre = eig i • vre := funext fun x ↦ by
      simpa [Matrix.mulVec, dotProduct, vre] using congrArg Complex.re (congrFun (heig i) x)
    have him : A *ᵥ vim = eig i • vim := funext fun x ↦ by
      simpa [Matrix.mulVec, dotProduct, vim] using congrArg Complex.im (congrFun (heig i) x)
    by_cases hre0 : vre ≠ 0
    · exact ⟨vre, hre0, hre⟩
    · push Not at hre0
      exact ⟨vim,
        fun him0 ↦ hψ0 (funext fun x ↦ Complex.ext (congrFun hre0 x) (congrFun him0 x)),
        him⟩

private def torusShiftEquiv (L : ℕ) (d : ZMod L × ZMod L) :
    (ZMod L × ZMod L) ≃ (ZMod L × ZMod L) :=
  ⟨fun p ↦ p + d, fun p ↦ p - d, fun p ↦ by simp, fun p ↦ by simp⟩

/-- Oriented shift-difference incidence matrix `(δ_{u, p + d} - δ_{u, p})` on `ZMod L × ZMod L`.
-/
def torusEdgeBoundary (L : ℕ) (d : ZMod L × ZMod L) :
    Matrix (ZMod L × ZMod L) (ZMod L × ZMod L) ℝ :=
  Matrix.of fun u p ↦ (if u = p + d then 1 else 0) - (if u = p then 1 else 0)
theorem torusEdgeBoundary_def (L : ℕ) (d : ZMod L × ZMod L) :
    torusEdgeBoundary L d =
      Matrix.of fun u p ↦ (if u = p + d then 1 else 0) - (if u = p then 1 else 0) := by rfl
@[simp, grind =] theorem torusEdgeBoundary_apply (L : ℕ) (d u p : ZMod L × ZMod L) :
    torusEdgeBoundary L d u p = (if u = p + d then 1 else 0) - (if u = p then 1 else 0) := by rfl

theorem torusEdgeBoundary_mulVec (L : ℕ) [NeZero L] (d : ZMod L × ZMod L)
    (g : ZMod L × ZMod L → ℝ) (u : ZMod L × ZMod L) :
    (torusEdgeBoundary L d *ᵥ g) u = g (u - d) - g u := by
  simp only [Matrix.mulVec, dotProduct, torusEdgeBoundary_apply, sub_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp (torusShiftEquiv L (-d)) (fun p ↦ if u = p + d then g p else 0)]
  simp [torusShiftEquiv, sub_eq_add_neg, add_assoc]

theorem torusEdgeBoundary_transpose_mulVec (L : ℕ) [NeZero L] (d : ZMod L × ZMod L)
    (g : ZMod L × ZMod L → ℝ) (p : ZMod L × ZMod L) :
    ((torusEdgeBoundary L d)ᵀ *ᵥ g) p = g (p + d) - g p := by
  simp [Matrix.mulVec, dotProduct, torusEdgeBoundary_apply, sub_mul, Finset.sum_sub_distrib]

theorem sum_torusEdgeBoundary_right (L : ℕ) [NeZero L] (d v : ZMod L × ZMod L) :
    ∑ p, torusEdgeBoundary L d v p = 0 := by
  simpa [Matrix.mulVec, dotProduct] using torusEdgeBoundary_mulVec L d (fun _ ↦ 1) v

theorem sum_torusEdgeBoundary_left (L : ℕ) [NeZero L] (d p : ZMod L × ZMod L) :
    ∑ v, torusEdgeBoundary L d v p = 0 := by
  simp [torusEdgeBoundary_apply]

private theorem torusEdgeBoundary_map_complex_mul_transpose_mulVec (L : ℕ) [NeZero L]
    (d : ZMod L × ZMod L) (g : ZMod L × ZMod L → ℂ) (u : ZMod L × ZMod L) :
    (((torusEdgeBoundary L d * (torusEdgeBoundary L d)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ g) u =
      2 * g u - g (u + d) - g (u - d) := by
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec]
  have hT : ∀ q, (((torusEdgeBoundary L d)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ g) q = g (q + d) - g q :=
    fun q ↦ by simp [Matrix.mulVec, dotProduct, torusEdgeBoundary_apply, sub_mul,
      apply_ite Complex.ofReal, Finset.sum_sub_distrib]
  have hM : ∀ h : ZMod L × ZMod L → ℂ,
      (((torusEdgeBoundary L d).map (algebraMap ℝ ℂ)) *ᵥ h) u = h (u - d) - h u := fun h ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, torusEdgeBoundary_apply,
      map_sub, apply_ite (algebraMap ℝ ℂ), map_one, map_zero, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib]
    rw [← Equiv.sum_comp (torusShiftEquiv L (-d)) (fun p ↦ if u = p + d then h p else 0)]
    simp [torusShiftEquiv, sub_eq_add_neg, add_assoc]
  rw [hM, hT, hT, sub_add_cancel]; ring

/-- Action of a directional edge-Laplacian block `∂_d ∂_dᵀ` on a torus Fourier mode `ψ_p`. -/
theorem torusEdgeLaplacian_mulVec_torusFourierMode (L : ℕ) [NeZero L]
    (d : ZMod L × ZMod L) (θ : ℝ) (p : Fin L × Fin L)
    (hp : ∀ u, torusFourierMode L p (u + d) =
      Complex.exp (Complex.I * (θ : ℂ)) * torusFourierMode L p u)
    (hm : ∀ u, torusFourierMode L p (u - d) =
      Complex.exp (-(Complex.I * (θ : ℂ))) * torusFourierMode L p u) :
    (torusEdgeBoundary L d * (torusEdgeBoundary L d)ᵀ).map (algebraMap ℝ ℂ) *ᵥ
        torusFourierMode L p =
      ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) • torusFourierMode L p := by
  ext u; rw [torusEdgeBoundary_map_complex_mul_transpose_mulVec, hp, hm, Pi.smul_apply,
    smul_eq_mul, ← two_sub_exp_I_sub_exp_neg_I]; ring

private theorem matrix_eq_of_mulVec_single {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (h : ∀ u v, (A *ᵥ Pi.single v 1) u = (B *ᵥ Pi.single v 1) u) :
    A = B := by
  ext u v; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h u v

/-- Directional shift-difference operators commute with each other's transposes. -/
theorem torusEdgeBoundary_comm_transpose (L : ℕ) [NeZero L] (d₁ d₂ : ZMod L × ZMod L) :
    torusEdgeBoundary L d₁ * (torusEdgeBoundary L d₂)ᵀ =
      (torusEdgeBoundary L d₂)ᵀ * torusEdgeBoundary L d₁ :=
  matrix_eq_of_mulVec_single fun u v ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, torusEdgeBoundary_mulVec,
      torusEdgeBoundary_transpose_mulVec, torusEdgeBoundary_transpose_mulVec,
      torusEdgeBoundary_transpose_mulVec, torusEdgeBoundary_mulVec, torusEdgeBoundary_mulVec,
      show u - d₁ + d₂ = u + d₂ - d₁ by abel]; ring

/-- Directional shift-difference operators commute with each other. -/
theorem torusEdgeBoundary_comm (L : ℕ) [NeZero L] (d₁ d₂ : ZMod L × ZMod L) :
    torusEdgeBoundary L d₁ * torusEdgeBoundary L d₂ =
      torusEdgeBoundary L d₂ * torusEdgeBoundary L d₁ :=
  matrix_eq_of_mulVec_single fun u v ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, torusEdgeBoundary_mulVec,
      torusEdgeBoundary_mulVec, torusEdgeBoundary_mulVec, torusEdgeBoundary_mulVec,
      torusEdgeBoundary_mulVec, torusEdgeBoundary_mulVec,
      show u - d₁ - d₂ = u - d₂ - d₁ by abel]
    ring

end Papers.arxiv_2410_15338
