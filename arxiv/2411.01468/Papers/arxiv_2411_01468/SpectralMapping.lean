module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk on Johnson graph", arXiv:2411.01468 (v1), https://arxiv.org/abs/2411.01468.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2411_01468.JohnsonReduction

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Quantum Walk Spectral Mapping Theorem on $J(n, k) \wedge_{v^*} S_m$

Formalizes the radial distance-shell lift $\ket{\tilde{g}}$, the intertwining identity
$K S K^* \ket{\tilde{g}} = \widetilde{J g}$, and the quantum-walk Spectral Mapping Theorem from
Section 4 (`\label{sec_proof}`, lines 504–515) of Taisuke Hosaka and
Etsuo Segawa, *Pulsation of quantum walk on Johnson graph* (`arXiv:2411.01468v1`).

## Main declarations

- `Papers.arxiv_2411_01468.liftShellVec`,
  `Papers.arxiv_2411_01468.liftShellVec_norm_sq`,
  `Papers.arxiv_2411_01468.boundaryOp_mul_shiftOp_mul_boundaryOpᴴ_liftShellVec`,
  `Papers.arxiv_2411_01468.smtDartState`,
  `Papers.arxiv_2411_01468.smtDartState_eigenvector`,
  `Papers.arxiv_2411_01468.smtDartState_inner`,
  `Papers.arxiv_2411_01468.smtDartState_norm_sq`

## Source correspondence

Corresponds to `main.tex`, Section 4 (`\label{sec_proof}`,
lines 504–515):
- Shell lift $\ket{\tilde{g}}$, intertwining $K S K^* \ket{\tilde{g}} = \widetilde{J g}$, and
  Spectral Mapping Theorem: `liftShellVec`, `liftShellVec_norm_sq`,
  `boundaryOp_mul_shiftOp_mul_boundaryOpᴴ_liftShellVec`, `smtDartState`,
  `smtDartState_eigenvector`, `smtDartState_inner`, `smtDartState_norm_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2411_01468

/-! ### 1. Distance-Shell Lift and Spectral Mapping Theorem -/

/-- Lift of a radial shell vector $g \in \mathbb{C}^{\{0, \dots, k\}}$ to
$\mathcal{H}_V = \mathbb{C}^{V(J(n, k)) \sqcup V_S}$, constant on each distance shell $X_j$ with
normalization $|X_j|^{-1/2}$ and vanishing on the star leaves $V_S$. -/
noncomputable def liftShellVec (n k m : ℕ) (vStar : JohnsonVertex n k)
    (g : Fin (k + 1) → ℂ) : JohnsonStarVertex n k m → ℂ
  | .inl v =>
      let j := k - (v.1 ∩ vStar.1).card
      g ⟨j, Nat.lt_succ_of_le (Nat.sub_le k _)⟩ /
        (Real.sqrt ((shellJ n k vStar j).card : ℝ) : ℂ)
  | .inr _ => 0

/-- Definitional expansion of `liftShellVec`. -/
theorem liftShellVec_def (n k m : ℕ) (vStar : JohnsonVertex n k)
    (g : Fin (k + 1) → ℂ) :
    liftShellVec n k m vStar g = fun
      | .inl v =>
          let j := k - (v.1 ∩ vStar.1).card
          g ⟨j, Nat.lt_succ_of_le (Nat.sub_le k _)⟩ /
            (Real.sqrt ((shellJ n k vStar j).card : ℝ) : ℂ)
      | .inr _ => 0 := rfl

@[simp]
theorem liftShellVec_inr (n k m : ℕ) (vStar : JohnsonVertex n k)
    (g : Fin (k + 1) → ℂ) (i : Fin m) :
    liftShellVec n k m vStar g (.inr i) = 0 := rfl

private lemma shellIdx_eq_iff {n k : ℕ} (vStar v : JohnsonVertex n k) (j : Fin (k + 1)) :
    k - (v.1 ∩ vStar.1).card = j.1 ↔ v ∈ shellJ n k vStar j.1 := by
  rw [mem_shellJ_iff]
  have hle : (v.1 ∩ vStar.1).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq v.2
  have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
  omega

/-- Evaluation of `liftShellVec` on a vertex $v \in X_j$. -/
theorem liftShellVec_inl_of_mem_shellJ {n k m : ℕ} {vStar v : JohnsonVertex n k}
    {j : Fin (k + 1)} (hv : v ∈ shellJ n k vStar j.1) (g : Fin (k + 1) → ℂ) :
    liftShellVec n k m vStar g (.inl v) =
      g j / (Real.sqrt ((shellJ n k vStar j.1).card : ℝ) : ℂ) := by
  have hidx : k - (v.1 ∩ vStar.1).card = j.1 := (shellIdx_eq_iff vStar v j).mpr hv
  simp only [liftShellVec, hidx]

private lemma card_shellJ_pos {n k j : ℕ} (h2k : 2 * k + 1 ≤ n) (hj : j ≤ k)
    (vStar : JohnsonVertex n k) :
    0 < (shellJ n k vStar j).card := by
  rw [card_shellJ vStar hj]
  exact Nat.mul_pos (Nat.choose_pos hj) (Nat.choose_pos (by omega))

private lemma deg_mul_card_shellJ_eq_unnormPiWeight {n k : ℕ} (m : ℕ) (hk : 1 ≤ k)
    (h2k : 2 * k + 1 ≤ n) {vStar v : JohnsonVertex n k} {j : Fin (k + 1)}
    (hv : v ∈ shellJ n k vStar j.1) :
    (((johnsonStarGraph n k m vStar).degree (.inl v) *
      (shellJ n k vStar j.1).card : ℕ) : ℝ) = unnormPiWeight n k m j := by
  have hj_lt : j.1 < k + 1 := j.2
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hj1
  · have hjz : j = 0 := Fin.ext hj0
    subst hjz
    have hv0 : v ∈ shellJ n k vStar 0 := hv
    rw [shellJ_zero, Finset.mem_singleton] at hv0
    rw [hv0, johnsonStarGraph_degree_inl_vStar, show (0 : Fin (k + 1)).1 = 0 from rfl,
      shellJ_zero, Finset.card_singleton, mul_one]
    simp [unnormPiWeight_def]
  · have hv_ne : v ≠ vStar := by
      intro h; rw [h, mem_shellJ_iff, Finset.inter_self, vStar.2] at hv; omega
    rw [johnsonStarGraph_degree_inl_of_ne m hv_ne, card_shellJ vStar (by omega)]
    have hj0' : j.1 ≠ 0 := by omega
    simp only [unnormPiWeight_def, hj0', ↓reduceIte, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n)]

/-- The shell lift preserves Euclidean $\ell^2$ norm: $\|\tilde{g}\|^2 = \|g\|^2$. -/
theorem liftShellVec_norm_sq {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (vStar : JohnsonVertex n k) (g : Fin (k + 1) → ℂ) :
    ∑ x : JohnsonStarVertex n k m, ‖liftShellVec n k m vStar g x‖ ^ 2 =
      ∑ j : Fin (k + 1), ‖g j‖ ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  rw [Fintype.sum_sum_type]
  simp only [liftShellVec_inr, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, add_zero]
  have hpart : (Finset.univ : Finset (JohnsonVertex n k)) =
      Finset.univ.biUnion fun j : Fin (k + 1) ↦ shellJ n k vStar j.1 := by
    ext v
    rw [Finset.mem_biUnion]
    refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩
    have hle : (v.1 ∩ vStar.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq v.2
    exact ⟨⟨k - (v.1 ∩ vStar.1).card, by omega⟩, Finset.mem_univ _,
      (shellIdx_eq_iff vStar v _).mp rfl⟩
  have hdisj : ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
      fun j ↦ shellJ n k vStar j.1 := fun j₁ _ j₂ _ hne ↦
    shellJ_pairwiseDisjoint vStar (by omega) (by omega) (Fin.val_ne_of_ne hne)
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_lt : j.1 < k + 1 := j.2
  have hcard_pos : (0 : ℝ) < (shellJ n k vStar j.1).card :=
    Nat.cast_pos.mpr (card_shellJ_pos h2k (by omega) vStar)
  have hterm : ∑ v ∈ shellJ n k vStar j.1, ‖liftShellVec n k m vStar g (.inl v)‖ ^ 2 =
      ∑ _v ∈ shellJ n k vStar j.1, ‖g j‖ ^ 2 / ((shellJ n k vStar j.1).card : ℝ) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [liftShellVec_inl_of_mem_shellJ hv, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hcard_pos.le]
  rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']

private lemma shiftOp_mulVec_apply (n k m : ℕ) (vStar : JohnsonVertex n k)
    (φ : (johnsonStarGraph n k m vStar).Dart → ℂ)
    (a : (johnsonStarGraph n k m vStar).Dart) :
    (shiftOp n k m vStar *ᵥ φ) a = φ a.symm := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single a.symm (fun b _ hb ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
  have hne : a ≠ b.symm := fun h ↦ hb (by simp [h])
  simp [hne]

private lemma boundaryOp_conjTranspose_mulVec_apply (n k m : ℕ) (vStar : JohnsonVertex n k)
    (ψ : JohnsonStarVertex n k m → ℂ) (a : (johnsonStarGraph n k m vStar).Dart) :
    ((boundaryOp n k m vStar)ᴴ *ᵥ ψ) a =
      match a.snd with
      | .inl w => (Real.sqrt ((johnsonStarGraph n k m vStar).degree (.inl w)) : ℂ)⁻¹ * ψ (.inl w)
      | .inr _ => 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single a.snd
    (fun v _ hv ↦ by simp [Matrix.conjTranspose_apply, Ne.symm hv])
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  cases h : a.snd <;> simp [Matrix.conjTranspose_apply, boundaryOp_apply, h]

private lemma boundaryOp_conjTranspose_mulVec_liftShellVec_apply {n k m : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) (vStar : JohnsonVertex n k)
    (g : Fin (k + 1) → ℂ) (a : (johnsonStarGraph n k m vStar).Dart) :
    ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g) a =
      match a.snd with
      | .inl w =>
          let lw : Fin (k + 1) := ⟨k - (w.1 ∩ vStar.1).card, Nat.lt_succ_of_le (Nat.sub_le k _)⟩
          g lw / (Real.sqrt (unnormPiWeight n k m lw) : ℂ)
      | .inr _ => 0 := by
  rw [boundaryOp_conjTranspose_mulVec_apply]
  cases hsnd : a.snd with
  | inr i => rfl
  | inl w =>
      dsimp only
      let lw : Fin (k + 1) := ⟨k - (w.1 ∩ vStar.1).card, Nat.lt_succ_of_le (Nat.sub_le k _)⟩
      have hw_mem : w ∈ shellJ n k vStar lw.1 := (shellIdx_eq_iff vStar w lw).mp rfl
      rw [liftShellVec_inl_of_mem_shellJ hw_mem]
      have hprod := deg_mul_card_shellJ_eq_unnormPiWeight m hk h2k hw_mem
      have hsqrt_prod :
          Real.sqrt ((johnsonStarGraph n k m vStar).degree (.inl w)) *
            Real.sqrt ((shellJ n k vStar lw.1).card : ℝ) =
          Real.sqrt (unnormPiWeight n k m lw) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, hprod]
      have hd_pos : 0 < (johnsonStarGraph n k m vStar).degree (.inl w) := by
        by_cases hw_eq : w = vStar
        · subst hw_eq; rw [johnsonStarGraph_degree_inl_vStar]
          have hd : 0 < k * (n - k) := Nat.mul_pos (by omega) (by omega); omega
        · rw [johnsonStarGraph_degree_inl_of_ne m hw_eq]; exact Nat.mul_pos (by omega) (by omega)
      have hc_pos : 0 < (shellJ n k vStar lw.1).card := card_shellJ_pos h2k (Nat.sub_le k _) vStar
      have hs1 : (Real.sqrt ((johnsonStarGraph n k m vStar).degree (.inl w)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)).ne'
      have hs2 : (Real.sqrt ((shellJ n k vStar lw.1).card : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hc_pos)).ne'
      change ((Real.sqrt ((johnsonStarGraph n k m vStar).degree (.inl w)) : ℂ)⁻¹) *
        (g lw / (Real.sqrt ((shellJ n k vStar lw.1).card : ℝ) : ℂ)) =
        g lw / (Real.sqrt (unnormPiWeight n k m lw) : ℂ)
      rw [← hsqrt_prod, Complex.ofReal_mul]
      field_simp [hs1, hs2]

private lemma boundaryOp_mulVec_apply (n k m : ℕ) (vStar : JohnsonVertex n k)
    (φ : (johnsonStarGraph n k m vStar).Dart → ℂ) (v : JohnsonStarVertex n k m) :
    (boundaryOp n k m vStar *ᵥ φ) v =
      match v with
      | .inl u => (Real.sqrt ((johnsonStarGraph n k m vStar).degree (.inl u)) : ℂ)⁻¹ *
          ∑ a ∈ Finset.univ.filter fun a : (johnsonStarGraph n k m vStar).Dart ↦ a.snd = .inl u,
            φ a
      | .inr _ => 0 := by
  rw [Matrix.mulVec, dotProduct]
  cases v with
  | inr i =>
      dsimp only
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [boundaryOp_apply]
  | inl u =>
      dsimp only
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a.snd = .inl u <;> simp [boundaryOp_apply, ha]

private lemma boundaryOp_mul_conjTranspose_mulVec_liftShellVec {n k m : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) (vStar : JohnsonVertex n k)
    (g : Fin (k + 1) → ℂ) :
    boundaryOp n k m vStar *ᵥ ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g) =
      liftShellVec n k m vStar g := by
  rw [Matrix.mulVec_mulVec]
  ext v
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single v
    (fun w _ hw ↦ by simp [boundaryOp_mul_conjTranspose_apply, Ne.symm hw])
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  cases v with
  | inr i => simp [boundaryOp_mul_conjTranspose_apply]
  | inl u =>
      have hdeg : 0 < (johnsonStarGraph n k m vStar).degree (.inl u) := by
        by_cases hu : u = vStar
        · subst hu; rw [johnsonStarGraph_degree_inl_vStar]
          have hd : 0 < k * (n - k) := Nat.mul_pos (by omega) (by omega); omega
        · rw [johnsonStarGraph_degree_inl_of_ne m hu]; exact Nat.mul_pos (by omega) (by omega)
      simp [boundaryOp_mul_conjTranspose_apply, hdeg]

private lemma sum_johnson_neighbors_shell {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (vStar u : JohnsonVertex n k) (j : Fin (k + 1)) (hu : u ∈ shellJ n k vStar j.1)
    (α : Fin (k + 1) → ℂ) :
    (∑ w ∈ (SimpleGraph.johnsonGraph (Fin n) k).neighborFinset u,
      α ⟨k - (w.1 ∩ vStar.1).card, Nat.lt_succ_of_le (Nat.sub_le k _)⟩) =
    (if h1 : 1 ≤ j.1 then (johnsonC j.1 : ℂ) * α ⟨j.1 - 1, by omega⟩ else 0) +
    (johnsonA n j.1 : ℂ) * α j +
    (if h2 : j.1 + 1 < k + 1 then (johnsonB n k j.1 : ℂ) * α ⟨j.1 + 1, h2⟩ else 0) := by
  classical
  have hj_le : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.2
  let N := (SimpleGraph.johnsonGraph (Fin n) k).neighborFinset u
  let S_prev : Finset (JohnsonVertex n k) :=
    if 1 ≤ (j : ℕ) then N.filter fun w ↦ w ∈ shellJ n k vStar ((j : ℕ) - 1) else ∅
  let S_same : Finset (JohnsonVertex n k) := N.filter fun w ↦ w ∈ shellJ n k vStar (j : ℕ)
  let S_next : Finset (JohnsonVertex n k) :=
    if (j : ℕ) + 1 < k + 1 then N.filter fun w ↦ w ∈ shellJ n k vStar ((j : ℕ) + 1) else ∅
  have hcard_same : S_same.card = johnsonA n (j : ℕ) := by
    have hEq : S_same = Finset.univ.filter fun w ↦
        (SimpleGraph.johnsonGraph (Fin n) k).Adj u w ∧ w ∈ shellJ n k vStar (j : ℕ) := by
      ext w; simp [S_same, N, SimpleGraph.mem_neighborFinset]
    rw [hEq, card_neighbors_in_same_shell vStar u hj_le hu]
  have hcard_prev : S_prev.card = if 1 ≤ (j : ℕ) then johnsonC (j : ℕ) else 0 := by
    dsimp only [S_prev]
    split_ifs with h1
    · have hEq : (N.filter fun w ↦ w ∈ shellJ n k vStar ((j : ℕ) - 1)) = Finset.univ.filter fun w ↦
          (SimpleGraph.johnsonGraph (Fin n) k).Adj u w ∧ w ∈ shellJ n k vStar ((j : ℕ) - 1) := by
        ext w; simp [N, SimpleGraph.mem_neighborFinset]
      rw [hEq, card_neighbors_in_prev_shell vStar u h1 hj_le hu]
    · simp
  have hcard_next : S_next.card = if (j : ℕ) + 1 < k + 1 then johnsonB n k (j : ℕ) else 0 := by
    dsimp only [S_next]
    split_ifs with h2
    · have hEq : (N.filter fun w ↦ w ∈ shellJ n k vStar ((j : ℕ) + 1)) = Finset.univ.filter fun w ↦
          (SimpleGraph.johnsonGraph (Fin n) k).Adj u w ∧ w ∈ shellJ n k vStar ((j : ℕ) + 1) := by
        ext w; simp [N, SimpleGraph.mem_neighborFinset]
      rw [hEq, card_neighbors_in_next_shell vStar u (by omega) hu]
    · simp
  have hsub_union : S_prev ∪ S_same ∪ S_next ⊆ N := by
    intro w hw
    simp only [Finset.mem_union] at hw
    rcases hw with (hw | hw) | hw
    · dsimp only [S_prev] at hw; split_ifs at hw
      · exact (Finset.mem_filter.mp hw).1
      · simp at hw
    · exact (Finset.mem_filter.mp hw).1
    · dsimp only [S_next] at hw; split_ifs at hw
      · exact (Finset.mem_filter.mp hw).1
      · simp at hw
  have hdisj_ps : Disjoint S_prev S_same := by
    dsimp only [S_prev]; split_ifs with h1
    · refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      have hdisj := shellJ_pairwiseDisjoint vStar (by omega : (j : ℕ) - 1 ≤ k) hj_le (by omega)
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
    · exact Finset.disjoint_empty_left _
  have hdisj_sn : Disjoint S_same S_next := by
    dsimp only [S_next]; split_ifs with h2
    · refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      have hdisj := shellJ_pairwiseDisjoint vStar hj_le (by omega : (j : ℕ) + 1 ≤ k) (by omega)
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
    · exact Finset.disjoint_empty_right _
  have hdisj_pn : Disjoint S_prev S_next := by
    dsimp only [S_prev, S_next]; split_ifs with h1 h2
    · refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      have hdisj := shellJ_pairwiseDisjoint vStar
        (by omega : (j : ℕ) - 1 ≤ k) (by omega : (j : ℕ) + 1 ≤ k) (by omega)
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  have hdisj2 : Disjoint (S_prev ∪ S_same) S_next :=
    Finset.disjoint_union_left.mpr ⟨hdisj_pn, hdisj_sn⟩
  have hcard_eq : (S_prev ∪ S_same ∪ S_next).card = N.card := by
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj_ps,
      hcard_prev, hcard_same, hcard_next, SimpleGraph.card_neighborFinset_eq_degree,
      johnsonGraph_degree,
      ← johnsonA_add_johnsonB_add_johnsonC (by omega : 2 * k ≤ n) hj_le]
    split_ifs with h1 h2
    · ring
    · have hjk : (j : ℕ) = k := by omega
      simp [johnsonB_def, hjk]; ring
    · have hj0 : (j : ℕ) = 0 := by omega
      simp [johnsonC_def, hj0]
    · omega
  have hN_eq : N = S_prev ∪ S_same ∪ S_next :=
    (Finset.eq_of_subset_of_card_le hsub_union (by omega)).symm
  change ∑ w ∈ N, α ⟨k - (w.1 ∩ vStar.1).card, Nat.lt_succ_of_le (Nat.sub_le k _)⟩ = _
  rw [hN_eq, Finset.sum_union hdisj2, Finset.sum_union hdisj_ps]
  have hsum_prev : (∑ w ∈ S_prev,
      α ⟨k - (w.1 ∩ vStar.1).card, Nat.lt_succ_of_le (Nat.sub_le k _)⟩) =
      if h1 : 1 ≤ (j : ℕ) then (johnsonC (j : ℕ) : ℂ) * α ⟨(j : ℕ) - 1, by omega⟩ else 0 := by
    dsimp only [S_prev]
    split_ifs with h1
    · have hcongr : ∀ w ∈ N.filter (fun w ↦ w ∈ shellJ n k vStar ((j : ℕ) - 1)),
          α ⟨k - (w.1 ∩ vStar.1).card, Nat.lt_succ_of_le (Nat.sub_le k _)⟩ =
            α ⟨(j : ℕ) - 1, by omega⟩ := fun w hw ↦ by
        congr 1; exact Fin.ext ((shellIdx_eq_iff vStar w ⟨(j : ℕ) - 1, by omega⟩).mpr
          (Finset.mem_filter.mp hw).2)
      have hcard_f :
          (N.filter (fun w ↦ w ∈ shellJ n k vStar ((j : ℕ) - 1))).card = johnsonC (j : ℕ) := by
        simpa [S_prev, h1] using hcard_prev
      rw [Finset.sum_congr rfl hcongr]
      exact (Finset.sum_const (α ⟨(j : ℕ) - 1, by omega⟩)).trans (by rw [hcard_f, nsmul_eq_mul])
    · simp
  have hsum_same : (∑ w ∈ S_same,
      α ⟨k - (w.1 ∩ vStar.1).card, Nat.lt_succ_of_le (Nat.sub_le k _)⟩) =
      (johnsonA n (j : ℕ) : ℂ) * α j := by
    have hcongr : ∀ w ∈ S_same,
        α ⟨k - (w.1 ∩ vStar.1).card, Nat.lt_succ_of_le (Nat.sub_le k _)⟩ = α j := fun w hw ↦ by
      congr 1; exact Fin.ext ((shellIdx_eq_iff vStar w j).mpr (Finset.mem_filter.mp hw).2)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_same, nsmul_eq_mul]
  have hsum_next : (∑ w ∈ S_next,
      α ⟨k - (w.1 ∩ vStar.1).card, Nat.lt_succ_of_le (Nat.sub_le k _)⟩) =
      if h2 : (j : ℕ) + 1 < k + 1 then
        (johnsonB n k (j : ℕ) : ℂ) * α ⟨(j : ℕ) + 1, h2⟩ else 0 := by
    dsimp only [S_next]
    split_ifs with h2
    · have hcongr : ∀ w ∈ N.filter (fun w ↦ w ∈ shellJ n k vStar ((j : ℕ) + 1)),
          α ⟨k - (w.1 ∩ vStar.1).card, Nat.lt_succ_of_le (Nat.sub_le k _)⟩ =
            α ⟨(j : ℕ) + 1, h2⟩ := fun w hw ↦ by
        congr 1; exact Fin.ext ((shellIdx_eq_iff vStar w ⟨(j : ℕ) + 1, h2⟩).mpr
          (Finset.mem_filter.mp hw).2)
      have hcard_f :
          (N.filter (fun w ↦ w ∈ shellJ n k vStar ((j : ℕ) + 1))).card = johnsonB n k (j : ℕ) := by
        simpa [S_next, h2] using hcard_next
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact_mod_cast hcard_f
    · simp
  rw [hsum_prev, hsum_same, hsum_next]

/-- Exact intertwining relation $K S K^* \ket{\tilde{g}} = \widetilde{J g}$ between the quantum
walk operators $K, S$ and the symmetrized reduced random walk matrix $J$. -/
theorem «boundaryOp_mul_shiftOp_mul_boundaryOpᴴ_liftShellVec» {n k m : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) (vStar : JohnsonVertex n k)
    (g : Fin (k + 1) → ℂ) :
    boundaryOp n k m vStar *ᵥ
      (shiftOp n k m vStar *ᵥ ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g)) =
      liftShellVec n k m vStar ((symWalkMatrix n k m).map Complex.ofReal *ᵥ g) := by
  ext v
  rw [boundaryOp_mulVec_apply]
  cases v with
  | inr i => simp
  | inl u =>
      dsimp only
      have hle : (u.1 ∩ vStar.1).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq u.2
      let j : Fin (k + 1) := ⟨k - (u.1 ∩ vStar.1).card, by omega⟩
      have hu : u ∈ shellJ n k vStar j.1 := (shellIdx_eq_iff vStar u j).mp rfl
      rw [liftShellVec_inl_of_mem_shellJ hu]
      let α : Fin (k + 1) → ℂ := fun l ↦
        g l / (Real.sqrt (unnormPiWeight n k m l) : ℂ)
      have hdart_sum :
          (∑ a ∈ Finset.univ.filter
            (fun a : (johnsonStarGraph n k m vStar).Dart ↦ a.snd = .inl u),
              (shiftOp n k m vStar *ᵥ
                ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g)) a) =
          ∑ w ∈ (SimpleGraph.johnsonGraph (Fin n) k).neighborFinset u,
            α ⟨k - (w.1 ∩ vStar.1).card, Nat.lt_succ_of_le (Nat.sub_le k _)⟩ := by
        have hsub :
            (Finset.univ.filter fun a : (johnsonStarGraph n k m vStar).Dart ↦
              a.snd = .inl u ∧ a.fst.isLeft) ⊆
            (Finset.univ.filter fun a : (johnsonStarGraph n k m vStar).Dart ↦ a.snd = .inl u) :=
          fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_nbij (fun a ↦ match a.fst with | .inl w => w | .inr _ => u)
            (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_) (fun w hw ↦ ?_) (fun a ha ↦ ?_)
          · obtain ⟨_, hsnd, hleft⟩ := Finset.mem_filter.mp ha
            rcases hfst : a.fst with w | i
            · simp only [SimpleGraph.mem_neighborFinset]
              have hadj := a.adj
              rw [hfst, hsnd] at hadj
              exact hadj.symm
            · simp [hfst] at hleft
          · obtain ⟨_, hsnd₁, hleft₁⟩ := Finset.mem_filter.mp ha₁
            obtain ⟨_, hsnd₂, hleft₂⟩ := Finset.mem_filter.mp ha₂
            rcases hfst₁ : a₁.fst with w₁ | i₁ <;> rcases hfst₂ : a₂.fst with w₂ | i₂
            · simp only [hfst₁, hfst₂] at h
              exact SimpleGraph.Dart.ext _ _
                (Prod.ext (by rw [hfst₁, hfst₂, h]) (hsnd₁.trans hsnd₂.symm))
            · simp [hfst₂] at hleft₂
            · simp [hfst₁] at hleft₁
            · simp [hfst₁] at hleft₁
          · rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
            refine ⟨⟨(.inl w, .inl u), hw.symm⟩, Finset.mem_coe.mpr (by simp), rfl⟩
          · obtain ⟨_, _, hleft⟩ := Finset.mem_filter.mp ha
            rcases hfst : a.fst with w | i
            · simp only [shiftOp_mulVec_apply,
                boundaryOp_conjTranspose_mulVec_liftShellVec_apply hk h2k vStar g]
              have hsymm_snd : a.symm.snd = .inl w := hfst
              rw [hsymm_snd]
            · simp [hfst] at hleft
        · intro a ha hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at ha hnot
          have hright : a.fst.isRight := by cases h : a.fst <;> simp_all
          rcases Sum.isRight_iff.mp hright with ⟨i, hfst⟩
          rw [shiftOp_mulVec_apply, boundaryOp_conjTranspose_mulVec_apply]
          have hsymm_snd : a.symm.snd = .inr i := hfst
          rw [hsymm_snd]
      rw [hdart_sum, sum_johnson_neighbors_shell hk h2k vStar u j hu α]
      have hmat_vec : ((symWalkMatrix n k m).map Complex.ofReal *ᵥ g) j =
          (if h1 : 1 ≤ j.1 then
            (symWalkMatrix n k m j ⟨j.1 - 1, by omega⟩ : ℂ) * g ⟨j.1 - 1, by omega⟩ else 0) +
          (symWalkMatrix n k m j j : ℂ) * g j +
          (if h2 : j.1 + 1 < k + 1 then
            (symWalkMatrix n k m j ⟨j.1 + 1, h2⟩ : ℂ) * g ⟨j.1 + 1, h2⟩ else 0) := by
        rw [Matrix.mulVec, dotProduct]
        let S : Finset (Fin (k + 1)) :=
          (if h1 : 1 ≤ j.1 then {⟨j.1 - 1, by omega⟩} else ∅) ∪ {j} ∪
          (if h2 : j.1 + 1 < k + 1 then {⟨j.1 + 1, h2⟩} else ∅)
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · have hd1 : Disjoint
              (if h1 : 1 ≤ j.1 then ({⟨j.1 - 1, by omega⟩} : Finset _) else ∅) {j} := by
            split_ifs with h1
            · rw [Finset.disjoint_singleton]
              exact fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
            · exact Finset.disjoint_empty_left _
          have hd2 : Disjoint
              ((if h1 : 1 ≤ j.1 then ({⟨j.1 - 1, by omega⟩} : Finset _) else ∅) ∪ {j})
              (if h2 : j.1 + 1 < k + 1 then {⟨j.1 + 1, h2⟩} else ∅) := by
            by_cases h2 : j.1 + 1 < k + 1
            · simp only [h2, ↓reduceDIte, Finset.disjoint_union_left, Finset.disjoint_singleton]
              refine ⟨?_, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
              by_cases h1 : 1 ≤ j.1
              · simp only [h1, ↓reduceDIte, Finset.disjoint_singleton]
                exact fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
              · simp [h1]
            · simp [h2]
          dsimp only [S]
          rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
          have ht1 : (∑ l ∈ (if h1 : 1 ≤ j.1 then ({⟨j.1 - 1, by omega⟩} : Finset _) else ∅),
              ((symWalkMatrix n k m).map Complex.ofReal j l) * g l) =
              if h1 : 1 ≤ j.1 then (symWalkMatrix n k m j ⟨j.1 - 1, by omega⟩ : ℂ) *
                g ⟨j.1 - 1, by omega⟩ else 0 := by
            split_ifs with h1 <;> simp [Matrix.map_apply]
          have ht2 : (∑ l ∈ (if h2 : j.1 + 1 < k + 1 then ({⟨j.1 + 1, h2⟩} : Finset _) else ∅),
              ((symWalkMatrix n k m).map Complex.ofReal j l) * g l) =
              if h2 : j.1 + 1 < k + 1 then (symWalkMatrix n k m j ⟨j.1 + 1, h2⟩ : ℂ) *
                g ⟨j.1 + 1, h2⟩ else 0 := by
            split_ifs with h2 <;> simp [Matrix.map_apply]
          rw [ht1, ht2]; simp [Matrix.map_apply]
        · intro l _ hl
          have hl_ne : l.1 ≠ j.1 ∧ (1 ≤ j.1 → l.1 ≠ j.1 - 1) ∧
              (j.1 + 1 < k + 1 → l.1 ≠ j.1 + 1) := by
            simp only [S, Finset.mem_union, Finset.mem_singleton, not_or] at hl
            refine ⟨fun h ↦ hl.1.2 (Fin.ext h), fun h1 h ↦ ?_, fun h2 h ↦ ?_⟩
            · simp only [h1, ↓reduceDIte, Finset.mem_singleton] at hl
              exact hl.1.1 (Fin.ext h)
            · simp only [h2, ↓reduceDIte, Finset.mem_singleton] at hl
              exact hl.2 (Fin.ext h)
          have hzero : symWalkMatrix n k m j l = 0 := by
            rw [symWalkMatrix_apply, projWalkMatrix_apply]
            split_ifs with c1 c2 c3 c4 <;> simp_all <;> omega
          simp only [Matrix.map_apply, hzero, Complex.ofReal_zero, zero_mul]
      rw [hmat_vec]
      have hj_le : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.2
      have hd_nat : 0 < k * (n - k) := Nat.mul_pos (by omega) (by omega)
      have hdeg_pos : (0 : ℝ) < (johnsonStarGraph n k m vStar).degree (.inl u) := by
        by_cases hu_eq : u = vStar
        · subst hu_eq; rw [johnsonStarGraph_degree_inl_vStar]
          exact Nat.cast_pos.mpr (by omega)
        · rw [johnsonStarGraph_degree_inl_of_ne m hu_eq]
          exact Nat.cast_pos.mpr hd_nat
      have hcard_pos : (0 : ℝ) < (shellJ n k vStar j.1).card :=
        Nat.cast_pos.mpr (card_shellJ_pos h2k hj_le vStar)
      have hprod_j : ((johnsonStarGraph n k m vStar).degree (.inl u) : ℝ) *
          ((shellJ n k vStar j.1).card : ℝ) = unnormPiWeight n k m j := by
        have h := deg_mul_card_shellJ_eq_unnormPiWeight m hk h2k hu
        push_cast at h; exact h
      have hstep : ∀ (t : ℝ) (l : Fin (k + 1)) (z : ℂ),
          ((Real.sqrt ((johnsonStarGraph n k m vStar).degree (.inl u)) : ℂ)⁻¹) *
            ((t : ℂ) * (z / (Real.sqrt (unnormPiWeight n k m l) : ℂ))) =
          (((Real.sqrt (unnormPiWeight n k m j) *
              (t / ((johnsonStarGraph n k m vStar).degree (.inl u) : ℝ)) *
              (Real.sqrt (unnormPiWeight n k m l))⁻¹ : ℝ) : ℂ) * z) /
            (Real.sqrt ((shellJ n k vStar j.1).card : ℝ) : ℂ) := by
        intro t l z
        set deg : ℝ := ((johnsonStarGraph n k m vStar).degree (.inl u) : ℝ)
        set cardj : ℝ := ((shellJ n k vStar j.1).card : ℝ)
        set pij : ℝ := unnormPiWeight n k m j
        set pil : ℝ := unnormPiWeight n k m l
        have hsqrt_j : Real.sqrt deg * Real.sqrt cardj = Real.sqrt pij := by
          rw [← Real.sqrt_mul hdeg_pos.le, hprod_j]
        have hsq_deg : (Real.sqrt deg : ℂ) ^ 2 = (deg : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hdeg_pos.le]
        have hs_deg : (Real.sqrt deg : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdeg_pos).ne'
        have hs_card : (Real.sqrt cardj : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hcard_pos).ne'
        have hs_pil : (Real.sqrt pil : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (unnormPiWeight_pos m hk h2k l)).ne'
        have hdeg_c : (deg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdeg_pos.ne'
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv]
        field_simp [hs_deg, hs_card, hs_pil, hdeg_c]
        have hrel : (Real.sqrt deg : ℂ) * (Real.sqrt cardj : ℂ) = (Real.sqrt pij : ℂ) := by
          rw [← Complex.ofReal_mul, hsqrt_j]
        calc (t : ℂ) * z * (deg : ℂ) * (Real.sqrt cardj : ℂ)
            = (t : ℂ) * z * (Real.sqrt cardj : ℂ) * (Real.sqrt deg : ℂ) ^ 2 := by
                rw [hsq_deg]; ring
          _ = (Real.sqrt deg : ℂ) * ((Real.sqrt deg : ℂ) * (Real.sqrt cardj : ℂ)) *
                (t : ℂ) * z := by ring
          _ = (Real.sqrt deg : ℂ) * (t : ℂ) * z * (Real.sqrt pij : ℂ) := by rw [hrel]; ring
      rw [mul_add, mul_add, add_div, add_div]
      congr 1
      · congr 1
        · split_ifs with h1
          · have hj_ne0 : j ≠ 0 := Fin.ne_of_val_ne (Nat.ne_of_gt h1)
            have hu_ne : u ≠ vStar := by
              intro h; rw [h, mem_shellJ_iff, Finset.inter_self, vStar.2] at hu; omega
            have hdeg_u : ((johnsonStarGraph n k m vStar).degree (.inl u) : ℝ) =
                (k * (n - k) : ℝ) := by
              rw [johnsonStarGraph_degree_inl_of_ne m hu_ne, Nat.cast_mul, Nat.cast_sub (by omega)]
            have hJ : symWalkMatrix n k m j ⟨j.1 - 1, by omega⟩ =
                Real.sqrt (unnormPiWeight n k m j) *
                  ((johnsonC j.1 : ℝ) / ((johnsonStarGraph n k m vStar).degree (.inl u) : ℝ)) *
                  (Real.sqrt (unnormPiWeight n k m ⟨j.1 - 1, by omega⟩))⁻¹ := by
              rw [symWalkMatrix_apply, projWalkMatrix_apply, hdeg_u]
              have hc2 : 1 ≤ j.1 ∧ j.1 - 1 + 1 = j.1 := ⟨h1, by omega⟩
              simp [hj_ne0, hc2]
            dsimp only [α]
            rw [hJ, ← Complex.ofReal_natCast, hstep]
          · simp
        · rcases Nat.eq_zero_or_pos j.1 with hj0 | hj1
          · simp [hj0, johnsonA_def]
          · have hj0' : j.1 ≠ 0 := by omega
            have hu_ne : u ≠ vStar := by
              intro h; rw [h, mem_shellJ_iff, Finset.inter_self, vStar.2] at hu; omega
            have hdeg_u : ((johnsonStarGraph n k m vStar).degree (.inl u) : ℝ) =
                (k * (n - k) : ℝ) := by
              rw [johnsonStarGraph_degree_inl_of_ne m hu_ne, Nat.cast_mul, Nat.cast_sub (by omega)]
            have hJ : symWalkMatrix n k m j j =
                Real.sqrt (unnormPiWeight n k m j) *
                  ((johnsonA n j.1 : ℝ) / ((johnsonStarGraph n k m vStar).degree (.inl u) : ℝ)) *
                  (Real.sqrt (unnormPiWeight n k m j))⁻¹ := by
              rw [symWalkMatrix_apply, projWalkMatrix_apply, hdeg_u]
              simp [hj0']
            dsimp only [α]
            rw [hJ, ← Complex.ofReal_natCast, hstep]
      · split_ifs with h2
        · rcases Nat.eq_zero_or_pos j.1 with hj0 | hj1
          · have hb0 : johnsonB n k j.1 = k * (n - k) := by simp [johnsonB_def, hj0]
            have hu0 : u = vStar := by
              have hu' : u ∈ shellJ n k vStar 0 := hj0 ▸ hu
              rwa [shellJ_zero, Finset.mem_singleton] at hu'
            have hdeg_u : ((johnsonStarGraph n k m vStar).degree (.inl u) : ℝ) =
                ((k * (n - k) + m : ℕ) : ℝ) := by
              rw [hu0, johnsonStarGraph_degree_inl_vStar]
            have hJ : symWalkMatrix n k m j ⟨j.1 + 1, h2⟩ =
                Real.sqrt (unnormPiWeight n k m j) *
                  ((johnsonB n k j.1 : ℝ) / ((johnsonStarGraph n k m vStar).degree (.inl u) : ℝ)) *
                  (Real.sqrt (unnormPiWeight n k m ⟨j.1 + 1, h2⟩))⁻¹ := by
              rw [symWalkMatrix_apply, projWalkMatrix_apply, hdeg_u, hb0, Nat.cast_mul,
                Nat.cast_sub (by omega : k ≤ n)]
              simp [hj0]
            dsimp only [α]
            rw [hJ, ← Complex.ofReal_natCast, hstep]
          · have hj0' : j.1 ≠ 0 := by omega
            have hj_ne0 : j ≠ 0 := Fin.ne_of_val_ne hj0'
            have hu_ne : u ≠ vStar := by
              intro h; rw [h, mem_shellJ_iff, Finset.inter_self, vStar.2] at hu; omega
            have hdeg_u : ((johnsonStarGraph n k m vStar).degree (.inl u) : ℝ) =
                (k * (n - k) : ℝ) := by
              rw [johnsonStarGraph_degree_inl_of_ne m hu_ne, Nat.cast_mul, Nat.cast_sub (by omega)]
            have hJ : symWalkMatrix n k m j ⟨j.1 + 1, h2⟩ =
                Real.sqrt (unnormPiWeight n k m j) *
                  ((johnsonB n k j.1 : ℝ) / ((johnsonStarGraph n k m vStar).degree (.inl u) : ℝ)) *
                  (Real.sqrt (unnormPiWeight n k m ⟨j.1 + 1, h2⟩))⁻¹ := by
              rw [symWalkMatrix_apply, projWalkMatrix_apply, hdeg_u]
              have hc2 : ¬ (1 ≤ j.1 ∧ j.1 + 1 + 1 = j.1) := by omega
              have hc3 : ¬ (1 ≤ j.1 ∧ j = ⟨j.1 + 1, h2⟩) := fun h ↦ by
                have := congrArg Fin.val h.2; dsimp at this; omega
              simp [hj_ne0, hc2, hc3]
            dsimp only [α]
            rw [hJ, ← Complex.ofReal_natCast, hstep]
        · simp

/-- Spectral Mapping Theorem lift of a radial eigenvector $g \in \ker(\cos\theta - J)$ to the
arc state $\ket{\psi_{\pm\theta}} = \frac{1}{\sqrt{2}|\sin\theta|}(K^* - e^{\pm i\theta}SK^*)
\ket{\tilde{g}}$. -/
noncomputable def smtDartState (n k m : ℕ) (vStar : JohnsonVertex n k)
    (sign θ : ℝ) (g : Fin (k + 1) → ℂ) : (johnsonStarGraph n k m vStar).Dart → ℂ :=
  ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)⁻¹ •
    ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g -
      Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ)) •
        (shiftOp n k m vStar *ᵥ ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g)))

/-- Definitional expansion of `smtDartState`. -/
theorem smtDartState_def (n k m : ℕ) (vStar : JohnsonVertex n k)
    (sign θ : ℝ) (g : Fin (k + 1) → ℂ) :
    smtDartState n k m vStar sign θ g =
      ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)⁻¹ •
        ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g -
          Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ)) •
            (shiftOp n k m vStar *ᵥ ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g))) :=
  rfl

private lemma exp_sign_theta_quadratic {sign θ : ℝ} (hsign : sign = 1 ∨ sign = -1) :
    1 - 2 * Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ)) * (Real.cos θ : ℂ) =
      -(Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ))) ^ 2 := by
  let ζ := Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ))
  have hcos : (2 : ℂ) * (Real.cos θ : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_cos, Complex.cos]
    field_simp [show (2 : ℂ) ≠ 0 by norm_num]
  rcases hsign with rfl | rfl
  · have hζ : ζ = Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp only [ζ]; congr 1; push_cast; ring
    have hprod : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc 1 - 2 * ζ * (Real.cos θ : ℂ)
        = 1 - ζ * (2 * (Real.cos θ : ℂ)) := by ring
      _ = 1 - Complex.exp ((θ : ℂ) * Complex.I) *
            (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) := by
            rw [hcos, hζ]
      _ = 1 - ((Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 +
            Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I))) := by ring
      _ = -ζ ^ 2 := by rw [hprod, hζ]; ring
  · have hζ : ζ = Complex.exp (-((θ : ℂ) * Complex.I)) := by
      dsimp only [ζ]; congr 1; push_cast; ring
    have hprod : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc 1 - 2 * ζ * (Real.cos θ : ℂ)
        = 1 - ζ * (2 * (Real.cos θ : ℂ)) := by ring
      _ = 1 - Complex.exp (-((θ : ℂ) * Complex.I)) *
            (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) := by
            rw [hcos, hζ]
      _ = 1 - (Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) +
            (Complex.exp (-((θ : ℂ) * Complex.I))) ^ 2) := by ring
      _ = -ζ ^ 2 := by rw [hprod, hζ]; ring

/-- Spectral Mapping Theorem eigenvector property: if $J g = (\cos\theta) g$ with
$\sin\theta \ne 0$, then $U \ket{\psi_{\pm\theta}} = e^{\pm i\theta}\ket{\psi_{\pm\theta}}$. -/
theorem smtDartState_eigenvector {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (vStar : JohnsonVertex n k) {sign θ : ℝ} (hsign : sign = 1 ∨ sign = -1)
    {g : Fin (k + 1) → ℂ}
    (hg : (symWalkMatrix n k m).map Complex.ofReal *ᵥ g = (Real.cos θ : ℂ) • g) :
    groverWalkOp n k m vStar *ᵥ smtDartState n k m vStar sign θ g =
      Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ)) • smtDartState n k m vStar sign θ g := by
  let K := boundaryOp n k m vStar
  let S := shiftOp n k m vStar
  let gtilde := liftShellVec n k m vStar g
  let φ := Kᴴ *ᵥ gtilde
  let ζ := Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ))
  have hKK : K *ᵥ φ = gtilde :=
    boundaryOp_mul_conjTranspose_mulVec_liftShellVec hk h2k vStar g
  have hKSK : K *ᵥ (S *ᵥ φ) = (Real.cos θ : ℂ) • gtilde := by
    calc K *ᵥ (S *ᵥ φ)
        = liftShellVec n k m vStar ((symWalkMatrix n k m).map Complex.ofReal *ᵥ g) :=
            «boundaryOp_mul_shiftOp_mul_boundaryOpᴴ_liftShellVec» hk h2k vStar g
      _ = liftShellVec n k m vStar ((Real.cos θ : ℂ) • g) := by rw [hg]
      _ = (Real.cos θ : ℂ) • gtilde := by
            ext v; cases v <;> simp [liftShellVec, gtilde, mul_div_assoc]
  have hSS : ∀ u, S *ᵥ (S *ᵥ u) = u := fun u ↦ by
    rw [Matrix.mulVec_mulVec, shiftOp_mul_self, Matrix.one_mulVec]
  have hU_raw : groverWalkOp n k m vStar *ᵥ (φ - ζ • (S *ᵥ φ)) =
      ζ • (φ - ζ • (S *ᵥ φ)) := by
    have hKdiff : K *ᵥ (φ - ζ • (S *ᵥ φ)) = (1 - ζ * (Real.cos θ : ℂ)) • gtilde := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hKK, hKSK]
      ext v; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    calc groverWalkOp n k m vStar *ᵥ (φ - ζ • (S *ᵥ φ))
        = S *ᵥ ((2 : ℂ) • (Kᴴ *ᵥ (K *ᵥ (φ - ζ • (S *ᵥ φ)))) - (φ - ζ • (S *ᵥ φ))) := by
            change (S * ((2 : ℂ) • (Kᴴ * K) - 1)) *ᵥ (φ - ζ • (S *ᵥ φ)) = _
            simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
              Matrix.one_mulVec]
      _ = S *ᵥ (((2 : ℂ) * (1 - ζ * (Real.cos θ : ℂ))) • φ - (φ - ζ • (S *ᵥ φ))) := by
            rw [hKdiff, Matrix.mulVec_smul, smul_smul]
      _ = ζ • (φ - ζ • (S *ᵥ φ)) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hSS]
            ext a
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            have hq := exp_sign_theta_quadratic (θ := θ) hsign
            dsimp only [ζ] at hq ⊢
            linear_combination (S *ᵥ φ) a * hq
  dsimp only [smtDartState]
  rw [Matrix.mulVec_smul, hU_raw, smul_comm]

private lemma star_exp_sign_theta (sign θ : ℝ) :
    star (Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ))) =
      Complex.exp (-((sign : ℂ) * Complex.I * (θ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Inner product preservation for the Spectral Mapping Theorem lift: for
$J g_2 = (\cos\theta) g_2$ and $\sin\theta \ne 0$,
$\langle \psi_{\pm\theta}(g_1), \psi_{\pm\theta}(g_2) \rangle = \langle g_1, g_2 \rangle$. -/
theorem smtDartState_inner {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (vStar : JohnsonVertex n k) {sign θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (hsign : sign = 1 ∨ sign = -1) (g₁ : Fin (k + 1) → ℂ) {g₂ : Fin (k + 1) → ℂ}
    (hg₂ : (symWalkMatrix n k m).map Complex.ofReal *ᵥ g₂ = (Real.cos θ : ℂ) • g₂) :
    ∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (smtDartState n k m vStar sign θ g₁ a) * smtDartState n k m vStar sign θ g₂ a =
      ∑ j : Fin (k + 1), star (g₁ j) * g₂ j := by
  let K := boundaryOp n k m vStar
  let S := shiftOp n k m vStar
  let gtilde₁ := liftShellVec n k m vStar g₁
  let gtilde₂ := liftShellVec n k m vStar g₂
  let φ₁ := Kᴴ *ᵥ gtilde₁
  let φ₂ := Kᴴ *ᵥ gtilde₂
  let ζ := Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ))
  have hadj_K : ∀ (u : JohnsonStarVertex n k m → ℂ)
      (w : (johnsonStarGraph n k m vStar).Dart → ℂ),
      ∑ a, star ((Kᴴ *ᵥ u) a) * w a = ∑ v, star (u v) * (K *ᵥ w) v := by
    intro u w
    simp_rw [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
      star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hadj_S : ∀ (w₁ w₂ : (johnsonStarGraph n k m vStar).Dart → ℂ),
      ∑ a, star ((S *ᵥ w₁) a) * w₂ a = ∑ a, star (w₁ a) * (S *ᵥ w₂) a := by
    intro w₁ w₂
    simp only [S, shiftOp_mulVec_apply]
    refine Finset.sum_nbij SimpleGraph.Dart.symm
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a b _ _ h ↦ by simpa using congrArg SimpleGraph.Dart.symm h)
      (fun a _ ↦ ⟨a.symm, Finset.mem_univ _, by simp⟩) (fun a _ ↦ by simp)
  have hgtilde_inner : ∑ v, star (gtilde₁ v) * gtilde₂ v = ∑ j, star (g₁ j) * g₂ j := by
    rw [Fintype.sum_sum_type]
    simp only [gtilde₁, gtilde₂, liftShellVec_inr, star_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
    have hpart : (Finset.univ : Finset (JohnsonVertex n k)) =
        Finset.univ.biUnion fun j : Fin (k + 1) ↦ shellJ n k vStar j.1 := by
      ext v
      rw [Finset.mem_biUnion]
      refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩
      have hle : (v.1 ∩ vStar.1).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq v.2
      exact ⟨⟨k - (v.1 ∩ vStar.1).card, by omega⟩, Finset.mem_univ _,
        (shellIdx_eq_iff vStar v _).mp rfl⟩
    have hdisj : ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
        fun j ↦ shellJ n k vStar j.1 := fun j₁ _ j₂ _ hne ↦
      shellJ_pairwiseDisjoint vStar (by omega) (by omega) (Fin.val_ne_of_ne hne)
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lt : j.1 < k + 1 := j.2
    have hcard_pos : (0 : ℝ) < (shellJ n k vStar j.1).card :=
      Nat.cast_pos.mpr (card_shellJ_pos h2k (by omega) vStar)
    have hterm : ∑ v ∈ shellJ n k vStar j.1,
        star (liftShellVec n k m vStar g₁ (.inl v)) * liftShellVec n k m vStar g₂ (.inl v) =
        ∑ _v ∈ shellJ n k vStar j.1,
          (star (g₁ j) * g₂ j) / ((shellJ n k vStar j.1).card : ℝ) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [liftShellVec_inl_of_mem_shellJ hv, liftShellVec_inl_of_mem_shellJ hv,
        star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hcard_pos.le]
    rw [hterm]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hcard_pos.ne')
  have hKK₂ : K *ᵥ φ₂ = gtilde₂ :=
    boundaryOp_mul_conjTranspose_mulVec_liftShellVec hk h2k vStar g₂
  have hKSK₂ : K *ᵥ (S *ᵥ φ₂) = (Real.cos θ : ℂ) • gtilde₂ := by
    calc K *ᵥ (S *ᵥ φ₂)
        = liftShellVec n k m vStar ((symWalkMatrix n k m).map Complex.ofReal *ᵥ g₂) :=
            «boundaryOp_mul_shiftOp_mul_boundaryOpᴴ_liftShellVec» hk h2k vStar g₂
      _ = liftShellVec n k m vStar ((Real.cos θ : ℂ) • g₂) := by rw [hg₂]
      _ = (Real.cos θ : ℂ) • gtilde₂ := by
            ext v; cases v <;> simp [liftShellVec, gtilde₂, mul_div_assoc]
  have hSS : ∀ u, S *ᵥ (S *ᵥ u) = u := fun u ↦ by
    rw [Matrix.mulVec_mulVec, shiftOp_mul_self, Matrix.one_mulVec]
  have hip1 : ∑ a, star (φ₁ a) * φ₂ a = ∑ j, star (g₁ j) * g₂ j := by
    rw [hadj_K, hKK₂, hgtilde_inner]
  have hip2 : ∑ a, star ((S *ᵥ φ₁) a) * (S *ᵥ φ₂) a = ∑ j, star (g₁ j) * g₂ j := by
    rw [hadj_S, hSS, hip1]
  have hip3 : ∑ a, star (φ₁ a) * (S *ᵥ φ₂) a =
      (Real.cos θ : ℂ) * ∑ j, star (g₁ j) * g₂ j := by
    rw [hadj_K, hKSK₂]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpull : (∑ v, star (gtilde₁ v) * ((Real.cos θ : ℂ) * gtilde₂ v)) =
        (Real.cos θ : ℂ) * ∑ v, star (gtilde₁ v) * gtilde₂ v := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hpull, hgtilde_inner]
  have hip4 : ∑ a, star ((S *ᵥ φ₁) a) * φ₂ a =
      (Real.cos θ : ℂ) * ∑ j, star (g₁ j) * g₂ j := by
    rw [hadj_S, hip3]
  have hraw : ∑ a, star ((φ₁ - ζ • (S *ᵥ φ₁)) a) * ((φ₂ - ζ • (S *ᵥ φ₂)) a) =
      ((2 * Real.sin θ ^ 2 : ℝ) : ℂ) * ∑ j, star (g₁ j) * g₂ j := by
    have hexp : ∀ a, star ((φ₁ - ζ • (S *ᵥ φ₁)) a) * ((φ₂ - ζ • (S *ᵥ φ₂)) a) =
        star (φ₁ a) * φ₂ a - ζ * (star (φ₁ a) * (S *ᵥ φ₂) a) -
        star ζ * (star ((S *ᵥ φ₁) a) * φ₂ a) +
        (star ζ * ζ) * (star ((S *ᵥ φ₁) a) * (S *ᵥ φ₂) a) := fun a ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul']
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hip1, hip2, hip3, hip4]
    have hζ_prod : star ζ * ζ = 1 := by
      dsimp only [ζ]
      rw [star_exp_sign_theta, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hζ_sum : ζ + star ζ = (2 : ℂ) * (Real.cos θ : ℂ) := by
      dsimp only [ζ]
      rw [star_exp_sign_theta, Complex.ofReal_cos]
      rcases hsign with rfl | rfl
      · have h1 : ((1 : ℝ) : ℂ) * Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by
          simp only [Complex.ofReal_one, one_mul]; ring
        rw [h1, Complex.cos]; simp only [neg_mul]; ring
      · have h1 : ((-1 : ℝ) : ℂ) * Complex.I * (θ : ℂ) = -(↑θ * Complex.I) := by
          push_cast; ring
        rw [h1, neg_neg, add_comm, Complex.cos]; simp only [neg_mul]; ring
    have htrig : 1 - (ζ + star ζ) * (Real.cos θ : ℂ) + (star ζ * ζ) =
        ((2 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
      rw [hζ_sum, hζ_prod]
      have hsc_c : ((Real.sin θ ^ 2 + Real.cos θ ^ 2 : ℝ) : ℂ) = 1 :=
        congrArg Complex.ofReal (Real.sin_sq_add_cos_sq θ)
      rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow] at hsc_c
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
      linear_combination -2 * hsc_c
    calc (∑ j, star (g₁ j) * g₂ j) - ζ * ((Real.cos θ : ℂ) * ∑ j, star (g₁ j) * g₂ j) -
          star ζ * ((Real.cos θ : ℂ) * ∑ j, star (g₁ j) * g₂ j) +
          (star ζ * ζ) * (∑ j, star (g₁ j) * g₂ j)
        = (1 - (ζ + star ζ) * (Real.cos θ : ℂ) + (star ζ * ζ)) * ∑ j, star (g₁ j) * g₂ j := by ring
      _ = ((2 * Real.sin θ ^ 2 : ℝ) : ℂ) * ∑ j, star (g₁ j) * g₂ j := by rw [htrig]
  dsimp only [smtDartState]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  have hfactor : ∀ a,
      star ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)⁻¹ * star ((φ₁ - ζ • (S *ᵥ φ₁)) a) *
        (((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)⁻¹ * (φ₂ - ζ • (S *ᵥ φ₂)) a) =
      ((((Real.sqrt 2 * |Real.sin θ|)⁻¹ ^ 2 : ℝ) : ℂ)) *
        (star ((φ₁ - ζ • (S *ᵥ φ₁)) a) * (φ₂ - ζ • (S *ᵥ φ₂)) a) := fun a ↦ by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  calc ∑ a, star ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)⁻¹ * star ((φ₁ - ζ • (S *ᵥ φ₁)) a) *
          (((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)⁻¹ * (φ₂ - ζ • (S *ᵥ φ₂)) a)
      = ∑ a, ((((Real.sqrt 2 * |Real.sin θ|)⁻¹ ^ 2 : ℝ) : ℂ)) *
          (star ((φ₁ - ζ • (S *ᵥ φ₁)) a) * (φ₂ - ζ • (S *ᵥ φ₂)) a) :=
          Finset.sum_congr rfl fun a _ ↦ hfactor a
    _ = ((((Real.sqrt 2 * |Real.sin θ|)⁻¹ ^ 2 : ℝ) : ℂ)) *
          ∑ a, star ((φ₁ - ζ • (S *ᵥ φ₁)) a) * (φ₂ - ζ • (S *ᵥ φ₂)) a := by
          rw [Finset.mul_sum]
    _ = ((2 * Real.sin θ ^ 2 : ℝ) : ℂ)⁻¹ *
          (((2 * Real.sin θ ^ 2 : ℝ) : ℂ) * ∑ j, star (g₁ j) * g₂ j) := by
          rw [hraw, ← Complex.ofReal_inv]
          congr 2
          rw [inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    _ = ∑ j, star (g₁ j) * g₂ j := by
          have hne_c : ((2 * Real.sin θ ^ 2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin))
          exact inv_mul_cancel_left₀ hne_c _

/-- Spectral Mapping Theorem norm preservation: $\|\psi_{\pm\theta}\|^2 = \|g\|^2$. -/
theorem smtDartState_norm_sq {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (vStar : JohnsonVertex n k) {sign θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (hsign : sign = 1 ∨ sign = -1) {g : Fin (k + 1) → ℂ}
    (hg : (symWalkMatrix n k m).map Complex.ofReal *ᵥ g = (Real.cos θ : ℂ) • g) :
    ∑ a : (johnsonStarGraph n k m vStar).Dart,
      ‖smtDartState n k m vStar sign θ g a‖ ^ 2 = ∑ j : Fin (k + 1), ‖g j‖ ^ 2 := by
  have hinner := smtDartState_inner hk h2k vStar hsin hsign g hg
  have hreal : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = star z * z := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hcast : ((∑ a, ‖smtDartState n k m vStar sign θ g a‖ ^ 2 : ℝ) : ℂ) =
      ((∑ j, ‖g j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [hreal]
    exact hinner
  exact Complex.ofReal_injective hcast

end Papers.arxiv_2411_01468
