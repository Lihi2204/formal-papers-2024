module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aniruddha Samanta, Deepshikha, Kinkar Chandra Das, "Unifying adjacency, Laplacian, and signless
Laplacian theories", arXiv:2406.06922 (2024-06-10), https://arxiv.org/abs/2406.06922. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2406_06922.Defs
public import Papers.arxiv_2406_06922.Preliminaries
public import Papers.arxiv_2406_06922.Rayleigh

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import PaperLib.LinearAlgebra.Charpoly.Algebraic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Spectral Radius and Exact $B_\alpha$-Spectra for Complete and Complete Bipartite Graphs

This module formalizes the Section 4 spectral-radius identity and the Subsection 4.1 exact
$B_\alpha$-spectra of complete graphs and complete bipartite graphs from `arXiv:2406.06922v1`:

1. **Spectral radius equals largest eigenvalue**: for every nonempty finite simple graph `G` and
   every $\alpha \in [0, 1]$, the spectral radius of `bAlphaMatrix G α` equals its largest
   eigenvalue `bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩` (generalizing the connected graph
   case), with the connected-graph specialization `Connected.realSpectralRadius_bAlphaMatrix_eq`.
2. **Complete graphs $K_V$**: characteristic polynomial `bAlphaCharpoly_top` over every commutative
   ring `R`, real spectrum multiset `bAlphaSpectrum_top`, and largest/smallest sorted eigenvalues.
3. **Complete bipartite graphs $K_{U, W}$**: the quadratic root invariants `fAlpha` and
   `fAlphaMinus`, Schur-complement characteristic polynomial `bAlphaCharpoly_completeBipartiteGraph`
   over every commutative ring `R`, real spectrum multiset `bAlphaSpectrum_completeBipartiteGraph`
   (generalizing $\alpha \in [0, 1)$ to all $\alpha : \mathbb{R}$), and largest/smallest sorted
   eigenvalues `bAlphaEigenvalues_completeBipartiteGraph_zero` and
   `bAlphaEigenvalues_completeBipartiteGraph_last`.

## Main declarations

- **Spectral radius (`Papers.arxiv_2406_06922`)**:
  `realSpectralRadius_bAlphaMatrix_eq`, `Connected.realSpectralRadius_bAlphaMatrix_eq`.
- **Complete graphs (`Papers.arxiv_2406_06922`)**:
  `bAlphaCharpoly_top`, `bAlphaSpectrum_top`, `bAlphaEigenvalues_top_zero_of_le_half`,
  `bAlphaEigenvalues_top_zero_of_half_le`, `bAlphaEigenvalues_top_zero_of_card_eq_one`,
  `bAlphaEigenvalues_top_zero`, `bAlphaEigenvalues_top_last_of_le_half`,
  `bAlphaEigenvalues_top_last_of_half_le`.
- **Complete bipartite graphs (`Papers.arxiv_2406_06922`)**:
  `fAlpha`, `fAlpha_def`, `fAlpha_apply`, `fAlpha_comm`, `fAlphaMinus`, `fAlphaMinus_def`,
  `fAlphaMinus_apply`, `fAlphaMinus_comm`, `fAlphaMinus_le_fAlpha`, `fAlpha_add_fAlphaMinus`,
  `fAlpha_mul_fAlphaMinus`, `mul_left_le_fAlpha`, `mul_right_le_fAlpha`,
  `fAlphaMinus_le_mul_left`, `fAlphaMinus_le_mul_right`,
  `bAlphaCharpoly_completeBipartiteGraph`, `bAlphaSpectrum_completeBipartiteGraph`,
  `bAlphaEigenvalues_completeBipartiteGraph_zero`,
  `bAlphaEigenvalues_completeBipartiteGraph_last`.

## Source correspondence

Corresponds to `arXiv:2406.06922v1`, Section 4:
- Spectral radius identity: `realSpectralRadius_bAlphaMatrix_eq`,
  `Connected.realSpectralRadius_bAlphaMatrix_eq`.
- Subsection 4.1, spectrum of complete graphs: `bAlphaCharpoly_top`, `bAlphaSpectrum_top`,
  `bAlphaEigenvalues_top_zero`.
- Subsection 4.1 and Subsection 4.2 definition of $f_\alpha(a, b)$: `fAlpha`,
  `fAlphaMinus`, `bAlphaCharpoly_completeBipartiteGraph`,
  `bAlphaSpectrum_completeBipartiteGraph`, `bAlphaEigenvalues_completeBipartiteGraph_zero`,
  `bAlphaEigenvalues_completeBipartiteGraph_last`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06922

open SimpleGraph Matrix
open scoped Matrix Polynomial

/-! ### 1. Spectral Radius Equals Largest Eigenvalue -/

section SpectralRadius

/-- For any nonempty finite simple graph `G` and any `α ∈ [0, 1]`, the real spectral radius of
`bAlphaMatrix G α` equals its largest eigenvalue `bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩`. -/
theorem realSpectralRadius_bAlphaMatrix_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (bAlphaMatrix G α).realSpectralRadius = bAlphaEigenvalues G α ⟨0, Fintype.card_pos⟩ := by
  have hsymm : (bAlphaMatrix G α).IsSymm := isSymm_bAlphaMatrix G α
  rcases le_or_gt α (1 / 2) with hle | hgt
  · have hquad_nonneg : ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ (bAlphaMatrix G α *ᵥ x) := fun x ↦ by
      rw [dotProduct_bAlphaMatrix_mulVec]
      have hdeg : 0 ≤ ∑ i : V, (G.degree i : ℝ) * x i ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have hedge : 0 ≤ (∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
        refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) (by norm_num)
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
      exact add_nonneg (mul_nonneg hα.1 hdeg) (mul_nonneg (by linarith) hedge)
    obtain ⟨v, hv1, heig⟩ := hsymm.exists_unit_eigenvector_minEigenvalue
    have hmin_nonneg : 0 ≤ hsymm.minEigenvalue := by
      have hq := hquad_nonneg v
      rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hq
    have hmin_le_max : hsymm.minEigenvalue ≤ hsymm.maxEigenvalue := by
      have hray := hsymm.dotProduct_mulVec_le_maxEigenvalue_mul v
      rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hray
    rw [hsymm.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue,
      max_eq_left (by linarith), hsymm.maxEigenvalue_eq_eigenvalues₀_zero, bAlphaEigenvalues_apply]
  · have hnn : ∀ i j : V, 0 ≤ bAlphaMatrix G α i j := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        rw [bAlphaMatrix_apply_self]
        exact mul_nonneg (sub_nonneg.mpr hα.2) (Nat.cast_nonneg _)
      · rw [bAlphaMatrix_apply_ne G α hij]
        split_ifs
        · linarith
        · exact le_rfl
    rw [hsymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hnn,
      hsymm.maxEigenvalue_eq_eigenvalues₀_zero, bAlphaEigenvalues_apply]

/-- Connected-graph specialization of `realSpectralRadius_bAlphaMatrix_eq`: for a connected finite
simple graph `G` and any `α ∈ [0, 1]`, `(bAlphaMatrix G α).realSpectralRadius` equals
`λ₁(B_\alpha)`. -/
theorem Connected.realSpectralRadius_bAlphaMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (bAlphaMatrix G α).realSpectralRadius =
      bAlphaEigenvalues G α ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ := by
  have : Nonempty V := hG.nonempty
  exact Papers.arxiv_2406_06922.realSpectralRadius_bAlphaMatrix_eq G hα

end SpectralRadius

/-! ### 2. Polynomial Lifting Helper and Complete Graphs $K_V$ -/

private lemma lift_bAlphaCharpoly_of_real {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q0 : (ℤ[X])[X]) (α : R)
    (hreal : ∀ a : ℝ, bAlphaCharpoly G a = Q0.map (Polynomial.aeval a).toRingHom) :
    bAlphaCharpoly G α = Q0.map (Polynomial.aeval α).toRingHom := by
  have hZX : bAlphaCharpoly G (Polynomial.X : ℤ[X]) = Q0 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    have hk : ∀ a : ℝ,
        ((bAlphaCharpoly G (Polynomial.X : ℤ[X])).coeff k).eval₂ (Int.castRingHom ℝ) a =
          (Q0.coeff k).eval₂ (Int.castRingHom ℝ) a := fun a ↦ by
      have ha : (bAlphaCharpoly G (Polynomial.X : ℤ[X])).map (Polynomial.aeval a).toRingHom =
          Q0.map (Polynomial.aeval a).toRingHom := by
        rw [map_bAlphaCharpoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
        exact hreal a
      simpa [Polynomial.coeff_map, Polynomial.aeval_def] using
        congrArg (fun p : ℝ[X] ↦ p.coeff k) ha
    exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
      (Polynomial.funext fun a ↦ by simpa [Polynomial.eval_map] using hk a)
  have hmap := congrArg (Polynomial.map (Polynomial.aeval α).toRingHom) hZX
  rwa [map_bAlphaCharpoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X] at hmap

section CompleteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma bAlphaCharpoly_top_real_aux [Nonempty V] (a : ℝ) :
    bAlphaCharpoly (⊤ : SimpleGraph V) a =
      (Polynomial.X - Polynomial.C (((Fintype.card V - 1 : ℕ) : ℝ) * a)) *
        (Polynomial.X - Polynomial.C ((1 - a) * (Fintype.card V : ℝ) - a)) ^
          (Fintype.card V - 1) := by
  let n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  let e := Fintype.equivFin V
  have hmat : (bAlphaMatrix (⊤ : SimpleGraph V) a).reindex e e =
      ((1 - a) * ((n - 1 : ℕ) : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (2 * a - 1) • Matrix.onesSubOne (Fin n) ℝ := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp [IsRegularOfDegree.top.degree_eq (e.symm i), n]
    · have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hij
      simp [hne, hij]
  have hlin :
      (((1 - a) * ((n - 1 : ℕ) : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
          (2 * a - 1) • Matrix.onesSubOne (Fin n) ℝ).mulVecLin =
        ((2 * a - 1) • Matrix.onesSubOne (Fin n) ℝ).mulVecLin +
          ((1 - a) * ((n - 1 : ℕ) : ℝ)) • (1 : Module.End ℝ (Fin n → ℝ)) := by
    ext x v
    simp [add_comm]
  rw [bAlphaCharpoly_def, ← Matrix.charpoly_reindex e _, hmat, ← Matrix.charpoly_mulVecLin, hlin,
    LinearMap.charpoly_add_smul, Matrix.charpoly_mulVecLin,
    Matrix.charpoly_smul_onesSubOne hn (2 * a - 1), Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.C_comp]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  congr 1
  · rw [show Polynomial.X - Polynomial.C ((1 - a) * ((n - 1 : ℕ) : ℝ)) -
          Polynomial.C (((n - 1 : ℕ) : ℝ) * (2 * a - 1)) =
        Polynomial.X -
          Polynomial.C ((1 - a) * ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (2 * a - 1)) by
      rw [map_add]; ring]
    congr 2; ring
  · congr 1
    have hC := map_sub (Polynomial.C (R := ℝ)) ((1 - a) * ((n - 1 : ℕ) : ℝ)) (2 * a - 1)
    rw [show Polynomial.X - Polynomial.C ((1 - a) * ((n - 1 : ℕ) : ℝ)) + Polynomial.C (2 * a - 1) =
        Polynomial.X - Polynomial.C ((1 - a) * ((n - 1 : ℕ) : ℝ) - (2 * a - 1)) by
      rw [hC]; ring]
    congr 2; rw [hcast]; ring

/-- Characteristic polynomial of `bAlphaMatrix (⊤ : SimpleGraph V) α` over any commutative ring
`R` on a nonempty finite vertex set `V`. -/
theorem bAlphaCharpoly_top {R : Type*} [CommRing R] [Nonempty V] (α : R) :
    bAlphaCharpoly (⊤ : SimpleGraph V) α =
      (Polynomial.X - Polynomial.C (((Fintype.card V - 1 : ℕ) : R) * α)) *
        (Polynomial.X - Polynomial.C ((1 - α) * (Fintype.card V : R) - α)) ^
          (Fintype.card V - 1) := by
  let Q0 : (ℤ[X])[X] :=
    (Polynomial.X - Polynomial.C (((Fintype.card V - 1 : ℕ) : ℤ[X]) * Polynomial.X)) *
      (Polynomial.X - Polynomial.C ((1 - Polynomial.X) * (Fintype.card V : ℤ[X]) -
        Polynomial.X)) ^ (Fintype.card V - 1)
  rw [lift_bAlphaCharpoly_of_real (⊤ : SimpleGraph V) Q0 α fun a ↦ by
    rw [bAlphaCharpoly_top_real_aux a]
    simp only [Q0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, map_natCast, map_one,
      Polynomial.aeval_X]]
  simp only [Q0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, map_natCast, map_one,
    Polynomial.aeval_X]

/-- Real $B_\alpha$-spectrum multiset of the complete graph `⊤ : SimpleGraph V` on a nonempty
finite vertex set `V`. -/
theorem bAlphaSpectrum_top [Nonempty V] (α : ℝ) :
    bAlphaSpectrum (⊤ : SimpleGraph V) α =
      {((Fintype.card V - 1 : ℕ) : ℝ) * α} +
        Multiset.replicate (Fintype.card V - 1) ((1 - α) * (Fintype.card V : ℝ) - α) := by
  have h1 := Polynomial.X_sub_C_ne_zero (((Fintype.card V - 1 : ℕ) : ℝ) * α)
  have h2 : (Polynomial.X - Polynomial.C ((1 - α) * (Fintype.card V : ℝ) - α)) ^
      (Fintype.card V - 1) ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [bAlphaSpectrum_def, bAlphaCharpoly_top α, Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton]

private lemma bAlphaEigenvalues_top_eq_of_le_half [Nonempty V] {α : ℝ} (hα : α ≤ 1 / 2) :
    bAlphaEigenvalues (⊤ : SimpleGraph V) α =
      fun k : Fin (Fintype.card V) ↦
        if k.1 + 1 < Fintype.card V then (1 - α) * (Fintype.card V : ℝ) - α
        else ((Fintype.card V - 1 : ℕ) : ℝ) * α := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hle : ((Fintype.card V - 1 : ℕ) : ℝ) * α ≤ (1 - α) * (Fintype.card V : ℝ) - α := by
    rw [hcast]
    have hnR : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    nlinarith
  let f : Fin (Fintype.card V) → ℝ := fun k ↦
    if k.1 + 1 < Fintype.card V then (1 - α) * (Fintype.card V : ℝ) - α
    else ((Fintype.card V - 1 : ℕ) : ℝ) * α
  have hf : Antitone f := fun i j hij ↦ by
    dsimp only [f]; have : i.1 ≤ j.1 := hij
    split_ifs <;> first | exact le_rfl | exact hle | omega
  refine bAlphaEigenvalues_eq_of_antitone hf ?_
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hn one_pos⟩
  have hval : (Finset.univ : Finset (Fin (Fintype.card V))).val =
      last ::ₘ (Finset.univ.erase last).val := by
    have h1 := congrArg Finset.val (Finset.insert_erase (Finset.mem_univ last)).symm
    rwa [Finset.insert_val_of_notMem (Finset.notMem_erase last Finset.univ)] at h1
  rw [bAlphaSpectrum_top α, hval, Multiset.map_cons,
    show (if last.1 + 1 < Fintype.card V then (1 - α) * (Fintype.card V : ℝ) - α
      else ((Fintype.card V - 1 : ℕ) : ℝ) * α) = ((Fintype.card V - 1 : ℕ) : ℝ) * α by
      simp [last, show ¬ (Fintype.card V - 1 + 1 < Fintype.card V) by omega],
    Multiset.map_congr rfl (g := fun _ ↦ (1 - α) * (Fintype.card V : ℝ) - α) fun x hx ↦ by
      have : x.1 ≠ Fintype.card V - 1 :=
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_def.mpr hx)).1 (Fin.ext h)
      simp [show x.1 + 1 < Fintype.card V by have := x.isLt; omega],
    Multiset.map_const', Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ last),
    Finset.card_univ, Fintype.card_fin, Multiset.singleton_add]

private lemma bAlphaEigenvalues_top_eq_of_half_le [Nonempty V] {α : ℝ} (hα : 1 / 2 ≤ α) :
    bAlphaEigenvalues (⊤ : SimpleGraph V) α =
      fun k : Fin (Fintype.card V) ↦
        if k.1 = 0 then ((Fintype.card V - 1 : ℕ) : ℝ) * α
        else (1 - α) * (Fintype.card V : ℝ) - α := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hle : (1 - α) * (Fintype.card V : ℝ) - α ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * α := by
    rw [hcast]
    have hnR : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    nlinarith
  let f : Fin (Fintype.card V) → ℝ := fun k ↦
    if k.1 = 0 then ((Fintype.card V - 1 : ℕ) : ℝ) * α
    else (1 - α) * (Fintype.card V : ℝ) - α
  have hf : Antitone f := fun i j hij ↦ by
    dsimp only [f]; have : i.1 ≤ j.1 := hij
    split_ifs <;> first | exact le_rfl | exact hle | omega
  refine bAlphaEigenvalues_eq_of_antitone hf ?_
  let first : Fin (Fintype.card V) := ⟨0, hn⟩
  have hval : (Finset.univ : Finset (Fin (Fintype.card V))).val =
      first ::ₘ (Finset.univ.erase first).val := by
    have h1 := congrArg Finset.val (Finset.insert_erase (Finset.mem_univ first)).symm
    rwa [Finset.insert_val_of_notMem (Finset.notMem_erase first Finset.univ)] at h1
  rw [bAlphaSpectrum_top α, hval, Multiset.map_cons,
    show (if first.1 = 0 then ((Fintype.card V - 1 : ℕ) : ℝ) * α
      else (1 - α) * (Fintype.card V : ℝ) - α) = ((Fintype.card V - 1 : ℕ) : ℝ) * α by
      simp [first],
    Multiset.map_congr rfl (g := fun _ ↦ (1 - α) * (Fintype.card V : ℝ) - α) fun x hx ↦ by
      have : x.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_def.mpr hx)).1 (Fin.ext h)
      simp [this],
    Multiset.map_const', Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ first),
    Finset.card_univ, Fintype.card_fin, Multiset.singleton_add]

/-- Largest $B_\alpha$-eigenvalue of `⊤ : SimpleGraph V` for `2 ≤ Fintype.card V` and `α ≤ 1 / 2`:
equals `(1 - α) * Fintype.card V - α`. -/
theorem bAlphaEigenvalues_top_zero_of_le_half (hV : 2 ≤ Fintype.card V) {α : ℝ}
    (hα : α ≤ 1 / 2) :
    bAlphaEigenvalues (⊤ : SimpleGraph V) α ⟨0, by omega⟩ =
      (1 - α) * (Fintype.card V : ℝ) - α := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [bAlphaEigenvalues_top_eq_of_le_half hα]
  simp [show 0 + 1 < Fintype.card V by omega]

/-- Largest $B_\alpha$-eigenvalue of `⊤ : SimpleGraph V` on a nonempty vertex set for `1 / 2 ≤ α`:
equals `(Fintype.card V - 1) * α`. -/
theorem bAlphaEigenvalues_top_zero_of_half_le [Nonempty V] {α : ℝ} (hα : 1 / 2 ≤ α) :
    bAlphaEigenvalues (⊤ : SimpleGraph V) α ⟨0, Fintype.card_pos⟩ =
      ((Fintype.card V - 1 : ℕ) : ℝ) * α := by
  rw [bAlphaEigenvalues_top_eq_of_half_le hα]
  simp

/-- Largest $B_\alpha$-eigenvalue of the $1$-vertex complete graph `⊤ : SimpleGraph V` equals `0`
for all `α : ℝ`. -/
theorem bAlphaEigenvalues_top_zero_of_card_eq_one (hV : Fintype.card V = 1) (α : ℝ) :
    bAlphaEigenvalues (⊤ : SimpleGraph V) α ⟨0, by omega⟩ = 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmem : bAlphaEigenvalues (⊤ : SimpleGraph V) α ⟨0, by omega⟩ ∈
      bAlphaSpectrum (⊤ : SimpleGraph V) α :=
    (mem_range_bAlphaEigenvalues_iff (⊤ : SimpleGraph V) α _).mp ⟨⟨0, by omega⟩, rfl⟩
  rw [bAlphaSpectrum_top α] at hmem
  simpa [hV] using hmem

/-- General formula for the largest $B_\alpha$-eigenvalue of the complete graph
`⊤ : SimpleGraph V` on any nonempty finite vertex set `V`. -/
theorem bAlphaEigenvalues_top_zero [Nonempty V] (α : ℝ) :
    bAlphaEigenvalues (⊤ : SimpleGraph V) α ⟨0, Fintype.card_pos⟩ =
      if 2 ≤ Fintype.card V then
        max (((Fintype.card V - 1 : ℕ) : ℝ) * α) ((1 - α) * (Fintype.card V : ℝ) - α)
      else 0 := by
  by_cases hV : 2 ≤ Fintype.card V
  · simp only [hV, ↓reduceIte]
    have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hnR : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    rcases le_or_gt α (1 / 2) with hα | hα
    · rw [bAlphaEigenvalues_top_zero_of_le_half hV hα, max_eq_right (by rw [hcast]; nlinarith)]
    · rw [bAlphaEigenvalues_top_zero_of_half_le hα.le, max_eq_left (by rw [hcast]; nlinarith)]
  · have hV1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    simp only [hV, ↓reduceIte]
    exact bAlphaEigenvalues_top_zero_of_card_eq_one hV1 α

/-- Smallest $B_\alpha$-eigenvalue of `⊤ : SimpleGraph V` on a nonempty vertex set for `α ≤ 1 / 2`:
equals `(Fintype.card V - 1) * α`. -/
theorem bAlphaEigenvalues_top_last_of_le_half [Nonempty V] {α : ℝ} (hα : α ≤ 1 / 2) :
    bAlphaEigenvalues (⊤ : SimpleGraph V) α
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      ((Fintype.card V - 1 : ℕ) : ℝ) * α := by
  rw [bAlphaEigenvalues_top_eq_of_le_half hα]
  have := Fintype.card_pos (α := V)
  simp [show ¬ (Fintype.card V - 1 + 1 < Fintype.card V) by omega]

/-- Smallest $B_\alpha$-eigenvalue of `⊤ : SimpleGraph V` for `2 ≤ Fintype.card V` and
`1 / 2 ≤ α`: equals `(1 - α) * Fintype.card V - α`. -/
theorem bAlphaEigenvalues_top_last_of_half_le (hV : 2 ≤ Fintype.card V) {α : ℝ}
    (hα : 1 / 2 ≤ α) :
    bAlphaEigenvalues (⊤ : SimpleGraph V) α
        ⟨Fintype.card V - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ =
      (1 - α) * (Fintype.card V : ℝ) - α := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [bAlphaEigenvalues_top_eq_of_half_le hα]
  simp [show Fintype.card V - 1 ≠ 0 by omega]

end CompleteGraph

/-! ### 3. The Function $f_\alpha(a, b)$ and Complete Bipartite Graphs $K_{U, W}$ -/

section CompleteBipartiteGraph

/-- Larger quadratic root $f_\alpha(a, b)$ appearing in the $B_\alpha$-spectrum of $K_{a, b}$:
$\frac{1}{2}\left[(1-\alpha)(a+b) + \sqrt{(1-\alpha)^2(a-b)^2 + 4(2\alpha-1)^2 ab}\right]$. -/
noncomputable def fAlpha (α : ℝ) (a b : ℕ) : ℝ :=
  ((1 - α) * ((a : ℝ) + (b : ℝ)) +
    Real.sqrt ((1 - α) ^ 2 * ((a : ℝ) - (b : ℝ)) ^ 2 + 4 * (2 * α - 1) ^ 2 * (a : ℝ) * (b : ℝ))) /
    2

/-- Definitional expansion of `fAlpha`. -/
theorem fAlpha_def (α : ℝ) (a b : ℕ) :
    fAlpha α a b =
      ((1 - α) * ((a : ℝ) + (b : ℝ)) +
        Real.sqrt
          ((1 - α) ^ 2 * ((a : ℝ) - (b : ℝ)) ^ 2 + 4 * (2 * α - 1) ^ 2 * (a : ℝ) * (b : ℝ))) /
        2 := by
  rfl

/-- Evaluation formula for `fAlpha`. -/
@[simp, grind =]
theorem fAlpha_apply (α : ℝ) (a b : ℕ) :
    fAlpha α a b =
      ((1 - α) * ((a : ℝ) + (b : ℝ)) +
        Real.sqrt
          ((1 - α) ^ 2 * ((a : ℝ) - (b : ℝ)) ^ 2 + 4 * (2 * α - 1) ^ 2 * (a : ℝ) * (b : ℝ))) /
        2 := by
  rfl

/-- Symmetry of `fAlpha` in the partition sizes `a` and `b`. -/
theorem fAlpha_comm (α : ℝ) (a b : ℕ) : fAlpha α a b = fAlpha α b a := by
  simp only [fAlpha_apply]
  have h1 : (1 - α) * ((a : ℝ) + (b : ℝ)) = (1 - α) * ((b : ℝ) + (a : ℝ)) := by ring
  have h2 : (1 - α) ^ 2 * ((a : ℝ) - (b : ℝ)) ^ 2 + 4 * (2 * α - 1) ^ 2 * (a : ℝ) * (b : ℝ) =
      (1 - α) ^ 2 * ((b : ℝ) - (a : ℝ)) ^ 2 + 4 * (2 * α - 1) ^ 2 * (b : ℝ) * (a : ℝ) := by ring
  rw [h1, h2]

/-- Smaller quadratic root $f_\alpha^-(a, b)$ appearing in the $B_\alpha$-spectrum of $K_{a, b}$:
$\frac{1}{2}\left[(1-\alpha)(a+b) - \sqrt{(1-\alpha)^2(a-b)^2 + 4(2\alpha-1)^2 ab}\right]$. -/
noncomputable def fAlphaMinus (α : ℝ) (a b : ℕ) : ℝ :=
  ((1 - α) * ((a : ℝ) + (b : ℝ)) -
    Real.sqrt ((1 - α) ^ 2 * ((a : ℝ) - (b : ℝ)) ^ 2 + 4 * (2 * α - 1) ^ 2 * (a : ℝ) * (b : ℝ))) /
    2

/-- Definitional expansion of `fAlphaMinus`. -/
theorem fAlphaMinus_def (α : ℝ) (a b : ℕ) :
    fAlphaMinus α a b =
      ((1 - α) * ((a : ℝ) + (b : ℝ)) -
        Real.sqrt
          ((1 - α) ^ 2 * ((a : ℝ) - (b : ℝ)) ^ 2 + 4 * (2 * α - 1) ^ 2 * (a : ℝ) * (b : ℝ))) /
        2 := by
  rfl

/-- Evaluation formula for `fAlphaMinus`. -/
@[simp, grind =]
theorem fAlphaMinus_apply (α : ℝ) (a b : ℕ) :
    fAlphaMinus α a b =
      ((1 - α) * ((a : ℝ) + (b : ℝ)) -
        Real.sqrt
          ((1 - α) ^ 2 * ((a : ℝ) - (b : ℝ)) ^ 2 + 4 * (2 * α - 1) ^ 2 * (a : ℝ) * (b : ℝ))) /
        2 := by
  rfl

/-- Symmetry of `fAlphaMinus` in the partition sizes `a` and `b`. -/
theorem fAlphaMinus_comm (α : ℝ) (a b : ℕ) : fAlphaMinus α a b = fAlphaMinus α b a := by
  simp only [fAlphaMinus_apply]
  have h1 : (1 - α) * ((a : ℝ) + (b : ℝ)) = (1 - α) * ((b : ℝ) + (a : ℝ)) := by ring
  have h2 : (1 - α) ^ 2 * ((a : ℝ) - (b : ℝ)) ^ 2 + 4 * (2 * α - 1) ^ 2 * (a : ℝ) * (b : ℝ) =
      (1 - α) ^ 2 * ((b : ℝ) - (a : ℝ)) ^ 2 + 4 * (2 * α - 1) ^ 2 * (b : ℝ) * (a : ℝ) := by ring
  rw [h1, h2]

private lemma disc_fAlpha_nonneg (α : ℝ) (a b : ℕ) :
    0 ≤ (1 - α) ^ 2 * ((a : ℝ) - (b : ℝ)) ^ 2 + 4 * (2 * α - 1) ^ 2 * (a : ℝ) * (b : ℝ) := by
  positivity

/-- The smaller quadratic root `fAlphaMinus α a b` is always at most `fAlpha α a b`. -/
theorem fAlphaMinus_le_fAlpha (α : ℝ) (a b : ℕ) : fAlphaMinus α a b ≤ fAlpha α a b := by
  simp only [fAlphaMinus_apply, fAlpha_apply]
  have hsqrt : 0 ≤ Real.sqrt ((1 - α) ^ 2 * ((a : ℝ) - (b : ℝ)) ^ 2 +
      4 * (2 * α - 1) ^ 2 * (a : ℝ) * (b : ℝ)) := Real.sqrt_nonneg _
  linarith

/-- Sum of the two quadratic roots `fAlpha α a b + fAlphaMinus α a b = (1 - α) * (a + b)`. -/
theorem fAlpha_add_fAlphaMinus (α : ℝ) (a b : ℕ) :
    fAlpha α a b + fAlphaMinus α a b = (1 - α) * ((a : ℝ) + (b : ℝ)) := by
  simp only [fAlpha_apply, fAlphaMinus_apply]; ring

/-- Product of the two quadratic roots
`fAlpha α a b * fAlphaMinus α a b = ((1 - α) ^ 2 - (2 * α - 1) ^ 2) * a * b`. -/
theorem fAlpha_mul_fAlphaMinus (α : ℝ) (a b : ℕ) :
    fAlpha α a b * fAlphaMinus α a b =
      ((1 - α) ^ 2 - (2 * α - 1) ^ 2) * (a : ℝ) * (b : ℝ) := by
  simp only [fAlpha_apply, fAlphaMinus_apply]
  have hsq := Real.sq_sqrt (disc_fAlpha_nonneg α a b)
  nlinarith

private lemma abs_mul_sub_le_sqrt_disc (α : ℝ) (a b : ℕ) :
    |(1 - α) * ((a : ℝ) - (b : ℝ))| ≤
      Real.sqrt
        ((1 - α) ^ 2 * ((a : ℝ) - (b : ℝ)) ^ 2 + 4 * (2 * α - 1) ^ 2 * (a : ℝ) * (b : ℝ)) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have hnonneg : 0 ≤ 4 * (2 * α - 1) ^ 2 * (a : ℝ) * (b : ℝ) := by positivity
  linarith [show ((1 - α) * ((a : ℝ) - (b : ℝ))) ^ 2 =
    (1 - α) ^ 2 * ((a : ℝ) - (b : ℝ)) ^ 2 by ring]

/-- For every `α : ℝ` and `a b : ℕ`, `(1 - α) * a ≤ fAlpha α a b`. -/
theorem mul_left_le_fAlpha (α : ℝ) (a b : ℕ) : (1 - α) * (a : ℝ) ≤ fAlpha α a b := by
  simp only [fAlpha_apply]
  have habs := (abs_le.mp (abs_mul_sub_le_sqrt_disc α a b)).2
  linarith

/-- For every `α : ℝ` and `a b : ℕ`, `(1 - α) * b ≤ fAlpha α a b`. -/
theorem mul_right_le_fAlpha (α : ℝ) (a b : ℕ) : (1 - α) * (b : ℝ) ≤ fAlpha α a b := by
  rw [fAlpha_comm]; exact mul_left_le_fAlpha α b a

/-- For every `α : ℝ` and `a b : ℕ`, `fAlphaMinus α a b ≤ (1 - α) * a`. -/
theorem fAlphaMinus_le_mul_left (α : ℝ) (a b : ℕ) : fAlphaMinus α a b ≤ (1 - α) * (a : ℝ) := by
  simp only [fAlphaMinus_apply]
  have habs := (abs_le.mp (abs_mul_sub_le_sqrt_disc α a b)).1
  linarith

/-- For every `α : ℝ` and `a b : ℕ`, `fAlphaMinus α a b ≤ (1 - α) * b`. -/
theorem fAlphaMinus_le_mul_right (α : ℝ) (a b : ℕ) : fAlphaMinus α a b ≤ (1 - α) * (b : ℝ) := by
  rw [fAlphaMinus_comm]; exact fAlphaMinus_le_mul_left α b a

private lemma degree_completeBipartiteGraph_inl {U W : Type*} [Fintype U] [Fintype W]
    [DecidableRel (completeBipartiteGraph U W).Adj] (u : U) :
    (completeBipartiteGraph U W).degree (Sum.inl u) = Fintype.card W := by
  classical
  rw [← card_neighborFinset_eq_degree,
    show (completeBipartiteGraph U W).neighborFinset (Sum.inl u) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ by
      ext x; cases x <;> simp [mem_neighborFinset],
    Finset.card_map, Finset.card_univ]

private lemma degree_completeBipartiteGraph_inr {U W : Type*} [Fintype U] [Fintype W]
    [DecidableRel (completeBipartiteGraph U W).Adj] (w : W) :
    (completeBipartiteGraph U W).degree (Sum.inr w) = Fintype.card U := by
  classical
  rw [← card_neighborFinset_eq_degree,
    show (completeBipartiteGraph U W).neighborFinset (Sum.inr w) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ by
      ext x; cases x <;> simp [mem_neighborFinset],
    Finset.card_map, Finset.card_univ]

private lemma det_smul_one_sub_smul_ones {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (a c : ℝ) :
    (a • (1 : Matrix W W ℝ) - c • Matrix.of fun (_ _ : W) ↦ (1 : ℝ)).det =
      (a - (Fintype.card W : ℝ) * c) * a ^ (Fintype.card W - 1) := by
  let q := Fintype.card W; have hq : 1 ≤ q := Fintype.card_pos; let e := Fintype.equivFin W
  have hre : (a • (1 : Matrix W W ℝ) - c • Matrix.of fun (_ _ : W) ↦ (1 : ℝ)).reindex e e =
      Matrix.scalar (Fin q) (a - c) - c • Matrix.onesSubOne (Fin q) ℝ := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
  have hev := Matrix.eval_charpoly (c • Matrix.onesSubOne (Fin q) ℝ) (a - c)
  rw [Matrix.charpoly_smul_onesSubOne hq c] at hev
  rw [← Matrix.det_reindex_self e, hre, ← hev]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [show ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 by rw [Nat.cast_sub hq, Nat.cast_one]]; ring

private lemma bAlphaCharpoly_completeBipartiteGraph_real {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W]
    [DecidableRel (completeBipartiteGraph U W).Adj] (a : ℝ) :
    bAlphaCharpoly (completeBipartiteGraph U W) a =
      (Polynomial.X ^ 2 -
          Polynomial.C ((1 - a) * ((Fintype.card U : ℝ) + (Fintype.card W : ℝ))) * Polynomial.X +
          Polynomial.C (((1 - a) ^ 2 - (2 * a - 1) ^ 2) * (Fintype.card U : ℝ) *
            (Fintype.card W : ℝ))) *
        (Polynomial.X - Polynomial.C ((1 - a) * (Fintype.card W : ℝ))) ^ (Fintype.card U - 1) *
        (Polynomial.X - Polynomial.C ((1 - a) * (Fintype.card U : ℝ))) ^ (Fintype.card W - 1) := by
  let p := Fintype.card U; let q := Fintype.card W; have hp : 1 ≤ p := Fintype.card_pos
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_univ.sdiff (Set.finite_singleton ((1 - a) * (q : ℝ)))).mono ?_)
  intro t ht
  have htne : t - (1 - a) * (q : ℝ) ≠ 0 := sub_ne_zero.mpr (by simpa using ht.2)
  change (bAlphaCharpoly (completeBipartiteGraph U W) a).eval t = _
  rw [bAlphaCharpoly_def, Matrix.eval_charpoly]
  let A : Matrix U U ℝ := (t - (1 - a) * (q : ℝ)) • (1 : Matrix U U ℝ)
  let B : Matrix U W ℝ := Matrix.of fun _ _ ↦ 1 - 2 * a
  let C : Matrix W U ℝ := Matrix.of fun _ _ ↦ 1 - 2 * a
  let D : Matrix W W ℝ := (t - (1 - a) * (p : ℝ)) • (1 : Matrix W W ℝ)
  have hblk : Matrix.scalar (U ⊕ W) t - bAlphaMatrix (completeBipartiteGraph U W) a =
      Matrix.fromBlocks A B C D := by
    ext x y
    rcases x with u | w <;> rcases y with u' | w'
    · by_cases h : u = u'
      · subst h; simp [A, degree_completeBipartiteGraph_inl, q]
      · simp [A, h]
    · have hadj : (completeBipartiteGraph U W).Adj (Sum.inl u) (Sum.inr w') := by
        simp [completeBipartiteGraph_adj]
      rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ Sum.inl_ne_inr,
        bAlphaMatrix_apply_of_adj a hadj, Matrix.fromBlocks_apply₁₂,
        show B = Matrix.of fun _ _ ↦ 1 - 2 * a from rfl, Matrix.of_apply]
      ring
    · have hadj : (completeBipartiteGraph U W).Adj (Sum.inr w) (Sum.inl u') := by
        simp [completeBipartiteGraph_adj]
      rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ Sum.inr_ne_inl,
        bAlphaMatrix_apply_of_adj a hadj, Matrix.fromBlocks_apply₂₁,
        show C = Matrix.of fun _ _ ↦ 1 - 2 * a from rfl, Matrix.of_apply]
      ring
    · by_cases h : w = w'
      · subst h; simp [D, degree_completeBipartiteGraph_inr, p]
      · simp [D, h]
  let Ainv : Matrix U U ℝ := (t - (1 - a) * (q : ℝ))⁻¹ • (1 : Matrix U U ℝ)
  have hAAinv : A * Ainv = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ htne, one_smul]
  have hinvA : A⁻¹ = Ainv := Matrix.inv_eq_right_inv hAAinv
  have hunitA : IsUnit A := IsUnit.of_mul_eq_one Ainv hAAinv
  have hschur : D - C * A⁻¹ * B =
      (t - (1 - a) * (p : ℝ)) • (1 : Matrix W W ℝ) -
        ((p : ℝ) * (1 - 2 * a) ^ 2 / (t - (1 - a) * (q : ℝ))) •
          Matrix.of fun (_ _ : W) ↦ (1 : ℝ) := by
    ext w w'
    rw [hinvA]; dsimp only [Ainv]; rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    simp only [D, C, B, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
      smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hblk, det_fromBlocks_schur₁₁ A B C D hunitA, hschur, det_smul_one_sub_smul_ones,
    show A.det = (t - (1 - a) * (q : ℝ)) ^ (p - 1) * (t - (1 - a) * (q : ℝ)) by
      rw [show A.det = (t - (1 - a) * (q : ℝ)) ^ p by simp [A, p], ← pow_succ,
        Nat.sub_add_cancel hp]]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, p, q]
  have hcancel : (t - (1 - a) * (Fintype.card W : ℝ)) *
      (t - (1 - a) * (Fintype.card U : ℝ) -
        (Fintype.card W : ℝ) * ((Fintype.card U : ℝ) * (1 - 2 * a) ^ 2 /
          (t - (1 - a) * (Fintype.card W : ℝ)))) =
      t ^ 2 - (1 - a) * ((Fintype.card U : ℝ) + (Fintype.card W : ℝ)) * t +
        ((1 - a) ^ 2 - (2 * a - 1) ^ 2) * (Fintype.card U : ℝ) * (Fintype.card W : ℝ) := by
    rw [mul_sub, ← mul_assoc,
      mul_comm (t - (1 - a) * (Fintype.card W : ℝ)) (Fintype.card W : ℝ),
      mul_assoc, mul_div_cancel₀ _ htne]
    ring
  rw [← hcancel]; ring

/-- Characteristic polynomial of `bAlphaMatrix (completeBipartiteGraph U W) α` over any
commutative ring `R` for nonempty finite vertex parts `U` and `W`. -/
theorem bAlphaCharpoly_completeBipartiteGraph (U W : Type*) {R : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W] [CommRing R]
    [DecidableRel (completeBipartiteGraph U W).Adj] (α : R) :
    bAlphaCharpoly (completeBipartiteGraph U W) α =
      (Polynomial.X ^ 2 -
          Polynomial.C ((1 - α) * ((Fintype.card U : R) + (Fintype.card W : R))) * Polynomial.X +
          Polynomial.C
            (((1 - α) ^ 2 - (2 * α - 1) ^ 2) * (Fintype.card U : R) * (Fintype.card W : R))) *
        (Polynomial.X - Polynomial.C ((1 - α) * (Fintype.card W : R))) ^ (Fintype.card U - 1) *
        (Polynomial.X - Polynomial.C ((1 - α) * (Fintype.card U : R))) ^ (Fintype.card W - 1) := by
  let Q0 : (ℤ[X])[X] :=
    (Polynomial.X ^ 2 -
        Polynomial.C ((1 - Polynomial.X) * ((Fintype.card U : ℤ[X]) + (Fintype.card W : ℤ[X]))) *
          Polynomial.X +
        Polynomial.C
          (((1 - Polynomial.X) ^ 2 - (2 * Polynomial.X - 1) ^ 2) * (Fintype.card U : ℤ[X]) *
            (Fintype.card W : ℤ[X]))) *
      (Polynomial.X - Polynomial.C ((1 - Polynomial.X) * (Fintype.card W : ℤ[X]))) ^
        (Fintype.card U - 1) *
      (Polynomial.X - Polynomial.C ((1 - Polynomial.X) * (Fintype.card U : ℤ[X]))) ^
        (Fintype.card W - 1)
  rw [lift_bAlphaCharpoly_of_real (completeBipartiteGraph U W) Q0 α fun a ↦ by
    rw [bAlphaCharpoly_completeBipartiteGraph_real a]
    simp only [Q0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_add, map_mul, map_pow,
      map_ofNat, map_natCast, map_one, Polynomial.aeval_X]]
  simp only [Q0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_add, map_mul, map_pow,
    map_ofNat, map_natCast, map_one, Polynomial.aeval_X]

/-- Real $B_\alpha$-spectrum multiset of the complete bipartite graph
`completeBipartiteGraph U W` for nonempty finite vertex parts `U` and `W` and any `α : ℝ`. -/
theorem bAlphaSpectrum_completeBipartiteGraph (U W : Type*) [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W]
    [DecidableRel (completeBipartiteGraph U W).Adj] (α : ℝ) :
    bAlphaSpectrum (completeBipartiteGraph U W) α =
      {fAlpha α (Fintype.card U) (Fintype.card W),
          fAlphaMinus α (Fintype.card U) (Fintype.card W)} +
        Multiset.replicate (Fintype.card W - 1) ((1 - α) * (Fintype.card U : ℝ)) +
        Multiset.replicate (Fintype.card U - 1) ((1 - α) * (Fintype.card W : ℝ)) := by
  let p := Fintype.card U; let q := Fintype.card W
  let rP := fAlpha α p q; let rM := fAlphaMinus α p q
  have hquad :
      Polynomial.X ^ 2 - Polynomial.C ((1 - α) * ((p : ℝ) + (q : ℝ))) * Polynomial.X +
          Polynomial.C (((1 - α) ^ 2 - (2 * α - 1) ^ 2) * (p : ℝ) * (q : ℝ)) =
        (Polynomial.X - Polynomial.C rP) * (Polynomial.X - Polynomial.C rM) := by
    have hsum : rP + rM = (1 - α) * ((p : ℝ) + (q : ℝ)) := fAlpha_add_fAlphaMinus α p q
    have hprod : rP * rM = ((1 - α) ^ 2 - (2 * α - 1) ^ 2) * (p : ℝ) * (q : ℝ) :=
      fAlpha_mul_fAlphaMinus α p q
    rw [← hsum, ← hprod, map_add, map_mul]; ring
  rw [bAlphaSpectrum_def, bAlphaCharpoly_completeBipartiteGraph U W α, hquad]
  have hne1 := Polynomial.X_sub_C_ne_zero rP; have hne2 := Polynomial.X_sub_C_ne_zero rM
  have hne3 : (Polynomial.X - Polynomial.C ((1 - α) * (q : ℝ))) ^ (p - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hne4 : (Polynomial.X - Polynomial.C ((1 - α) * (p : ℝ))) ^ (q - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
    Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton]
  simp only [Multiset.insert_eq_cons]; rw [add_right_comm]; congr 1

private lemma mem_bAlphaSpectrum_completeBipartiteGraph_bounds {U W : Type*} [Fintype U]
    [DecidableEq U] [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W]
    [DecidableRel (completeBipartiteGraph U W).Adj] {α μ : ℝ}
    (hμ : μ ∈ bAlphaSpectrum (completeBipartiteGraph U W) α) :
    fAlphaMinus α (Fintype.card U) (Fintype.card W) ≤ μ ∧
      μ ≤ fAlpha α (Fintype.card U) (Fintype.card W) := by
  rw [bAlphaSpectrum_completeBipartiteGraph U W α] at hμ
  simp only [Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton,
    Multiset.mem_replicate] at hμ
  rcases hμ with ((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩
  · exact ⟨fAlphaMinus_le_fAlpha α _ _, le_rfl⟩
  · exact ⟨le_rfl, fAlphaMinus_le_fAlpha α _ _⟩
  · exact ⟨fAlphaMinus_le_mul_left α _ _, mul_left_le_fAlpha α _ _⟩
  · exact ⟨fAlphaMinus_le_mul_right α _ _, mul_right_le_fAlpha α _ _⟩

/-- Largest sorted $B_\alpha$-eigenvalue of `completeBipartiteGraph U W` equals
`fAlpha α (Fintype.card U) (Fintype.card W)` for all `α : ℝ`. -/
theorem bAlphaEigenvalues_completeBipartiteGraph_zero (U W : Type*) [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W]
    [DecidableRel (completeBipartiteGraph U W).Adj] (α : ℝ) :
    bAlphaEigenvalues (completeBipartiteGraph U W) α ⟨0, Fintype.card_pos⟩ =
      fAlpha α (Fintype.card U) (Fintype.card W) := by
  have hmem_P : fAlpha α (Fintype.card U) (Fintype.card W) ∈
      bAlphaSpectrum (completeBipartiteGraph U W) α := by
    rw [bAlphaSpectrum_completeBipartiteGraph U W α]; simp
  obtain ⟨i, hi⟩ := (mem_range_bAlphaEigenvalues_iff _ α _).mpr hmem_P
  have hle : fAlpha α (Fintype.card U) (Fintype.card W) ≤
      bAlphaEigenvalues (completeBipartiteGraph U W) α ⟨0, Fintype.card_pos⟩ :=
    hi ▸ bAlphaEigenvalues_antitone (completeBipartiteGraph U W) α (Fin.zero_le i)
  have hmem_zero : bAlphaEigenvalues (completeBipartiteGraph U W) α ⟨0, Fintype.card_pos⟩ ∈
      bAlphaSpectrum (completeBipartiteGraph U W) α :=
    (mem_range_bAlphaEigenvalues_iff _ α _).mp ⟨⟨0, Fintype.card_pos⟩, rfl⟩
  exact le_antisymm (mem_bAlphaSpectrum_completeBipartiteGraph_bounds hmem_zero).2 hle

/-- Smallest sorted $B_\alpha$-eigenvalue of `completeBipartiteGraph U W` equals
`fAlphaMinus α (Fintype.card U) (Fintype.card W)` for all `α : ℝ`. -/
theorem bAlphaEigenvalues_completeBipartiteGraph_last (U W : Type*) [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] [Nonempty U] [Nonempty W]
    [DecidableRel (completeBipartiteGraph U W).Adj] (α : ℝ) :
    bAlphaEigenvalues (completeBipartiteGraph U W) α
        ⟨Fintype.card (U ⊕ W) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      fAlphaMinus α (Fintype.card U) (Fintype.card W) := by
  have hmem_M : fAlphaMinus α (Fintype.card U) (Fintype.card W) ∈
      bAlphaSpectrum (completeBipartiteGraph U W) α := by
    rw [bAlphaSpectrum_completeBipartiteGraph U W α]; simp
  obtain ⟨i, hi⟩ := (mem_range_bAlphaEigenvalues_iff _ α _).mpr hmem_M
  let lastIdx : Fin (Fintype.card (U ⊕ W)) :=
    ⟨Fintype.card (U ⊕ W) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hge : bAlphaEigenvalues (completeBipartiteGraph U W) α lastIdx ≤
      fAlphaMinus α (Fintype.card U) (Fintype.card W) :=
    hi ▸ bAlphaEigenvalues_antitone (completeBipartiteGraph U W) α (Nat.le_sub_one_of_lt i.isLt)
  have hmem_last : bAlphaEigenvalues (completeBipartiteGraph U W) α lastIdx ∈
      bAlphaSpectrum (completeBipartiteGraph U W) α :=
    (mem_range_bAlphaEigenvalues_iff _ α _).mp ⟨lastIdx, rfl⟩
  exact le_antisymm hge (mem_bAlphaSpectrum_completeBipartiteGraph_bounds hmem_last).1

end CompleteBipartiteGraph

end Papers.arxiv_2406_06922
