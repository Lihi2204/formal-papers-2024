module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2402_13090.Hankel

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Willems' Fundamental Lemma and Controllable Shift-Register Witnesses

This module formalizes Lemma 1 (`\label{lem:fl}`, `\label{eq:Hankel_description}`) and the full
row-rank initial-state / input Hankel properties from Section 2 (`main.tex`, lines 126–138 and
170–176) of Philipp Schmitz, Manuel Schaller, Matthias Voigt, and Karl Worthmann, *"Fast and
memory-efficient optimization for large-scale data-driven predictive control"*
(`arXiv:2402.13090v1`):

1. **Full-row-rank state-input matrix and Willems' fundamental lemma**: trajectory preservation by
   block Hankel column combinations (`isLTITrajectory_of_blockHankel_mulVec`), Cayley–Hamilton
   annihilation and surjectivity of the stacked initial-state and input Hankel matrix
   (`surjective_fromRows_initialBlockProj_blockHankel`,
   `rank_fromRows_initialBlockProj_blockHankel`), full row rank of the initial-state selector
   product (`rank_initialBlockProj_mul_blockHankel`), and the nonparametric trajectory
   characterization (`willems_fundamental_lemma`).
2. **Concrete shift-register witnesses and hypothesis sharpness**: explicit controllable $2$-state
   single-input witnesses (`shiftControllableA`, `shiftControllableB`, `shiftDataX`, `shiftDataU`)
   with horizon $L = 2$ and data length $N = 7$, together with counterexamples
   (`exists_not_willems_without_controllable`, `exists_not_willems_of_pe_pred`) showing that
   `willems_fundamental_lemma` fails without controllability or when persistency of excitation of
   order $L + n$ is weakened to $L + n - 1$.

## Main declarations

- `Papers.«arxiv-2402.13090».isLTITrajectory_of_blockHankel_mulVec`,
  `Papers.«arxiv-2402.13090».surjective_fromRows_initialBlockProj_blockHankel`,
  `Papers.«arxiv-2402.13090».rank_fromRows_initialBlockProj_blockHankel`,
  `Papers.«arxiv-2402.13090».rank_initialBlockProj_mul_blockHankel`,
  `Papers.«arxiv-2402.13090».willems_fundamental_lemma`.
- `Papers.«arxiv-2402.13090».shiftControllableA`, `Papers.«arxiv-2402.13090».shiftControllableB`,
  `Papers.«arxiv-2402.13090».shiftDataX`, `Papers.«arxiv-2402.13090».shiftDataU`,
  `Papers.«arxiv-2402.13090».isControllable_shiftControllable`,
  `Papers.«arxiv-2402.13090».isLTITrajectory_shiftData`,
  `Papers.«arxiv-2402.13090».isPersistentlyExciting_shiftDataU`,
  `Papers.«arxiv-2402.13090».willems_shiftData_two`,
  `Papers.«arxiv-2402.13090».exists_not_willems_without_controllable`,
  `Papers.«arxiv-2402.13090».exists_not_willems_of_pe_pred`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`):
- `\label{lem:fl}`, `\label{eq:Hankel_description}` (`main.tex:126–138`):
  `isLTITrajectory_of_blockHankel_mulVec`, `surjective_fromRows_initialBlockProj_blockHankel`,
  `rank_fromRows_initialBlockProj_blockHankel`, `willems_fundamental_lemma`.
- Rank of $\mathcal{P}$ (`main.tex:170–176`): `rank_initialBlockProj_mul_blockHankel`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

open Matrix

/-! ### 1. Full-row-rank state-input matrix and Willems' fundamental lemma -/

section WillemsFundamentalLemma

/-- Any linear combination of length-$L$ windows of an LTI data trajectory $(x_{\mathrm{tilde}},
u_{\mathrm{tilde}})$ ($L \le N$) via `blockHankel` is itself a length-$L$ LTI trajectory. -/
theorem isLTITrajectory_of_blockHankel_mulVec {R : Type*} [CommRing R] {n m N L : ℕ}
    (hLN : L ≤ N) {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    {xTilde : Fin N → Fin n → R} {uTilde : Fin N → Fin m → R}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    {x : Fin L → Fin n → R} {u : Fin L → Fin m → R} {z : Fin (N - L + 1) → R}
    (hx : Function.uncurry x = blockHankel L xTilde *ᵥ z)
    (hu : Function.uncurry u = blockHankel L uTilde *ᵥ z) :
    IsLTITrajectory A B x u := by
  have h_unroll : ∀ {d : ℕ} (wTilde : Fin N → Fin d → R) (w : Fin L → Fin d → R),
      Function.uncurry w = blockHankel L wTilde *ᵥ z →
      ∀ i : Fin L, w i = ∑ j : Fin (N - L + 1),
        z j • wTilde ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ := by
    intro d wTilde w hw i
    ext r
    have hir := congr_fun hw (i, r)
    simp only [Function.uncurry_apply_pair, mulVec, dotProduct, blockHankel_apply_of_le hLN,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] at hir ⊢
    exact hir
  intro k hk
  have hk' : k < L := Nat.lt_of_succ_lt hk
  rw [h_unroll xTilde x hx ⟨k + 1, hk⟩, h_unroll xTilde x hx ⟨k, hk'⟩,
    h_unroll uTilde u hu ⟨k, hk'⟩,
    show A *ᵥ ∑ j : Fin (N - L + 1), z j • xTilde ⟨k + j.val, by have := j.isLt; omega⟩ =
      ∑ j : Fin (N - L + 1), A *ᵥ (z j • xTilde ⟨k + j.val, by have := j.isLt; omega⟩)
      from map_sum A.mulVecLin _ _,
    show B *ᵥ ∑ j : Fin (N - L + 1), z j • uTilde ⟨k + j.val, by have := j.isLt; omega⟩ =
      ∑ j : Fin (N - L + 1), B *ᵥ (z j • uTilde ⟨k + j.val, by have := j.isLt; omega⟩)
      from map_sum B.mulVecLin _ _,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hkj : (k + j.val) + 1 < N := by have := j.isLt; omega
  have hidx : (⟨(k + 1) + j.val, by have := j.isLt; omega⟩ : Fin N) = ⟨(k + j.val) + 1, hkj⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx, htraj (k + j.val) hkj, smul_add, mulVec_smul, mulVec_smul]

private lemma eq_zero_of_transpose_mulVec_eq_zero_of_surjective {I J : Type*}
    [Fintype I] [Fintype J] {M : Matrix I J ℝ} (hsurj : Function.Surjective M.mulVec)
    {v : I → ℝ} (hv : Mᵀ *ᵥ v = 0) : v = 0 := by
  obtain ⟨z, hz⟩ := hsurj v
  have hdot : v ⬝ᵥ v = 0 := by
    calc v ⬝ᵥ v = v ⬝ᵥ (M *ᵥ z) := by rw [hz]
      _ = z ⬝ᵥ (Mᵀ *ᵥ v) := (dotProduct_transpose_mulVec M z v).symm
      _ = 0 := by rw [hv, dotProduct_zero]
  exact dotProduct_self_eq_zero.mp hdot

private lemma mulVec_surjective_of_transpose_mulVec_eq_zero {I J : Type*}
    [Fintype I] [Fintype J] {M : Matrix I J ℝ} (hker : ∀ v : I → ℝ, Mᵀ *ᵥ v = 0 → v = 0) :
    Function.Surjective M.mulVec := by
  have hinj : Function.Injective M.vecMul := fun v₁ v₂ (hv : v₁ ᵥ* M = v₂ ᵥ* M) ↦
    sub_eq_zero.mp (hker _ (by rw [mulVec_transpose, sub_vecMul, hv, sub_self]))
  exact mulVec_surjective_iff_rank_eq_card.mpr ((M.rank_eq_card_iff_vecMul_injective).mpr hinj)

private lemma forced_step_hankel_reindex {n m N L : ℕ} (hL : 1 ≤ L) (hLN : L + n ≤ N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (uTilde : Fin N → Fin m → ℝ) (ξ : Fin n → ℝ) (c : ℕ → ℝ)
    (k : Fin (N - (L + n) + 1)) (s : Fin (n + 1)) :
    c s.val * (∑ i : Fin s.val,
      ξ ⬝ᵥ ((A ^ (s.val - 1 - i.val) * B) *ᵥ
        uTilde ⟨k.val + i.val,
          Nat.lt_trans (Nat.add_lt_add_left i.isLt k.val)
            (by have := s.isLt; have := k.isLt; omega)⟩)) =
    ∑ d : Fin (L + n),
      (if d.val < s.val then c s.val • ((A ^ (s.val - 1 - d.val) * B)ᵀ *ᵥ ξ) else 0) ⬝ᵥ
        uTilde ⟨d.val + k.val, by have := d.isLt; have := k.isLt; omega⟩ := by
  let embS : Fin s.val ↪ Fin (L + n) :=
    ⟨fun i ↦ ⟨i.val, by have := i.isLt; have := s.isLt; omega⟩,
     fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
  have hembS : ∀ i, (embS i).val = i.val := fun _ ↦ rfl
  symm
  calc ∑ d : Fin (L + n),
        (if d.val < s.val then c s.val • ((A ^ (s.val - 1 - d.val) * B)ᵀ *ᵥ ξ) else 0) ⬝ᵥ
          uTilde ⟨d.val + k.val, by have := d.isLt; have := k.isLt; omega⟩
      = ∑ d ∈ Finset.univ.map embS,
          (if d.val < s.val then c s.val • ((A ^ (s.val - 1 - d.val) * B)ᵀ *ᵥ ξ) else 0) ⬝ᵥ
            uTilde ⟨d.val + k.val, by have := d.isLt; have := k.isLt; omega⟩ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ ?_
        have hd' : ¬ d.val < s.val := fun hlt ↦
          hd (Finset.mem_map.mpr ⟨⟨d.val, hlt⟩, Finset.mem_univ _, rfl⟩)
        rw [ite_eq_right hd', zero_dotProduct]
    _ = _ := by
        rw [Finset.sum_map, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (embS i).val < s.val := i.isLt
        have hidx : (⟨(embS i).val + k.val, by have := (embS i).isLt; have := k.isLt; omega⟩ :
            Fin N) = ⟨k.val + i.val, Nat.lt_trans (Nat.add_lt_add_left i.isLt k.val)
              (by have := s.isLt; have := k.isLt; omega)⟩ :=
          Fin.ext (Nat.add_comm i.val k.val)
        rw [ite_eq_left hi, hidx, hembS, smul_dotProduct, smul_eq_mul]
        congr 1
        rw [dotProduct_comm, dotProduct_transpose_mulVec]

private lemma eta_step_hankel_reindex {n m N L : ℕ} (hLN : L + n ≤ N)
    (uTilde : Fin N → Fin m → ℝ) (η : Fin L → Fin m → ℝ) (c : ℕ → ℝ)
    (k : Fin (N - (L + n) + 1)) (j : Fin L) :
    ∑ s : Fin (n + 1),
      c s.val * (η j ⬝ᵥ uTilde ⟨(k.val + s.val) + j.val,
        by have := s.isLt; have := j.isLt; have := k.isLt; omega⟩) =
    ∑ d : Fin (L + n),
      (if j.val ≤ d.val ∧ d.val - j.val ≤ n then c (d.val - j.val) • η j else 0) ⬝ᵥ
        uTilde ⟨d.val + k.val, by have := d.isLt; have := k.isLt; omega⟩ := by
  let embJ : Fin (n + 1) ↪ Fin (L + n) :=
    ⟨fun s ↦ ⟨s.val + j.val, by have := s.isLt; have := j.isLt; omega⟩,
     fun a b hab ↦ Fin.ext (by have := Fin.mk.inj hab; omega)⟩
  have hembJ : ∀ s, (embJ s).val = s.val + j.val := fun _ ↦ rfl
  symm
  calc ∑ d : Fin (L + n),
        (if j.val ≤ d.val ∧ d.val - j.val ≤ n then c (d.val - j.val) • η j else 0) ⬝ᵥ
          uTilde ⟨d.val + k.val, by have := d.isLt; have := k.isLt; omega⟩
      = ∑ d ∈ Finset.univ.map embJ,
          (if j.val ≤ d.val ∧ d.val - j.val ≤ n then c (d.val - j.val) • η j else 0) ⬝ᵥ
            uTilde ⟨d.val + k.val, by have := d.isLt; have := k.isLt; omega⟩ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ ?_
        have hd' : ¬ (j.val ≤ d.val ∧ d.val - j.val ≤ n) := by
          rintro ⟨hd1, hd2⟩
          refine hd (Finset.mem_map.mpr ⟨⟨d.val - j.val, by omega⟩, Finset.mem_univ _, ?_⟩)
          exact Fin.ext (by rw [hembJ]; dsimp; omega)
        rw [ite_eq_right hd', zero_dotProduct]
    _ = _ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs_cond : j.val ≤ (embJ s).val ∧ (embJ s).val - j.val ≤ n := by
          rw [hembJ]; have := s.isLt; omega
        have hsub : (embJ s).val - j.val = s.val := by rw [hembJ]; exact Nat.add_sub_cancel _ _
        have hidx : (⟨(embJ s).val + k.val, by have := (embJ s).isLt; have := k.isLt; omega⟩ :
            Fin N) = ⟨(k.val + s.val) + j.val,
              by have := s.isLt; have := j.isLt; have := k.isLt; omega⟩ :=
          Fin.ext (by dsimp; rw [hembJ]; omega)
        rw [ite_eq_left hs_cond, hsub, hidx, smul_dotProduct, smul_eq_mul]

private lemma cayley_hamilton_hankel_annihilation {n m N L : ℕ} (hL : 1 ≤ L) (hLN : L + n ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (ξ : Fin n → ℝ) (η : Fin L → Fin m → ℝ)
    (hker : ∀ (t : ℕ) (ht : t + L ≤ N),
      ξ ⬝ᵥ xTilde ⟨t, by omega⟩ +
        ∑ j : Fin L, η j ⬝ᵥ uTilde ⟨t + j.val, by have := j.isLt; omega⟩ = 0)
    (k : Fin (N - (L + n) + 1)) :
    let c : ℕ → ℝ := fun s ↦ A.charpoly.coeff s
    let γ₁ : Fin (L + n) → Fin m → ℝ := fun d ↦
      ∑ s : Fin (n + 1),
        if d.val < s.val then c s.val • ((A ^ (s.val - 1 - d.val) * B)ᵀ *ᵥ ξ) else 0
    let γ₂ : Fin (L + n) → Fin m → ℝ := fun d ↦
      ∑ j : Fin L,
        if j.val ≤ d.val ∧ d.val - j.val ≤ n then c (d.val - j.val) • η j else 0
    ∑ d : Fin (L + n),
      (γ₁ d + γ₂ d) ⬝ᵥ uTilde ⟨d.val + k.val, by have := d.isLt; have := k.isLt; omega⟩ = 0 := by
  intro c γ₁ γ₂
  have hkN : k.val + L + n ≤ N := by have := k.isLt; omega
  have hCH : ∑ s : Fin (n + 1),
      c s.val * (ξ ⬝ᵥ ((A ^ s.val) *ᵥ xTilde ⟨k.val, by omega⟩)) = 0 := by
    have heval := Matrix.aeval_self_charpoly A
    rw [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim, Fintype.card_fin,
      ← Fin.sum_univ_eq_sum_range] at heval
    have hzero : (∑ s : Fin (n + 1), c s.val • A ^ s.val) *ᵥ xTilde ⟨k.val, by omega⟩ = 0 := by
      change (∑ s : Fin (n + 1), A.charpoly.coeff s.val • A ^ s.val) *ᵥ _ = 0
      rw [heval, zero_mulVec]
    simpa only [Matrix.sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      dotProduct_zero] using congrArg (ξ ⬝ᵥ ·) hzero
  have hTotal : ∑ s : Fin (n + 1),
      c s.val * (ξ ⬝ᵥ xTilde ⟨k.val + s.val, by have := s.isLt; omega⟩ +
        ∑ j : Fin L, η j ⬝ᵥ uTilde ⟨(k.val + s.val) + j.val,
          by have := s.isLt; have := j.isLt; omega⟩) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      rw [hker (k.val + s.val) (by have := s.isLt; omega), mul_zero]
  have hSplit : ∑ s : Fin (n + 1),
      c s.val * (ξ ⬝ᵥ xTilde ⟨k.val + s.val, by have := s.isLt; omega⟩ +
        ∑ j : Fin L, η j ⬝ᵥ uTilde ⟨(k.val + s.val) + j.val,
          by have := s.isLt; have := j.isLt; omega⟩) =
      (∑ s : Fin (n + 1), c s.val * (ξ ⬝ᵥ ((A ^ s.val) *ᵥ xTilde ⟨k.val, by omega⟩))) +
      (∑ s : Fin (n + 1), c s.val * (∑ i : Fin s.val,
        ξ ⬝ᵥ ((A ^ (s.val - 1 - i.val) * B) *ᵥ uTilde ⟨k.val + i.val,
          Nat.lt_trans (Nat.add_lt_add_left i.isLt k.val) (by have := s.isLt; omega)⟩))) +
      (∑ s : Fin (n + 1), c s.val * (∑ j : Fin L,
        η j ⬝ᵥ uTilde ⟨(k.val + s.val) + j.val, by have := s.isLt; have := j.isLt; omega⟩)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [htraj.eq_pow_add_sum k.val s.val (by have := s.isLt; omega), dotProduct_add,
      dotProduct_sum]
    ring
  have hF : (∑ s : Fin (n + 1), c s.val * (∑ i : Fin s.val,
      ξ ⬝ᵥ ((A ^ (s.val - 1 - i.val) * B) *ᵥ uTilde ⟨k.val + i.val,
        Nat.lt_trans (Nat.add_lt_add_left i.isLt k.val) (by have := s.isLt; omega)⟩))) =
      ∑ d : Fin (L + n), γ₁ d ⬝ᵥ uTilde ⟨d.val + k.val, by have := d.isLt; omega⟩ := by
    simp_rw [forced_step_hankel_reindex hL hLN A B uTilde ξ c k]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ ↦ (sum_dotProduct _ _ _).symm
  have hE : (∑ s : Fin (n + 1), c s.val * (∑ j : Fin L,
      η j ⬝ᵥ uTilde ⟨(k.val + s.val) + j.val, by have := s.isLt; have := j.isLt; omega⟩)) =
      ∑ d : Fin (L + n), γ₂ d ⬝ᵥ uTilde ⟨d.val + k.val, by have := d.isLt; omega⟩ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [eta_step_hankel_reindex hLN uTilde η c k]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ ↦ (sum_dotProduct _ _ _).symm
  rw [hSplit, hCH, zero_add, hF, hE, ← Finset.sum_add_distrib] at hTotal
  simpa only [add_dotProduct] using hTotal

/-- Under controllability of $(A, B)$ and persistency of excitation of $\tilde{u}_N$ of order
$L + n$ ($1 \le L$), the stacked initial-state and input Hankel matrix
$\begin{bmatrix} \mathcal{P} \\ H_L(\tilde{u}_N) \end{bmatrix}$ has surjective `mulVec`. -/
theorem surjective_fromRows_initialBlockProj_blockHankel {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde) :
    Function.Surjective
      (Matrix.fromRows (initialBlockProj n L * blockHankel L xTilde)
        (blockHankel L uTilde)).mulVec := by
  have hLN_add : L + n ≤ N := hpe.2.1
  have hLN : L ≤ N := by omega
  apply mulVec_surjective_of_transpose_mulVec_eq_zero
  intro w hw
  let ξ : Fin n → ℝ := fun r ↦ w (Sum.inl r)
  let η : Fin L → Fin m → ℝ := fun j s ↦ w (Sum.inr (j, s))
  have hker : ∀ (t : ℕ) (ht : t + L ≤ N),
      ξ ⬝ᵥ xTilde ⟨t, by omega⟩ +
        ∑ j : Fin L, η j ⬝ᵥ uTilde ⟨t + j.val, by have := j.isLt; omega⟩ = 0 := by
    intro t ht
    have hcol := congr_fun hw ⟨t, by omega⟩
    simp only [Pi.zero_apply, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type,
      fromRows_apply_inl, fromRows_apply_inr, initialBlockProj_mul_apply hL,
      Fintype.sum_prod_type] at hcol
    rw [← hcol]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [blockHankel_apply_of_le hLN]
      simp only [Nat.zero_add, mul_comm]; rfl
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [blockHankel_apply_of_le hLN]
      have hidx : (⟨j.val + t, by have := j.isLt; omega⟩ : Fin N) =
          ⟨t + j.val, by have := j.isLt; omega⟩ := Fin.ext (Nat.add_comm j.val t)
      rw [hidx, mul_comm]
  let c : ℕ → ℝ := fun s ↦ A.charpoly.coeff s
  let γ₁ : Fin (L + n) → Fin m → ℝ := fun d ↦
    ∑ s : Fin (n + 1),
      if d.val < s.val then c s.val • ((A ^ (s.val - 1 - d.val) * B)ᵀ *ᵥ ξ) else 0
  let γ₂ : Fin (L + n) → Fin m → ℝ := fun d ↦
    ∑ j : Fin L,
      if j.val ≤ d.val ∧ d.val - j.val ≤ n then c (d.val - j.val) • η j else 0
  let γ : Fin (L + n) × Fin m → ℝ := fun p ↦ (γ₁ p.1 + γ₂ p.1) p.2
  have hγ_ker : (blockHankel (L + n) uTilde)ᵀ *ᵥ γ = 0 := by
    ext k
    simp only [Pi.zero_apply, mulVec, dotProduct, transpose_apply, Fintype.sum_prod_type]
    rw [← cayley_hamilton_hankel_annihilation hL hLN_add htraj ξ η hker k]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [blockHankel_apply_of_le hLN_add, mul_comm]
  have hγ_zero : γ = 0 :=
    eq_zero_of_transpose_mulVec_eq_zero_of_surjective
      ((isPersistentlyExciting_iff_surjective_mulVec.mp hpe).2.2) hγ_ker
  have hγ_sum : ∀ d : Fin (L + n), γ₁ d + γ₂ d = 0 := fun d ↦
    funext fun s ↦ congr_fun hγ_zero (d, s)
  have hlead : c n = 1 := by
    have hdeg : A.charpoly.natDegree = n := by
      rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact hdeg ▸ A.charpoly_monic.leadingCoeff
  have hη_ind : ∀ m_idx : ℕ, ∀ j : Fin L, L - 1 - j.val = m_idx → η j = 0 := by
    intro m_idx
    induction m_idx using Nat.strong_induction_on with
    | ind m_idx ih =>
      intro j hj_idx
      let d : Fin (L + n) := ⟨j.val + n, by have := j.isLt; omega⟩
      have hd0 := hγ_sum d
      have hγ₁_d : γ₁ d = 0 := Finset.sum_eq_zero fun s _ ↦
        ite_eq_right (by dsimp [d]; have := s.isLt; omega)
      have hγ₂_d : γ₂ d = η j := by
        dsimp [γ₂, d]
        rw [Fintype.sum_eq_single j]
        · rw [ite_eq_left ⟨Nat.le_add_right j.val n, by omega⟩, Nat.add_sub_cancel_left, hlead,
            one_smul]
        · intro j' hj'
          by_cases hlt : j'.val < j.val
          · exact ite_eq_right (by omega)
          · have hgt : j.val < j'.val :=
              Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun heq ↦ hj' (Fin.ext heq.symm))
            rw [ih (L - 1 - j'.val) (by have := j'.isLt; omega) j' rfl, smul_zero, ite_self]
      rw [hγ₁_d, hγ₂_d, zero_add] at hd0
      exact hd0
  have hη : ∀ j : Fin L, η j = 0 := fun j ↦ hη_ind (L - 1 - j.val) j rfl
  have hξ_step : ∀ q : ℕ, q < n → (A ^ q * B)ᵀ *ᵥ ξ = 0 := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hq
      let d : Fin (L + n) := ⟨n - 1 - q, by omega⟩
      have hd0 := hγ_sum d
      have hγ₂_d : γ₂ d = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hη j, smul_zero, ite_self]
      rw [hγ₂_d, add_zero] at hd0
      dsimp [γ₁, d] at hd0
      rw [Fin.sum_univ_castSucc] at hd0
      have hinit : (∑ s : Fin n,
          if n - 1 - q < (Fin.castSucc s).val then
            c (Fin.castSucc s).val •
              ((A ^ ((Fin.castSucc s).val - 1 - (n - 1 - q)) * B)ᵀ *ᵥ ξ)
          else 0) = 0 := Finset.sum_eq_zero fun s _ ↦ by
        rw [Fin.val_castSucc]
        by_cases hs : n - 1 - q < s.val
        · rw [ite_eq_left hs, ih (s.val - 1 - (n - 1 - q)) (by have := s.isLt; omega)
            (by have := s.isLt; omega), smul_zero]
        · exact ite_eq_right hs
      rw [hinit, zero_add, Fin.val_last, ite_eq_left (by omega),
        show n - 1 - (n - 1 - q) = q by omega, hlead, one_smul] at hd0
      exact hd0
  have hunobs : Matrix.unobservableSubmoduleUpTo Aᵀ Bᵀ (Fintype.card (Fin n)) = ⊥ :=
    Matrix.isObservable_iff_unobservableSubmoduleUpTo_card.mp
      (Matrix.isControllable_iff_isObservable_transpose.mp hctrl)
  have hξ_mem : ξ ∈ Matrix.unobservableSubmoduleUpTo Aᵀ Bᵀ (Fintype.card (Fin n)) := by
    rw [Matrix.mem_unobservableSubmoduleUpTo_iff, Fintype.card_fin]
    intro q hq
    rw [← Matrix.transpose_pow, ← Matrix.transpose_mul]
    exact hξ_step q hq
  rw [hunobs, Submodule.mem_bot] at hξ_mem
  ext p
  cases p with
  | inl r => exact congr_fun hξ_mem r
  | inr q => exact congr_fun (hη q.1) q.2

/-- Under controllability of $(A, B)$ and persistency of excitation of $\tilde{u}_N$ of order
$L + n$ ($1 \le L$), the stacked initial-state and input Hankel matrix has full row rank
$n + m L$. -/
theorem rank_fromRows_initialBlockProj_blockHankel {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde) :
    (Matrix.fromRows (initialBlockProj n L * blockHankel L xTilde)
      (blockHankel L uTilde)).rank = n + m * L := by
  have hsurj := surjective_fromRows_initialBlockProj_blockHankel hL hctrl htraj hpe
  rw [mulVec_surjective_iff_rank_eq_card] at hsurj
  simpa [Fintype.card_sum, Fintype.card_prod, mul_comm] using hsurj

/-- Under the assumptions of Willems' fundamental lemma, the initial-state data matrix
$\mathcal{P} = [I_n \;\; 0] H_L(\tilde{x}_N)$ has full row rank $n$. -/
theorem rank_initialBlockProj_mul_blockHankel {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde) :
    (initialBlockProj n L * blockHankel L xTilde).rank = n := by
  have hsurj_full := surjective_fromRows_initialBlockProj_blockHankel hL hctrl htraj hpe
  have hsurj : Function.Surjective (initialBlockProj n L * blockHankel L xTilde).mulVec := by
    intro x₀
    obtain ⟨z, hz⟩ := hsurj_full (Sum.elim x₀ 0)
    refine ⟨z, ?_⟩
    rw [fromRows_mulVec] at hz
    ext r; simpa using congr_fun hz (Sum.inl r)
  simpa using mulVec_surjective_iff_rank_eq_card.mp hsurj

/-- **Willems' fundamental lemma**: if $(A, B)$ is controllable and $(\tilde{x}_N, \tilde{u}_N)$ is
a length-$N$ trajectory of $(A, B)$ whose input $\tilde{u}_N$ is persistently exciting of order
$L + n$ ($1 \le L$), then $(x, u)$ is a length-$L$ trajectory of $(A, B)$ if and only if there
exists $z \in \mathbb{R}^{N - L + 1}$ such that $\mathrm{uncurry}\,x = H_L(\tilde{x}_N) z$ and
$\mathrm{uncurry}\,u = H_L(\tilde{u}_N) z$. -/
theorem willems_fundamental_lemma {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde)
    (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) :
    IsLTITrajectory A B x u ↔
      ∃ z : Fin (N - L + 1) → ℝ,
        Function.uncurry x = blockHankel L xTilde *ᵥ z ∧
        Function.uncurry u = blockHankel L uTilde *ᵥ z := by
  have hLN : L ≤ N := by have := hpe.2.1; omega
  constructor
  · intro hxutraj
    obtain ⟨z, hz⟩ := surjective_fromRows_initialBlockProj_blockHankel hL hctrl htraj hpe
      (Sum.elim (x ⟨0, hL⟩) (Function.uncurry u))
    rw [fromRows_mulVec] at hz
    have hz_init : (initialBlockProj n L * blockHankel L xTilde) *ᵥ z = x ⟨0, hL⟩ := by
      ext r; simpa using congr_fun hz (Sum.inl r)
    have hz_u : blockHankel L uTilde *ᵥ z = Function.uncurry u := by
      ext p; simpa using congr_fun hz (Sum.inr p)
    let x' : Fin L → Fin n → ℝ := Function.curry (blockHankel L xTilde *ᵥ z)
    have hx'_uncurry : Function.uncurry x' = blockHankel L xTilde *ᵥ z :=
      Function.uncurry_curry _
    have hx'traj : IsLTITrajectory A B x' u :=
      isLTITrajectory_of_blockHankel_mulVec hLN htraj hx'_uncurry hz_u.symm
    have hx₀ : x ⟨0, hL⟩ = x' ⟨0, hL⟩ := by
      rw [← hz_init, initialBlockProj_mul_blockHankel_mulVec hL]; rfl
    have hxx' : x = x' := eq_of_isLTITrajectory hxutraj hx'traj hL hx₀ rfl
    exact ⟨z, hxx' ▸ hx'_uncurry, hz_u.symm⟩
  · rintro ⟨z, hx, hu⟩
    exact isLTITrajectory_of_blockHankel_mulVec hLN htraj hx hu

end WillemsFundamentalLemma

/-! ### 2. Concrete shift-register witnesses and hypothesis sharpness -/

section ShiftWitnesses

/-- State transition matrix $A = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$ of the controllable
$2$-state shift-register LTI system. -/
def shiftControllableA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional characterization of `shiftControllableA`. -/
theorem shiftControllableA_def :
    shiftControllableA = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0 := rfl

@[simp, grind =]
lemma shiftControllableA_apply (i j : Fin 2) :
    shiftControllableA i j = if i = 1 ∧ j = 0 then 1 else 0 := rfl

/-- Input matrix $B = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$ of the controllable $2$-state
shift-register LTI system. -/
def shiftControllableB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional characterization of `shiftControllableB`. -/
theorem shiftControllableB_def :
    shiftControllableB = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := rfl

@[simp, grind =]
lemma shiftControllableB_apply (i : Fin 2) (j : Fin 1) :
    shiftControllableB i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- Length-$7$ impulse input sequence $\tilde{u}$ with $\tilde{u}_3 = 1$ and $0$ elsewhere, which
is persistently exciting of order $4$. -/
def shiftDataU : Fin 7 → Fin 1 → ℝ :=
  fun k j ↦ if k.val = 3 ∧ j = 0 then 1 else 0

/-- Definitional characterization of `shiftDataU`. -/
theorem shiftDataU_def : shiftDataU = fun k j ↦ if k.val = 3 ∧ j = 0 then 1 else 0 := rfl

@[simp, grind =]
lemma shiftDataU_apply (k : Fin 7) (j : Fin 1) :
    shiftDataU k j = if k.val = 3 ∧ j = 0 then 1 else 0 := rfl

/-- Length-$7$ state trajectory $\tilde{x}$ of `(shiftControllableA, shiftControllableB)` driven
from $\tilde{x}_0 = 0$ by `shiftDataU`. -/
def shiftDataX : Fin 7 → Fin 2 → ℝ :=
  fun k i ↦ if (k.val = 4 ∧ i = 0) ∨ (k.val = 5 ∧ i = 1) then 1 else 0

/-- Definitional characterization of `shiftDataX`. -/
theorem shiftDataX_def :
    shiftDataX = fun k i ↦ if (k.val = 4 ∧ i = 0) ∨ (k.val = 5 ∧ i = 1) then 1 else 0 := rfl

@[simp, grind =]
lemma shiftDataX_apply (k : Fin 7) (i : Fin 2) :
    shiftDataX k i = if (k.val = 4 ∧ i = 0) ∨ (k.val = 5 ∧ i = 1) then 1 else 0 := rfl

/-- The $2$-state shift-register pair `(shiftControllableA, shiftControllableB)` is controllable. -/
theorem isControllable_shiftControllable :
    Matrix.IsControllable shiftControllableA shiftControllableB := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro y
  have h0 : (shiftControllableB *ᵥ fun _ ↦ y 0) ∈
      Matrix.reachableSubmodule shiftControllableA shiftControllableB :=
    Matrix.mulVec_mem_reachableSubmodule _ _ _
  have h1 : ((shiftControllableA ^ 1 * shiftControllableB) *ᵥ fun _ ↦ y 1) ∈
      Matrix.reachableSubmodule shiftControllableA shiftControllableB :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 _
  have hy : y = (shiftControllableB *ᵥ fun _ ↦ y 0) +
      ((shiftControllableA ^ 1 * shiftControllableB) *ᵥ fun _ ↦ y 1) := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hy]
  exact add_mem h0 h1

/-- The concrete length-$7$ data pair `(shiftDataX, shiftDataU)` is an LTI trajectory of
`(shiftControllableA, shiftControllableB)`. -/
theorem isLTITrajectory_shiftData :
    IsLTITrajectory shiftControllableA shiftControllableB shiftDataX shiftDataU := by
  intro k hk
  ext i
  have hk6 : k < 6 := by omega
  interval_cases k <;> fin_cases i <;> simp [mulVec, dotProduct]

/-- The impulse input sequence `shiftDataU` of length $7$ is persistently exciting of order $4$. -/
theorem isPersistentlyExciting_shiftDataU :
    IsPersistentlyExciting 4 shiftDataU := by
  rw [isPersistentlyExciting_iff_surjective_mulVec]
  refine ⟨by omega, by omega, fun y ↦ ⟨fun j ↦ y (⟨3 - j.val, by have := j.isLt; omega⟩, 0), ?_⟩⟩
  ext ⟨i, r⟩
  fin_cases r
  rw [mulVec, dotProduct, Fintype.sum_eq_single ⟨3 - i.val, by have := i.isLt; omega⟩]
  · rw [blockHankel_apply_of_le (by omega : 4 ≤ 7)]
    have hsum : i.val + (3 - i.val) = 3 := by have := i.isLt; omega
    have hsub : (⟨3 - (3 - i.val), by have := i.isLt; omega⟩ : Fin 4) = i :=
      Fin.ext (by dsimp; have := i.isLt; omega)
    simp [hsum, hsub]
  · intro j hj
    rw [blockHankel_apply_of_le (by omega : 4 ≤ 7)]
    have hne : i.val + j.val ≠ 3 := fun heq ↦ hj (Fin.ext (by dsimp; omega))
    simp [hne]

/-- Concrete instantiation of Willems' fundamental lemma at horizon $L = 2$ on the $2$-state
shift-register system `(shiftControllableA, shiftControllableB)` and length-$7$ data trajectory
`(shiftDataX, shiftDataU)`. -/
theorem willems_shiftData_two (x : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → Fin 1 → ℝ) :
    IsLTITrajectory shiftControllableA shiftControllableB x u ↔
      ∃ z : Fin 6 → ℝ,
        Function.uncurry x = blockHankel 2 shiftDataX *ᵥ z ∧
        Function.uncurry u = blockHankel 2 shiftDataU *ᵥ z :=
  willems_fundamental_lemma (by omega : 1 ≤ 2) isControllable_shiftControllable
    isLTITrajectory_shiftData isPersistentlyExciting_shiftDataU x u

/-- **Sharpness of controllability in Willems' fundamental lemma**: there exist an uncontrollable
$2$-state single-input system $(A, B)$, a length-$7$ trajectory $(\tilde{x}_7, \tilde{u}_7)$ whose
input is persistently exciting of order $L + n = 4$ ($L = 2$), and a length-$2$ trajectory $(x, u)$
that does not lie in the column space of the block Hankel data matrices. -/
theorem exists_not_willems_without_controllable :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (xTilde : Fin 7 → Fin 2 → ℝ) (uTilde : Fin 7 → Fin 1 → ℝ)
      (x : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → Fin 1 → ℝ),
      ¬ Matrix.IsControllable A B ∧
      IsLTITrajectory A B xTilde uTilde ∧
      IsPersistentlyExciting (2 + 2) uTilde ∧
      IsLTITrajectory A B x u ∧
      ¬ ∃ z : Fin (7 - 2 + 1) → ℝ,
          Function.uncurry x = blockHankel 2 xTilde *ᵥ z ∧
          Function.uncurry u = blockHankel 2 uTilde *ᵥ z := by
  let xTilde : Fin 7 → Fin 2 → ℝ := fun k i ↦ if k.val = 4 ∧ i = 0 then 1 else 0
  let x : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k.val = 0 ∧ i = 1 then 1 else 0
  refine ⟨0, shiftControllableB, xTilde, shiftDataU, x, 0, ?_, ?_,
    isPersistentlyExciting_shiftDataU, ?_, ?_⟩
  · intro hctrl
    obtain ⟨N, uSeq, huSeq⟩ :=
      (Matrix.isControllable_iff_forall_exists_control_zero.mp hctrl)
        (fun i ↦ if i = 1 then 1 else 0)
    have hval := congr_fun huSeq 1
    cases N with
    | zero => simp at hval
    | succ N => rw [Matrix.controlTrajectory_succ] at hval; simp [mulVec, dotProduct] at hval
  · intro k hk
    ext i
    have hk6 : k < 6 := by omega
    interval_cases k <;> fin_cases i <;> simp [xTilde, mulVec, dotProduct]
  · intro k hk
    ext i
    have hk0 : k = 0 := by omega
    subst hk0
    fin_cases i <;> simp [x]
  · rintro ⟨z, hx, _⟩
    have h01 := congr_fun hx (0, 1)
    have hzero : (blockHankel 2 xTilde *ᵥ z) (0, 1) = 0 := by
      rw [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [blockHankel_apply_of_le (by omega : 2 ≤ 7)]
      simp [xTilde]
    rw [hzero] at h01
    simp [x] at h01

/-- **Sharpness of persistency-of-excitation order $L + n$ in Willems' fundamental lemma**: on the
controllable $2$-state shift-register system ($n = 2, m = 1$) at horizon $L = 2$, there exist a
length-$5$ data trajectory $(\tilde{x}_5, \tilde{u}_5)$ whose input is persistently exciting of
order $L + n - 1 = 3$ and a length-$2$ trajectory $(x, u)$ that cannot be represented via the
block Hankel data matrices. -/
theorem exists_not_willems_of_pe_pred :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (xTilde : Fin 5 → Fin 2 → ℝ) (uTilde : Fin 5 → Fin 1 → ℝ)
      (x : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → Fin 1 → ℝ),
      Matrix.IsControllable A B ∧
      IsLTITrajectory A B xTilde uTilde ∧
      IsPersistentlyExciting (2 + 2 - 1) uTilde ∧
      IsLTITrajectory A B x u ∧
      ¬ ∃ z : Fin (5 - 2 + 1) → ℝ,
          Function.uncurry x = blockHankel 2 xTilde *ᵥ z ∧
          Function.uncurry u = blockHankel 2 uTilde *ᵥ z := by
  let uTilde : Fin 5 → Fin 1 → ℝ := fun k j ↦ if k.val = 2 ∧ j = 0 then 1 else 0
  let xTilde : Fin 5 → Fin 2 → ℝ :=
    fun k i ↦ if (k.val = 3 ∧ i = 0) ∨ (k.val = 4 ∧ i = 1) then 1 else 0
  let x : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k.val = 0 ∧ i = 1 then 1 else 0
  refine ⟨shiftControllableA, shiftControllableB, xTilde, uTilde, x, 0,
    isControllable_shiftControllable, ?_, ?_, ?_, ?_⟩
  · intro k hk
    ext i
    have hk4 : k < 4 := by omega
    interval_cases k <;> fin_cases i <;> simp [xTilde, uTilde, mulVec, dotProduct]
  · rw [show 2 + 2 - 1 = 3 by rfl, isPersistentlyExciting_iff_surjective_mulVec]
    refine ⟨by omega, by omega, fun y ↦ ⟨fun j ↦ y (⟨2 - j.val, by have := j.isLt; omega⟩, 0), ?_⟩⟩
    ext ⟨i, r⟩
    fin_cases r
    rw [mulVec, dotProduct, Fintype.sum_eq_single ⟨2 - i.val, by have := i.isLt; omega⟩]
    · rw [blockHankel_apply_of_le (by omega : 3 ≤ 5)]
      have hsum : i.val + (2 - i.val) = 2 := by have := i.isLt; omega
      have hsub : (⟨2 - (2 - i.val), by have := i.isLt; omega⟩ : Fin 3) = i :=
        Fin.ext (by dsimp; have := i.isLt; omega)
      simp [uTilde, hsum, hsub]
    · intro j hj
      rw [blockHankel_apply_of_le (by omega : 3 ≤ 5)]
      have hne : i.val + j.val ≠ 2 := fun heq ↦ hj (Fin.ext (by dsimp; omega))
      simp [uTilde, hne]
  · intro k hk
    ext i
    have hk0 : k = 0 := by omega
    subst hk0
    fin_cases i <;> simp [x, mulVec, dotProduct]
  · rintro ⟨z, hx, _⟩
    have h01 := congr_fun hx (0, 1)
    have hzero : (blockHankel 2 xTilde *ᵥ z) (0, 1) = 0 := by
      rw [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [blockHankel_apply_of_le (by omega : 2 ≤ 5)]
      have hne4 : j.val ≠ 4 := by have := j.isLt; omega
      simp [xTilde, hne4]
    rw [hzero] at h01
    simp [x] at h01

end ShiftWitnesses

end Papers.arxiv_2402_13090
