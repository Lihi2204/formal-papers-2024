module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zongbo Bao, Philippe van Dordrecht, Jonas
   Helsen, "Tolerant testing of stabilizer states with a polynomial gap via a generalized
   uncertainty relation", arXiv:2410.21811, https://arxiv.org/abs/2410.21811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21811.LovaszTheta
public import Papers.arxiv_2410_21811.SymplecticGraph
public import Papers.arxiv_2410_21811.SymplecticSubspaces
public import Papers.arxiv_2410_21811.WeylOperators

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Generalized Uncertainty Relation via Lovász Theta

This module formalizes Section 3 and Lemma 20 (`lemma:ur-final`) of arXiv:2410.21811:
the anti-commutation graph `Γ_A` of a set of Weyl operators, the normalized Hamiltonian
extremal quantity `Ψ₀(A)` (`main.tex:534`), finite-dimensional anti-commutation matrix
representations `AnticommRep Γ` and `Ψ(Γ)` (Definition 4.6 of Hastings–O'Donnell 2022,
`main.tex:577-588`), Proposition 4.8 of Hastings–O'Donnell (`Ψ(Γ) ≤ ϑ(Γ)`, `main.tex:591-595`),
the generalized uncertainty relation (`lem:gen_unc`, `main.tex:599-606`), the folklore
anti-commuting uncertainty relation (`fact:ur0`, `main.tex:520-525`), and the subspace
uncertainty bound (`lemma:ur-final`, `main.tex:641-649`).

## Main definitions

* `Papers.arxiv_2410_21811.anticommGraph`: anti-commutation graph `Γ_A` on a finite set `A`
  of Weyl operators (`sympInner x y = 1`).
* `Papers.arxiv_2410_21811.subspaceAnticommGraph`: anti-commutation graph `Γ_V` on a subspace
  `V ≤ 𝔽₂^{2n}`.
* `Papers.arxiv_2410_21811.weylHamiltonianOp`: linear combination `H_A(a) |ψ⟩ = ∑ a_x W_x |ψ⟩`.
* `Papers.arxiv_2410_21811.psi0`: `Ψ₀(A) = sup_{‖a‖₂ = 1, ‖ψ‖ = 1} ‖H_A(a) |ψ⟩‖²`.
* `Papers.arxiv_2410_21811.AnticommRep`: finite-dimensional Hermitian involutory matrix
  representation of the anti-commutation relations of a simple graph `Γ`.
* `Papers.arxiv_2410_21811.psi`: `Ψ(Γ)` maximizing `‖(∑ a_v χ_v) |ψ⟩‖²` over all
  representations `χ ∈ AnticommRep Γ`, unit vectors `a`, and unit states `|ψ⟩`.

## Main results

* `Papers.arxiv_2410_21811.sum_weylExp_sq_le_psi0` (`lemma:ur-obversation`, `main.tex:543-549`)
* `Papers.arxiv_2410_21811.psi0_le_psi` (`main.tex:589`)
* `Papers.arxiv_2410_21811.psi_le_lovaszThetaSDP` (`prop:HOprop`, `main.tex:591-595`)
* `Papers.arxiv_2410_21811.generalized_uncertainty_relation` (`lem:gen_unc`, `main.tex:599-606`)
* `Papers.arxiv_2410_21811.anticommuting_uncertainty_relation` (`fact:ur0`, `main.tex:520-525`)
* `Papers.arxiv_2410_21811.lovaszThetaSDP_subspaceAnticommGraph_le` &
  `Papers.arxiv_2410_21811.subspace_uncertainty_bound` (`lemma:ur-final`, `main.tex:641-649`)
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Finset ComplexOrder

namespace Papers.arxiv_2410_21811

section AnticommGraphAndReps

/-- Anti-commutation graph `Γ_A` of a finite set `A ⊆ 𝔽₂^{2n}` of Weyl operators (`main.tex:526`):
two operators `W_x, W_y` are adjacent iff they anti-commute (`sympInner x y = 1`). -/
@[expose] def anticommGraph {n : ℕ} (A : Finset (PhaseSpace n)) : SimpleGraph A where
  Adj x y := sympInner x.1 y.1 = 1
  symm := ⟨fun _ _ h ↦ by rwa [sympInner_comm]⟩
  loopless := ⟨fun x h ↦ by simp [sympInner_self] at h⟩

/-- Anti-commutation graph `Γ_V` on a subspace `V ≤ 𝔽₂^{2n}`. -/
@[expose] def subspaceAnticommGraph {n : ℕ} (V : Submodule (ZMod 2) (PhaseSpace n)) :
    SimpleGraph V where
  Adj x y := sympInner x.1 y.1 = 1
  symm := ⟨fun _ _ h ↦ by rwa [sympInner_comm]⟩
  loopless := ⟨fun x h ↦ by simp [sympInner_self] at h⟩

/-- Action of the linear combination Hamiltonian `H_A(a) = ∑_{x ∈ A} a_x W_x` on `|ψ⟩`. -/
@[expose] def weylHamiltonianOp {n : ℕ} (A : Finset (PhaseSpace n)) (a : A → ℝ)
    (ψ : QubitState n) : QubitState n :=
  ∑ x : A, (a x : ℂ) • weylAction x.1 ψ

/-- The extremal squared operator norm `Ψ₀(A) = sup_{‖a‖₂ = 1} ‖H_A(a)^2‖` (`main.tex:534`),
equivalently `sup_{‖a‖₂ = 1, ‖ψ‖ = 1} ‖H_A(a) |ψ⟩‖²` since `H_A(a)` is Hermitian. -/
def psi0 {n : ℕ} (A : Finset (PhaseSpace n)) : ℝ :=
  sSup { r : ℝ | ∃ (a : A → ℝ) (ψ : QubitState n),
    (∑ x : A, (a x) ^ 2) = 1 ∧ ‖ψ‖ = 1 ∧ r = ‖weylHamiltonianOp A a ψ‖ ^ 2 }

/-- A finite-dimensional Hermitian involutory matrix representation `χ ∈ ℭ(Γ)` of the
anti-commutation relations encoded by a simple graph `Γ` (`main.tex:577-589`, Hastings–O'Donnell
2022 Section 2.6 & Definition 4.6). -/
structure AnticommRep {V : Type*} (Γ : SimpleGraph V) where
  /-- Hilbert-space dimension `d > 0` of the matrix representation. -/
  dim : ℕ
  dim_pos : 0 < dim
  /-- Family of `d × d` Hermitian involutory matrices `χ_v` indexed by vertices `v : V`. -/
  op : V → Matrix (Fin dim) (Fin dim) ℂ
  isHermitian : ∀ v, (op v).IsHermitian
  sq_eq_one : ∀ v, op v * op v = 1
  anticomm : ∀ u v, Γ.Adj u v → op u * op v + op v * op u = 0

/-- Action of `l = ∑_{v} a_v χ_v` on a state `|ψ⟩ ∈ ℂ^d` in a representation `R : AnticommRep Γ`. -/
@[expose] def repHamiltonianOp {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    (R : AnticommRep Γ) (a : V → ℝ) (ψ : EuclideanSpace ℂ (Fin R.dim)) :
    EuclideanSpace ℂ (Fin R.dim) :=
  ∑ v : V, (a v : ℂ) • WithLp.toLp 2 (R.op v *ᵥ ψ.ofLp)

/-- Extremal value `Ψ(Γ)` over all finite-dimensional anti-commutation representations of `Γ`
(Definition 4.6 of Hastings–O'Donnell 2022, `main.tex:577-588`). -/
def psi {V : Type*} [Fintype V] (Γ : SimpleGraph V) : ℝ :=
  sSup { r : ℝ | ∃ (R : AnticommRep Γ) (a : V → ℝ) (ψ : EuclideanSpace ℂ (Fin R.dim)),
    (∑ v : V, (a v) ^ 2) = 1 ∧ ‖ψ‖ = 1 ∧ r = ‖repHamiltonianOp R a ψ‖ ^ 2 }

private lemma reindex_mul_eq {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv e (fun k ↦ A (e.symm i) k * B k (e.symm j))
    (fun k ↦ A (e.symm i) (e.symm k) * B (e.symm k) (e.symm j)) fun k ↦ by simp

private lemma reindex_one_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : Matrix.reindex e e (1 : Matrix α α ℂ) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma reindex_add_eq {α β : Type*} (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A + B) = Matrix.reindex e e A + Matrix.reindex e e B := by
  ext i j
  simp [Matrix.reindex_apply]

private lemma reindex_zero_eq {α β : Type*} (e : α ≃ β) :
    Matrix.reindex e e (0 : Matrix α α ℂ) = 0 := by
  ext i j
  simp [Matrix.reindex_apply]

/-- Helper: reindexing `weylMatrix` via `e : (Fin n → ZMod 2) ≃ Fin (2^n)` yields an explicit
`AnticommRep (anticommGraph A)`. -/
def weylAnticommRep {n : ℕ} (A : Finset (PhaseSpace n)) :
    AnticommRep (anticommGraph A) := by
  let e : (Fin n → ZMod 2) ≃ Fin (2 ^ n) :=
    (Fintype.equivFin (Fin n → ZMod 2)).trans
      (finCongr (by simp [ZMod.card]))
  refine
    { dim := 2 ^ n
      dim_pos := pow_pos (by norm_num) n
      op := fun x ↦ Matrix.reindex e e (weylMatrix x.1)
      isHermitian := fun x ↦ ?_
      sq_eq_one := fun x ↦ ?_
      anticomm := fun x y hxy ↦ ?_ }
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex, (weylMatrix_isHermitian x.1).eq]
  · rw [← reindex_mul_eq, weylMatrix_mul_self, reindex_one_eq]
  · rw [← reindex_mul_eq, ← reindex_mul_eq, ← reindex_add_eq]
    have hcomm := weylMatrix_mul_comm_symplectic x.1 y.1
    have h1 : sympInner x.1 y.1 = 1 := hxy
    rw [h1, ZMod.val_one, pow_one, neg_one_smul] at hcomm
    rw [hcomm, neg_add_cancel, reindex_zero_eq]

/-- Every finite simple graph `Γ` admits a concrete finite-dimensional `AnticommRep Γ` built from
multi-qubit Weyl operators (one qubit per edge of `Γ`, placing `X` on the lower endpoint and `Z`
on the higher endpoint). -/
theorem nonempty_anticommRep {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    Nonempty (AnticommRep Γ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let edges : Finset (Fin (Fintype.card V) × Fin (Fintype.card V)) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ Γ.Adj (eV.symm p.1) (eV.symm p.2)
  let m : ℕ := edges.card
  let eE : Fin m ≃ { p // p ∈ edges } := (Fintype.equivFinOfCardEq (Fintype.card_coe edges)).symm
  let xOf : V → PhaseSpace m := fun v ↦
    (fun idx ↦ if eV v = (eE idx).1.1 then 1 else 0,
     fun idx ↦ if eV v = (eE idx).1.2 then 1 else 0)
  have hsymp : ∀ u v : V, sympInner (xOf u) (xOf v) = if Γ.Adj u v then 1 else 0 := by
    intro u v
    by_cases huv : Γ.Adj u v
    · simp only [huv, ↓reduceIte]
      have hne : eV u ≠ eV v := fun h ↦ Γ.loopless.irrefl u ((eV.injective h) ▸ huv)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (eV u, eV v) ∈ edges := by
          simp [edges, hlt, huv]
        let idx₀ : Fin m := eE.symm ⟨(eV u, eV v), hmem⟩
        have hidx₀ : (eE idx₀).1 = (eV u, eV v) := by simp [idx₀]
        simp only [sympInner_eq_sum]
        have hS1 : (∑ i : Fin m, (xOf u).1 i * (xOf v).2 i) = 1 := by
          rw [Finset.sum_eq_single idx₀]
          · simp [xOf, hidx₀]
          · intro idx _ hne_idx
            have hpne : (eE idx).1 ≠ (eV u, eV v) := fun h ↦ hne_idx (by
              apply eE.injective; exact Subtype.ext (h.trans hidx₀.symm))
            have h1 : ¬ (eV u = (eE idx).1.1 ∧ eV v = (eE idx).1.2) := fun ⟨h1, h2⟩ ↦
              hpne (Prod.ext h1.symm h2.symm)
            by_cases hu1 : eV u = (eE idx).1.1 <;> by_cases hv2 : eV v = (eE idx).1.2 <;>
              simp_all [xOf]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hS2 : (∑ i : Fin m, (xOf u).2 i * (xOf v).1 i) = 0 := by
          refine Finset.sum_eq_zero fun idx _ ↦ ?_
          have hlt_idx : (eE idx).1.1 < (eE idx).1.2 :=
            (Finset.mem_filter.mp (eE idx).2).2.1
          have h2 : ¬ (eV u = (eE idx).1.2 ∧ eV v = (eE idx).1.1) := fun ⟨h1, h2⟩ ↦
            not_lt.mpr hlt.le (h2 ▸ h1 ▸ hlt_idx)
          by_cases hu2 : eV u = (eE idx).1.2 <;> by_cases hv1 : eV v = (eE idx).1.1 <;>
            simp_all [xOf]
        rw [hS1, hS2, add_zero]
      · have hmem : (eV v, eV u) ∈ edges := by
          simp [edges, hgt, huv.symm]
        let idx₀ : Fin m := eE.symm ⟨(eV v, eV u), hmem⟩
        have hidx₀ : (eE idx₀).1 = (eV v, eV u) := by simp [idx₀]
        simp only [sympInner_eq_sum]
        have hS1 : (∑ i : Fin m, (xOf u).1 i * (xOf v).2 i) = 0 := by
          refine Finset.sum_eq_zero fun idx _ ↦ ?_
          have hlt_idx : (eE idx).1.1 < (eE idx).1.2 :=
            (Finset.mem_filter.mp (eE idx).2).2.1
          have h2 : ¬ (eV u = (eE idx).1.1 ∧ eV v = (eE idx).1.2) := fun ⟨h1, h2⟩ ↦
            not_lt.mpr hgt.le (h1 ▸ h2 ▸ hlt_idx)
          by_cases hu1 : eV u = (eE idx).1.1 <;> by_cases hv2 : eV v = (eE idx).1.2 <;>
            simp_all [xOf]
        have hS2 : (∑ i : Fin m, (xOf u).2 i * (xOf v).1 i) = 1 := by
          rw [Finset.sum_eq_single idx₀]
          · simp [xOf, hidx₀]
          · intro idx _ hne_idx
            have hpne : (eE idx).1 ≠ (eV v, eV u) := fun h ↦ hne_idx (by
              apply eE.injective; exact Subtype.ext (h.trans hidx₀.symm))
            have h1 : ¬ (eV u = (eE idx).1.2 ∧ eV v = (eE idx).1.1) := fun ⟨h1, h2⟩ ↦
              hpne (Prod.ext h2.symm h1.symm)
            by_cases hu2 : eV u = (eE idx).1.2 <;> by_cases hv1 : eV v = (eE idx).1.1 <;>
              simp_all [xOf]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hS1, hS2, zero_add]
    · simp only [huv, ↓reduceIte, sympInner_eq_sum]
      have hS1 : (∑ i : Fin m, (xOf u).1 i * (xOf v).2 i) = 0 := by
        refine Finset.sum_eq_zero fun idx _ ↦ ?_
        have hadj : Γ.Adj (eV.symm (eE idx).1.1) (eV.symm (eE idx).1.2) :=
          (Finset.mem_filter.mp (eE idx).2).2.2
        have h1 : ¬ (eV u = (eE idx).1.1 ∧ eV v = (eE idx).1.2) := fun ⟨hu, hv⟩ ↦ huv (by
          simpa [← hu, ← hv] using hadj)
        by_cases hu1 : eV u = (eE idx).1.1 <;> by_cases hv2 : eV v = (eE idx).1.2 <;>
          simp_all [xOf]
      have hS2 : (∑ i : Fin m, (xOf u).2 i * (xOf v).1 i) = 0 := by
        refine Finset.sum_eq_zero fun idx _ ↦ ?_
        have hadj : Γ.Adj (eV.symm (eE idx).1.1) (eV.symm (eE idx).1.2) :=
          (Finset.mem_filter.mp (eE idx).2).2.2
        have h2 : ¬ (eV u = (eE idx).1.2 ∧ eV v = (eE idx).1.1) := fun ⟨hu, hv⟩ ↦ huv (by
          simpa [← hu, ← hv] using hadj.symm)
        by_cases hu2 : eV u = (eE idx).1.2 <;> by_cases hv1 : eV v = (eE idx).1.1 <;>
          simp_all [xOf]
      rw [hS1, hS2, add_zero]
  let eQ : (Fin m → ZMod 2) ≃ Fin (2 ^ m) :=
    (Fintype.equivFin (Fin m → ZMod 2)).trans
      (finCongr (by simp [ZMod.card]))
  refine ⟨{ dim := 2 ^ m
            dim_pos := pow_pos (by norm_num) m
            op := fun v ↦ Matrix.reindex eQ eQ (weylMatrix (xOf v))
            isHermitian := fun v ↦ by
              rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex, (weylMatrix_isHermitian _).eq]
            sq_eq_one := fun v ↦ by
              rw [← reindex_mul_eq, weylMatrix_mul_self, reindex_one_eq]
            anticomm := fun u v huv ↦ by
              rw [← reindex_mul_eq, ← reindex_mul_eq, ← reindex_add_eq]
              have hcomm := weylMatrix_mul_comm_symplectic (xOf u) (xOf v)
              simp only [hsymp u v, huv, ↓reduceIte, ZMod.val_one, pow_one, neg_one_smul] at hcomm
              rw [hcomm, neg_add_cancel, reindex_zero_eq] }⟩

end AnticommGraphAndReps

section UncertaintyBounds

private lemma inner_mulVec_hermitian {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (ψ : EuclideanSpace ℂ (Fin d)) :
    ⟪WithLp.toLp 2 (A *ᵥ ψ.ofLp), WithLp.toLp 2 (B *ᵥ ψ.ofLp)⟫_ℂ =
      ⟪ψ, WithLp.toLp 2 ((A * B) *ᵥ ψ.ofLp)⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.star_mulVec, hA.eq]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]

private theorem repHamiltonianOp_norm_sq_le_card {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    (R : AnticommRep Γ) (a : V → ℝ) (ψ : EuclideanSpace ℂ (Fin R.dim))
    (ha : (∑ v : V, (a v) ^ 2) = 1) (hψ : ‖ψ‖ = 1) :
    ‖repHamiltonianOp R a ψ‖ ^ 2 ≤ (Fintype.card V : ℝ) := by
  have hnorm_v : ∀ v : V, ‖WithLp.toLp 2 (R.op v *ᵥ ψ.ofLp)‖ = 1 := fun v ↦ by
    have hsq : ‖WithLp.toLp 2 (R.op v *ᵥ ψ.ofLp)‖ ^ 2 = 1 := by
      have hC : ((‖WithLp.toLp 2 (R.op v *ᵥ ψ.ofLp)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        have h1 : ⟪WithLp.toLp 2 (R.op v *ᵥ ψ.ofLp), WithLp.toLp 2 (R.op v *ᵥ ψ.ofLp)⟫_ℂ =
            ((‖WithLp.toLp 2 (R.op v *ᵥ ψ.ofLp)‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal]
          push_cast; rfl
        rw [← h1, inner_mulVec_hermitian (R.isHermitian v), R.sq_eq_one v, Matrix.one_mulVec]
        change ⟪ψ, ψ⟫_ℂ = 1
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ, RCLike.ofReal_eq_complex_ofReal]
        norm_num
      exact_mod_cast hC
    nlinarith [norm_nonneg (WithLp.toLp 2 (R.op v *ᵥ ψ.ofLp))]
  have htri : ‖repHamiltonianOp R a ψ‖ ≤ ∑ v : V, |a v| := by
    calc ‖repHamiltonianOp R a ψ‖
        ≤ ∑ v : V, ‖(a v : ℂ) • WithLp.toLp 2 (R.op v *ᵥ ψ.ofLp)‖ := norm_sum_le _ _
      _ = ∑ v : V, |a v| := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hnorm_v v, mul_one]
  have hcs : (∑ v : V, |a v|) ^ 2 ≤ (Fintype.card V : ℝ) * (∑ v : V, (a v) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ ↦ (1 : ℝ))
      (fun v ↦ |a v|)
    simpa [one_mul, sq_abs] using h
  rw [ha, mul_one] at hcs
  calc ‖repHamiltonianOp R a ψ‖ ^ 2
      ≤ (∑ v : V, |a v|) ^ 2 := by nlinarith [norm_nonneg (repHamiltonianOp R a ψ)]
    _ ≤ (Fintype.card V : ℝ) := hcs

private theorem psi0_bddAbove {n : ℕ} (A : Finset (PhaseSpace n)) :
    BddAbove { r : ℝ | ∃ (a : A → ℝ) (ψ : QubitState n),
      (∑ x : A, (a x) ^ 2) = 1 ∧ ‖ψ‖ = 1 ∧ r = ‖weylHamiltonianOp A a ψ‖ ^ 2 } := by
  refine ⟨(A.card : ℝ), ?_⟩
  rintro r ⟨a, ψ, ha, hψ, rfl⟩
  have htri : ‖weylHamiltonianOp A a ψ‖ ≤ ∑ x : A, |a x| := by
    calc ‖weylHamiltonianOp A a ψ‖
        ≤ ∑ x : A, ‖(a x : ℂ) • weylAction x.1 ψ‖ := norm_sum_le _ _
      _ = ∑ x : A, |a x| := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_weylAction, hψ, mul_one]
  have hcs : (∑ x : A, |a x|) ^ 2 ≤ (A.card : ℝ) * (∑ x : A, (a x) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A) (fun _ ↦ (1 : ℝ))
      (fun x ↦ |a x|)
    simpa [one_mul, sq_abs] using h
  rw [ha, mul_one] at hcs
  nlinarith [norm_nonneg (weylHamiltonianOp A a ψ)]

private theorem psi_bddAbove {V : Type*} [Fintype V] (Γ : SimpleGraph V) :
    BddAbove { r : ℝ | ∃ (R : AnticommRep Γ) (a : V → ℝ) (ψ : EuclideanSpace ℂ (Fin R.dim)),
      (∑ v : V, (a v) ^ 2) = 1 ∧ ‖ψ‖ = 1 ∧ r = ‖repHamiltonianOp R a ψ‖ ^ 2 } := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro r ⟨R, a, ψ, ha, hψ, rfl⟩
  exact repHamiltonianOp_norm_sq_le_card R a ψ ha hψ

/-- **Lemma 15 (`lemma:ur-obversation`, `main.tex:543-549`)**: for any finite set `A ⊆ 𝔽₂^{2n}` of
Weyl operators and any unit state `|ψ⟩`, `∑_{x ∈ A} ⟨ψ | W_x | ψ⟩² ≤ Ψ₀(A)`. -/
theorem sum_weylExp_sq_le_psi0 {n : ℕ} (A : Finset (PhaseSpace n)) {ψ : QubitState n}
    (hψ : ‖ψ‖ = 1) :
    (∑ x ∈ A, (weylExp ψ x) ^ 2) ≤ psi0 A := by
  have hsum_eq : (∑ x ∈ A, (weylExp ψ x) ^ 2) = ∑ x : A, (weylExp ψ x.1) ^ 2 :=
    (Finset.sum_coe_sort A (fun x ↦ (weylExp ψ x) ^ 2)).symm
  rw [hsum_eq]
  set S : ℝ := ∑ x : A, (weylExp ψ x.1) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0]
    by_cases hA : A.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hA
      classical
      let a : A → ℝ := fun x ↦ if x = ⟨x₀, hx₀⟩ then 1 else 0
      have ha : (∑ x : A, (a x) ^ 2) = 1 := by
        rw [Finset.sum_eq_single ⟨x₀, hx₀⟩]
        · simp [a]
        · intro x _ hx; simp [a, hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact le_trans (sq_nonneg _)
        (le_csSup (psi0_bddAbove A) ⟨a, ψ, ha, hψ, rfl⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      simp [psi0]
  · let a : A → ℝ := fun x ↦ weylExp ψ x.1 / Real.sqrt S
    have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
    have ha : (∑ x : A, (a x) ^ 2) = 1 := by
      simp only [a, div_pow, Real.sq_sqrt hS_nn, ← Finset.sum_div]
      exact div_self hS_pos.ne'
    have hinner : ⟪ψ, weylHamiltonianOp A a ψ⟫_ℂ = (Real.sqrt S : ℂ) := by
      simp only [weylHamiltonianOp, inner_sum, inner_smul_right, inner_weylAction_eq_weylExp]
      have hR : (∑ x : A, (a x : ℂ) * (weylExp ψ x.1 : ℂ)) =
          ((∑ x : A, a x * weylExp ψ x.1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hR]
      congr 1
      calc ∑ x : A, a x * weylExp ψ x.1
          = (∑ x : A, (weylExp ψ x.1) ^ 2) / Real.sqrt S := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ ↦ by simp only [a]; ring
        _ = S / Real.sqrt S := rfl
        _ = Real.sqrt S := by
            rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hS_nn]
    have hcs : Real.sqrt S ≤ ‖weylHamiltonianOp A a ψ‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) ψ (weylHamiltonianOp A a ψ)
      rw [hinner, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, hψ, one_mul] at h
      exact h
    have hsq : S ≤ ‖weylHamiltonianOp A a ψ‖ ^ 2 := by
      have := sq_le_sq' (by linarith [norm_nonneg (weylHamiltonianOp A a ψ)]) hcs
      rwa [Real.sq_sqrt hS_nn] at this
    exact le_trans hsq (le_csSup (psi0_bddAbove A) ⟨a, ψ, ha, hψ, rfl⟩)

/-- **Inequality `Ψ₀(A) ≤ Ψ(Γ_A)` (`main.tex:589`)**: the Weyl operators indexed by `A` form a
concrete matrix representation `weylAnticommRep A ∈ AnticommRep (anticommGraph A)`. -/
theorem psi0_le_psi {n : ℕ} (A : Finset (PhaseSpace n)) :
    psi0 A ≤ psi (anticommGraph A) := by
  by_cases hA : A.Nonempty
  · refine csSup_le ?_ ?_
    · obtain ⟨x₀, hx₀⟩ := hA
      classical
      let a : A → ℝ := fun x ↦ if x = ⟨x₀, hx₀⟩ then 1 else 0
      have ha : (∑ x : A, (a x) ^ 2) = 1 := by
        rw [Finset.sum_eq_single ⟨x₀, hx₀⟩]
        · simp [a]
        · intro x _ hx; simp [a, hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact ⟨_, a, basisZeroState n, ha, (isStabilizerState_basisZero n).1, rfl⟩
    · rintro r ⟨a, ψ, ha, hψ, rfl⟩
      let e : (Fin n → ZMod 2) ≃ Fin (2 ^ n) :=
        (Fintype.equivFin (Fin n → ZMod 2)).trans
          (finCongr (by simp [ZMod.card]))
      let R : AnticommRep (anticommGraph A) := weylAnticommRep A
      let φ : EuclideanSpace ℂ (Fin R.dim) := WithLp.toLp 2 (fun i ↦ ψ.ofLp (e.symm i))
      have hφ_norm : ‖φ‖ = 1 := by
        have hsq : ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
        rw [hψ, one_pow] at hsq
        nlinarith [norm_nonneg φ]
      have hnorm_eq : ‖weylHamiltonianOp A a ψ‖ = ‖repHamiltonianOp R a φ‖ := by
        have hpt : ∀ u : Fin n → ZMod 2,
            (weylHamiltonianOp A a ψ).ofLp u = (repHamiltonianOp R a φ).ofLp (e u) := fun u ↦ by
          have hL : (weylHamiltonianOp A a ψ).ofLp u =
              ∑ x : A, (a x : ℂ) * (weylMatrix x.1 *ᵥ ψ.ofLp) u := by
            simp [weylHamiltonianOp, weylAction_ofLp]
          have hR : ∀ j : Fin R.dim, (repHamiltonianOp R a φ).ofLp j =
              ∑ x : A, (a x : ℂ) * (R.op x *ᵥ φ.ofLp) j := fun j ↦ by
            simp [repHamiltonianOp]
          rw [hL, hR (e u)]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 1
          simp only [Matrix.mulVec, dotProduct, R, weylAnticommRep, Matrix.reindex_apply,
            Matrix.submatrix_apply, φ]
          exact Fintype.sum_equiv e _ _ fun v ↦ by simp [e]
        have hsq : ‖weylHamiltonianOp A a ψ‖ ^ 2 = ‖repHamiltonianOp R a φ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv e _ _ fun u ↦ by rw [hpt u]
        nlinarith [norm_nonneg (weylHamiltonianOp A a ψ), norm_nonneg (repHamiltonianOp R a φ)]
      rw [hnorm_eq]
      exact le_csSup (psi_bddAbove (anticommGraph A)) ⟨R, a, φ, ha, hφ_norm, rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    simp [psi0, psi]

/-- **Proposition 17 (`prop:HOprop`, Proposition 4.8 of Hastings–O'Donnell 2022,
`main.tex:591-595`)**: for every finite simple graph `Γ`, `Ψ(Γ) ≤ ϑ(Γ)`. -/
theorem psi_le_lovaszThetaSDP {V : Type*} [Fintype V] (Γ : SimpleGraph V) :
    psi Γ ≤ lovaszThetaSDP Γ := by
  by_cases hV : Nonempty V
  · refine csSup_le ?_ ?_
    · obtain ⟨R⟩ := nonempty_anticommRep Γ
      obtain ⟨v₀⟩ := hV
      classical
      let a : V → ℝ := fun v ↦ if v = v₀ then 1 else 0
      have ha : (∑ v : V, (a v) ^ 2) = 1 := by
        rw [Finset.sum_eq_single v₀]
        · simp [a]
        · intro v _ hv; simp [a, hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      let i₀ : Fin R.dim := ⟨0, R.dim_pos⟩
      let ψ : EuclideanSpace ℂ (Fin R.dim) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else 0)
      have hψ : ‖ψ‖ = 1 := by
        have hsq : ‖ψ‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀]
          · simp [ψ]
          · intro i _ hi; simp [ψ, hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        nlinarith [norm_nonneg ψ]
      exact ⟨_, R, a, ψ, ha, hψ, rfl⟩
    · rintro r ⟨R, a, ψ, ha, hψ, rfl⟩
      let w : V → EuclideanSpace ℂ (Fin R.dim) := fun v ↦ WithLp.toLp 2 (R.op v *ᵥ ψ.ofLp)
      let ρ : Matrix V V ℝ := Matrix.of fun u v ↦ a u * a v * (⟪w u, w v⟫_ℂ).re
      have hinner_op : ∀ u v : V, ⟪w u, w v⟫_ℂ =
          ⟪ψ, WithLp.toLp 2 ((R.op u * R.op v) *ᵥ ψ.ofLp)⟫_ℂ := fun u v ↦
        inner_mulVec_hermitian (R.isHermitian u) ψ
      have hdiag : ∀ u : V, ⟪w u, w u⟫_ℂ = 1 := fun u ↦ by
        rw [hinner_op u u, R.sq_eq_one u, Matrix.one_mulVec]
        change ⟪ψ, ψ⟫_ℂ = 1
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ, RCLike.ofReal_eq_complex_ofReal]
        norm_num
      have hquad : ∀ x : V → ℝ, x ⬝ᵥ (ρ *ᵥ x) =
          ‖∑ v : V, ((x v * a v : ℝ) : ℂ) • w v‖ ^ 2 := fun x ↦ by
        have hC : ((‖∑ v : V, ((x v * a v : ℝ) : ℂ) • w v‖ ^ 2 : ℝ) : ℂ) =
            ⟪∑ u : V, ((x u * a u : ℝ) : ℂ) • w u, ∑ v : V, ((x v * a v : ℝ) : ℂ) • w v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal]
          push_cast; rfl
        have hre := congrArg Complex.re hC
        simp only [Complex.ofReal_re, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal] at hre
        rw [hre]
        simp only [dotProduct, Matrix.mulVec, ρ, Matrix.of_apply, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        have hsym : (⟪w v, w u⟫_ℂ).re = (⟪w u, w v⟫_ℂ).re := by
          rw [← inner_conj_symm, Complex.conj_re]
        have hm : (((x u * a u : ℝ) : ℂ) * (((x v * a v : ℝ) : ℂ) * ⟪w v, w u⟫_ℂ)).re =
            (x u * a u) * ((x v * a v) * (⟪w u, w v⟫_ℂ).re) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, hsym]
          ring
        rw [hm]; ring
      have hfeas : IsLovaszFeasible Γ ρ := by
        refine ⟨?_, ?_, ?_⟩
        · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
          · ext u v
            simp only [Matrix.conjTranspose_apply, star_trivial, ρ, Matrix.of_apply]
            rw [← inner_conj_symm, Complex.conj_re]
            ring
          · simp only [star_trivial]
            rw [hquad x]
            exact sq_nonneg _
        · simp only [Matrix.trace, Matrix.diag, ρ, Matrix.of_apply, hdiag, Complex.one_re,
            mul_one, ← sq]
          exact ha
        · intro u v huv
          simp only [ρ, Matrix.of_apply]
          have hsum0 : ⟪w u, w v⟫_ℂ + ⟪w v, w u⟫_ℂ = 0 := by
            rw [hinner_op u v, hinner_op v u]
            have hadd : WithLp.toLp 2 ((R.op u * R.op v) *ᵥ ψ.ofLp) +
                WithLp.toLp 2 ((R.op v * R.op u) *ᵥ ψ.ofLp) = 0 := by
              ext i
              have := congrFun (congrArg (· *ᵥ ψ.ofLp) (R.anticomm u v huv)) i
              simpa [Matrix.add_mulVec] using this
            rw [← inner_add_right, hadd, inner_zero_right]
          have hre0 := congrArg Complex.re hsum0
          simp only [Complex.add_re, Complex.zero_re] at hre0
          have hsym : (⟪w v, w u⟫_ℂ).re = (⟪w u, w v⟫_ℂ).re := by
            rw [← inner_conj_symm, Complex.conj_re]
          rw [hsym] at hre0
          have hzero : (⟪w u, w v⟫_ℂ).re = 0 := by linarith
          rw [hzero, mul_zero]
      have hobj : (ρ * allOnesMatrix V).trace = ‖repHamiltonianOp R a ψ‖ ^ 2 := by
        rw [trace_mul_allOnes]
        have h1 := hquad (fun _ ↦ 1)
        simp only [one_mul] at h1
        have hdot : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (ρ *ᵥ fun _ ↦ 1) = ∑ u : V, ∑ v : V, ρ u v := by
          simp [dotProduct, Matrix.mulVec]
        rw [← hdot, h1]
        rfl
      rw [← hobj]
      exact trace_mul_allOnes_le_lovaszThetaSDP hfeas
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [lovaszThetaSDP_eq_zero_of_isEmpty]
    simp [psi]

/-- **Lemma 18 (Generalized uncertainty relation, `lem:gen_unc`, `main.tex:599-606`)**: for any
finite set `A ⊆ 𝔽₂^{2n}` of Weyl operators and any unit state `|ψ⟩`,
`∑_{x ∈ A} ⟨ψ | W_x | ψ⟩² ≤ Ψ₀(A) ≤ Ψ(Γ_A) ≤ ϑ(Γ_A)`. -/
theorem generalized_uncertainty_relation {n : ℕ} (A : Finset (PhaseSpace n))
    {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    (∑ x ∈ A, (weylExp ψ x) ^ 2) ≤ psi0 A ∧
      psi0 A ≤ psi (anticommGraph A) ∧
      psi (anticommGraph A) ≤ lovaszThetaSDP (anticommGraph A) :=
  ⟨sum_weylExp_sq_le_psi0 A hψ, psi0_le_psi A, psi_le_lovaszThetaSDP (anticommGraph A)⟩

/-- **Fact 14 (Folklore anti-commuting uncertainty relation, `fact:ur0`, `main.tex:520-525`)**:
for any set `A ⊆ 𝔽₂^{2n}` of pairwise anti-commuting Weyl operators and any unit state `|ψ⟩`,
`∑_{x ∈ A} ⟨ψ | W_x | ψ⟩² ≤ 1`. -/
theorem anticommuting_uncertainty_relation {n : ℕ} (A : Finset (PhaseSpace n))
    (hanti : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → sympInner x y = 1)
    {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    (∑ x ∈ A, (weylExp ψ x) ^ 2) ≤ 1 := by
  by_cases hA : A.Nonempty
  · have : Nonempty A := hA.to_subtype
    have htop : anticommGraph A = ⊤ := by
      ext x y
      simp only [anticommGraph, SimpleGraph.top_adj]
      constructor
      · intro h heq; subst heq; exact (anticommGraph A).loopless.irrefl x h
      · intro hne; exact hanti x.1 x.2 y.1 y.2 (Subtype.coe_ne_coe.mpr hne)
    obtain ⟨h1, h2, h3⟩ := generalized_uncertainty_relation A hψ
    have h4 : lovaszThetaSDP (anticommGraph A) = 1 := by
      rw [htop, lovaszThetaSDP_top]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    simp [hA]

end UncertaintyBounds

section SubspaceUncertainty

/-- **Lovász theta upper bound on a subspace anti-commutation graph (`lemma:ur-final`,
`main.tex:641-685`)**: if a subspace `V ≤ 𝔽₂^{2n}` has symplectic decomposition
`V ≃ₗ 𝔽₂^{2k} × 𝔽₂^m` (`|V| = 2^{2k + m}`), then `ϑ(Γ_V) ≤ 2^{k + m} = |V| / 2^k`. -/
theorem lovaszThetaSDP_subspaceAnticommGraph_le {n k m : ℕ}
    {V : Submodule (ZMod 2) (PhaseSpace n)}
    (e : V ≃ₗ[ZMod 2] PhaseSpace k × (Fin m → ZMod 2))
    (hsymp : ∀ x y : V, sympInner x.1 y.1 = sympInner (e x).1 (e y).1) :
    let _ : DecidablePred (· ∈ V) := Classical.decPred _
    lovaszThetaSDP (subspaceAnticommGraph V) ≤ (2 : ℝ) ^ (k + m) := by
  classical
  dsimp only
  -- Graph `Γ_Pk` on `PhaseSpace k` with adjacency `sympInner p q = 1`.
  let ΓPk : SimpleGraph (PhaseSpace k) :=
    { Adj := fun p q ↦ sympInner p q = 1
      symm := ⟨fun _ _ h ↦ by rwa [sympInner_comm]⟩
      loopless := ⟨fun p h ↦ by simp [sympInner_self] at h⟩ }
  -- Full graph `Γ_W` on `PhaseSpace k × (Fin m → ZMod 2)` induced by `e`.
  let ΓW : SimpleGraph (PhaseSpace k × (Fin m → ZMod 2)) :=
    { Adj := fun a b ↦ sympInner a.1 b.1 = 1
      symm := ⟨fun _ _ h ↦ by rwa [sympInner_comm]⟩
      loopless := ⟨fun a h ↦ by simp [sympInner_self] at h⟩ }
  -- Isomorphism `subspaceAnticommGraph V ≃g ΓW`.
  let isoW : subspaceAnticommGraph V ≃g ΓW :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        simp only [ΓW, subspaceAnticommGraph, LinearEquiv.coe_toEquiv, hsymp x y] }
  -- Containment `ΓPk ⊠ ⊥ ≤ ΓW` (`main.tex:656`).
  have hle : ΓPk.strongProd (⊥ : SimpleGraph (Fin m → ZMod 2)) ≤ ΓW := by
    intro a b hab
    rw [SimpleGraph.strongProd_adj] at hab
    rcases hab with ⟨hne, h1, h2⟩
    rcases h1 with h1eq | h1adj
    · rcases h2 with h2eq | h2adj
      · exact absurd (Prod.ext h1eq h2eq) hne
      · exact h2adj.elim
    · exact h1adj
  -- Isomorphism `ΓPk ≃g disjointUnionGraph (symplecticGraph k)ᶜ (⊥ : SimpleGraph Unit)`.
  let ePk : PhaseSpace k ≃ ({ x : PhaseSpace k // x ≠ 0 } ⊕ Unit) :=
    { toFun := fun p ↦ if hp : p = 0 then Sum.inr () else Sum.inl ⟨p, hp⟩
      invFun := fun s ↦ Sum.elim Subtype.val (fun _ ↦ 0) s
      left_inv := fun p ↦ by by_cases hp : p = 0 <;> simp [hp]
      right_inv := fun s ↦ by
        cases s with
        | inl x => simp [x.2]
        | inr u => cases u; simp }
  let isoPk : ΓPk ≃g disjointUnionGraph (symplecticGraph k)ᶜ (⊥ : SimpleGraph Unit) :=
    { toEquiv := ePk
      map_rel_iff' := fun {p q} ↦ by
        by_cases hp : p = 0 <;> by_cases hq : q = 0
        · simp [ePk, hp, hq, ΓPk, sympInner_zero_left]
        · simp [ePk, hp, hq, ΓPk, sympInner_zero_left]
        · simp [ePk, hp, hq, ΓPk, sympInner_zero_right]
        · simp only [ePk, Equiv.coe_fn_mk, hp, hq, ↓reduceDIte, disjointUnionGraph_adj_inl_inl,
            SimpleGraph.compl_adj, symplecticGraph_adj, ΓPk]
          constructor
          · intro ⟨hne, hnot⟩
            have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
            rcases h2 (sympInner p q) with h0 | h1
            · exact False.elim (hnot ⟨hne, h0⟩)
            · exact h1
          · intro h1
            have hne : (⟨p, hp⟩ : { x : PhaseSpace k // x ≠ 0 }) ≠ ⟨q, hq⟩ := by
              intro heq
              have hpq : p = q := congrArg Subtype.val heq
              subst hpq
              simp [sympInner_self] at h1
            refine ⟨hne, fun h ↦ ?_⟩
            have h0 : sympInner p q = 0 := h.2
            rw [h1] at h0
            exact one_ne_zero h0 }
  have hθ_Pk : lovaszThetaSDP ΓPk = (2 : ℝ) ^ k := by
    rw [lovaszThetaSDP_eq_of_iso isoPk, lovaszThetaSDP_disjointUnion,
      lovaszThetaSDP_compl_symplecticGraph, lovaszThetaSDP_bot]
    simp
  have hθ_bot : lovaszThetaSDP (⊥ : SimpleGraph (Fin m → ZMod 2)) = (2 : ℝ) ^ m := by
    rw [lovaszThetaSDP_bot]
    simp [ZMod.card]
  calc lovaszThetaSDP (subspaceAnticommGraph V)
      = lovaszThetaSDP ΓW := lovaszThetaSDP_eq_of_iso isoW
    _ ≤ lovaszThetaSDP (ΓPk.strongProd (⊥ : SimpleGraph (Fin m → ZMod 2))) :=
        lovaszThetaSDP_anti_of_le hle
    _ = lovaszThetaSDP ΓPk * lovaszThetaSDP (⊥ : SimpleGraph (Fin m → ZMod 2)) :=
        lovaszThetaSDP_strongProd ΓPk ⊥
    _ = (2 : ℝ) ^ k * (2 : ℝ) ^ m := by rw [hθ_Pk, hθ_bot]
    _ = (2 : ℝ) ^ (k + m) := (pow_add 2 k m).symm

/-- **Lemma 20 (`lemma:ur-final`, `main.tex:641-649`)**: for any subspace `V ≤ 𝔽₂^{2n}` with
symplectic decomposition `V ≃ₗ 𝔽₂^{2k} × 𝔽₂^m` and any unit state `|ψ⟩`,
`∑_{x ∈ V} ⟨ψ | W_x | ψ⟩² ≤ ϑ(Γ_V) ≤ |V| / 2^k = 2^{k + m}`. -/
theorem subspace_uncertainty_bound {n k m : ℕ}
    {V : Submodule (ZMod 2) (PhaseSpace n)}
    (e : V ≃ₗ[ZMod 2] PhaseSpace k × (Fin m → ZMod 2))
    (hsymp : ∀ x y : V, sympInner x.1 y.1 = sympInner (e x).1 (e y).1)
    {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    let _ : DecidablePred (· ∈ V) := Classical.decPred _
    (∑ x : V, (weylExp ψ x.1) ^ 2) ≤ lovaszThetaSDP (subspaceAnticommGraph V) ∧
      lovaszThetaSDP (subspaceAnticommGraph V) ≤ (Nat.card V : ℝ) / (2 : ℝ) ^ k ∧
      (Nat.card V : ℝ) / (2 : ℝ) ^ k = (2 : ℝ) ^ (k + m) := by
  classical
  dsimp only
  let AV : Finset (PhaseSpace n) := Finset.univ.filter (· ∈ V)
  let eV : AV ≃ V :=
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let iso : anticommGraph AV ≃g subspaceAnticommGraph V :=
    { toEquiv := eV
      map_rel_iff' := fun {_ _} ↦ by simp [anticommGraph, subspaceAnticommGraph, eV] }
  obtain ⟨h1, h2, h3⟩ := generalized_uncertainty_relation AV hψ
  have hsum_eq : (∑ x : V, (weylExp ψ x.1) ^ 2) = ∑ x ∈ AV, (weylExp ψ x) ^ 2 := by
    rw [← Finset.sum_coe_sort AV (fun x ↦ (weylExp ψ x) ^ 2)]
    exact (Fintype.sum_equiv eV _ _ fun _ ↦ rfl).symm
  have hθ_eq : lovaszThetaSDP (anticommGraph AV) = lovaszThetaSDP (subspaceAnticommGraph V) :=
    lovaszThetaSDP_eq_of_iso iso
  have hcard : Nat.card V = 2 ^ (2 * k + m) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_add, ← pow_add, two_mul]
  have hdiv : (Nat.card V : ℝ) / (2 : ℝ) ^ k = (2 : ℝ) ^ (k + m) := by
    rw [hcard]
    push_cast
    rw [show 2 * k + m = k + (k + m) by omega, pow_add]
    have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2ne]
  refine ⟨?_, ?_, hdiv⟩
  · linarith
  · rw [hdiv]
    exact lovaszThetaSDP_subspaceAnticommGraph_le e hsymp

end SubspaceUncertainty

end Papers.arxiv_2410_21811
