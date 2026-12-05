module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Das, Siddhartha Ganguly, Ashwin
   Aravind, Debasish Chatterjee, "Data-driven distributionally robust MPC for systems with
   multiplicative noise: A semi-infinite semi-definite programming approach", arXiv:2408.15193,
   https://arxiv.org/abs/2408.15193. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15193.SISDP.Problem

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Exact Relaxation Theorem for Semi-Infinite Semidefinite Programs

Proves Theorem `\ref{thrm:mtns:value_func_equality}` (`Problem_Setup.tex`, lines 113–128) of Das,
Ganguly, Aravind, and Chatterjee (`arXiv:2408.15193`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

Under compact nonempty `𝒜 ⊆ Matrix.SymmFrobenius (Fin n)` and Slater strict feasibility
`IsStrictlyFeasible n 𝒜 b`, the global supremum of the `nBar n`-sample relaxed SDP value
`relaxedValue n C b` over `sampledConstraintSet n 𝒜` is attained at some tuple
`dbarStar ∈ sampledConstraintSet n 𝒜`, and its optimal value equals the original SI-SDP value:
`sisdpOptVal n C 𝒜 b = relaxedValue n C b dbarStar`.

## Proof Architecture

Rather than relying on Proposition `\ref{prop:regularity of G}`(b) (which fails upper
semicontinuity without strict feasibility at the limit point), we give a direct conic duality and
Carathéodory proof:

1. If `sisdpOptVal n C 𝒜 b = ⊥` (`-∞`), weak duality (`relaxedValue_le_sisdpOptVal`) implies
   `relaxedValue n C b dbar = ⊥` for every `dbar ∈ sampledConstraintSet n 𝒜`.
2. When `sisdpOptVal n C 𝒜 b = (yStar : EReal)` is finite, we form the compact generator set
   `G` in `WithLp 2 (Matrix.SymmFrobenius (Fin n) × ℝ)` consisting of `(A, -b)` for `A ∈ 𝒜`,
   `(-outerSelf v, 0)` for `‖v‖ = 1`, and `(0, -1)`. Slater strict feasibility `(Xbar, 1)`
   strictly separates `G` from `0`, ensuring the generated convex cone `KCone` is closed.
3. By Hahn–Banach cone separation (`ProperCone.hyperplane_separation'`), `(-C, yStar) ∈ KCone`.
4. The spectral theorem compresses the PSD rank-one sum to `≤ n ≤ nBar n` unit eigenvectors,
   and conic Carathéodory compression (`cone_caratheodory_aux`) reduces the `𝒜`-sum to `≤ nBar n`
   matrices while preserving `-∑ λ_j b ≥ yStar`, yielding `dbarStar ∈ sampledConstraintSet n 𝒜`.

## Main declarations

- `Papers.«arxiv-2408.15193».cone_caratheodory_aux`: Carathéodory compression for cones in
  `Matrix.SymmFrobenius (Fin n)` with linear RHS bound under strict feasibility.
- `Papers.«arxiv-2408.15193».psd_eq_sum_eigenvalues_outerSelf`: spectral rank-one decomposition
  of positive semidefinite matrices in `Matrix.SymmFrobenius (Fin n)` over unit eigenvectors.
- `Papers.«arxiv-2408.15193».value_func_equality`:
  main Theorem `\ref{thrm:mtns:value_func_equality}`
  (existence of global maximizer and exact value equality).
- `Papers.«arxiv-2408.15193».value_func_equality_real`: real-valued specialization when finite.
- `Papers.«arxiv-2408.15193».fin2_sisdp_value_equality_witness`: concrete non-vacuous `Fin 2`
  instantiation of Theorem `\ref{thrm:mtns:value_func_equality}`.

## Source correspondence

- `Problem_Setup.tex`, Theorem `\ref{thrm:mtns:value_func_equality}` and global maximization
  problem `\eqref{e:global_max_prob}`, lines 113–128.
-/

@[expose] public section

namespace Papers.arxiv_2408_15193

open Set Finset
open scoped Matrix RealInnerProductSpace

section Helpers

private lemma continuous_finsetSum {X M ι : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma inner_outerSelf_eq {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) :
    inner ℝ (Matrix.SymmFrobenius.outerSelf v) X = v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp) := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_outerSelf]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma continuous_outerSelf {n : ℕ} :
    Continuous (Matrix.SymmFrobenius.outerSelf :
      EuclideanSpace ℝ (Fin n) → Matrix.SymmFrobenius (Fin n)) := by
  rw [Metric.continuous_iff]
  intro v₀ ε hε
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, ∑ j : Fin n,
        (v.ofLp i * v.ofLp j - v₀.ofLp i * v₀.ofLp j) ^ 2 := by
    refine continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ?_
    have hi : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i :=
      PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
    have hj : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j :=
      PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j
    exact ((hi.mul hj).sub continuous_const).pow 2
  have h0 : (∑ i : Fin n, ∑ j : Fin n,
      (v₀.ofLp i * v₀.ofLp j - v₀.ofLp i * v₀.ofLp j) ^ 2) = 0 := by simp
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun v hv ↦ ?_⟩
  rw [dist_eq_norm]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (v.ofLp i * v.ofLp j - v₀.ofLp i * v₀.ofLp j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq :
      ‖Matrix.SymmFrobenius.outerSelf v - Matrix.SymmFrobenius.outerSelf v₀‖ ^ 2 < ε ^ 2 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
    simpa only [map_sub, Matrix.sub_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      Real.dist_eq, h0, sub_zero, abs_of_nonneg hnonneg] using hball hv
  nlinarith [norm_nonneg (Matrix.SymmFrobenius.outerSelf v - Matrix.SymmFrobenius.outerSelf v₀)]

private lemma posSemidef_of_unitSphere {n : ℕ}
    (X : Matrix.SymmFrobenius (Fin n))
    (hS : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 ≤ v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp)) :
    X.toMatrix.PosSemidef := by
  rw [posSemidef_iff_forall_dotProduct]
  intro v
  by_cases hv : v = 0
  · subst hv; simp
  · have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : EuclideanSpace ℝ (Fin n) := (‖v‖⁻¹) • v
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hvnorm.ne']
    have hu_nonneg := hS u hu_mem
    have hv_eq : v.ofLp = ‖v‖ • u.ofLp := by
      simp only [u, WithLp.ofLp_smul, smul_smul, mul_inv_cancel₀ hvnorm.ne', one_smul]
    rw [hv_eq]
    have hquad : (‖v‖ • u.ofLp) ⬝ᵥ (X.toMatrix *ᵥ (‖v‖ • u.ofLp)) =
        (‖v‖ * ‖v‖) * (u.ofLp ⬝ᵥ (X.toMatrix *ᵥ u.ofLp)) := by
      rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hquad]
    exact mul_nonneg (mul_self_nonneg ‖v‖) hu_nonneg

private lemma posDef_quadForm_pos_of_unitSphere {n : ℕ}
    {Xbar : Matrix.SymmFrobenius (Fin n)} (hPD : Xbar.toMatrix.PosDef)
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < v.ofLp ⬝ᵥ (Xbar.toMatrix *ᵥ v.ofLp) := by
  rw [Metric.mem_sphere, dist_zero_right] at hv
  have hvne : v.ofLp ≠ 0 := by
    intro h0
    have hv0 : v = 0 := PiLp.ext fun i ↦ congrFun h0 i
    rw [hv0, norm_zero] at hv
    norm_num at hv
  simpa only [star_trivial] using hPD.dotProduct_mulVec_pos hvne

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {m N : ℕ} (hm : m ≤ N)
    (f : ℕ → M) (hf0 : ∀ k, m ≤ k → f k = 0) :
    (∑ j : Fin N, f j.1) = ∑ i : Fin m, f i.1 := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  have hN : N = m + (N - m) := (Nat.add_sub_of_le hm).symm
  rw [hN, Finset.sum_range_add]
  have hzero : ∑ k ∈ Finset.range (N - m), f (m + k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hf0 (m + k) (Nat.le_add_right m k)
  rw [hzero, add_zero]

private lemma isCompact_convexHull_of_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Set E} (hG_comp : IsCompact G) (hG_ne : G.Nonempty) :
    IsCompact (convexHull ℝ G) := by
  classical
  obtain ⟨g₀, hg₀⟩ := hG_ne
  let D : ℕ := Module.finrank ℝ E + 1
  let Δ : Set (Fin D → ℝ) := {w | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1}
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {w : Fin D → ℝ | ∀ k, 0 ≤ w k} := by
      have heq : {w : Fin D → ℝ | ∀ k, 0 ≤ w k} = ⋂ k : Fin D, {w | 0 ≤ w k} := by
        ext w; simp
      rw [heq]
      exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)
    have h2 : IsClosed {w : Fin D → ℝ | ∑ k, w k = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k) continuous_const
    exact h1.inter h2
  have hΔ_bdd : Bornology.IsBounded Δ := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin D → ℝ)]
    refine ⟨1, fun w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    rw [Real.norm_of_nonneg (hw.1 k)]
    exact (Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ k)).trans hw.2.le
  have hΔ_comp : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
  have hprod_comp : IsCompact (Δ ×ˢ Set.pi Set.univ fun _ : Fin D ↦ G) :=
    hΔ_comp.prod (isCompact_univ_pi fun _ ↦ hG_comp)
  let φ : (Fin D → ℝ) × (Fin D → E) → E := fun p ↦ ∑ k : Fin D, p.1 k • p.2 k
  have hφ_cont : Continuous φ :=
    continuous_finsetSum Finset.univ fun k _ ↦
      ((continuous_apply k).comp continuous_fst).smul ((continuous_apply k).comp continuous_snd)
  have himg_eq : convexHull ℝ G = φ '' (Δ ×ˢ Set.pi Set.univ fun _ : Fin D ↦ G) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy
      obtain ⟨ι, _, z, w, hzG, haff, hw0, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hy
      have hcard : Fintype.card ι ≤ D :=
        (AffineIndependent.card_le_finrank_succ haff).trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := Fintype.equivFin ι
      let w' : Fin D → ℝ := fun k ↦ if hk : k.1 < Fintype.card ι then w (e.symm ⟨k.1, hk⟩) else 0
      let z' : Fin D → E := fun k ↦ if hk : k.1 < Fintype.card ι then z (e.symm ⟨k.1, hk⟩) else g₀
      refine ⟨(w', z'), ⟨⟨fun k ↦ ?_, ?_⟩, fun k _ ↦ ?_⟩, ?_⟩
      · dsimp only [w']; split_ifs with hk; exacts [(hw0 _).le, le_rfl]
      · let g : ℕ → ℝ := fun m ↦
          if hm : m < Fintype.card ι then w (e.symm ⟨m, hm⟩) else 0
        have hleft : ∑ k : Fin D, w' k = ∑ k : Fin D, g k.1 := rfl
        rw [hleft, sum_fin_split hcard g fun m hm ↦ by simp [g, Nat.not_lt.mpr hm]]
        have hmid : ∑ i : Fin (Fintype.card ι), g i.1 =
            ∑ i : Fin (Fintype.card ι), w (e.symm i) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [g, i.2]
        rw [hmid, Fintype.sum_equiv e.symm (fun i ↦ w (e.symm i)) w (fun _ ↦ rfl), hw1]
      · dsimp only [z']; split_ifs with hk; exacts [hzG ⟨_, rfl⟩, hg₀]
      · dsimp only [φ]
        let f : ℕ → E := fun m ↦
          if hm : m < Fintype.card ι then w (e.symm ⟨m, hm⟩) • z (e.symm ⟨m, hm⟩) else 0
        have hleft : ∑ k : Fin D, w' k • z' k = ∑ k : Fin D, f k.1 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [w', z', f]
          split_ifs <;> simp
        rw [hleft, sum_fin_split hcard f fun m hm ↦ by simp [f, Nat.not_lt.mpr hm]]
        have hmid : ∑ i : Fin (Fintype.card ι), f i.1 =
            ∑ i : Fin (Fintype.card ι), w (e.symm i) • z (e.symm i) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [f, i.2]
        rw [hmid, Fintype.sum_equiv e.symm (fun i ↦ w (e.symm i) • z (e.symm i))
          (fun i ↦ w i • z i) (fun _ ↦ rfl)]
    · rintro y ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hzG⟩, rfl⟩
      exact (convex_convexHull ℝ G).sum_mem (fun k _ ↦ hw0 k) hw1
        (fun k _ ↦ subset_convexHull ℝ G (hzG k (Set.mem_univ k)))
  rw [himg_eq]
  exact hprod_comp.image hφ_cont

/-- Spectral rank-one decomposition of a positive semidefinite symmetric matrix
`P : Matrix.SymmFrobenius (Fin n)` into a nonnegative combination of `n` orthonormal
eigenvector outer products `outerSelf (u r)` with `‖u r‖ = 1`. -/
theorem psd_eq_sum_eigenvalues_outerSelf {n : ℕ}
    (P : Matrix.SymmFrobenius (Fin n)) (hP : P.toMatrix.PosSemidef) :
    ∃ (u : Fin n → EuclideanSpace ℝ (Fin n)) (μ : Fin n → ℝ),
      (∀ r, u r ∈ unitBall n) ∧ (∀ r, 0 ≤ μ r) ∧
        P = ∑ r : Fin n, μ r • Matrix.SymmFrobenius.outerSelf (u r) := by
  let hHerm := P.isHermitian_toMatrix
  let b := hHerm.eigenvectorBasis
  let lam := hHerm.eigenvalues
  refine ⟨fun r ↦ b r, lam, fun r ↦ ?_, fun r ↦ ?_, ?_⟩
  · rw [mem_unitBall_iff, b.orthonormal.norm_eq_one r]
  · change 0 ≤ hHerm.eigenvalues r
    rw [hHerm.eigenvalues_eq r]
    simpa only [RCLike.re_to_real] using hP.dotProduct_mulVec_nonneg (b r).ofLp
  · ext i j
    rw [map_sum]
    simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul,
      Matrix.SymmFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
    have hspec := congrFun (congrFun hHerm.spectral_theorem i) j
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.star_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_real_eq_id,
      Function.comp_apply, id_eq, star_trivial] at hspec
    rw [hspec]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring

/-- Conic Carathéodory compression on `Matrix.SymmFrobenius (Fin n)`: under strict
feasibility `IsStrictlyFeasible n 𝒜 b`, any finite nonnegative combination `∑ i ∈ s, w i • A i`
of elements `A i ∈ 𝒜` can be compressed to a subset `s' ⊆ s` with `s'.card ≤ nBar n` and
nonnegative weights `w'` preserving the matrix sum while satisfying
`-(∑ i ∈ s, w i) * b ≤ -(∑ i ∈ s', w' i) * b`. -/
theorem cone_caratheodory_aux {n : ℕ}
    {𝒜 : Set (Matrix.SymmFrobenius (Fin n))} {b : ℝ}
    (hstrict : IsStrictlyFeasible n 𝒜 b)
    {ι : Type*} (s : Finset ι) (A : ι → Matrix.SymmFrobenius (Fin n))
    (hA : ∀ i ∈ s, A i ∈ 𝒜) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ s' ⊆ s, s'.card ≤ nBar n ∧ ∃ w' : ι → ℝ, (∀ i ∈ s', 0 ≤ w' i) ∧
      (∑ i ∈ s', w' i • A i = ∑ i ∈ s, w i • A i) ∧
      (-(∑ i ∈ s, w i) * b ≤ -(∑ i ∈ s', w' i) * b) := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s w with
  | ind k ih =>
    let s₀ : Finset ι := s.filter (fun i ↦ 0 < w i)
    have hs₀_sub : s₀ ⊆ s := Finset.filter_subset _ _
    have hsumA₀ : ∑ i ∈ s₀, w i • A i = ∑ i ∈ s, w i • A i := by
      refine Finset.sum_subset hs₀_sub fun i his his₀ ↦ ?_
      have hle : w i ≤ 0 := by simpa [s₀, his] using his₀
      have h0 : w i = 0 := le_antisymm hle (hw i his)
      simp [h0]
    have hsumW₀ : ∑ i ∈ s₀, w i = ∑ i ∈ s, w i := by
      refine Finset.sum_subset hs₀_sub fun i his his₀ ↦ ?_
      have hle : w i ≤ 0 := by simpa [s₀, his] using his₀
      exact le_antisymm hle (hw i his)
    by_cases hle : s₀.card ≤ nBar n
    · exact ⟨s₀, hs₀_sub, hle, w, fun i hi ↦ hw i (hs₀_sub hi), hsumA₀, by rw [hsumW₀]⟩
    · have hgt : nBar n < s₀.card := Nat.lt_of_not_ge hle
      have hnot_ind : ¬ LinearIndependent ℝ (fun i : s₀ ↦ A i.1) := by
        intro hind
        have hle_rank := hind.fintype_card_le_finrank
        rw [Fintype.card_coe, finrank_symmFrobenius_eq_nBar] at hle_rank
        omega
      rw [Fintype.not_linearIndependent_iff] at hnot_ind
      obtain ⟨c, hcsum, i₀, hi₀⟩ := hnot_ind
      let σ : ℝ := if 0 ≤ (∑ i : s₀, c i) * b then 1 else -1
      let c' : s₀ → ℝ := fun i ↦ σ * c i
      have hc'sum : ∑ i : s₀, c' i • A i.1 = 0 := by
        calc
          ∑ i : s₀, (σ * c i) • A i.1
              = ∑ i : s₀, σ • (c i • A i.1) :=
            Finset.sum_congr rfl fun i _ ↦ mul_smul σ (c i) (A i.1)
          _ = σ • ∑ i : s₀, c i • A i.1 := by rw [← Finset.smul_sum]
          _ = 0 := by rw [hcsum, smul_zero]
      have hc'b : 0 ≤ (∑ i : s₀, c' i) * b := by
        have hrew : (∑ i : s₀, c' i) * b = σ * ((∑ i : s₀, c i) * b) := by
          simp only [c', ← Finset.mul_sum, mul_assoc]
        rw [hrew]
        rcases le_or_gt 0 ((∑ i : s₀, c i) * b) with hp | hp
        · have hσ : σ = 1 := by simp only [σ, hp, ↓reduceIte]
          rw [hσ, one_mul]
          exact hp
        · have hσ : σ = -1 := by simp only [σ, not_le.mpr hp, ↓reduceIte]
          rw [hσ]
          nlinarith
      have hc'i₀ : c' i₀ ≠ 0 := by
        have hσ : σ ≠ 0 := by
          dsimp only [σ]
          split_ifs <;> norm_num
        exact mul_ne_zero hσ hi₀
      have hex_pos : ∃ i : s₀, 0 < c' i := by
        by_contra! hnonpos
        have hneg_i₀ : 0 < -c' i₀ := lt_of_le_of_ne (neg_nonneg.mpr (hnonpos i₀))
          (neg_ne_zero.mpr hc'i₀).symm
        rcases lt_or_ge 0 b with hbpos | hble
        · have hsum_pos : 0 < ∑ i : s₀, -c' i :=
            Finset.sum_pos' (fun i _ ↦ neg_nonneg.mpr (hnonpos i))
              ⟨i₀, Finset.mem_univ i₀, hneg_i₀⟩
          have hneg_prod : (∑ i : s₀, c' i) * b = -((∑ i : s₀, -c' i) * b) := by
            simp only [Finset.sum_neg_distrib]; ring
          have hprod_pos : 0 < (∑ i : s₀, -c' i) * b := mul_pos hsum_pos hbpos
          linarith
        · obtain ⟨Xbar, _, hlt⟩ := id hstrict
          have hzero : inner ℝ (∑ i : s₀, (-c' i) • A i.1) Xbar = 0 := by
            have hnegA : ∑ i : s₀, (-c' i) • A i.1 = 0 := by
              simp only [neg_smul, Finset.sum_neg_distrib, hc'sum, neg_zero]
            rw [hnegA, inner_zero_left]
          rw [sum_inner] at hzero
          have hterm_le : ∀ i : s₀, (-c' i) * inner ℝ (A i.1) Xbar ≤ 0 := by
            intro i
            have hiA : inner ℝ (A i.1) Xbar < b := hlt (A i.1) (hA i.1 (hs₀_sub i.2))
            exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (hnonpos i)) (hiA.le.trans hble)
          have hi₀_lt : (-c' i₀) * inner ℝ (A i₀.1) Xbar < 0 :=
            mul_neg_of_pos_of_neg hneg_i₀
              ((hlt (A i₀.1) (hA i₀.1 (hs₀_sub i₀.2))).trans_le hble)
          have hsum_lt : ∑ i : s₀, inner ℝ ((-c' i) • A i.1) Xbar < 0 := by
            simp only [real_inner_smul_left]
            exact (Finset.sum_lt_sum (fun i _ ↦ hterm_le i)
              ⟨i₀, Finset.mem_univ i₀, hi₀_lt⟩).trans_eq Finset.sum_const_zero
          linarith
      let sPos : Finset s₀ := Finset.univ.filter (fun i : s₀ ↦ 0 < c' i)
      have hsPos_ne : sPos.Nonempty :=
        let ⟨i, hi⟩ := hex_pos
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      obtain ⟨iMin, hiMin_mem, hiMin⟩ :=
        sPos.exists_min_image (fun i : s₀ ↦ w i.1 / c' i) hsPos_ne
      have hc'Min : 0 < c' iMin := (Finset.mem_filter.mp hiMin_mem).2
      have hwMin : 0 < w iMin.1 := (Finset.mem_filter.mp iMin.2).2
      let τ : ℝ := w iMin.1 / c' iMin
      have hτpos : 0 < τ := div_pos hwMin hc'Min
      let wNew : ι → ℝ := fun i ↦ if h : i ∈ s₀ then w i - τ * c' ⟨i, h⟩ else 0
      have hwNew_iMin : wNew iMin.1 = 0 := by
        simp only [wNew, iMin.2, ↓reduceDIte, τ]
        field_simp [hc'Min.ne']
        ring
      have hwNew_nonneg : ∀ i ∈ s₀.erase iMin.1, 0 ≤ wNew i := by
        intro i hi
        have his₀ : i ∈ s₀ := Finset.erase_subset _ _ hi
        simp only [wNew, his₀, ↓reduceDIte]
        by_cases hcp : 0 < c' ⟨i, his₀⟩
        · have hle_ratio : τ ≤ w i / c' ⟨i, his₀⟩ :=
            hiMin ⟨i, his₀⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp⟩)
          have hmul : τ * c' ⟨i, his₀⟩ ≤ w i := (le_div_iff₀ hcp).mp hle_ratio
          linarith
        · push Not at hcp
          have hwi : 0 ≤ w i := hw i (hs₀_sub his₀)
          have hmul : τ * c' ⟨i, his₀⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτpos.le hcp
          linarith
      have hsum_eraseA : ∑ i ∈ s₀.erase iMin.1, wNew i • A i = ∑ i ∈ s, w i • A i := by
        rw [← hsumA₀]
        have h1 : ∑ i ∈ s₀.erase iMin.1, wNew i • A i = ∑ i ∈ s₀, wNew i • A i := by
          refine Finset.sum_subset (Finset.erase_subset _ _) fun i his hise ↦ ?_
          have hieq : i = iMin.1 := by simpa [his] using hise
          subst hieq
          simp [hwNew_iMin]
        rw [h1]
        have h2 : ∑ i ∈ s₀, wNew i • A i =
            ∑ i : s₀, (w i.1 - τ * c' i) • A i.1 := by
          rw [← Finset.sum_coe_sort s₀ (fun i ↦ wNew i • A i)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [wNew, i.2, ↓reduceDIte]
        rw [h2]
        have h3 : ∑ i : s₀, (w i.1 - τ * c' i) • A i.1 =
            (∑ i : s₀, w i.1 • A i.1) - τ • (∑ i : s₀, c' i • A i.1) := by
          simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
        rw [h3, hc'sum, smul_zero, sub_zero, Finset.sum_coe_sort s₀ (fun i ↦ w i • A i)]
      have hsum_eraseW : -(∑ i ∈ s, w i) * b ≤ -(∑ i ∈ s₀.erase iMin.1, wNew i) * b := by
        rw [← hsumW₀]
        have h1 : ∑ i ∈ s₀.erase iMin.1, wNew i = ∑ i ∈ s₀, wNew i := by
          refine Finset.sum_subset (Finset.erase_subset _ _) fun i his hise ↦ ?_
          have hieq : i = iMin.1 := by simpa [his] using hise
          subst hieq
          simp [hwNew_iMin]
        rw [h1]
        have h2 : ∑ i ∈ s₀, wNew i = (∑ i ∈ s₀, w i) - τ * (∑ i : s₀, c' i) := by
          rw [← Finset.sum_coe_sort s₀ wNew, ← Finset.sum_coe_sort s₀ w]
          have h2' : ∑ i : s₀, wNew i.1 = ∑ i : s₀, (w i.1 - τ * c' i) :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [wNew, i.2, ↓reduceDIte]
          rw [h2', Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [h2]
        have hcalc : -(∑ i ∈ s₀, w i - τ * ∑ i : s₀, c' i) * b =
            -(∑ i ∈ s₀, w i) * b + τ * ((∑ i : s₀, c' i) * b) := by ring
        rw [hcalc]
        exact le_add_of_nonneg_right (mul_nonneg hτpos.le hc'b)
      have hcard_lt : (s₀.erase iMin.1).card < k := by
        rw [← hcard]
        exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem iMin.2)
          (Finset.card_le_card hs₀_sub)
      obtain ⟨s', hs'sub, hs'card, w', hw', hA', hW'⟩ :=
        ih (s₀.erase iMin.1).card hcard_lt (s₀.erase iMin.1)
          (fun i hi ↦ hA i (hs₀_sub (Finset.erase_subset _ _ hi)))
          wNew hwNew_nonneg rfl
      exact ⟨s', hs'sub.trans ((Finset.erase_subset _ _).trans hs₀_sub), hs'card,
        w', hw', hA'.trans hsum_eraseA, hsum_eraseW.trans hW'⟩

end Helpers

section MainTheorem

/-- **Theorem `\ref{thrm:mtns:value_func_equality}` (Exact Relaxation for SI-SDPs)**:
Consider the semi-infinite semidefinite program `\eqref{eq:mtns:CSIP_original}` /
`\eqref{eq:main SD-SIP}` with compact nonempty index set `𝒜 ⊆ Matrix.SymmFrobenius (Fin n)` and
Slater strict feasibility `IsStrictlyFeasible n 𝒜 b`. Then there exists an `nBar n`-sample
tuple `dbarStar ∈ sampledConstraintSet n 𝒜` that attains the global supremum of
`relaxedValue n C b` over `sampledConstraintSet n 𝒜`, and its relaxed optimal value equals
`sisdpOptVal n C 𝒜 b`. -/
theorem value_func_equality {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    {𝒜 : Set (Matrix.SymmFrobenius (Fin n))} (h𝒜 : IsCompact 𝒜) (h𝒜ne : 𝒜.Nonempty)
    (b : ℝ) (hstrict : IsStrictlyFeasible n 𝒜 b) :
    ∃ dbarStar ∈ sampledConstraintSet n 𝒜,
      (∀ dbar ∈ sampledConstraintSet n 𝒜,
        relaxedValue n C b dbar ≤ relaxedValue n C b dbarStar) ∧
      sisdpOptVal n C 𝒜 b = relaxedValue n C b dbarStar := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let d0 : Fin (nBar 0) → SemiInfiniteParam 0 := fun j ↦ j.elim0
    refine ⟨d0, ?_, ?_, ?_⟩
    · exact (mem_sampledConstraintSet_iff 𝒜 d0).mpr fun j ↦ j.elim0
    · intro dbar _
      have heq : dbar = d0 := funext fun j ↦ j.elim0
      rw [heq]
    · obtain ⟨A₀, hA₀⟩ := h𝒜ne
      obtain ⟨Xbar, _, hlt⟩ := hstrict
      have hXbar0 : Xbar = 0 := Subsingleton.elim Xbar 0
      have hlt0 : inner ℝ A₀ (0 : Matrix.SymmFrobenius (Fin 0)) < b := hXbar0 ▸ hlt A₀ hA₀
      rw [inner_zero_right] at hlt0
      have hbpos : 0 < b := hlt0
      have hadm_eq : admissibleSet 0 𝒜 b = {0} := by
        ext X
        rw [Subsingleton.elim X 0, mem_admissibleSet_iff, mem_singleton_iff]
        refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨?_, fun A _ ↦ ?_⟩⟩
        · change (0 : Matrix (Fin 0) (Fin 0) ℝ).PosSemidef
          exact Matrix.PosSemidef.zero
        · rw [inner_zero_right]; exact hbpos.le
      have hrel_eq : relaxedFeasibleSet 0 b d0 = {0} := by
        ext X
        rw [Subsingleton.elim X 0, mem_relaxedFeasibleSet_iff, mem_singleton_iff]
        simp
      rw [sisdpOptVal_def, relaxedValue_def, hadm_eq, hrel_eq]
  · have hne_adm : (admissibleSet n 𝒜 b).Nonempty := hstrict.admissibleSet_nonempty
    obtain ⟨Xadm, hXadm⟩ := hne_adm
    have hne_top : sisdpOptVal n C 𝒜 b ≠ ⊤ := by
      rw [sisdpOptVal_def]
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (sInf_le ⟨Xadm, hXadm, rfl⟩)
    by_cases hbot : sisdpOptVal n C 𝒜 b = ⊥
    · obtain ⟨A₀, hA₀⟩ := h𝒜ne
      let dbarStar : Fin (nBar n) → SemiInfiniteParam n := fun _ ↦ (A₀, 0)
      have hdStar : dbarStar ∈ sampledConstraintSet n 𝒜 :=
        (mem_sampledConstraintSet_iff 𝒜 dbarStar).mpr fun _ ↦ ⟨hA₀, zero_mem_unitBall n⟩
      have hvalStar : relaxedValue n C b dbarStar = ⊥ :=
        le_bot_iff.mp ((relaxedValue_le_sisdpOptVal hdStar).trans hbot.le)
      refine ⟨dbarStar, hdStar, fun dbar hdbar ↦ ?_, hbot.trans hvalStar.symm⟩
      rw [hvalStar]
      exact (relaxedValue_le_sisdpOptVal hdbar).trans hbot.le
    · let yStar : ℝ := (sisdpOptVal n C 𝒜 b).toReal
      have hyStar : sisdpOptVal n C 𝒜 b = (yStar : EReal) :=
        (EReal.coe_toReal hne_top hbot).symm
      let E := WithLp 2 (Matrix.SymmFrobenius (Fin n) × ℝ)
      let eLin : E ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin n) × ℝ :=
        WithLp.linearEquiv 2 ℝ (Matrix.SymmFrobenius (Fin n) × ℝ)
      have heSymm_cont : Continuous eLin.symm := eLin.symm.continuous_of_finiteDimensional
      let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
      have hS_comp : IsCompact S := isCompact_sphere 0 1
      let gA : Matrix.SymmFrobenius (Fin n) → E := fun A ↦ eLin.symm (A, -b)
      let gV : EuclideanSpace ℝ (Fin n) → E :=
        fun v ↦ eLin.symm (-Matrix.SymmFrobenius.outerSelf v, 0)
      let g₀ : E := eLin.symm (0, -1)
      let G : Set E := (gA '' 𝒜) ∪ (gV '' S) ∪ {g₀}
      have hgA_cont : Continuous gA :=
        heSymm_cont.comp (continuous_id.prodMk continuous_const)
      have hgV_cont : Continuous gV :=
        heSymm_cont.comp (continuous_outerSelf.neg.prodMk continuous_const)
      have hG_comp : IsCompact G :=
        ((h𝒜.image hgA_cont).union (hS_comp.image hgV_cont)).union isCompact_singleton
      have hG_ne : G.Nonempty := ⟨g₀, by simp [G]⟩
      obtain ⟨Xbar, hXbarPD, hXbar_lt⟩ := id hstrict
      let z₀ : E := eLin.symm (Xbar, 1)
      have hinner_lp : ∀ (X₁ X₂ : Matrix.SymmFrobenius (Fin n)) (t₁ t₂ : ℝ),
          inner ℝ (eLin.symm (X₁, t₁)) (eLin.symm (X₂, t₂)) = inner ℝ X₁ X₂ + t₁ * t₂ := by
        intro X₁ X₂ t₁ t₂
        have h1 : ∀ X t, (eLin.symm (X, t)).ofLp.1 = X := fun _ _ ↦ rfl
        have h2 : ∀ X t, (eLin.symm (X, t)).ofLp.2 = t := fun _ _ ↦ rfl
        rw [WithLp.prod_inner_apply, h1, h1, h2, h2, RCLike.inner_apply, conj_trivial]
        ring
      have hz₀_neg : ∀ g ∈ G, inner ℝ g z₀ < 0 := by
        intro g hg
        rcases hg with ((⟨A, hA, rfl⟩ | ⟨v, hv, rfl⟩) | rfl)
        · rw [hinner_lp]
          linarith [hXbar_lt A hA]
        · rw [hinner_lp, inner_neg_left, inner_outerSelf_eq, zero_mul, add_zero, neg_lt_zero]
          exact posDef_quadForm_pos_of_unitSphere hXbarPD hv
        · rw [hinner_lp, inner_zero_left]
          norm_num
      have hcont_z₀ : Continuous (fun g : E ↦ inner ℝ g z₀) :=
        continuous_id.inner continuous_const
      obtain ⟨gMax, hgMax_mem, hgMax⟩ :=
        hG_comp.exists_isMaxOn hG_ne hcont_z₀.continuousOn
      set δ : ℝ := -inner ℝ gMax z₀
      have hδ : 0 < δ := neg_pos.mpr (hz₀_neg gMax hgMax_mem)
      have hG_bound : ∀ g ∈ G, inner ℝ g z₀ ≤ -δ := by
        intro g hg
        have hle : inner ℝ g z₀ ≤ inner ℝ gMax z₀ := hgMax hg
        linarith
      let Hconv : Set E := convexHull ℝ G
      have hHconv_comp : IsCompact Hconv :=
        isCompact_convexHull_of_finiteDimensional hG_comp hG_ne
      have hHconv_conv : Convex ℝ Hconv := convex_convexHull ℝ G
      have hHconv_bound : ∀ y ∈ Hconv, inner ℝ y z₀ ≤ -δ := by
        intro y hy
        obtain ⟨ι, _, z, w, hzG, _, _, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hy
        simp only [sum_inner, real_inner_smul_left]
        calc
          ∑ i : ι, w i * inner ℝ (z i) z₀
              ≤ ∑ i : ι, w i * (-δ) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hG_bound (z i) (hzG ⟨i, rfl⟩))
                (le_of_lt (‹∀ i, 0 < w i› i))
          _ = (∑ i : ι, w i) * (-δ) := (Finset.sum_mul _ _ _).symm
          _ = -δ := by rw [hw1, one_mul]
      let Cset : Set E := {w | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ Hconv, w = t • y}
      have hCset_closed : IsClosed Cset := by
        rw [← isSeqClosed_iff_isClosed]
        intro u w hu hlim
        choose t ht0 y hyH huy using hu
        have hlim_inner : Filter.Tendsto (fun k ↦ -inner ℝ (u k) z₀)
            Filter.atTop (nhds (-inner ℝ w z₀)) :=
          hcont_z₀.neg.continuousAt.tendsto.comp hlim
        obtain ⟨M₀, hM₀⟩ := hlim_inner.bddAbove_range
        let M : ℝ := max 0 M₀ / δ
        have hmem_prod : ∀ k, (t k, y k) ∈ Set.Icc 0 M ×ˢ Hconv := by
          intro k
          refine ⟨⟨ht0 k, (le_div_iff₀ hδ).mpr ?_⟩, hyH k⟩
          have hk_le : t k * δ ≤ -inner ℝ (u k) z₀ := by
            rw [huy k, real_inner_smul_left]
            nlinarith [hHconv_bound (y k) (hyH k), ht0 k]
          exact hk_le.trans ((hM₀ ⟨k, rfl⟩).trans (le_max_right _ _))
        obtain ⟨⟨tLim, yLim⟩, ⟨htLim, hyLim⟩, φ, hφ_mono, hφ_lim⟩ :=
          (isCompact_Icc.prod hHconv_comp).tendsto_subseq hmem_prod
        have hu_sub : Filter.Tendsto (fun k ↦ u (φ k)) Filter.atTop (nhds (tLim • yLim)) := by
          have heq : (fun k ↦ u (φ k)) = (fun p : ℝ × E ↦ p.1 • p.2) ∘
              (fun k ↦ (t (φ k), y (φ k))) := funext fun k ↦ huy (φ k)
          rw [heq]
          exact (continuous_fst.smul continuous_snd).continuousAt.tendsto.comp hφ_lim
        have hw_eq : w = tLim • yLim :=
          tendsto_nhds_unique (hlim.comp hφ_mono.tendsto_atTop) hu_sub
        exact ⟨tLim, htLim.1, yLim, hyLim, hw_eq⟩
      let KCone : ProperCone ℝ E :=
        { carrier := Cset
          zero_mem' :=
            ⟨0, le_rfl, g₀, subset_convexHull ℝ G (by simp [G]), (zero_smul ℝ g₀).symm⟩
          add_mem' := by
            rintro _ _ ⟨t₁, ht₁, y₁, hy₁, rfl⟩ ⟨t₂, ht₂, y₂, hy₂, rfl⟩
            rcases eq_or_lt_of_le (add_nonneg ht₁ ht₂) with h0 | hpos
            · have ht10 : t₁ = 0 := by linarith
              have ht20 : t₂ = 0 := by linarith
              simp only [ht10, ht20, zero_smul, add_zero]
              exact ⟨0, le_rfl, g₀, subset_convexHull ℝ G (by simp [G]), (zero_smul ℝ g₀).symm⟩
            · refine ⟨t₁ + t₂, hpos.le,
                (t₁ / (t₁ + t₂)) • y₁ + (t₂ / (t₁ + t₂)) • y₂, ?_, ?_⟩
              · exact hHconv_conv hy₁ hy₂ (div_nonneg ht₁ hpos.le) (div_nonneg ht₂ hpos.le)
                  (by field_simp [hpos.ne'])
              · rw [smul_add, smul_smul, smul_smul,
                  mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
          smul_mem' := by
            rintro c _ ⟨t, ht, y, hy, rfl⟩
            exact ⟨(c : ℝ) * t, mul_nonneg c.2 ht, y, hy, (mul_smul (c : ℝ) t y).symm⟩
          isClosed' := hCset_closed }
      let zStar : E := eLin.symm (-C, yStar)
      have hzStar_mem : zStar ∈ KCone := by
        by_contra hzStar_nmem
        obtain ⟨p, hp_cone, hp_neg⟩ := KCone.hyperplane_separation' hzStar_nmem
        let q : E := -p
        have hq_cone : ∀ w ∈ KCone, inner ℝ w q ≤ 0 := fun w hw ↦ by
          rw [inner_neg_right, neg_nonpos]; exact hp_cone w hw
        have hq_pos : 0 < inner ℝ zStar q := by
          rw [inner_neg_right, neg_pos]; exact hp_neg
        let X' : Matrix.SymmFrobenius (Fin n) := (eLin q).1
        let t' : ℝ := (eLin q).2
        have hq_eq : q = eLin.symm (X', t') := (eLin.symm_apply_apply q).symm
        have ht'_nonneg : 0 ≤ t' := by
          have h0 := hq_cone g₀
            ⟨1, zero_le_one, g₀, subset_convexHull ℝ G (by simp [G]), (one_smul ℝ g₀).symm⟩
          rw [hq_eq, hinner_lp, inner_zero_left] at h0
          linarith
        have hX'_psd : X'.toMatrix.PosSemidef := by
          refine posSemidef_of_unitSphere X' fun v hv ↦ ?_
          have hv0 := hq_cone (gV v) ⟨1, zero_le_one, gV v,
            subset_convexHull ℝ G (Or.inl (Or.inr ⟨v, hv, rfl⟩)), (one_smul ℝ (gV v)).symm⟩
          rw [hq_eq, hinner_lp, inner_neg_left, zero_mul, add_zero, neg_nonpos] at hv0
          rwa [← inner_outerSelf_eq]
        have hX'_lin : ∀ A ∈ 𝒜, inner ℝ A X' ≤ t' * b := by
          intro A hA
          have hA0 := hq_cone (gA A) ⟨1, zero_le_one, gA A,
            subset_convexHull ℝ G (Or.inl (Or.inl ⟨A, hA, rfl⟩)), (one_smul ℝ (gA A)).symm⟩
          rw [hq_eq, hinner_lp] at hA0
          linarith
        have hstrict_ineq : inner ℝ C X' < t' * yStar := by
          rw [hq_eq, hinner_lp, inner_neg_left] at hq_pos
          linarith
        rcases eq_or_lt_of_le ht'_nonneg with ht0 | htpos
        · rw [← ht0, zero_mul] at hstrict_ineq hX'_lin
          let s : ℝ := (inner ℝ C Xbar - yStar + 1) / (-inner ℝ C X')
          have hspos : 0 < s := by
            have hy_le : yStar ≤ inner ℝ C Xbar := by
              rw [← EReal.coe_le_coe_iff, ← hyStar, sisdpOptVal_def]
              exact sInf_le ⟨Xbar, ⟨hXbarPD.posSemidef, fun A hA ↦ (hXbar_lt A hA).le⟩, rfl⟩
            exact div_pos (by linarith) (neg_pos.mpr hstrict_ineq)
          have hX_mem : Xbar + s • X' ∈ admissibleSet n 𝒜 b := by
            rw [mem_admissibleSet_iff]
            refine ⟨?_, fun A hA ↦ ?_⟩
            · rw [map_add, map_smul]
              exact hXbarPD.posSemidef.add (hX'_psd.smul hspos.le)
            · rw [inner_add_right, real_inner_smul_right]
              nlinarith [hXbar_lt A hA, hX'_lin A hA]
          have hy_le : yStar ≤ inner ℝ C (Xbar + s • X') := by
            rw [← EReal.coe_le_coe_iff, ← hyStar, sisdpOptVal_def]
            exact sInf_le ⟨Xbar + s • X', hX_mem, rfl⟩
          rw [inner_add_right, real_inner_smul_right] at hy_le
          have hs_prod : s * inner ℝ C X' = -(inner ℝ C Xbar - yStar + 1) := by
            dsimp only [s]
            field_simp [hstrict_ineq.ne]
          linarith
        · have hX_mem : (t'⁻¹) • X' ∈ admissibleSet n 𝒜 b := by
            rw [mem_admissibleSet_iff]
            refine ⟨?_, fun A hA ↦ ?_⟩
            · rw [map_smul]
              exact hX'_psd.smul (inv_nonneg.mpr htpos.le)
            · rw [real_inner_smul_right, ← div_eq_inv_mul, div_le_iff₀' htpos]
              exact hX'_lin A hA
          have hy_le : yStar ≤ inner ℝ C ((t'⁻¹) • X') := by
            rw [← EReal.coe_le_coe_iff, ← hyStar, sisdpOptVal_def]
            exact sInf_le ⟨(t'⁻¹) • X', hX_mem, rfl⟩
          rw [real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀' htpos] at hy_le
          linarith
      obtain ⟨t, ht0, y, hyH, hzy⟩ := hzStar_mem
      obtain ⟨ι, _, z, w, hzG, _, hw0, _, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hyH
      let FA : Finset ι := Finset.univ.filter (fun i ↦ z i ∈ gA '' 𝒜)
      let FV : Finset ι := Finset.univ.filter (fun i ↦ z i ∉ gA '' 𝒜 ∧ z i ∈ gV '' S)
      let F₀ : Finset ι := Finset.univ.filter (fun i ↦ z i ∉ gA '' 𝒜 ∧ z i ∉ gV '' S)
      obtain ⟨A₀, hA₀⟩ := h𝒜ne
      let A_of : ι → Matrix.SymmFrobenius (Fin n) :=
        fun i ↦ if h : z i ∈ gA '' 𝒜 then Classical.choose h else A₀
      have hA_of_mem : ∀ i ∈ FA, A_of i ∈ 𝒜 := by
        intro i hi
        have hmem : z i ∈ gA '' 𝒜 := (Finset.mem_filter.mp hi).2
        simp only [A_of, hmem, ↓reduceDIte]
        exact (Classical.choose_spec hmem).1
      have hA_of_eq : ∀ i ∈ FA, z i = gA (A_of i) := by
        intro i hi
        have hmem : z i ∈ gA '' 𝒜 := (Finset.mem_filter.mp hi).2
        simp only [A_of, hmem, ↓reduceDIte]
        exact (Classical.choose_spec hmem).2.symm
      let v_of : ι → EuclideanSpace ℝ (Fin n) :=
        fun i ↦ if h : z i ∈ gV '' S then Classical.choose h else 0
      have hv_of_eq : ∀ i ∈ FV, z i = gV (v_of i) := by
        intro i hi
        have hmem : z i ∈ gV '' S := (Finset.mem_filter.mp hi).2.2
        simp only [v_of, hmem, ↓reduceDIte]
        exact (Classical.choose_spec hmem).2.symm
      have hF₀_eq : ∀ i ∈ F₀, z i = g₀ := by
        intro i hi
        have hiProp := (Finset.mem_filter.mp hi).2
        have hiG := hzG ⟨i, rfl⟩
        rcases hiG with ((h1 | h2) | h3)
        · exact absurd h1 hiProp.1
        · exact absurd h2 hiProp.2
        · exact h3
      have hF_split : ∀ {M : Type} [AddCommMonoid M] (f : ι → M),
          (∑ i : ι, f i) = (∑ i ∈ FA, f i) + (∑ i ∈ FV, f i) + (∑ i ∈ F₀, f i) := by
        intro M _ f
        have hsub1 : (Finset.univ : Finset ι) = FA ∪ (FV ∪ F₀) := by
          ext i
          simp only [FA, FV, F₀, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
          tauto
        have hdisj1 : Disjoint FA (FV ∪ F₀) := by
          rw [Finset.disjoint_left]
          intro i hiA hiVF
          simp only [FA, FV, F₀, Finset.mem_union, Finset.mem_filter] at hiA hiVF
          tauto
        have hdisj2 : Disjoint FV F₀ := by
          rw [Finset.disjoint_left]
          intro i hiV hi0
          simp only [FV, F₀, Finset.mem_filter] at hiV hi0
          tauto
        rw [hsub1, Finset.sum_union hdisj1, Finset.sum_union hdisj2, add_assoc]
      have hsum_F : t • (∑ i : ι, w i • z i) = ∑ i : ι, (t * w i) • z i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ smul_smul t (w i) (z i)
      have hzy' : zStar =
          (∑ i ∈ FA, (t * w i) • gA (A_of i)) +
            (∑ i ∈ FV, (t * w i) • gV (v_of i)) +
            (∑ i ∈ F₀, (t * w i) • g₀) := by
        rw [hzy, hsum_F, hF_split]
        congr 1
        · congr 1
          · exact Finset.sum_congr rfl fun i hi ↦ by rw [← hA_of_eq i hi]
          · exact Finset.sum_congr rfl fun i hi ↦ by rw [← hv_of_eq i hi]
        · exact Finset.sum_congr rfl fun i hi ↦ by rw [hF₀_eq i hi]
      let proj1 : E →ₗ[ℝ] Matrix.SymmFrobenius (Fin n) :=
        (LinearMap.fst ℝ (Matrix.SymmFrobenius (Fin n)) ℝ).comp eLin.toLinearMap
      let proj2 : E →ₗ[ℝ] ℝ :=
        (LinearMap.snd ℝ (Matrix.SymmFrobenius (Fin n)) ℝ).comp eLin.toLinearMap
      have hcomp1 : -C =
          (∑ i ∈ FA, (t * w i) • A_of i) -
            (∑ i ∈ FV, (t * w i) • Matrix.SymmFrobenius.outerSelf (v_of i)) := by
        have h1 := congrArg proj1 hzy'
        simp only [map_add, map_sum, map_smul] at h1
        have hp1_z : proj1 zStar = -C := by simp [proj1, zStar]
        have hp1_A : ∀ i, proj1 (gA (A_of i)) = A_of i := fun i ↦ by simp [proj1, gA]
        have hp1_V : ∀ i, proj1 (gV (v_of i)) =
            -Matrix.SymmFrobenius.outerSelf (v_of i) := fun i ↦ by simp [proj1, gV]
        have hp1_0 : proj1 g₀ = 0 := by simp [proj1, g₀]
        simp_rw [hp1_z, hp1_A, hp1_V, hp1_0, smul_zero, Finset.sum_const_zero, add_zero,
          smul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg] at h1
        exact h1
      have hcomp2 : yStar ≤ -(∑ i ∈ FA, t * w i) * b := by
        have h2 := congrArg proj2 hzy'
        simp only [map_add, map_sum, map_smul, smul_eq_mul] at h2
        have hp2_z : proj2 zStar = yStar := by simp [proj2, zStar]
        have hp2_A : ∀ i, proj2 (gA (A_of i)) = -b := fun i ↦ by simp [proj2, gA]
        have hp2_V : ∀ i, proj2 (gV (v_of i)) = 0 := fun i ↦ by simp [proj2, gV]
        have hp2_0 : proj2 g₀ = -1 := by simp [proj2, g₀]
        simp_rw [hp2_z, hp2_A, hp2_V, hp2_0, mul_zero, Finset.sum_const_zero, add_zero] at h2
        have hF₀_nonneg : 0 ≤ ∑ i ∈ F₀, t * w i :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg ht0 (le_of_lt (hw0 i))
        have hrewA : (∑ i ∈ FA, (t * w i) * (-b)) = -(∑ i ∈ FA, t * w i) * b := by
          rw [← Finset.sum_mul]; ring
        have hrew0 : (∑ i ∈ F₀, (t * w i) * (-1)) = -(∑ i ∈ F₀, t * w i) := by
          rw [← Finset.sum_mul]; ring
        rw [hrewA, hrew0] at h2
        linarith
      let P : Matrix.SymmFrobenius (Fin n) :=
        ∑ i ∈ FV, (t * w i) • Matrix.SymmFrobenius.outerSelf (v_of i)
      have hP_psd : P.toMatrix.PosSemidef := by
        change (∑ i ∈ FV, (t * w i) • Matrix.SymmFrobenius.outerSelf (v_of i)).toMatrix.PosSemidef
        rw [map_sum]
        refine Matrix.posSemidef_sum FV fun i _ ↦ ?_
        rw [map_smul]
        exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf (v_of i)).smul
          (mul_nonneg ht0 (le_of_lt (hw0 i)))
      obtain ⟨u, μ, hu_ball, hμ_nonneg, hP_eq⟩ := psd_eq_sum_eigenvalues_outerSelf P hP_psd
      obtain ⟨s', _, hs'card, w', hw', hsumA_eq, hsumW_le⟩ :=
        cone_caratheodory_aux hstrict FA A_of hA_of_mem (fun i ↦ t * w i)
          (fun i _ ↦ mul_nonneg ht0 (le_of_lt (hw0 i)))
      let eS := s'.equivFin
      let A_slot : Fin (nBar n) → Matrix.SymmFrobenius (Fin n) :=
        fun j ↦ if hj : j.1 < s'.card then A_of (eS.symm ⟨j.1, hj⟩).1 else A₀
      let lam : Fin (nBar n) → ℝ :=
        fun j ↦ if hj : j.1 < s'.card then w' (eS.symm ⟨j.1, hj⟩).1 else 0
      let v_slot : Fin (nBar n) → EuclideanSpace ℝ (Fin n) :=
        fun j ↦ if hj : j.1 < n then u ⟨j.1, hj⟩ else 0
      let mu_slot : Fin (nBar n) → ℝ :=
        fun j ↦ if hj : j.1 < n then μ ⟨j.1, hj⟩ else 0
      let dbarStar : Fin (nBar n) → SemiInfiniteParam n := fun j ↦ (A_slot j, v_slot j)
      have hdStar_mem : dbarStar ∈ sampledConstraintSet n 𝒜 := by
        rw [mem_sampledConstraintSet_iff]
        intro j
        refine ⟨?_, ?_⟩
        · dsimp only [dbarStar, A_slot]
          split_ifs with hj
          · exact hA_of_mem _ (‹s' ⊆ FA› (eS.symm ⟨j.1, hj⟩).2)
          · exact hA₀
        · dsimp only [dbarStar, v_slot]
          split_ifs with hj
          · exact hu_ball ⟨j.1, hj⟩
          · exact zero_mem_unitBall n
      have hlam_nonneg : ∀ j, 0 ≤ lam j := by
        intro j
        dsimp only [lam]
        split_ifs with hj
        · exact hw' _ (eS.symm ⟨j.1, hj⟩).2
        · exact le_rfl
      have hmu_nonneg : ∀ j, 0 ≤ mu_slot j := by
        intro j
        dsimp only [mu_slot]
        split_ifs with hj
        · exact hμ_nonneg ⟨j.1, hj⟩
        · exact le_rfl
      have hA_slot_sum :
          ∑ j : Fin (nBar n), lam j • A_slot j = ∑ i ∈ FA, (t * w i) • A_of i := by
        rw [← hsumA_eq]
        let fA : ℕ → Matrix.SymmFrobenius (Fin n) := fun k ↦
          if hk : k < s'.card then w' (eS.symm ⟨k, hk⟩).1 • A_of (eS.symm ⟨k, hk⟩).1 else 0
        have hleft : ∑ j : Fin (nBar n), lam j • A_slot j = ∑ j : Fin (nBar n), fA j.1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [lam, A_slot, fA]
          split_ifs <;> simp
        rw [hleft, sum_fin_split hs'card fA fun k hk ↦ by simp [fA, Nat.not_lt.mpr hk]]
        have hmid : ∑ i : Fin s'.card, fA i.1 = ∑ i : Fin s'.card,
            w' (eS.symm i).1 • A_of (eS.symm i).1 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [fA, i.2]
        rw [hmid, Fintype.sum_equiv eS.symm
          (fun i : Fin s'.card ↦ w' (eS.symm i).1 • A_of (eS.symm i).1)
          (fun g : s' ↦ w' g.1 • A_of g.1) (fun _ ↦ rfl),
          Finset.sum_coe_sort s' (fun i ↦ w' i • A_of i)]
      have hlam_sum_le : yStar ≤ -(∑ j : Fin (nBar n), lam j) * b := by
        have hlam_eq : ∑ j : Fin (nBar n), lam j = ∑ i ∈ s', w' i := by
          let fl : ℕ → ℝ := fun k ↦ if hk : k < s'.card then w' (eS.symm ⟨k, hk⟩).1 else 0
          have hleft : ∑ j : Fin (nBar n), lam j = ∑ j : Fin (nBar n), fl j.1 := rfl
          rw [hleft, sum_fin_split hs'card fl fun k hk ↦ by simp [fl, Nat.not_lt.mpr hk]]
          have hmid : ∑ i : Fin s'.card, fl i.1 = ∑ i : Fin s'.card, w' (eS.symm i).1 :=
            Finset.sum_congr rfl fun i _ ↦ by simp [fl, i.2]
          rw [hmid, Fintype.sum_equiv eS.symm
            (fun i : Fin s'.card ↦ w' (eS.symm i).1)
            (fun g : s' ↦ w' g.1) (fun _ ↦ rfl),
            Finset.sum_coe_sort s' w']
        rw [hlam_eq]
        exact hcomp2.trans hsumW_le
      have hv_slot_sum :
          ∑ j : Fin (nBar n), mu_slot j • Matrix.SymmFrobenius.outerSelf (v_slot j) = P := by
        rw [hP_eq]
        let fV : ℕ → Matrix.SymmFrobenius (Fin n) := fun k ↦
          if hk : k < n then μ ⟨k, hk⟩ • Matrix.SymmFrobenius.outerSelf (u ⟨k, hk⟩) else 0
        have hleft : ∑ j : Fin (nBar n), mu_slot j • Matrix.SymmFrobenius.outerSelf (v_slot j) =
            ∑ j : Fin (nBar n), fV j.1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [mu_slot, v_slot, fV]
          split_ifs <;> simp
        rw [hleft, sum_fin_split (le_nBar n) fV fun k hk ↦ by simp [fV, Nat.not_lt.mpr hk]]
        exact Finset.sum_congr rfl fun r _ ↦ by simp [fV, r.2]
      have hC_repr : C =
          (∑ j : Fin (nBar n), mu_slot j • Matrix.SymmFrobenius.outerSelf (v_slot j)) -
            (∑ j : Fin (nBar n), lam j • A_slot j) := by
        rw [hv_slot_sum, hA_slot_sum]
        have hneg : -C = (∑ i ∈ FA, (t * w i) • A_of i) - P := hcomp1
        rw [← neg_neg C, hneg]
        abel
      have hlower_bound : (yStar : EReal) ≤ relaxedValue n C b dbarStar := by
        rw [relaxedValue_def]
        refine le_sInf ?_
        rintro _ ⟨X, hX, rfl⟩
        rw [EReal.coe_le_coe_iff]
        rw [mem_relaxedFeasibleSet_iff] at hX
        have hinner : inner ℝ C X =
            (∑ j : Fin (nBar n), mu_slot j *
              ((dbarStar j).2.ofLp ⬝ᵥ (X.toMatrix *ᵥ (dbarStar j).2.ofLp))) -
            (∑ j : Fin (nBar n), lam j * inner ℝ (dbarStar j).1 X) := by
          conv_lhs => rw [hC_repr]
          rw [inner_sub_left, sum_inner, sum_inner]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [real_inner_smul_left, inner_outerSelf_eq]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [real_inner_smul_left]
        have hterm1 : 0 ≤ ∑ j : Fin (nBar n), mu_slot j *
            ((dbarStar j).2.ofLp ⬝ᵥ (X.toMatrix *ᵥ (dbarStar j).2.ofLp)) :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmu_nonneg j) (hX j).2
        have hterm2 : ∑ j : Fin (nBar n), lam j * inner ℝ (dbarStar j).1 X ≤
            (∑ j : Fin (nBar n), lam j) * b := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hX j).1 (hlam_nonneg j)
        linarith
      have hval_eq : sisdpOptVal n C 𝒜 b = relaxedValue n C b dbarStar := by
        refine le_antisymm (hyStar ▸ hlower_bound) (relaxedValue_le_sisdpOptVal hdStar_mem)
      exact ⟨dbarStar, hdStar_mem,
        fun dbar hdbar ↦ (relaxedValue_le_sisdpOptVal hdbar).trans hval_eq.le, hval_eq⟩

/-- **Real-valued Exact Relaxation Corollary**: when `sisdpOptVal n C 𝒜 b ≠ ⊥` under the
hypotheses of Theorem `\ref{thrm:mtns:value_func_equality}`, the `EReal` relaxed value equals
`(relaxedValueReal n C b dbarStar : EReal)` and bounds every bounded-below relaxation. -/
theorem value_func_equality_real {n : ℕ} (C : Matrix.SymmFrobenius (Fin n))
    {𝒜 : Set (Matrix.SymmFrobenius (Fin n))} (h𝒜 : IsCompact 𝒜) (h𝒜ne : 𝒜.Nonempty)
    (b : ℝ) (hstrict : IsStrictlyFeasible n 𝒜 b)
    (hfin : sisdpOptVal n C 𝒜 b ≠ ⊥) :
    ∃ dbarStar ∈ sampledConstraintSet n 𝒜,
      (∀ dbar ∈ sampledConstraintSet n 𝒜,
        BddBelow ((fun X ↦ inner ℝ C X) '' relaxedFeasibleSet n b dbar) →
          relaxedValueReal n C b dbar ≤ relaxedValueReal n C b dbarStar) ∧
      relaxedValueReal n C b dbarStar = (sisdpOptVal n C 𝒜 b).toReal := by
  obtain ⟨dbarStar, hdStar, hmax, heq⟩ := value_func_equality C h𝒜 h𝒜ne b hstrict
  have hne_top : sisdpOptVal n C 𝒜 b ≠ ⊤ := by
    obtain ⟨Xadm, hXadm⟩ := hstrict.admissibleSet_nonempty
    rw [sisdpOptVal_def]
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (sInf_le ⟨Xadm, hXadm, rfl⟩)
  have hstar_eq : relaxedValueReal n C b dbarStar = (sisdpOptVal n C 𝒜 b).toReal := by
    rw [heq, relaxedValue_def, relaxedValueReal_def]
    set S : Set ℝ := (fun X ↦ inner ℝ C X) '' relaxedFeasibleSet n b dbarStar
    have himg : (fun X ↦ (inner ℝ C X : EReal)) '' relaxedFeasibleSet n b dbarStar =
        ((↑) : ℝ → EReal) '' S := by
      ext z; simp [S]
    rw [himg]
    have hSne : S.Nonempty := (hstrict.admissibleSet_nonempty.mono
      (admissibleSet_subset_relaxedFeasibleSet hdStar)).image _
    have hSbot : sInf (((↑) : ℝ → EReal) '' S) ≠ ⊥ := by
      rw [← himg, ← relaxedValue_def, ← heq]; exact hfin
    have hStop : sInf (((↑) : ℝ → EReal) '' S) ≠ ⊤ := by
      rw [← himg, ← relaxedValue_def, ← heq]; exact hne_top
    have hcoe : sInf (((↑) : ℝ → EReal) '' S) =
        ((sInf (((↑) : ℝ → EReal) '' S)).toReal : EReal) :=
      (EReal.coe_toReal hStop hSbot).symm
    have hle_all : ∀ r ∈ S, (sInf (((↑) : ℝ → EReal) '' S)).toReal ≤ r := by
      intro r hr
      rw [← EReal.coe_le_coe_iff, ← hcoe]
      exact sInf_le ⟨r, hr, rfl⟩
    have hbdd : BddBelow S := ⟨_, fun r hr ↦ hle_all r hr⟩
    refine le_antisymm ?_ (le_csInf hSne hle_all)
    rw [← EReal.coe_le_coe_iff, ← hcoe]
    exact le_sInf fun z ⟨r, hr, hzr⟩ ↦ hzr ▸ EReal.coe_le_coe_iff.mpr (csInf_le hbdd hr)
  refine ⟨dbarStar, hdStar, fun dbar hdbar hbdd ↦ ?_, hstar_eq⟩
  have hne : (relaxedFeasibleSet n b dbar).Nonempty :=
    hstrict.admissibleSet_nonempty.mono (admissibleSet_subset_relaxedFeasibleSet hdbar)
  have hcoe_db : relaxedValue n C b dbar = (relaxedValueReal n C b dbar : EReal) :=
    relaxedValue_eq_coe_relaxedValueReal hne hbdd
  have hle_ereal := hmax dbar hdbar
  rw [hcoe_db, ← heq, ← EReal.coe_toReal hne_top hfin, EReal.coe_le_coe_iff] at hle_ereal
  exact hle_ereal.trans hstar_eq.symm.le

/-- Non-vacuous `Fin 2` witness jointly satisfying all hypotheses of
Theorem `\ref{thrm:mtns:value_func_equality}` (`IsCompact 𝒜`, `𝒜.Nonempty`,
`IsStrictlyFeasible 2 𝒜 1`) and exhibiting the exact value equality `sisdpOptVal = 0`. -/
theorem fin2_sisdp_value_equality_witness :
    let I2 : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
    let 𝒜 : Set (Matrix.SymmFrobenius (Fin 2)) := Metric.closedBall I2 (1 / 2)
    IsCompact 𝒜 ∧ 𝒜.Nonempty ∧ IsStrictlyFeasible 2 𝒜 1 ∧
      ∃ dbarStar ∈ sampledConstraintSet 2 𝒜,
        sisdpOptVal 2 I2 𝒜 1 = relaxedValue 2 I2 1 dbarStar ∧
        sisdpOptVal 2 I2 𝒜 1 = (0 : EReal) := by
  intro I2 𝒜
  have hcomp : IsCompact 𝒜 := isCompact_closedBall I2 (1 / 2)
  have hne : 𝒜.Nonempty := ⟨I2, Metric.mem_closedBall_self (by norm_num)⟩
  have hstrict : IsStrictlyFeasible 2 𝒜 1 := by
    refine ⟨(1 / 4 : ℝ) • I2, ?_, fun A hA ↦ ?_⟩
    · rw [map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact Matrix.PosDef.one.smul (by norm_num)
    · rw [Metric.mem_closedBall, dist_eq_norm] at hA
      have hI2_norm_sq : ‖I2‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.SymmFrobenius.inner_eq_sum,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm]
        simp [Fin.sum_univ_two]
        norm_num
      have hI2_norm : ‖I2‖ ≤ 2 := by nlinarith [norm_nonneg I2]
      have hsplit : inner ℝ A ((1 / 4 : ℝ) • I2) =
          (1 / 4 : ℝ) * inner ℝ I2 I2 + (1 / 4 : ℝ) * inner ℝ (A - I2) I2 := by
        have hAeq : A = (A - I2) + I2 := (sub_add_cancel A I2).symm
        conv_lhs => rw [hAeq]
        rw [inner_add_left, real_inner_smul_right, real_inner_smul_right]
        ring
      have hcs : inner ℝ (A - I2) I2 ≤ ‖A - I2‖ * ‖I2‖ := real_inner_le_norm (A - I2) I2
      have hII : inner ℝ I2 I2 = 2 := by
        rw [real_inner_self_eq_norm_sq, hI2_norm_sq]
      nlinarith [norm_nonneg (A - I2), norm_nonneg I2]
  obtain ⟨dbarStar, hdStar, _, heq⟩ := value_func_equality I2 hcomp hne 1 hstrict
  have hval0 : sisdpOptVal 2 I2 𝒜 1 = (0 : EReal) := by
    rw [sisdpOptVal_def]
    have h0mem : (0 : Matrix.SymmFrobenius (Fin 2)) ∈ admissibleSet 2 𝒜 1 := by
      rw [mem_admissibleSet_iff]
      refine ⟨?_, fun A _ ↦ ?_⟩
      · change (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef
        exact Matrix.PosSemidef.zero
      · rw [inner_zero_right]; norm_num
    refine le_antisymm (sInf_le ⟨0, h0mem, by simp⟩) (le_sInf ?_)
    rintro _ ⟨X, hX, rfl⟩
    rw [EReal.coe_nonneg]
    rw [mem_admissibleSet_iff] at hX
    exact ProperCone.inner_nonneg_of_mem_psdCone
      (ProperCone.mem_psdCone_iff.mpr Matrix.PosSemidef.one)
      (ProperCone.mem_psdCone_iff.mpr hX.1)
  exact ⟨hcomp, hne, hstrict, dbarStar, hdStar, heq, hval0⟩

end MainTheorem

end Papers.arxiv_2408_15193

