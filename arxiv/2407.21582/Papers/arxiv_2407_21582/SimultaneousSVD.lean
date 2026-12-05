module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma, Sushil Singla, "Non-linear
   classification of finite-dimensional simple $C^*$-algebras", arXiv:2407.21582,
   https://arxiv.org/abs/2407.21582. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21582.LeftSymmetricVertices
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Simultaneous Singular Value Decomposition of Maximal Ortho-Chains (Lemma 3.8)

This module formalizes **Lemma 3.8** of Bojan Kuzma and Sushil Singla,
*Non-linear classification of finite-dimensional simple $C^*$-algebras* (`arXiv:2407.21582`),
proved under standard Lean axioms:

- Simultaneous singular value decomposition (`HasSimultaneousSVD`,
  `HasProjectiveSimultaneousSVD`, `HasReducedSimultaneousSVD`; `main.tex:402`).
- **Lemma 3.8 (`\label{lem7}`, Part 1 & adapted-basis Part 2)**: For any maximal loopless chain
  `(A_1, ..., A_n)` in `Γ₀`, `Γ`, or `Γ̂₀`, there exist matrices `B_1, ..., B_{n-1}` with
  `B_i^⊥ = A_i^⊥` (`1 ≤ i < n`) such that `{B_1, ..., B_{n-1}, A_n}` has a simultaneous SVD via
  unitaries `(U, V)`, and when `2 ≤ n` in `(M_n(ℝ), ℝ)`, `(M_n(ℂ), ℂ)`, or `(M_n(ℂ), ℝ)`,
  `U A_{n-1} Vᴴ` is also diagonal of the form `β • diag(1, ..., 1, μ)` with `β ≠ 0` and `‖μ‖ < 1`
  (`lemma_3_8_rclike`, `lemma_3_8_complex_real`, `lemma_3_8_quat`, and
  `lemma_3_8_projective_and_reduced_rclike`).

The `n = 2` counterexample and standard-frame repair for the second sentence of Lemma 3.8
(`main.tex:406-409`), together with Concluding Remarks 4(A)–4(B) and the penultimate-chain
extension cardinality invariant, are formalized in `PenultimateExtensions.lean`; see also
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21582

open Quaternion
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Matrix

/-! ### Section 1: Simultaneous singular value decomposition (`main.tex:402`) -/

section Defs

/-- A set `S` of matrices in `M_n(R)` has a simultaneous singular value decomposition if there
exist unitary matrices `U, V ∈ U_n(R)` such that `U M Vᴴ` is diagonal with nonnegative real entries
for every `M ∈ S` (`main.tex:402`). -/
def HasSimultaneousSVD {R : Type*} {n : ℕ} [Ring R] [StarRing R] [Algebra ℝ R]
    (S : Set (Matrix (Fin n) (Fin n) R)) : Prop :=
  ∃ U V : unitary (Matrix (Fin n) (Fin n) R),
    ∀ M ∈ S, ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧
      U.1 * M * V.1ᴴ = Matrix.diagonal fun i ↦ algebraMap ℝ R (d i)

theorem hasSimultaneousSVD_def {R : Type*} {n : ℕ} [Ring R] [StarRing R] [Algebra ℝ R]
    (S : Set (Matrix (Fin n) (Fin n) R)) :
    HasSimultaneousSVD S =
      ∃ U V : unitary (Matrix (Fin n) (Fin n) R),
        ∀ M ∈ S, ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧
          U.1 * M * V.1ᴴ = Matrix.diagonal fun i ↦ algebraMap ℝ R (d i) := by rfl

@[simp]
theorem hasSimultaneousSVD_iff {R : Type*} {n : ℕ} [Ring R] [StarRing R] [Algebra ℝ R]
    {S : Set (Matrix (Fin n) (Fin n) R)} :
    HasSimultaneousSVD S ↔
      ∃ U V : unitary (Matrix (Fin n) (Fin n) R),
        ∀ M ∈ S, ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧
          U.1 * M * V.1ᴴ = Matrix.diagonal fun i ↦ algebraMap ℝ R (d i) := by
  exact Iff.rfl

/-- A set of vertices in `Γ(M_n(R))` over `𝔽` has a simultaneous SVD if each vertex admits a
representative such that the resulting set of matrices has a simultaneous SVD (`main.tex:402`). -/
def HasProjectiveSimultaneousSVD (𝔽 : Type*) {R : Type*} {n : ℕ}
    [DivisionRing 𝔽] [Ring R] [StarRing R] [Algebra ℝ R] [Module 𝔽 (Matrix (Fin n) (Fin n) R)]
    (C : Set (ℙ 𝔽 (Matrix (Fin n) (Fin n) R))) : Prop :=
  ∃ rep : C → Matrix (Fin n) (Fin n) R,
    (∀ p : C, ∃ hp : rep p ≠ 0, Projectivization.mk 𝔽 (rep p) hp = p.1) ∧
      HasSimultaneousSVD (Set.range rep)

@[simp]
theorem hasProjectiveSimultaneousSVD_iff {𝔽 R : Type*} {n : ℕ}
    [DivisionRing 𝔽] [Ring R] [StarRing R] [Algebra ℝ R] [Module 𝔽 (Matrix (Fin n) (Fin n) R)]
    {C : Set (ℙ 𝔽 (Matrix (Fin n) (Fin n) R))} :
    HasProjectiveSimultaneousSVD 𝔽 C ↔
      ∃ rep : C → Matrix (Fin n) (Fin n) R,
        (∀ p : C, ∃ hp : rep p ≠ 0, Projectivization.mk 𝔽 (rep p) hp = p.1) ∧
          HasSimultaneousSVD (Set.range rep) := by
  exact Iff.rfl

/-- A set of vertices in `Γ̂₀(M_n(R))` (or any twin quotient of a digraph `D` on `M_n(R)`) has a
simultaneous SVD if each vertex admits a representative such that the resulting set of matrices has
a simultaneous SVD (`main.tex:402`). -/
def HasReducedSimultaneousSVD {R : Type*} {n : ℕ} [Ring R] [StarRing R] [Algebra ℝ R]
    {D : Digraph (Matrix (Fin n) (Fin n) R)} (C : Set D.TwinClass) : Prop :=
  ∃ rep : C → Matrix (Fin n) (Fin n) R,
    (∀ q : C, ⟦rep q⟧ = q.1) ∧ HasSimultaneousSVD (Set.range rep)

@[simp]
theorem hasReducedSimultaneousSVD_iff {R : Type*} {n : ℕ} [Ring R] [StarRing R] [Algebra ℝ R]
    {D : Digraph (Matrix (Fin n) (Fin n) R)} {C : Set D.TwinClass} :
    HasReducedSimultaneousSVD C ↔
      ∃ rep : C → Matrix (Fin n) (Fin n) R,
        (∀ q : C, ⟦rep q⟧ = q.1) ∧ HasSimultaneousSVD (Set.range rep) := by
  exact Iff.rfl

end Defs

/-! ### Section 2: Orthonormal flag bases for `RCLike` and right-quaternionic chains -/

section FlagBases

private theorem exists_orthonormal_flag_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (S : Fin n → Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (hmono : ∀ i j : Fin n, i ≤ j → S i ≤ S j)
    (hdim : ∀ i : Fin n, Module.finrank 𝕜 (S i) = i.1 + 1) :
    ∀ m : ℕ, (hm : m ≤ n) →
      ∃ u : Fin m → EuclideanSpace 𝕜 (Fin n),
        (∀ i : Fin m, u i ∈ S ⟨i.1, lt_of_lt_of_le i.2 hm⟩) ∧
        Orthonormal 𝕜 u ∧
        ∀ i : Fin m, Submodule.span 𝕜 (u '' {j : Fin m | j ≤ i}) =
          S ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  | 0, _ =>
    ⟨Fin.elim0, fun i ↦ i.elim0,
      orthonormal_iff_ite.mpr fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | m + 1, hm1 => by
    have hm : m ≤ n := Nat.le_of_succ_le hm1
    obtain ⟨u₀, hu₀_mem, hu₀_on, hu₀_span⟩ := exists_orthonormal_flag_rclike S hmono hdim m hm
    let S_top : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) := S ⟨m, hm1⟩
    have hu₀_in_top : ∀ j : Fin m, u₀ j ∈ S_top := fun j ↦
      hmono ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ⟨m, hm1⟩ (Fin.le_iff_val_le_val.mpr j.2.le) (hu₀_mem j)
    let W₀ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) := Submodule.span 𝕜 (Set.range u₀)
    have hW₀_dim : Module.finrank 𝕜 W₀ = m := by
      rw [finrank_span_eq_card hu₀_on.linearIndependent, Fintype.card_fin]
    have hnot_le : ¬ S_top ≤ W₀ := fun hle ↦ by
      have hfr := Submodule.finrank_mono hle
      rw [hdim ⟨m, hm1⟩, hW₀_dim] at hfr
      dsimp at hfr
      omega
    obtain ⟨y, hyS, hyW⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    let y' : EuclideanSpace 𝕜 (Fin n) := y - ∑ j : Fin m, ⟪u₀ j, y⟫_𝕜 • u₀ j
    have hy'_mem : y' ∈ S_top :=
      S_top.sub_mem hyS (S_top.sum_mem fun j _ ↦ S_top.smul_mem _ (hu₀_in_top j))
    have hy'_ne : y' ≠ 0 := fun h0 ↦ hyW (by
      rw [sub_eq_zero.mp h0]
      exact Submodule.sum_mem W₀ fun j _ ↦ W₀.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
    have hy'_orth : ∀ j : Fin m, ⟪u₀ j, y'⟫_𝕜 = 0 := fun j ↦ by
      simp only [y', inner_sub_right, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single j]
      · rw [orthonormal_iff_ite.mp hu₀_on j j, ite_eq_left rfl, mul_one, sub_self]
      · intro l _ hlj
        rw [orthonormal_iff_ite.mp hu₀_on j l, ite_eq_right (Ne.symm hlj), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hn_pos : 0 < ‖y'‖ := norm_pos_iff.mpr hy'_ne
    let um : EuclideanSpace 𝕜 (Fin n) := ((‖y'‖⁻¹ : ℝ) : 𝕜) • y'
    have hum_mem : um ∈ S_top := S_top.smul_mem _ hy'_mem
    have hum_norm : ‖um‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hn_pos),
        inv_mul_cancel₀ hn_pos.ne']
    have hum_orth : ∀ j : Fin m, ⟪u₀ j, um⟫_𝕜 = 0 := fun j ↦ by
      rw [inner_smul_right, hy'_orth j, mul_zero]
    let u : Fin (m + 1) → EuclideanSpace 𝕜 (Fin n) :=
      fun i ↦ if hi : i.1 < m then u₀ ⟨i.1, hi⟩ else um
    have hu_mem : ∀ i : Fin (m + 1), u i ∈ S ⟨i.1, lt_of_lt_of_le i.2 hm1⟩ := fun i ↦ by
      dsimp [u]
      split_ifs with hi
      · exact hu₀_mem ⟨i.1, hi⟩
      · have hfin : (⟨i.1, lt_of_lt_of_le i.2 hm1⟩ : Fin n) = ⟨m, hm1⟩ :=
          Fin.ext (by have := i.2; dsimp; omega)
        rw [hfin]; exact hum_mem
    have hu_on : Orthonormal 𝕜 u := by
      rw [orthonormal_iff_ite]
      intro i j
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · simp only [u, hi, hj, ↓reduceDIte]
        have heq_iff : (⟨i.1, hi⟩ : Fin m) = ⟨j.1, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
        simp only [orthonormal_iff_ite.mp hu₀_on ⟨i.1, hi⟩ ⟨j.1, hj⟩, heq_iff]
      · simp only [u, hi, hj, ↓reduceDIte]
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        rw [ite_eq_right hij, hum_orth ⟨i.1, hi⟩]
      · simp only [u, hi, hj, ↓reduceDIte]
        have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
        rw [ite_eq_right hij, inner_eq_zero_symm.mp (hum_orth ⟨j.1, hj⟩)]
      · simp only [u, hi, hj, ↓reduceDIte]
        have hij : i = j := Fin.ext (by have := i.2; have := j.2; omega)
        rw [ite_eq_left hij, inner_self_eq_norm_sq_to_K, hum_norm]; simp
    refine ⟨u, hu_mem, hu_on, fun i ↦ ?_⟩
    by_cases hi : i.1 < m
    · have himg : u '' {j : Fin (m + 1) | j ≤ i} = u₀ '' {j : Fin m | j ≤ ⟨i.1, hi⟩} := by
        ext x; constructor
        · rintro ⟨j, hj, rfl⟩
          have hj_lt : j.1 < m := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hj) hi
          refine ⟨⟨j.1, hj_lt⟩, Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hj), ?_⟩
          simp [u, hj_lt]
        · rintro ⟨j, hj, rfl⟩
          refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩,
            Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hj), ?_⟩
          simp [u, j.2]
      rw [himg, hu₀_span ⟨i.1, hi⟩]
    · have hset : u '' {j : Fin (m + 1) | j ≤ i} = Set.range u := by
        ext x; refine ⟨fun ⟨j, _, hx⟩ ↦ ⟨j, hx⟩, fun ⟨j, hx⟩ ↦
          ⟨j, Fin.le_iff_val_le_val.mpr (by have := i.2; have := j.2; omega), hx⟩⟩
      have hfin : (⟨i.1, lt_of_lt_of_le i.2 hm1⟩ : Fin n) = ⟨m, hm1⟩ :=
        Fin.ext (by have := i.2; dsimp; omega)
      rw [hset, hfin]
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦
          hmono ⟨j.1, lt_of_lt_of_le j.2 hm1⟩ ⟨m, hm1⟩
            (Fin.le_iff_val_le_val.mpr (by have := j.2; dsimp; omega)) (hu_mem j))) ?_
      rw [finrank_span_eq_card hu_on.linearIndependent, Fintype.card_fin, hdim ⟨m, hm1⟩]

private def quatVecInner {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : ℍ[ℝ] :=
  star x.ofLp ⬝ᵥ y.ofLp

private theorem quatVecInner_self {n : ℕ} (x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatVecInner x x = ((‖x‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [quatVecInner, dotProduct, Pi.star_apply]
  have hcast : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ),
      ((∑ r ∈ s, f r : ℝ) : ℍ[ℝ]) = ∑ r ∈ s, (f r : ℍ[ℝ]) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  rw [hcast]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]

private theorem quatVecInner_add_right {n : ℕ} (x y₁ y₂ : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatVecInner x (y₁ + y₂) = quatVecInner x y₁ + quatVecInner x y₂ :=
  dotProduct_add (star x.ofLp) y₁.ofLp y₂.ofLp

private theorem quatVecInner_sub_right {n : ℕ} (x y₁ y₂ : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatVecInner x (y₁ - y₂) = quatVecInner x y₁ - quatVecInner x y₂ :=
  dotProduct_sub (star x.ofLp) y₁.ofLp y₂.ofLp

private theorem quatVecInner_op_smul_right {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
    (q : ℍ[ℝ]) :
    quatVecInner x (MulOpposite.op q • y) = quatVecInner x y * q := by
  simp only [quatVecInner, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ (mul_assoc _ _ q).symm

private theorem quatVecInner_real_smul_right {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
    (r : ℝ) :
    quatVecInner x (r • y) = r • quatVecInner x y := by
  simp only [quatVecInner, dotProduct, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_smul_comm r (star (x.ofLp i)) (y.ofLp i)

private theorem quatVecInner_star_symm {n : ℕ} (x y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatVecInner y x = star (quatVecInner x y) := by
  simp only [quatVecInner, dotProduct, Pi.star_apply, star_sum, star_mul, star_star]

private theorem quat_right_linearIndependent_of_orthonormal {n m : ℕ}
    {u : Fin m → PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}
    (hnorm : ∀ i, ‖u i‖ = 1) (horth : ∀ i j, i ≠ j → quatVecInner (u i) (u j) = 0) :
    LinearIndependent ℍ[ℝ]ᵐᵒᵖ u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum_inner : ∀ (s : Finset (Fin m)),
      quatVecInner (u i) (∑ j ∈ s, g j • u j) =
        ∑ j ∈ s, quatVecInner (u i) (u j) * (g j).unop := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [quatVecInner]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, quatVecInner_add_right, ih, Finset.sum_insert ha]
      congr 1
      simpa using quatVecInner_op_smul_right (u i) (u a) (g a).unop
  have h0 := congrArg (quatVecInner (u i)) hg
  rw [hsum_inner, show quatVecInner (u i) 0 = 0 by simp [quatVecInner]] at h0
  rw [Finset.sum_eq_single i] at h0
  · rw [quatVecInner_self, hnorm i, one_pow, Quaternion.coe_one, one_mul] at h0
    exact MulOpposite.unop_injective h0
  · intro j _ hji; rw [horth i j hji.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem exists_orthonormal_flag_quat {n : ℕ}
    (S : Fin n → Submodule ℍ[ℝ]ᵐᵒᵖ (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))
    (hmono : ∀ i j : Fin n, i ≤ j → S i ≤ S j)
    (hdim : ∀ i : Fin n, Module.finrank ℍ[ℝ]ᵐᵒᵖ (S i) = i.1 + 1) :
    ∀ m : ℕ, (hm : m ≤ n) →
      ∃ u : Fin m → PiLp 2 fun _ : Fin n ↦ ℍ[ℝ],
        (∀ i : Fin m, u i ∈ S ⟨i.1, lt_of_lt_of_le i.2 hm⟩) ∧
        (∀ i : Fin m, ‖u i‖ = 1) ∧
        (∀ i j : Fin m, i ≠ j → quatVecInner (u i) (u j) = 0) ∧
        ∀ i : Fin m, Submodule.span ℍ[ℝ]ᵐᵒᵖ (u '' {j : Fin m | j ≤ i}) =
          S ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  | 0, _ =>
    ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | m + 1, hm1 => by
    have := finiteDimensional_quatPiLp_right n
    have hm : m ≤ n := Nat.le_of_succ_le hm1
    obtain ⟨u₀, hu₀_mem, hu₀_norm, hu₀_orth, hu₀_span⟩ :=
      exists_orthonormal_flag_quat S hmono hdim m hm
    let S_top : Submodule ℍ[ℝ]ᵐᵒᵖ (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := S ⟨m, hm1⟩
    have hu₀_in_top : ∀ j : Fin m, u₀ j ∈ S_top := fun j ↦
      hmono ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ⟨m, hm1⟩ (Fin.le_iff_val_le_val.mpr j.2.le) (hu₀_mem j)
    let W₀ : Submodule ℍ[ℝ]ᵐᵒᵖ (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :=
      Submodule.span ℍ[ℝ]ᵐᵒᵖ (Set.range u₀)
    have hu₀_li : LinearIndependent ℍ[ℝ]ᵐᵒᵖ u₀ :=
      quat_right_linearIndependent_of_orthonormal hu₀_norm hu₀_orth
    have hW₀_dim : Module.finrank ℍ[ℝ]ᵐᵒᵖ W₀ = m := by
      rw [finrank_span_eq_card hu₀_li, Fintype.card_fin]
    have hnot_le : ¬ S_top ≤ W₀ := fun hle ↦ by
      have hfr := Submodule.finrank_mono hle
      rw [hdim ⟨m, hm1⟩, hW₀_dim] at hfr
      dsimp at hfr
      omega
    obtain ⟨y, hyS, hyW⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    let y' : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] :=
      y - ∑ j : Fin m, MulOpposite.op (quatVecInner (u₀ j) y) • u₀ j
    have hy'_mem : y' ∈ S_top :=
      S_top.sub_mem hyS (S_top.sum_mem fun j _ ↦ S_top.smul_mem _ (hu₀_in_top j))
    have hy'_ne : y' ≠ 0 := fun h0 ↦ hyW (by
      rw [sub_eq_zero.mp h0]
      exact Submodule.sum_mem W₀ fun j _ ↦ W₀.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
    have hsum_inner : ∀ (j : Fin m) (s : Finset (Fin m)),
        quatVecInner (u₀ j) (∑ l ∈ s, MulOpposite.op (quatVecInner (u₀ l) y) • u₀ l) =
          ∑ l ∈ s, quatVecInner (u₀ j) (u₀ l) * quatVecInner (u₀ l) y := fun j s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [quatVecInner]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, quatVecInner_add_right, ih, Finset.sum_insert ha,
          quatVecInner_op_smul_right]
    have hy'_orth : ∀ j : Fin m, quatVecInner (u₀ j) y' = 0 := fun j ↦ by
      rw [quatVecInner_sub_right, hsum_inner, Finset.sum_eq_single j]
      · rw [quatVecInner_self, hu₀_norm j, one_pow, Quaternion.coe_one, one_mul, sub_self]
      · intro l _ hlj; rw [hu₀_orth j l hlj.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hn_pos : 0 < ‖y'‖ := norm_pos_iff.mpr hy'_ne
    let um : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := (‖y'‖⁻¹ : ℝ) • y'
    have hum_smul_op : um = MulOpposite.op ((‖y'‖⁻¹ : ℝ) : ℍ[ℝ]) • y' :=
      PiLp.ext fun r ↦ by
        change (‖y'‖⁻¹ : ℝ) • y'.ofLp r = y'.ofLp r * ((‖y'‖⁻¹ : ℝ) : ℍ[ℝ])
        rw [Quaternion.mul_coe_eq_smul]
    have hum_mem : um ∈ S_top := hum_smul_op ▸ S_top.smul_mem _ hy'_mem
    have hum_norm : ‖um‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']
    have hum_orth : ∀ j : Fin m, quatVecInner (u₀ j) um = 0 := fun j ↦ by
      rw [quatVecInner_real_smul_right, hy'_orth j, smul_zero]
    let u : Fin (m + 1) → PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] :=
      fun i ↦ if hi : i.1 < m then u₀ ⟨i.1, hi⟩ else um
    have hu_mem : ∀ i : Fin (m + 1), u i ∈ S ⟨i.1, lt_of_lt_of_le i.2 hm1⟩ := fun i ↦ by
      dsimp [u]; split_ifs with hi
      · exact hu₀_mem ⟨i.1, hi⟩
      · have hfin : (⟨i.1, lt_of_lt_of_le i.2 hm1⟩ : Fin n) = ⟨m, hm1⟩ :=
          Fin.ext (by have := i.2; dsimp; omega)
        rw [hfin]; exact hum_mem
    have hu_norm : ∀ i : Fin (m + 1), ‖u i‖ = 1 := fun i ↦ by
      dsimp [u]; split_ifs with hi
      · exact hu₀_norm ⟨i.1, hi⟩
      · exact hum_norm
    have hu_orth : ∀ i j : Fin (m + 1), i ≠ j → quatVecInner (u i) (u j) = 0 := fun i j hij ↦ by
      dsimp [u]; split_ifs with hi hj hj
      · exact hu₀_orth ⟨i.1, hi⟩ ⟨j.1, hj⟩ (by intro h; apply hij; simpa [Fin.ext_iff] using h)
      · exact hum_orth ⟨i.1, hi⟩
      · rw [quatVecInner_star_symm, hum_orth ⟨j.1, hj⟩, star_zero]
      · exact absurd (Fin.ext (by have := i.2; have := j.2; omega)) hij
    refine ⟨u, hu_mem, hu_norm, hu_orth, fun i ↦ ?_⟩
    by_cases hi : i.1 < m
    · have himg : u '' {j : Fin (m + 1) | j ≤ i} = u₀ '' {j : Fin m | j ≤ ⟨i.1, hi⟩} := by
        ext x; constructor
        · rintro ⟨j, hj, rfl⟩
          have hj_lt : j.1 < m := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hj) hi
          refine ⟨⟨j.1, hj_lt⟩, Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hj), ?_⟩
          simp [u, hj_lt]
        · rintro ⟨j, hj, rfl⟩
          refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩,
            Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hj), ?_⟩
          simp [u, j.2]
      rw [himg, hu₀_span ⟨i.1, hi⟩]
    · have hset : u '' {j : Fin (m + 1) | j ≤ i} = Set.range u := by
        ext x; refine ⟨fun ⟨j, _, hx⟩ ↦ ⟨j, hx⟩, fun ⟨j, hx⟩ ↦
          ⟨j, Fin.le_iff_val_le_val.mpr (by have := i.2; have := j.2; omega), hx⟩⟩
      have hfin : (⟨i.1, lt_of_lt_of_le i.2 hm1⟩ : Fin n) = ⟨m, hm1⟩ :=
        Fin.ext (by have := i.2; dsimp; omega)
      rw [hset, hfin]
      have hu_li := quat_right_linearIndependent_of_orthonormal hu_norm hu_orth
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦
          hmono ⟨j.1, lt_of_lt_of_le j.2 hm1⟩ ⟨m, hm1⟩
            (Fin.le_iff_val_le_val.mpr (by have := j.2; dsimp; omega)) (hu_mem j))) ?_
      rw [finrank_span_eq_card hu_li, Fintype.card_fin, hdim ⟨m, hm1⟩]

end FlagBases

/-! ### Section 3: Lemma 3.8 across `RCLike` and quaternionic models -/

section Lemma38

section Lemma38RCLike

open scoped Matrix.Norms.L2Operator

theorem unitary_mul_toEuclideanLin_norm' {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) 𝕜)) (x : EuclideanSpace 𝕜 (Fin n)) :
    ‖Matrix.toEuclideanLin U.1 x‖ = ‖x‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)
  have hUU : U.1ᴴ * U.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
  have hcomp : T U.1ᴴ (T U.1 x) = x := by
    ext i
    change (U.1ᴴ *ᵥ (U.1 *ᵥ x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have h1 : ⟪T U.1 x, T U.1 x⟫_𝕜 = ⟪x, x⟫_𝕜 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, Matrix.star_eq_conjTranspose, hcomp]
  have hre := congrArg RCLike.re h1
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hre

private theorem lemma_3_8_core_rclike {𝕜 𝔽 : Type*} [RCLike 𝕜] [RCLike 𝔽] {n : ℕ} [NeZero n]
    [NormedSpace 𝔽 (Matrix (Fin n) (Fin n) 𝕜)] [Module 𝔽 (EuclideanSpace 𝕜 (Fin n))]
    (toK : 𝔽 →+* 𝕜)
    (hsmul_vec : ∀ (α : 𝔽) (z : EuclideanSpace 𝕜 (Fin n)), α • z = toK α • z)
    (hreal_toK : ∀ r : ℝ, toK (r : 𝔽) = (r : 𝕜))
    (hlem33 : ∀ {X Y : Matrix (Fin n) (Fin n) 𝕜} (_ : X ≠ 0) (_ : Y ≠ 0),
      (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet X ⊆
        (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet Y ↔
      normAttainingSet X ⊆ normAttainingSet Y ∧
        ∃ α : 𝔽, α ≠ 0 ∧ ∀ u ∈ normAttainingSet X,
          Matrix.toEuclideanLin X u = α • Matrix.toEuclideanLin Y u)
    (hcor34 : ∀ {X Y : Matrix (Fin n) (Fin n) 𝕜} (_ : X ≠ 0) (_ : Y ≠ 0),
      (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet X =
        (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet Y ↔
      normAttainingSet X = normAttainingSet Y ∧
        ∃ α : 𝔽, α ≠ 0 ∧ ∀ u ∈ normAttainingSet X,
          Matrix.toEuclideanLin X u = α • Matrix.toEuclideanLin Y u)
    (hdims : ∀ (A : Fin n → Matrix (Fin n) (Fin n) 𝕜), (∀ i, A i ≠ 0) →
      (∀ i j : Fin n, i < j →
        (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j)) →
      ∀ i : Fin n, Module.finrank 𝕜 (normAttainingSubmodule (A i)) = i.1 + 1)
    (A : Fin n → Matrix (Fin n) (Fin n) 𝕜) (hA : ∀ i, A i ≠ 0)
    (hchain : ∀ i j : Fin n, i < j →
      (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) ⊂
        (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j)) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    ∃ (B : Fin n → Matrix (Fin n) (Fin n) 𝕜) (U V : unitary (Matrix (Fin n) (Fin n) 𝕜)),
      B last = A last ∧
      (∀ i : Fin n, B i ≠ 0 ∧
        (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (B i) =
          (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i)) ∧
      (∀ i : Fin n, ∃ d : Fin n → ℝ, (∀ k, 0 ≤ d k) ∧
        U.1 * B i * V.1ᴴ = Matrix.diagonal fun k ↦ algebraMap ℝ 𝕜 (d k)) ∧
      (∀ hn2 : 2 ≤ n,
        let pen : Fin n := ⟨n - 2, by omega⟩
        (U.1 * A pen * V.1ᴴ).IsDiag ∧
        ∃ (β : 𝔽) (μ : 𝕜), β ≠ 0 ∧ ‖μ‖ < 1 ∧
          U.1 * A pen * V.1ᴴ =
            toK β • Matrix.diagonal fun k : Fin n ↦ if k ≤ pen then (1 : 𝕜) else μ) := by
  intro last
  have hn_pos : 0 < n := NeZero.pos n
  have hmono_M : ∀ i j : Fin n, i ≤ j →
      normAttainingSubmodule (A i) ≤ normAttainingSubmodule (A j) := fun i j hij ↦ by
    rcases lt_or_eq_of_le hij with hlt | rfl
    · have hsub := ((hlem33 (hA i) (hA j)).mp (hchain i j hlt).subset).1
      rwa [← SetLike.coe_subset_coe, coe_normAttainingSubmodule, coe_normAttainingSubmodule]
    · exact le_rfl
  obtain ⟨u, _, hu_on, hu_span_raw⟩ :=
    exists_orthonormal_flag_rclike (fun i ↦ normAttainingSubmodule (A i))
      hmono_M (hdims A hA hchain) n le_rfl
  have hu_span : ∀ i : Fin n,
      Submodule.span 𝕜 (u '' {j : Fin n | j ≤ i}) = normAttainingSubmodule (A i) := fun i ↦ by
    simpa using hu_span_raw i
  have hlast_top : normAttainingSubmodule (A last) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hdims A hA hchain last, finrank_euclideanSpace_fin]
    simp only [last]; omega
  have hσ_pos : 0 < ‖A last‖ := norm_pos_iff.mpr (hA last)
  let W_raw : Matrix (Fin n) (Fin n) 𝕜 := ((‖A last‖⁻¹ : ℝ) : 𝕜) • A last
  have hW_mem : W_raw ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) := by
    have hker : (A last)ᴴ * A last - ((‖A last‖ ^ 2 : ℝ) : 𝕜) • 1 = 0 := by
      have hset : normAttainingSet (A last) = Set.univ := by
        rw [← coe_normAttainingSubmodule, hlast_top]; ext x; simp
      rw [lemma_3_1_rclike] at hset
      apply Matrix.toEuclideanLin.injective; rw [map_zero]
      refine LinearMap.ext fun x ↦ LinearMap.mem_ker.mp ?_
      have hx : x ∈ (LinearMap.ker (Matrix.toEuclideanLin
          ((A last)ᴴ * A last - ((‖A last‖ ^ 2 : ℝ) : 𝕜) • 1)) : Set _) := by
        rw [hset]; trivial
      exact hx
    have hAA := sub_eq_zero.mp hker
    have hleft : star W_raw * W_raw = 1 := by
      rw [Matrix.star_eq_conjTranspose]
      simp only [W_raw, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAA]
      have h1 : ((‖A last‖⁻¹ : ℝ) : 𝕜) * (((‖A last‖⁻¹ : ℝ) : 𝕜) * ((‖A last‖ ^ 2 : ℝ) : 𝕜)) =
          1 := by
        rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
        have : ‖A last‖⁻¹ * (‖A last‖⁻¹ * ‖A last‖ ^ 2) = 1 := by field_simp [hσ_pos.ne']
        rw [this, RCLike.ofReal_one]
      rw [h1, one_smul]
    exact Unitary.mem_iff.mpr ⟨hleft, mul_eq_one_comm.mp hleft⟩
  let V_col : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun r k ↦ (u k).ofLp r
  have hV_col_mem : V_col ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) := by
    have hleft : star V_col * V_col = 1 := by
      rw [Matrix.star_eq_conjTranspose]
      ext j l
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V_col, Matrix.of_apply,
        Matrix.one_apply]
      have h_ip : ∑ x : Fin n, star ((u j).ofLp x) * (u l).ofLp x = ⟪u j, u l⟫_𝕜 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
      rw [h_ip, orthonormal_iff_ite.mp hu_on j l]
    exact Unitary.mem_iff.mpr ⟨hleft, mul_eq_one_comm.mp hleft⟩
  let V_u : unitary (Matrix (Fin n) (Fin n) 𝕜) := ⟨V_col, hV_col_mem⟩
  let W_u : unitary (Matrix (Fin n) (Fin n) 𝕜) := ⟨W_raw, hW_mem⟩
  let U_u : unitary (Matrix (Fin n) (Fin n) 𝕜) := W_u * V_u
  let U : unitary (Matrix (Fin n) (Fin n) 𝕜) := star U_u
  let V : unitary (Matrix (Fin n) (Fin n) 𝕜) := star V_u
  have hUU : U.1 * U_u.1 = 1 := U_u.2.1
  have hVV : V_u.1ᴴ * V_u.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V_u.2.1
  have hV_mul : V_u.1 * V_u.1ᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V_u.2.2
  have hV_conj : V.1ᴴ = V_u.1 := Matrix.conjTranspose_conjTranspose V_col
  let D_proj : Fin n → Matrix (Fin n) (Fin n) 𝕜 := fun i ↦
    Matrix.diagonal fun k : Fin n ↦ if k ≤ i then (1 : 𝕜) else 0
  let B : Fin n → Matrix (Fin n) (Fin n) 𝕜 := fun i ↦
    if i = last then A last else U_u.1 * D_proj i * V_u.1ᴴ
  have hV_mulVec_uk : ∀ k : Fin n,
      Matrix.toEuclideanLin V_u.1ᴴ (u k) = EuclideanSpace.single k 1 := fun k ↦ by
    ext j
    change (V_colᴴ *ᵥ (u k).ofLp) j = (Pi.single k 1 : Fin n → 𝕜) j
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, V_col, Matrix.of_apply,
      Pi.single_apply]
    have h_ip : ∑ x : Fin n, star ((u j).ofLp x) * (u k).ofLp x = ⟪u j, u k⟫_𝕜 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [h_ip, orthonormal_iff_ite.mp hu_on j k]
  have hV_col_single : ∀ k : Fin n,
      Matrix.toEuclideanLin V_u.1 (EuclideanSpace.single k 1) = u k := fun k ↦ by
    ext r
    change (V_col *ᵥ (EuclideanSpace.single k (1 : 𝕜)).ofLp) r = (u k).ofLp r
    simp [V_col, Matrix.mulVec, dotProduct]
  have hBi_props : ∀ i : Fin n, i ≠ last →
      ‖B i‖ = 1 ∧ normAttainingSubmodule (B i) = normAttainingSubmodule (A i) ∧
      ∀ x ∈ normAttainingSubmodule (A i),
        Matrix.toEuclideanLin (B i) x =
          (‖A last‖⁻¹ : ℝ) • Matrix.toEuclideanLin (A last) x := by
    intro i hi_ne
    have hBi_def : B i = U_u.1 * D_proj i * V_u.1ᴴ := ite_eq_right hi_ne
    have hDi_norm : ‖D_proj i‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
        rw [one_mul]
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        change ‖(D_proj i *ᵥ x.ofLp) k‖ ^ 2 ≤ ‖x.ofLp k‖ ^ 2
        rw [Matrix.mulVec_diagonal]
        by_cases hk : k ≤ i <;> simp [hk]
      · let e0 : EuclideanSpace 𝕜 (Fin n) := EuclideanSpace.single 0 1
        have hle : ‖Matrix.toEuclideanLin (D_proj i) e0‖ ≤ ‖D_proj i‖ * ‖e0‖ := by
          simpa [Matrix.l2_opNorm_def] using
            (Matrix.toEuclideanLin (D_proj i)).toContinuousLinearMap.le_opNorm e0
        have hmv : Matrix.toEuclideanLin (D_proj i) e0 = e0 := by
          ext k; change (D_proj i *ᵥ e0.ofLp) k = e0.ofLp k
          by_cases hk : k = 0 <;> simp [D_proj, e0, hk, Matrix.mulVec_diagonal]
        simpa [hmv, e0] using hle
    have hBi_norm : ‖B i‖ = 1 := by
      let he := unitaryBiMulLinearIsometryRCLike (𝕜 := 𝕜) (𝔽 := ℝ)
        (fun r X Y ↦ by
          simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
          exact ⟨(Matrix.mul_smul X (r : 𝕜) Y).symm, Matrix.smul_mul (r : 𝕜) X Y⟩) U_u V_u
      rw [hBi_def, ← hDi_norm]
      exact he.norm_map (D_proj i)
    have hU_iso : ∀ z : EuclideanSpace 𝕜 (Fin n),
        ‖Matrix.toEuclideanLin U_u.1 z‖ = ‖z‖ := unitary_mul_toEuclideanLin_norm' U_u
    have hV_iso : ∀ z : EuclideanSpace 𝕜 (Fin n),
        ‖Matrix.toEuclideanLin V_u.1ᴴ z‖ = ‖z‖ := unitary_mul_toEuclideanLin_norm' (star V_u)
    have hM_Bi : normAttainingSubmodule (B i) = Submodule.span 𝕜 (u '' {j : Fin n | j ≤ i}) := by
      apply le_antisymm
      · intro x hx
        rw [mem_normAttainingSubmodule_iff, hBi_norm, one_mul, hBi_def] at hx
        have hmul : Matrix.toEuclideanLin (U_u.1 * D_proj i * V_u.1ᴴ) x =
            Matrix.toEuclideanLin U_u.1
              (Matrix.toEuclideanLin (D_proj i) (Matrix.toEuclideanLin V_u.1ᴴ x)) := by
          ext r; change ((U_u.1 * D_proj i * V_u.1ᴴ) *ᵥ x.ofLp) r = _
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hmul, hU_iso, ← hV_iso x] at hx
        set y := Matrix.toEuclideanLin V_u.1ᴴ x
        have hy_zero : ∀ k : Fin n, ¬ k ≤ i → y.ofLp k = 0 := fun k hk ↦ by
          have hsq := congrArg (· ^ 2) hx
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
          change ∑ l : Fin n, ‖(D_proj i *ᵥ y.ofLp) l‖ ^ 2 = ∑ l : Fin n, ‖y.ofLp l‖ ^ 2 at hsq
          have hdiff : ∑ l : Fin n, (‖y.ofLp l‖ ^ 2 - ‖(D_proj i *ᵥ y.ofLp) l‖ ^ 2) = 0 := by
            rw [Finset.sum_sub_distrib, hsq, sub_self]
          have hnn : ∀ l ∈ (Finset.univ : Finset (Fin n)),
              0 ≤ ‖y.ofLp l‖ ^ 2 - ‖(D_proj i *ᵥ y.ofLp) l‖ ^ 2 := fun l _ ↦ by
            rw [Matrix.mulVec_diagonal]; by_cases hl : l ≤ i <;> simp [hl]
          have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff k (Finset.mem_univ k)
          rw [Matrix.mulVec_diagonal] at hk0
          simpa [hk] using hk0
        have hx_rec : x = Matrix.toEuclideanLin V_u.1 y := by
          ext r; change x.ofLp r = (V_u.1 *ᵥ (V_u.1ᴴ *ᵥ x.ofLp)) r
          rw [Matrix.mulVec_mulVec, hV_mul, Matrix.one_mulVec]
        have hy_sum : y =
            ∑ k ∈ Finset.univ.filter (· ≤ i), y.ofLp k • EuclideanSpace.single k 1 := by
          ext k
          let evalk : EuclideanSpace 𝕜 (Fin n) →+ 𝕜 :=
            ⟨⟨fun z ↦ z.ofLp k, rfl⟩, fun _ _ ↦ rfl⟩
          change evalk y = evalk (∑ l ∈ Finset.univ.filter (· ≤ i),
            y.ofLp l • EuclideanSpace.single l 1)
          rw [map_sum]
          change y.ofLp k = ∑ l ∈ Finset.univ.filter (· ≤ i),
            y.ofLp l * (Pi.single l 1 : Fin n → 𝕜) k
          by_cases hk : k ≤ i
          · rw [Finset.sum_eq_single k]
            · simp
            · intro l _ hlk; simp [Pi.single_eq_of_ne (Ne.symm hlk)]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) h
          · rw [hy_zero k hk, eq_comm]
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            have hkl : k ≠ l := fun h ↦ hk (h ▸ (Finset.mem_filter.mp hl).2)
            simp [Pi.single_eq_of_ne hkl]
        rw [hx_rec, hy_sum, map_sum]
        refine Submodule.sum_mem _ fun k hk ↦ ?_
        rw [map_smul, hV_col_single k]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨k, hk, rfl⟩
        rw [SetLike.mem_coe, mem_normAttainingSubmodule_iff, hBi_norm, one_mul, hBi_def]
        have hmul : Matrix.toEuclideanLin (U_u.1 * D_proj i * V_u.1ᴴ) (u k) =
            Matrix.toEuclideanLin U_u.1
              (Matrix.toEuclideanLin (D_proj i) (Matrix.toEuclideanLin V_u.1ᴴ (u k))) := by
          ext r; change ((U_u.1 * D_proj i * V_u.1ᴴ) *ᵥ (u k).ofLp) r = _
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have hDk : Matrix.toEuclideanLin (D_proj i) (EuclideanSpace.single k 1) =
            EuclideanSpace.single k 1 := by
          ext l; change (D_proj i *ᵥ (Pi.single k 1 : Fin n → 𝕜)) l = (Pi.single k 1 : Fin n → 𝕜) l
          rw [Matrix.mulVec_diagonal]
          by_cases hlk : l = k
          · subst hlk; simp [Set.mem_ofPred.mp hk]
          · simp [Pi.single_eq_of_ne hlk]
        rw [hmul, hV_mulVec_uk k, hDk, hU_iso, hu_on.1 k]
        simp
    rw [hu_span i] at hM_Bi
    refine ⟨hBi_norm, hM_Bi, ?_⟩
    have hact_uk : ∀ k : Fin n, k ≤ i →
        Matrix.toEuclideanLin (B i) (u k) =
          (‖A last‖⁻¹ : ℝ) • Matrix.toEuclideanLin (A last) (u k) := fun k hk ↦ by
      rw [hBi_def]
      have hmul : Matrix.toEuclideanLin (U_u.1 * D_proj i * V_u.1ᴴ) (u k) =
          Matrix.toEuclideanLin W_u.1
            (Matrix.toEuclideanLin V_u.1
              (Matrix.toEuclideanLin (D_proj i) (Matrix.toEuclideanLin V_u.1ᴴ (u k)))) := by
        ext r; change ((W_raw * V_col * D_proj i * V_colᴴ) *ᵥ (u k).ofLp) r = _
        simp [W_u, V_u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hDk : Matrix.toEuclideanLin (D_proj i) (EuclideanSpace.single k 1) =
          EuclideanSpace.single k 1 := by
        ext l; change (D_proj i *ᵥ (Pi.single k 1 : Fin n → 𝕜)) l = (Pi.single k 1 : Fin n → 𝕜) l
        rw [Matrix.mulVec_diagonal]
        by_cases hlk : l = k
        · subst hlk; simp [hk]
        · simp [Pi.single_eq_of_ne hlk]
      rw [hmul, hV_mulVec_uk k, hDk, hV_col_single k]
      change Matrix.toEuclideanLin (((‖A last‖⁻¹ : ℝ) : 𝕜) • A last) (u k) = _
      rw [map_smul, LinearMap.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    intro x hx
    rw [← hu_span i] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, hk, rfl⟩; exact hact_uk k hk
    · simp
    · intro y₁ y₂ _ _ ih₁ ih₂; rw [map_add, map_add, smul_add, ih₁, ih₂]
    · intro c y _ ih
      rw [map_smul, map_smul, ih, RCLike.real_smul_eq_coe_smul (K := 𝕜),
        RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_comm]
  refine ⟨B, U, V, ite_eq_left rfl, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = last
    · subst hi; simp [B, hA last]
    · obtain ⟨hBi_norm, hM_Bi, hact⟩ := hBi_props i hi
      have hBi_ne : B i ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hBi_norm; exact zero_ne_one hBi_norm
      have hi_lt : i < last :=
        lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by have := i.2; simp only [last]; omega)) hi
      obtain ⟨_, α, hα, hprop⟩ := (hlem33 (hA i) (hA last)).mp (hchain i last hi_lt).subset
      refine ⟨hBi_ne, (hcor34 hBi_ne (hA i)).mpr ?_⟩
      have hM_set : normAttainingSet (B i) = normAttainingSet (A i) := by
        rw [← coe_normAttainingSubmodule, ← coe_normAttainingSubmodule, hM_Bi]
      refine ⟨hM_set, ((‖A last‖⁻¹ : ℝ) : 𝔽) * α⁻¹,
        mul_ne_zero (by simp [hσ_pos.ne']) (inv_ne_zero hα), fun x hx ↦ ?_⟩
      have hx_sub : x ∈ normAttainingSubmodule (A i) := by
        rwa [← SetLike.mem_coe, coe_normAttainingSubmodule, ← hM_set]
      have hx_set : x ∈ normAttainingSet (A i) := hM_set ▸ hx
      have hαK : toK α ≠ 0 := fun h0 ↦ hα (toK.injective (h0.trans toK.map_zero.symm))
      rw [hact x hx_sub, RCLike.real_smul_eq_coe_smul (K := 𝕜), hsmul_vec, map_mul, hreal_toK,
        map_inv₀, hprop x hx_set, hsmul_vec, smul_smul, mul_assoc,
        inv_mul_cancel₀ hαK, mul_one]
  · intro i
    by_cases hi : i = last
    · subst hi
      set σ_last : ℝ := ‖A last‖
      refine ⟨fun _ ↦ σ_last, fun _ ↦ hσ_pos.le, ?_⟩
      have hAlast_eq : A last = (σ_last : 𝕜) • W_u.1 := by
        change A last = (σ_last : 𝕜) • (((σ_last⁻¹ : ℝ) : 𝕜) • A last)
        rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hσ_pos.ne', RCLike.ofReal_one, one_smul]
      have hU_val : U.1 = V_u.1ᴴ * W_u.1ᴴ := Matrix.conjTranspose_mul W_raw V_col
      have hWW : W_u.1ᴴ * W_u.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact W_u.2.1
      have h1 : V_u.1ᴴ * W_u.1ᴴ * W_u.1 * V_u.1 = 1 := by
        calc V_u.1ᴴ * W_u.1ᴴ * W_u.1 * V_u.1
            = V_u.1ᴴ * (W_u.1ᴴ * W_u.1) * V_u.1 := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hWW, Matrix.mul_one, hVV]
      calc U.1 * B last * V.1ᴴ
          = (V_u.1ᴴ * W_u.1ᴴ) * ((σ_last : 𝕜) • W_u.1) * V_u.1 := by
            simp only [B, ↓reduceIte, hV_conj, hU_val]; rw [hAlast_eq]
        _ = (σ_last : 𝕜) • (V_u.1ᴴ * W_u.1ᴴ * W_u.1 * V_u.1) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = (σ_last : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) := by rw [h1]
        _ = Matrix.diagonal fun _ ↦ algebraMap ℝ 𝕜 σ_last := by
            ext r c; by_cases hrc : r = c <;> simp [hrc]
    · refine ⟨fun k ↦ if k ≤ i then 1 else 0, fun k ↦ by dsimp; split_ifs <;> norm_num, ?_⟩
      rw [show B i = U_u.1 * D_proj i * V_u.1ᴴ from ite_eq_right hi, hV_conj]
      calc U.1 * (U_u.1 * D_proj i * V_u.1ᴴ) * V_u.1
          = (U.1 * U_u.1) * D_proj i * (V_u.1ᴴ * V_u.1) := by simp only [Matrix.mul_assoc]
        _ = D_proj i := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.diagonal fun k ↦ algebraMap ℝ 𝕜 (if k ≤ i then (1 : ℝ) else 0) := by
          ext r c; by_cases hrc : r = c
          · subst hrc; by_cases hr : r ≤ i <;> simp [D_proj, hr]
          · simp [D_proj, hrc]
  · intro hn2 pen
    have hpen_lt : pen < last := by dsimp [pen, last]; exact Fin.mk_lt_mk.mpr (by omega)
    obtain ⟨_, α, hα, hprop⟩ := (hlem33 (hA pen) (hA last)).mp (hchain pen last hpen_lt).subset
    let β : 𝔽 := α * ((‖A last‖ : ℝ) : 𝔽)
    have hβ_ne : β ≠ 0 := mul_ne_zero hα (by simp [hσ_pos.ne'])
    have htoK_β_ne : toK β ≠ 0 := fun h0 ↦ hβ_ne (toK.injective (h0.trans toK.map_zero.symm))
    let M : Matrix (Fin n) (Fin n) 𝕜 := U.1 * A pen * V.1ᴴ
    have hUk_col : ∀ k : Fin n,
        Matrix.toEuclideanLin U_u.1 (EuclideanSpace.single k 1) =
          Matrix.toEuclideanLin W_u.1 (u k) := fun k ↦ by
      have hmul : Matrix.toEuclideanLin U_u.1 (EuclideanSpace.single k 1) =
          Matrix.toEuclideanLin W_u.1
            (Matrix.toEuclideanLin V_u.1 (EuclideanSpace.single k 1)) := by
        ext r; change ((W_raw * V_col) *ᵥ (EuclideanSpace.single k (1 : 𝕜)).ofLp) r =
          (W_raw *ᵥ (V_col *ᵥ (EuclideanSpace.single k (1 : 𝕜)).ofLp)) r
        rw [Matrix.mulVec_mulVec]
      rw [hmul, hV_col_single k]
    have hM_entry : ∀ r c : Fin n,
        M r c = ⟪Matrix.toEuclideanLin W_u.1 (u r), Matrix.toEuclideanLin (A pen) (u c)⟫_𝕜 := by
      intro r c
      have h1 : M r c =
          ⟪EuclideanSpace.single r 1,
            Matrix.toEuclideanLin M (EuclideanSpace.single c 1)⟫_𝕜 := by
        rw [PiLp.inner_apply, Finset.sum_eq_single r]
        · rw [RCLike.inner_apply]
          change M r c =
            (M *ᵥ (Pi.single c 1 : Fin n → 𝕜)) r * starRingEnd 𝕜 ((Pi.single r 1 : Fin n → 𝕜) r)
          simp
        · intro l _ hlr
          rw [RCLike.inner_apply]
          have h0 : (EuclideanSpace.single r (1 : 𝕜)).ofLp l = 0 := Pi.single_eq_of_ne hlr 1
          rw [h0, map_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
      have h2 : Matrix.toEuclideanLin M (EuclideanSpace.single c 1) =
          Matrix.toEuclideanLin U.1 (Matrix.toEuclideanLin (A pen) (u c)) := by
        have hmul : Matrix.toEuclideanLin M (EuclideanSpace.single c 1) =
            Matrix.toEuclideanLin U.1
              (Matrix.toEuclideanLin (A pen)
                (Matrix.toEuclideanLin V_u.1 (EuclideanSpace.single c 1))) := by
          ext l
          change ((U.1 * A pen * V.1ᴴ) *ᵥ (EuclideanSpace.single c (1 : 𝕜)).ofLp) l =
            (U.1 *ᵥ (A pen *ᵥ (V_u.1 *ᵥ (EuclideanSpace.single c (1 : 𝕜)).ofLp))) l
          rw [hV_conj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hmul, hV_col_single c]
      rw [h1, h2]
      let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)
      have hadj : ⟪EuclideanSpace.single r 1, T U.1 (Matrix.toEuclideanLin (A pen) (u c))⟫_𝕜 =
          ⟪T U_u.1 (EuclideanSpace.single r 1), Matrix.toEuclideanLin (A pen) (u c)⟫_𝕜 := by
        have hU_star : U.1 = star U_u.1 := rfl
        rw [hU_star, map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      change ⟪EuclideanSpace.single r 1,
          Matrix.toEuclideanLin U.1 (Matrix.toEuclideanLin (A pen) (u c))⟫_𝕜 =
        ⟪Matrix.toEuclideanLin U_u.1 (EuclideanSpace.single r 1),
          Matrix.toEuclideanLin (A pen) (u c)⟫_𝕜 at hadj
      rwa [hUk_col r] at hadj
    have hApen_uk : ∀ k : Fin n, k ≤ pen →
        Matrix.toEuclideanLin (A pen) (u k) = toK β • Matrix.toEuclideanLin W_u.1 (u k) :=
      fun k hk ↦ by
        have huk_mem : u k ∈ normAttainingSet (A pen) := by
          rw [← coe_normAttainingSubmodule, ← hu_span pen]
          exact Submodule.subset_span ⟨k, hk, rfl⟩
        have hAlast_eq : A last = ((‖A last‖ : ℝ) : 𝕜) • W_u.1 := by
          change A last = ((‖A last‖ : ℝ) : 𝕜) • (((‖A last‖⁻¹ : ℝ) : 𝕜) • A last)
          rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hσ_pos.ne', RCLike.ofReal_one,
            one_smul]
        rw [hprop (u k) huk_mem, hsmul_vec, hAlast_eq, map_smul, LinearMap.smul_apply, smul_smul]
        congr 1
        simp [β, map_mul, hreal_toK]
    have hWu_orth : ∀ r c : Fin n,
        ⟪Matrix.toEuclideanLin W_u.1 (u r), Matrix.toEuclideanLin W_u.1 (u c)⟫_𝕜 =
          if r = c then 1 else 0 := fun r c ↦ by
      let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)
      have hWW : W_u.1ᴴ * W_u.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact W_u.2.1
      have hcomp : T W_u.1ᴴ (T W_u.1 (u c)) = u c := by
        ext l; change (W_u.1ᴴ *ᵥ (W_u.1 *ᵥ (u c).ofLp)) l = (u c).ofLp l
        rw [Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec]
      have h1 : ⟪T W_u.1 (u r), T W_u.1 (u c)⟫_𝕜 = ⟪u r, u c⟫_𝕜 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, Matrix.star_eq_conjTranspose, hcomp]
      change ⟪Matrix.toEuclideanLin W_u.1 (u r), Matrix.toEuclideanLin W_u.1 (u c)⟫_𝕜 =
        ⟪u r, u c⟫_𝕜 at h1
      rwa [orthonormal_iff_ite.mp hu_on r c] at h1
    have hM_col_le : ∀ (r c : Fin n), c ≤ pen →
        M r c = if r = c then toK β else 0 := fun r c hc ↦ by
      rw [hM_entry r c, hApen_uk c hc, inner_smul_right, hWu_orth r c]
      split_ifs <;> simp
    have hM_last_col_off : ∀ r : Fin n, r ≤ pen → M r last = 0 := fun r hr ↦ by
      have hur_mem : u r ∈ normAttainingSet (A pen) := by
        rw [← coe_normAttainingSubmodule, ← hu_span pen]
        exact Submodule.subset_span ⟨r, hr, rfl⟩
      rw [lemma_3_1_rclike, SetLike.mem_coe, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
        sub_eq_zero] at hur_mem
      have hadj_ip : ⟪Matrix.toEuclideanLin (A pen) (u r),
          Matrix.toEuclideanLin (A pen) (u last)⟫_𝕜 =
          ⟪Matrix.toEuclideanLin ((A pen)ᴴ * A pen) (u r), u last⟫_𝕜 := by
        let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)
        change ⟪T (A pen) (u r), T (A pen) (u last)⟫_𝕜 = ⟪T ((A pen)ᴴ * A pen) (u r), u last⟫_𝕜
        have hcomp : T ((A pen)ᴴ * A pen) (u r) = T (star (A pen)) (T (A pen) (u r)) := by
          rw [Matrix.star_eq_conjTranspose, map_mul]; rfl
        rw [hcomp, map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      have hr_ne_last : r ≠ last := ne_of_lt (lt_of_le_of_lt hr hpen_lt)
      have h1_act : Matrix.toEuclideanLin
          (((‖A pen‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) (u r) =
          ((‖A pen‖ ^ 2 : ℝ) : 𝕜) • u r := by
        ext l; change ((((‖A pen‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix _ _ _)) *ᵥ (u r).ofLp) l = _
        simp [Matrix.smul_mulVec, Matrix.one_mulVec]
      have hip_zero : ⟪Matrix.toEuclideanLin (A pen) (u r),
          Matrix.toEuclideanLin (A pen) (u last)⟫_𝕜 = 0 := by
        rw [hadj_ip, hur_mem, h1_act, inner_smul_left, orthonormal_iff_ite.mp hu_on r last,
          ite_eq_right hr_ne_last, mul_zero]
      rw [hApen_uk r hr, inner_smul_left] at hip_zero
      have hconj_ne : starRingEnd 𝕜 (toK β) ≠ 0 := by simpa using htoK_β_ne
      rw [hM_entry r last]
      exact (mul_eq_zero.mp hip_zero).resolve_left hconj_ne
    have hM_diag : M.IsDiag := fun r c hrc ↦ by
      change M r c = 0
      by_cases hc : c ≤ pen
      · rw [hM_col_le r c hc, ite_eq_right hrc]
      · have hc_last : c = last := Fin.ext (by
          have := c.2; simp only [pen, last, Fin.le_def] at hc ⊢; omega)
        subst hc_last
        have hr_le : r ≤ pen := Fin.le_iff_val_le_val.mpr (by
          have := r.2
          have hne_val : r.1 ≠ last.1 := Fin.val_ne_of_ne hrc
          simp only [pen, last] at hne_val ⊢; omega)
        exact hM_last_col_off r hr_le
    let μ : 𝕜 := (toK β)⁻¹ * M last last
    have hM_form : M = toK β • Matrix.diagonal fun k : Fin n ↦ if k ≤ pen then (1 : 𝕜) else μ := by
      ext r c
      by_cases hrc : r = c
      · subst hrc
        simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        by_cases hr : r ≤ pen
        · rw [ite_eq_left hr, mul_one, hM_col_le r r hr, ite_eq_left rfl]
        · have hr_last : r = last := Fin.ext (by
            have := r.2; simp only [pen, last, Fin.le_def] at hr ⊢; omega)
          subst hr_last
          rw [ite_eq_right (not_le.mpr hpen_lt)]
          dsimp [μ]; rw [mul_inv_cancel_left₀ htoK_β_ne]
      · rw [hM_diag hrc]; simp [hrc]
    have htoK_β_norm : ‖toK β‖ = ‖A pen‖ := by
      let i0 : Fin n := ⟨0, NeZero.pos n⟩
      have hi0_le : i0 ≤ pen := Fin.zero_le pen
      have hu0_mem : u i0 ∈ normAttainingSubmodule (A pen) := by
        rw [← hu_span pen]; exact Submodule.subset_span ⟨i0, hi0_le, rfl⟩
      have h1 := (mem_normAttainingSubmodule_iff (A := A pen)).mp hu0_mem
      rw [hu_on.1 i0, mul_one, hApen_uk i0 hi0_le, norm_smul,
        unitary_mul_toEuclideanLin_norm' W_u, hu_on.1 i0, mul_one] at h1
      exact h1
    have hM_last_norm : ‖M last last‖ < ‖A pen‖ := by
      have hcol_norm : ‖Matrix.toEuclideanLin (A pen) (u last)‖ = ‖M last last‖ := by
        have hU_norm := unitary_mul_toEuclideanLin_norm' U (Matrix.toEuclideanLin (A pen) (u last))
        have hMe : Matrix.toEuclideanLin M (EuclideanSpace.single last 1) =
            Matrix.toEuclideanLin U.1 (Matrix.toEuclideanLin (A pen) (u last)) := by
          have hmul : Matrix.toEuclideanLin M (EuclideanSpace.single last 1) =
              Matrix.toEuclideanLin U.1
                (Matrix.toEuclideanLin (A pen)
                  (Matrix.toEuclideanLin V_u.1 (EuclideanSpace.single last 1))) := by
            ext l
            change ((U.1 * A pen * V.1ᴴ) *ᵥ (EuclideanSpace.single last (1 : 𝕜)).ofLp) l =
              (U.1 *ᵥ (A pen *ᵥ (V_u.1 *ᵥ (EuclideanSpace.single last (1 : 𝕜)).ofLp))) l
            rw [hV_conj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [hmul, hV_col_single last]
        rw [← hU_norm, ← hMe]
        have hM_single : Matrix.toEuclideanLin M (EuclideanSpace.single last 1) =
            M last last • EuclideanSpace.single last 1 := by
          ext r
          change (M *ᵥ (Pi.single last 1 : Fin n → 𝕜)) r =
            M last last * (Pi.single last 1 : Fin n → 𝕜) r
          simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
          by_cases hr : r = last
          · subst hr; simp
          · rw [hM_diag hr]; simp [Pi.single_eq_of_ne hr]
        rw [hM_single, norm_smul]; simp
      have hle : ‖Matrix.toEuclideanLin (A pen) (u last)‖ ≤ ‖A pen‖ := by
        have h1 : ‖Matrix.toEuclideanLin (A pen) (u last)‖ ≤ ‖A pen‖ * ‖u last‖ := by
          simpa [Matrix.l2_opNorm_def] using
            (Matrix.toEuclideanLin (A pen)).toContinuousLinearMap.le_opNorm (u last)
        rwa [hu_on.1 last, mul_one] at h1
      rw [← hcol_norm]
      refine lt_of_le_of_ne hle fun hEq ↦ ?_
      have hulast_mem : u last ∈ normAttainingSubmodule (A pen) := by
        rw [mem_normAttainingSubmodule_iff, hu_on.1 last, mul_one]; exact hEq
      rw [← hu_span pen] at hulast_mem
      have horth_span : ∀ z ∈ Submodule.span 𝕜 (u '' {j : Fin n | j ≤ pen}),
          ⟪u last, z⟫_𝕜 = 0 := fun z hz ↦ by
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
          (fun c _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hz
        rintro _ ⟨j, hj, rfl⟩
        have hne : last ≠ j := ne_of_gt (lt_of_le_of_lt hj hpen_lt)
        rw [orthonormal_iff_ite.mp hu_on last j, ite_eq_right hne]
      have hself0 := horth_span (u last) hulast_mem
      rw [orthonormal_iff_ite.mp hu_on last last, ite_eq_left rfl] at hself0
      exact one_ne_zero hself0
    have hμ_lt : ‖μ‖ < 1 := by
      have hpos_b : 0 < ‖toK β‖ := norm_pos_iff.mpr htoK_β_ne
      dsimp [μ]
      rw [norm_mul, norm_inv, htoK_β_norm]
      rw [htoK_β_norm] at hpos_b
      exact (inv_mul_lt_iff₀ hpos_b).mpr (by linarith)
    exact ⟨hM_diag, β, μ, hβ_ne, hμ_lt, hM_form⟩

/-- **Lemma 3.8** (`\label{lem7}`, Part 1 + adapted-basis Part 2) for `M_n(𝕜)` over `[RCLike 𝕜]`
(`ℝ` or `ℂ`) in `Γ₀`: for any ordered maximal loopless chain `A : Fin n → M_n(𝕜)`, there exist
`B : Fin n → M_n(𝕜)` and unitaries `U, V` such that `B (n - 1) = A (n - 1)`, `(B i)^⊥ = (A i)^⊥` for
all `i`, `Set.range B` has simultaneous SVD via `(U, V)`, and when `2 ≤ n`, `U A (n - 2) Vᴴ` is
diagonal of the form `β • diag(1, ..., 1, μ)` with `β ≠ 0` and `‖μ‖ < 1`. -/
theorem lemma_3_8_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    (A : Fin n → Matrix (Fin n) (Fin n) 𝕜) (hA : ∀ i, A i ≠ 0)
    (hchain : ∀ i j : Fin n, i < j →
      (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) ⊂
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j)) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    ∃ (B : Fin n → Matrix (Fin n) (Fin n) 𝕜) (U V : unitary (Matrix (Fin n) (Fin n) 𝕜)),
      B last = A last ∧
      (∀ i : Fin n, B i ≠ 0 ∧
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (B i) =
          (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i)) ∧
      HasSimultaneousSVD (Set.range B) ∧
      (∀ i : Fin n, ∃ d : Fin n → ℝ, (∀ k, 0 ≤ d k) ∧
        U.1 * B i * V.1ᴴ = Matrix.diagonal fun k ↦ algebraMap ℝ 𝕜 (d k)) ∧
      (∀ hn2 : 2 ≤ n,
        let pen : Fin n := ⟨n - 2, by omega⟩
        (U.1 * A pen * V.1ᴴ).IsDiag ∧
        ∃ (β μ : 𝕜), β ≠ 0 ∧ ‖μ‖ < 1 ∧
          U.1 * A pen * V.1ᴴ =
            β • Matrix.diagonal fun k : Fin n ↦ if k ≤ pen then (1 : 𝕜) else μ) := by
  obtain ⟨B, U, V, hBlast, hBout, hBsvd, hpen⟩ :=
    lemma_3_8_core_rclike (RingHom.id 𝕜) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun hX hY ↦ lemma_3_3_rclike_spatial hX hY)
      (fun hX hY ↦ corollary_3_4_rclike_spatial hX hY)
      (fun f hf hm ↦ (lemma_3_5_rclike f hf hm).2 rfl)
      A hA hchain
  refine ⟨B, U, V, hBlast, hBout, ⟨U, V, ?_⟩, hBsvd, fun hn2 ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩; exact hBsvd i
  · simpa using hpen hn2

/-- **Lemma 3.8** (`\label{lem7}`, Part 1 + adapted-basis Part 2) for `M_n(ℂ)` viewed over `ℝ` in
`Γ₀`. -/
theorem lemma_3_8_complex_real {n : ℕ} [NeZero n]
    (A : Fin n → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, A i ≠ 0)
    (hchain : ∀ i j : Fin n, i < j →
      (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (A i) ⊂
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (A j)) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    ∃ (B : Fin n → Matrix (Fin n) (Fin n) ℂ) (U V : unitary (Matrix (Fin n) (Fin n) ℂ)),
      B last = A last ∧
      (∀ i : Fin n, B i ≠ 0 ∧
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (B i) =
          (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (A i)) ∧
      HasSimultaneousSVD (Set.range B) ∧
      (∀ hn2 : 2 ≤ n,
        let pen : Fin n := ⟨n - 2, by omega⟩
        (U.1 * A pen * V.1ᴴ).IsDiag ∧
        ∃ (β : ℝ) (μ : ℂ), β ≠ 0 ∧ ‖μ‖ < 1 ∧
          U.1 * A pen * V.1ᴴ =
            (β : ℂ) • Matrix.diagonal fun k : Fin n ↦ if k ≤ pen then (1 : ℂ) else μ) := by
  obtain ⟨B, U, V, hBlast, hBout, hBsvd, hpen⟩ :=
    lemma_3_8_core_rclike (algebraMap ℝ ℂ)
      (fun r z ↦ RCLike.real_smul_eq_coe_smul (K := ℂ) r z)
      (fun _ ↦ rfl)
      (fun hX hY ↦ lemma_3_3_complex_real_spatial hX hY)
      (fun hX hY ↦ corollary_3_4_complex_real_spatial hX hY)
      (fun f hf hm ↦ (lemma_3_5_complex_real f hf hm).2 rfl)
      A hA hchain
  refine ⟨B, U, V, hBlast, hBout, ⟨U, V, ?_⟩, fun hn2 ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩; exact hBsvd i
  · simpa using hpen hn2

/-- **Lemma 3.8** in `Γ` and `Γ̂₀` for `M_n(𝕜)` over `[RCLike 𝕜]`: every ordered
maximal loopless ortho-chain in `Γ̂₀` (resp. `Γ`) admits an ordered loopless ortho-chain with the
same final vertex and identical out-neighborhoods that has simultaneous SVD
(`HasReducedSimultaneousSVD`, resp. `HasProjectiveSimultaneousSVD`; `main.tex:406-408`). -/
theorem lemma_3_8_projective_and_reduced_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n] :
    (∀ A : Fin n → (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).TwinClass,
      (∀ i : Fin n,
        ¬ (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).Adj (A i) (A i)) →
      (∀ i j : Fin n, i < j →
        (NormedSpace.reducedOrthoDigraph 𝕜
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) ⊂
          (NormedSpace.reducedOrthoDigraph 𝕜
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j)) →
      let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      ∃ B : Fin n → (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).TwinClass,
        B last = A last ∧
        (∀ i : Fin n,
          ¬ (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).Adj (B i) (B i) ∧
          (NormedSpace.reducedOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (B i) =
            (NormedSpace.reducedOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i)) ∧
        HasReducedSimultaneousSVD (Set.range B)) ∧
    (∀ A : Fin n → ℙ 𝕜 (Matrix (Fin n) (Fin n) 𝕜),
      (∀ i j : Fin n, i < j →
        (NormedSpace.projectiveOrthoDigraph 𝕜
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) ⊂
          (NormedSpace.projectiveOrthoDigraph 𝕜
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j)) →
      let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      ∃ B : Fin n → ℙ 𝕜 (Matrix (Fin n) (Fin n) 𝕜),
        B last = A last ∧
        (∀ i : Fin n,
          (NormedSpace.projectiveOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (B i) =
            (NormedSpace.projectiveOrthoDigraph 𝕜
              (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i)) ∧
        HasProjectiveSimultaneousSVD 𝕜 (Set.range B)) := by
  constructor
  · intro A hA_loop hA_mono last
    let f : Fin n → Matrix (Fin n) (Fin n) 𝕜 := fun i ↦ (A i).out
    have hf_ne : ∀ i : Fin n, f i ≠ 0 := fun i ↦ by
      have hloop := hA_loop i
      rw [← Quotient.out_eq (A i), NormedSpace.reducedOrthoDigraph_adj_self_mk_iff] at hloop
      exact hloop
    have hf_chain : ∀ i j : Fin n, i < j →
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (f i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (f j) := by
      intro i j hij
      rw [← NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_ssubset_iff]
      simp only [f, Quotient.out_eq]
      exact hA_mono i j hij
    obtain ⟨B_m, U, V, hBlast, hBout, _, hBdiag, _⟩ := lemma_3_8_rclike f hf_ne hf_chain
    let B : Fin n → (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).TwinClass :=
      fun i ↦ ⟦B_m i⟧
    have hBlast_red : B last = A last := by
      change ⟦B_m last⟧ = A last
      rw [hBlast]
      exact Quotient.out_eq (A last)
    have hBout_red : ∀ i : Fin n,
        ¬ (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).Adj (B i) (B i) ∧
        (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (B i) =
          (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) :=
      fun i ↦ by
        refine ⟨?_, ?_⟩
        · change ¬ (NormedSpace.reducedOrthoDigraph 𝕜 _).Adj ⟦B_m i⟧ ⟦B_m i⟧
          rw [NormedSpace.reducedOrthoDigraph_adj_self_mk_iff]
          exact (hBout i).1
        · change (NormedSpace.reducedOrthoDigraph 𝕜 _).outNeighborSet ⟦B_m i⟧ =
            (NormedSpace.reducedOrthoDigraph 𝕜 _).outNeighborSet (A i)
          rw [← Quotient.out_eq (A i), NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_eq_iff]
          exact (hBout i).2
    have hmem_idx : ∀ q : Set.range B, ∃ i : Fin n, B i = q.1 := fun q ↦ q.2
    choose idx hidx using hmem_idx
    refine ⟨B, hBlast_red, hBout_red, ⟨fun q ↦ B_m (idx q), fun q ↦ hidx q, U, V, ?_⟩⟩
    rintro _ ⟨q, rfl⟩; exact hBdiag (idx q)
  · intro A hA_mono last
    let f : Fin n → Matrix (Fin n) (Fin n) 𝕜 := fun i ↦ (A i).rep
    have hf_ne : ∀ i, f i ≠ 0 := fun i ↦ (A i).rep_ne_zero
    have hf_chain : ∀ i j : Fin n, i < j →
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (f i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (f j) := by
      intro i j hij
      rw [← NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_ssubset_iff (hf_ne i) (hf_ne j)]
      simp only [f, Projectivization.mk_rep]
      exact hA_mono i j hij
    obtain ⟨B_m, U, V, hBlast, hBout, _, hBdiag, _⟩ := lemma_3_8_rclike f hf_ne hf_chain
    let B : Fin n → ℙ 𝕜 (Matrix (Fin n) (Fin n) 𝕜) :=
      fun i ↦ Projectivization.mk 𝕜 (B_m i) (hBout i).1
    have hmk : ∀ (X Y : Matrix (Fin n) (Fin n) 𝕜) (hX : X ≠ 0) (hY : Y ≠ 0), X = Y →
        Projectivization.mk 𝕜 X hX = Projectivization.mk 𝕜 Y hY :=
      fun _ _ _ _ h ↦ by subst h; rfl
    have hBlast_proj : B last = A last :=
      (hmk _ _ _ (hf_ne last) hBlast).trans (Projectivization.mk_rep (A last))
    have hBout_proj : ∀ i : Fin n,
        (NormedSpace.projectiveOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (B i) =
          (NormedSpace.projectiveOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) :=
      fun i ↦ by
        rw [← Projectivization.mk_rep (A i)]
        exact (NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_eq_iff
          (hBout i).1 (hf_ne i)).mpr (hBout i).2
    have hmem_idx : ∀ p : Set.range B, ∃ i : Fin n, B i = p.1 := fun p ↦ p.2
    choose idx hidx using hmem_idx
    refine ⟨B, hBlast_proj, hBout_proj, ⟨fun p ↦ B_m (idx p), fun p ↦ ?_, U, V, ?_⟩⟩
    · exact ⟨(hBout (idx p)).1, hidx p⟩
    · rintro _ ⟨p, rfl⟩; exact hBdiag (idx p)

end Lemma38RCLike

section Lemma38Quat

open scoped Matrix.Norms.QuatL2Operator

/-- **Lemma 3.8** (`\label{lem7}`, Part 1) for `M_n(ℍ)` over `ℝ` in `Γ₀`: for any ordered maximal
loopless chain `A : Fin n → M_n(ℍ)`, there exist `B : Fin n → M_n(ℍ)` such that
`B (n - 1) = A (n - 1)`, `(B i)^⊥ = (A i)^⊥` for all `i`, and `Set.range B` has a simultaneous
singular value decomposition. -/
theorem lemma_3_8_quat {n : ℕ} [NeZero n]
    (A : Fin n → Matrix (Fin n) (Fin n) ℍ[ℝ]) (hA : ∀ i, A i ≠ 0)
    (hchain : ∀ i j : Fin n, i < j →
      (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (A i) ⊂
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (A j)) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    ∃ B : Fin n → Matrix (Fin n) (Fin n) ℍ[ℝ],
      B last = A last ∧
      (∀ i : Fin n, B i ≠ 0 ∧
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (B i) =
          (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (A i)) ∧
      HasSimultaneousSVD (Set.range B) := by
  intro last
  have hn_pos : 0 < n := NeZero.pos n
  have := finiteDimensional_quatPiLp_right n
  have hmono_M : ∀ i j : Fin n, i ≤ j →
      quatNormAttainingRightSubmodule (A i) ≤ quatNormAttainingRightSubmodule (A j) :=
    fun i j hij ↦ by
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact (ssubset_quatNormAttainingRightSubmodule (hA i) (hA j) (hchain i j hlt)).le
      · exact le_rfl
  obtain ⟨u, _, hu_norm, hu_orth, hu_span_raw⟩ :=
    exists_orthonormal_flag_quat (fun i ↦ quatNormAttainingRightSubmodule (A i))
      hmono_M ((lemma_3_5_quat A hA hchain).2 rfl) n le_rfl
  have hu_span : ∀ i : Fin n,
      Submodule.span ℍ[ℝ]ᵐᵒᵖ (u '' {j : Fin n | j ≤ i}) =
        quatNormAttainingRightSubmodule (A i) := fun i ↦ by simpa using hu_span_raw i
  have hlast_top : quatNormAttainingRightSubmodule (A last) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [(lemma_3_5_quat A hA hchain).2 rfl last, finrank_quatPiLp_right]
    simp only [last]; omega
  obtain ⟨r_last, W_u, hr_last_ne, hAlast_eq⟩ := isNonzeroScalarUnitary_iff.mp
    ((isNonzeroScalarUnitary_quat_iff_quatNormAttainingRightSubmodule_eq_top (hA last)).mpr
      hlast_top)
  let sgn : ℝ := if 0 < r_last then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_pos : 0 < sgn * r_last := by
    dsimp [sgn]
    split_ifs with hpos
    · linarith
    · have hneg : r_last < 0 := lt_of_le_of_ne (not_lt.mp hpos) hr_last_ne
      linarith
  let W_pos_raw : Matrix (Fin n) (Fin n) ℍ[ℝ] := sgn • W_u.1
  have hW_pos_mem : W_pos_raw ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
    have hc1 : ∀ (s : ℝ) (X Y : Matrix (Fin n) (Fin n) ℍ[ℝ]), (s • X) * Y = s • (X * Y) :=
      fun s X Y ↦ Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Finset.smul_sum]
    have hc2 : ∀ (s : ℝ) (X Y : Matrix (Fin n) (Fin n) ℍ[ℝ]), X * (s • Y) = s • (X * Y) :=
      fun s X Y ↦ Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Finset.smul_sum]
    have hst : star W_pos_raw = sgn • star W_u.1 := Matrix.ext fun i j ↦ by
      simp [W_pos_raw, Matrix.star_apply]
    refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
    · rw [hst]; dsimp [W_pos_raw]; rw [hc1, hc2, smul_smul, hsgn_sq, one_smul]; exact W_u.2.1
    · rw [hst]; dsimp [W_pos_raw]; rw [hc1, hc2, smul_smul, hsgn_sq, one_smul]; exact W_u.2.2
  let W'_u : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := ⟨W_pos_raw, hW_pos_mem⟩
  have hAlast_pos : A last = (sgn * r_last) • W'_u.1 := by
    change A last = (sgn * r_last) • (sgn • W_u.1)
    rw [smul_smul, mul_comm sgn r_last, mul_assoc, hsgn_sq, mul_one]
    exact hAlast_eq
  let V_col : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.of fun r k ↦ (u k).ofLp r
  have hV_col_mem : V_col ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
    have hleft : star V_col * V_col = 1 := by
      rw [Matrix.star_eq_conjTranspose]
      refine Matrix.ext fun j l ↦ ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V_col, Matrix.of_apply,
        Matrix.one_apply]
      have h_ip : ∑ r : Fin n, star ((u j).ofLp r) * (u l).ofLp r = quatVecInner (u j) (u l) := rfl
      rw [h_ip]
      by_cases hjl : j = l
      · subst hjl; rw [quatVecInner_self, hu_norm j, one_pow, Quaternion.coe_one]; simp
      · rw [hu_orth j l hjl, ite_eq_right hjl]
    have hright : V_col * star V_col = 1 := by
      apply Matrix.toComplexBlockMatrix_injective
      have h1 : (Matrix.toComplexBlockMatrix V_col)ᴴ * Matrix.toComplexBlockMatrix V_col = 1 := by
        rw [← Matrix.toComplexBlockMatrix_conjTranspose, ← Matrix.toComplexBlockMatrix_mul,
          ← Matrix.star_eq_conjTranspose, hleft, Matrix.toComplexBlockMatrix_one]
      have h2 := mul_eq_one_comm.mp h1
      rwa [← Matrix.toComplexBlockMatrix_conjTranspose, ← Matrix.toComplexBlockMatrix_mul,
        ← Matrix.star_eq_conjTranspose, ← Matrix.toComplexBlockMatrix_one] at h2
    exact Unitary.mem_iff.mpr ⟨hleft, hright⟩
  let V_u : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := ⟨V_col, hV_col_mem⟩
  let U_u : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := W'_u * V_u
  let U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := star U_u
  let V : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := star V_u
  have hUU : U.1 * U_u.1 = 1 := U_u.2.1
  have hVV : V_u.1ᴴ * V_u.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V_u.2.1
  have hV_mul : V_u.1 * V_u.1ᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V_u.2.2
  have hV_conj : V.1ᴴ = V_u.1 := Matrix.conjTranspose_conjTranspose V_col
  let D_proj : Fin n → Matrix (Fin n) (Fin n) ℍ[ℝ] := fun i ↦
    Matrix.diagonal fun k : Fin n ↦ if k ≤ i then (1 : ℍ[ℝ]) else 0
  let B : Fin n → Matrix (Fin n) (Fin n) ℍ[ℝ] := fun i ↦
    if i = last then A last else U_u.1 * D_proj i * V_u.1ᴴ
  have hU_vec : ∀ (Z : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]),
      ‖WithLp.toLp 2 (Z.1 *ᵥ x.ofLp)‖ = ‖x‖ := fun Z x ↦ by
    refine le_antisymm (by simpa [Matrix.quatL2OpNorm_unitary_eq_one Z] using
      Matrix.quatL2OpNorm_mulVec Z.1 x) ?_
    have hZZ : Z.1ᴴ * Z.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Z.2.1
    have hx : x = WithLp.toLp 2 (Z.1ᴴ *ᵥ (WithLp.toLp 2 (Z.1 *ᵥ x.ofLp)).ofLp) :=
      PiLp.ext fun r ↦ by
        change x.ofLp r = (Z.1ᴴ *ᵥ (Z.1 *ᵥ x.ofLp)) r
        rw [Matrix.mulVec_mulVec, hZZ, Matrix.one_mulVec]
    have hZ' : ‖Z.1ᴴ‖ = 1 := by
      rw [Matrix.quatL2OpNorm_conjTranspose, Matrix.quatL2OpNorm_unitary_eq_one Z]
    conv_lhs => rw [hx]
    simpa [hZ'] using Matrix.quatL2OpNorm_mulVec Z.1ᴴ (WithLp.toLp 2 (Z.1 *ᵥ x.ofLp))
  have hV_uk : ∀ k : Fin n, V_u.1ᴴ *ᵥ (u k).ofLp = (Pi.single k 1 : Fin n → ℍ[ℝ]) := fun k ↦ by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, V_u, V_col, Matrix.of_apply,
      Pi.single_apply]
    have h_ip : ∑ r : Fin n, star ((u j).ofLp r) * (u k).ofLp r = quatVecInner (u j) (u k) := rfl
    rw [h_ip]
    by_cases hjk : j = k
    · subst hjk; rw [quatVecInner_self, hu_norm j, one_pow, Quaternion.coe_one]; simp
    · rw [hu_orth j k hjk, ite_eq_right hjk]
  have hV_single : ∀ k : Fin n, V_u.1 *ᵥ (Pi.single k 1 : Fin n → ℍ[ℝ]) = (u k).ofLp := fun k ↦ by
    funext r; simp [V_u, V_col, Matrix.mulVec_single]
  refine ⟨B, ite_eq_left rfl, ?_, U, V, ?_⟩
  · intro i
    by_cases hi : i = last
    · subst hi; simp [B, hA last]
    · have hBi_def : B i = U_u.1 * D_proj i * V_u.1ᴴ := ite_eq_right hi
      have hDi_norm : ‖D_proj i‖ = 1 := by
        refine le_antisymm ?_ (by simpa [D_proj] using
          Matrix.norm_apply_le_quatL2OpNorm (D_proj i) 0 0)
        rw [Matrix.quatL2OpNorm_le_iff _ zero_le_one]
        intro x hx
        have hx_sq : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
        rw [PiLp.norm_sq_eq_of_L2] at hx_sq
        refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [PiLp.norm_sq_eq_of_L2, one_pow]
        refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) hx_sq.le
        change ‖(D_proj i *ᵥ x.ofLp) k‖ ^ 2 ≤ ‖x.ofLp k‖ ^ 2
        rw [Matrix.mulVec_diagonal]; by_cases hk : k ≤ i <;> simp [hk]
      have hBi_norm : ‖B i‖ = 1 := by
        rw [hBi_def]
        exact ((unitaryBiMulLinearIsometryQuat U_u V_u).norm_map (D_proj i)).trans hDi_norm
      have hBi_ne : B i ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hBi_norm; exact zero_ne_one hBi_norm
      have hM_Bi : quatNormAttainingRightSubmodule (B i) =
          Submodule.span ℍ[ℝ]ᵐᵒᵖ (u '' {j : Fin n | j ≤ i}) := by
        apply le_antisymm
        · intro x hx
          rw [mem_quatNormAttainingRightSubmodule_iff, hBi_norm, one_mul, hBi_def] at hx
          have hmul : (U_u.1 * D_proj i * V_u.1ᴴ) *ᵥ x.ofLp =
              U_u.1 *ᵥ (D_proj i *ᵥ (V_u.1ᴴ *ᵥ x.ofLp)) := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          have hVstar : ‖WithLp.toLp 2 (V_u.1ᴴ *ᵥ x.ofLp)‖ = ‖x‖ := by
            simpa [Matrix.star_eq_conjTranspose] using hU_vec (star V_u) x
          rw [hmul, hU_vec U_u] at hx
          have hx_norm_eq : ‖WithLp.toLp 2 (D_proj i *ᵥ (V_u.1ᴴ *ᵥ x.ofLp))‖ =
              ‖WithLp.toLp 2 (V_u.1ᴴ *ᵥ x.ofLp)‖ := hx.trans hVstar.symm
          set y : Fin n → ℍ[ℝ] := V_u.1ᴴ *ᵥ x.ofLp
          have hy_zero : ∀ k : Fin n, ¬ k ≤ i → y k = 0 := fun k hk ↦ by
            have hsq := congrArg (· ^ 2) hx_norm_eq
            rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
            change ∑ l : Fin n, ‖(D_proj i *ᵥ y) l‖ ^ 2 = ∑ l : Fin n, ‖y l‖ ^ 2 at hsq
            have hdiff : ∑ l : Fin n, (‖y l‖ ^ 2 - ‖(D_proj i *ᵥ y) l‖ ^ 2) = 0 := by
              rw [Finset.sum_sub_distrib, hsq, sub_self]
            have hnn : ∀ l ∈ (Finset.univ : Finset (Fin n)),
                0 ≤ ‖y l‖ ^ 2 - ‖(D_proj i *ᵥ y) l‖ ^ 2 := fun l _ ↦ by
              rw [Matrix.mulVec_diagonal]; by_cases hl : l ≤ i <;> simp [hl]
            have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff k (Finset.mem_univ k)
            rw [Matrix.mulVec_diagonal] at hk0
            simpa [hk] using hk0
          have hx_sum : x = ∑ k ∈ Finset.univ.filter (· ≤ i), MulOpposite.op (y k) • u k := by
            refine PiLp.ext fun r ↦ ?_
            have hx_rec : x.ofLp r = (V_u.1 *ᵥ y) r := by
              dsimp [y]; rw [Matrix.mulVec_mulVec, hV_mul, Matrix.one_mulVec]
            let evalr : (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) →+ ℍ[ℝ] :=
              ⟨⟨fun z ↦ z.ofLp r, rfl⟩, fun _ _ ↦ rfl⟩
            have hsum_eval : (∑ k ∈ Finset.univ.filter (· ≤ i),
                MulOpposite.op (y k) • u k).ofLp r =
                ∑ k ∈ Finset.univ.filter (· ≤ i), (u k).ofLp r * y k :=
              map_sum evalr (fun k ↦ MulOpposite.op (y k) • u k) _
            rw [hx_rec, hsum_eval]
            simp only [Matrix.mulVec, dotProduct]
            rw [← Finset.sum_subset (Finset.filter_subset (· ≤ i) Finset.univ)]
            · exact Finset.sum_congr rfl fun k _ ↦ rfl
            · intro k _ hk
              have hnot_le : ¬ k ≤ i :=
                fun hle ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩)
              rw [hy_zero k hnot_le, mul_zero]
          rw [hx_sum]
          exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
            (Submodule.subset_span ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨k, hk, rfl⟩
          rw [SetLike.mem_coe, mem_quatNormAttainingRightSubmodule_iff, hBi_norm, one_mul, hBi_def]
          have hDk : D_proj i *ᵥ (Pi.single k 1 : Fin n → ℍ[ℝ]) = Pi.single k 1 := by
            funext l; rw [Matrix.mulVec_diagonal]
            by_cases hlk : l = k
            · subst hlk; simp [Set.mem_ofPred.mp hk]
            · simp [Pi.single_eq_of_ne hlk]
          have hmul : (U_u.1 * D_proj i * V_u.1ᴴ) *ᵥ (u k).ofLp =
              U_u.1 *ᵥ (D_proj i *ᵥ (V_u.1ᴴ *ᵥ (u k).ofLp)) := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [hmul, hV_uk k, hDk, hU_vec U_u, hu_norm k]
          simp
      rw [hu_span i] at hM_Bi
      have hact_Bi : ∀ x ∈ quatNormAttainingRightSubmodule (A i),
          B i *ᵥ x.ofLp = (sgn * r_last)⁻¹ • (A last *ᵥ x.ofLp) := by
        intro x hx
        rw [← hu_span i] at hx
        refine Submodule.span_induction ?_
          (by simp)
          (fun y₁ y₂ _ _ ih₁ ih₂ ↦ by
            change B i *ᵥ (y₁.ofLp + y₂.ofLp) = (sgn * r_last)⁻¹ • (A last *ᵥ (y₁.ofLp + y₂.ofLp))
            rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add, ih₁, ih₂])
          (fun q y _ ih ↦ by
            have hrmul : ∀ (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) (v : Fin n → ℍ[ℝ]),
                M *ᵥ (fun r ↦ v r * q.unop) = fun r ↦ (M *ᵥ v) r * q.unop :=
              fun M v ↦ funext fun r ↦ by
                simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
            change B i *ᵥ (fun r ↦ y.ofLp r * q.unop) =
              (sgn * r_last)⁻¹ • (A last *ᵥ fun r ↦ y.ofLp r * q.unop)
            rw [hrmul, hrmul, ih]; funext r; simp)
          hx
        rintro _ ⟨k, hk, rfl⟩
        have hDk : D_proj i *ᵥ (Pi.single k 1 : Fin n → ℍ[ℝ]) = Pi.single k 1 := by
          funext l; rw [Matrix.mulVec_diagonal]
          by_cases hlk : l = k
          · subst hlk; simp [Set.mem_ofPred.mp hk]
          · simp [Pi.single_eq_of_ne hlk]
        have hmul : B i *ᵥ (u k).ofLp =
            W'_u.1 *ᵥ (V_u.1 *ᵥ (D_proj i *ᵥ (V_u.1ᴴ *ᵥ (u k).ofLp))) := by
          rw [hBi_def]; simp [U_u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hmul, hV_uk k, hDk, hV_single k, hAlast_pos]
        funext r
        change (W'_u.1 *ᵥ (u k).ofLp) r =
          (sgn * r_last)⁻¹ • (((sgn * r_last) • W'_u.1) *ᵥ (u k).ofLp) r
        have hsm : (((sgn * r_last) • W'_u.1) *ᵥ (u k).ofLp) r =
            (sgn * r_last) • (W'_u.1 *ᵥ (u k).ofLp) r := by
          simp [Matrix.mulVec, dotProduct, Finset.smul_sum]
        rw [hsm, inv_smul_smul₀ hsgn_pos.ne']
      have hi_lt : i < last :=
        lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by have := i.2; simp only [last]; omega)) hi
      obtain ⟨_, α, hα, hprop⟩ := (lemma_3_3_quat_spatial (hA i) (hA last)).mp
        (hchain i last hi_lt).subset
      refine ⟨hBi_ne, (corollary_3_4_quat_spatial hBi_ne (hA i)).mpr ?_⟩
      have hM_set : quatNormAttainingSet (B i) = quatNormAttainingSet (A i) := by
        rw [← coe_quatNormAttainingRightSubmodule, ← coe_quatNormAttainingRightSubmodule, hM_Bi]
      refine ⟨hM_set, (sgn * r_last)⁻¹ * α⁻¹,
        mul_ne_zero (inv_ne_zero hsgn_pos.ne') (inv_ne_zero hα), fun x hx ↦ ?_⟩
      have hx_set : x ∈ quatNormAttainingSet (A i) := hM_set ▸ hx
      have hx_sub : x ∈ quatNormAttainingRightSubmodule (A i) := by
        rwa [← SetLike.mem_coe, coe_quatNormAttainingRightSubmodule]
      rw [hact_Bi x hx_sub, hprop x hx_set, mul_smul, inv_smul_smul₀ hα]
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i = last
    · subst hi
      refine ⟨fun _ ↦ sgn * r_last, fun _ ↦ hsgn_pos.le, ?_⟩
      simp only [B, ↓reduceIte, hV_conj]
      have hU_val : U.1 = V_u.1ᴴ * W'_u.1ᴴ := Matrix.conjTranspose_mul W'_u.1 V_col
      have hWW : W'_u.1ᴴ * W'_u.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact W'_u.2.1
      have hc1 : ∀ (s : ℝ) (X Y : Matrix (Fin n) (Fin n) ℍ[ℝ]), (s • X) * Y = s • (X * Y) :=
        fun s X Y ↦ Matrix.ext fun r c ↦ by simp [Matrix.mul_apply, Finset.smul_sum]
      have hc2 : ∀ (s : ℝ) (X Y : Matrix (Fin n) (Fin n) ℍ[ℝ]), X * (s • Y) = s • (X * Y) :=
        fun s X Y ↦ Matrix.ext fun r c ↦ by simp [Matrix.mul_apply, Finset.smul_sum]
      rw [hAlast_pos, hU_val, hc2, hc1]
      have h1 : V_u.1ᴴ * W'_u.1ᴴ * W'_u.1 * V_u.1 = 1 := by
        calc V_u.1ᴴ * W'_u.1ᴴ * W'_u.1 * V_u.1
            = V_u.1ᴴ * (W'_u.1ᴴ * W'_u.1) * V_u.1 := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hWW, Matrix.mul_one, hVV]
      rw [h1]
      exact Matrix.ext fun r c ↦ by
        by_cases hrc : r = c
        · subst hrc; simp [Algebra.smul_def]
        · simp [hrc]
    · refine ⟨fun k ↦ if k ≤ i then 1 else 0, fun k ↦ by dsimp; split_ifs <;> norm_num, ?_⟩
      rw [show B i = U_u.1 * D_proj i * V_u.1ᴴ from ite_eq_right hi, hV_conj]
      calc U.1 * (U_u.1 * D_proj i * V_u.1ᴴ) * V_u.1
          = (U.1 * U_u.1) * D_proj i * (V_u.1ᴴ * V_u.1) := by simp only [Matrix.mul_assoc]
        _ = D_proj i := by rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.diagonal fun k ↦ algebraMap ℝ ℍ[ℝ] (if k ≤ i then (1 : ℝ) else 0) :=
          Matrix.ext fun r c ↦ by
            by_cases hrc : r = c
            · subst hrc; by_cases hr : r ≤ i <;> simp [D_proj, hr]
            · simp [D_proj, hrc]

end Lemma38Quat

end Lemma38

end Papers.arxiv_2407_21582
