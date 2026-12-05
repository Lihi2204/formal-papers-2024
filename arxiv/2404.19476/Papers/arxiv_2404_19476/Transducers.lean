module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandrs Belovs, "Global Phase Helps in
   Quantum Search: Yet Another Look at the Welded Tree Problem", arXiv:2404.19476,
   https://arxiv.org/abs/2404.19476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transducers and Quantum Transduction

This module formalizes Section 2.1 ("Transducers", `sec:transducers`) of Aleksandrs Belovs,
*Global Phase Helps in Quantum Search: Yet Another Look at the Welded Tree Problem*
(`arXiv:2404.19476`).

## Main definitions

- `Papers.arxiv_2404_19476.Transducer`: a unitary operator on the orthogonal direct sum
  `WithLp 2 (H × L)` of a public space `H` and a private space `L`.
- `Papers.arxiv_2404_19476.IsTransduction`, `Papers.arxiv_2404_19476.Transduces`: the
  transduction relation `S (ξ ⊕ v) = τ ⊕ v` (`eqn:1transduce`).
- `Papers.arxiv_2404_19476.transduceEquiv`: the unique induced unitary `H ≃ₗᵢ[ℂ] H` mapping
  `ξ ↦ τ(S, ξ)`.
- `Papers.arxiv_2404_19476.catalyst`, `Papers.arxiv_2404_19476.transductionComplexity`: the
  unique minimum-norm catalyst `v(S, ξ) ∈ L` and transduction complexity `W(S, ξ) = ‖v(S, ξ)‖^2`.
- `Papers.arxiv_2404_19476.transducerAlgorithm`: the explicit unitary quantum algorithm using `K`
  controlled applications of `S` and `K + 2` `S`-independent elementary unitaries (two Householder
  preparations and `K` cyclic counter shifts).

## Main results

- `Papers.arxiv_2404_19476.introTransduce`: Theorem 2 (`thm:introTransduce`, `main.tex:315-324`).
- `Papers.arxiv_2404_19476.transducer_compilation_error`,
  `Papers.arxiv_2404_19476.transducer_thm`: Theorem 3 (`thm:transducer`, `main.tex:332-341`).
-/

public section

namespace Papers.arxiv_2404_19476

open scoped InnerProductSpace

/-- A quantum transducer is a unitary operator on the orthogonal direct sum `H ⊕ L` of a public
space `H` and a private space `L`. -/
public abbrev Transducer (H L : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] :=
  WithLp 2 (H × L) ≃ₗᵢ[ℂ] WithLp 2 (H × L)

section Core

variable {H L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- `IsTransduction S ξ τ v` asserts that `S (ξ ⊕ v) = τ ⊕ v` (`eqn:1transduce`, `main.tex:321`),
so `S` transduces `ξ` into `τ` with catalyst `v`. -/
def IsTransduction (S : Transducer H L) (ξ τ : H) (v : L) : Prop :=
  S (WithLp.toLp 2 (ξ, v)) = WithLp.toLp 2 (τ, v)

/-- `Transduces S ξ τ` asserts that there exists a catalyst `v ∈ L` such that
`S (ξ ⊕ v) = τ ⊕ v`. -/
def Transduces (S : Transducer H L) (ξ τ : H) : Prop :=
  ∃ v : L, IsTransduction S ξ τ v

theorem isTransduction_iff (S : Transducer H L) (ξ τ : H) (v : L) :
    IsTransduction S ξ τ v ↔ S (WithLp.toLp 2 (ξ, v)) = WithLp.toLp 2 (τ, v) := by
  rfl

theorem transduces_iff_exists (S : Transducer H L) (ξ τ : H) :
    Transduces S ξ τ ↔ ∃ v : L, IsTransduction S ξ τ v := by
  rfl

theorem isTransduction_zero (S : Transducer H L) : IsTransduction S 0 0 0 := by
  rw [isTransduction_iff]
  have h0 : WithLp.toLp 2 ((0 : H), (0 : L)) = 0 := rfl
  rw [h0, map_zero]

theorem isTransduction_add {S : Transducer H L} {ξ₁ τ₁ ξ₂ τ₂ : H} {v₁ v₂ : L}
    (h₁ : IsTransduction S ξ₁ τ₁ v₁) (h₂ : IsTransduction S ξ₂ τ₂ v₂) :
    IsTransduction S (ξ₁ + ξ₂) (τ₁ + τ₂) (v₁ + v₂) := by
  rw [isTransduction_iff] at h₁ h₂ ⊢
  have hL : WithLp.toLp 2 (ξ₁ + ξ₂, v₁ + v₂) =
      WithLp.toLp 2 (ξ₁, v₁) + WithLp.toLp 2 (ξ₂, v₂) := rfl
  have hR : WithLp.toLp 2 (τ₁ + τ₂, v₁ + v₂) =
      WithLp.toLp 2 (τ₁, v₁) + WithLp.toLp 2 (τ₂, v₂) := rfl
  rw [hL, map_add, h₁, h₂, hR]

theorem isTransduction_smul {S : Transducer H L} {ξ τ : H} {v : L} (c : ℂ)
    (h : IsTransduction S ξ τ v) :
    IsTransduction S (c • ξ) (c • τ) (c • v) := by
  rw [isTransduction_iff] at h ⊢
  have hL : WithLp.toLp 2 (c • ξ, c • v) = c • WithLp.toLp 2 (ξ, v) := rfl
  have hR : WithLp.toLp 2 (c • τ, c • v) = c • WithLp.toLp 2 (τ, v) := rfl
  rw [hL, map_smul, h, hR]

theorem isTransduction_sub {S : Transducer H L} {ξ₁ τ₁ ξ₂ τ₂ : H} {v₁ v₂ : L}
    (h₁ : IsTransduction S ξ₁ τ₁ v₁) (h₂ : IsTransduction S ξ₂ τ₂ v₂) :
    IsTransduction S (ξ₁ - ξ₂) (τ₁ - τ₂) (v₁ - v₂) := by
  simpa [sub_eq_add_neg] using isTransduction_add h₁ (isTransduction_smul (-1 : ℂ) h₂)

/-- A transduction preserves the norm of the public vector: `‖τ‖ = ‖ξ‖`. -/
theorem isTransduction_norm_eq {S : Transducer H L} {ξ τ : H} {v : L}
    (h : IsTransduction S ξ τ v) : ‖τ‖ = ‖ξ‖ := by
  rw [isTransduction_iff] at h
  have hnorm : ‖S (WithLp.toLp 2 (ξ, v))‖ ^ 2 = ‖WithLp.toLp 2 (ξ, v)‖ ^ 2 := by
    rw [S.norm_map]
  rw [h, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at hnorm
  change ‖τ‖ ^ 2 + ‖v‖ ^ 2 = ‖ξ‖ ^ 2 + ‖v‖ ^ 2 at hnorm
  have hsq : ‖τ‖ ^ 2 = ‖ξ‖ ^ 2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg τ) (norm_nonneg ξ)).mp hsq

/-- Uniqueness of the transduced target `τ` for a given transducer `S` and input `ξ`. -/
theorem isTransduction_unique_target {S : Transducer H L} {ξ τ₁ τ₂ : H} {v₁ v₂ : L}
    (h₁ : IsTransduction S ξ τ₁ v₁) (h₂ : IsTransduction S ξ τ₂ v₂) : τ₁ = τ₂ := by
  have hsub := isTransduction_sub h₁ h₂
  rw [sub_self] at hsub
  have h0 := isTransduction_norm_eq hsub
  rw [norm_zero, norm_eq_zero, sub_eq_zero] at h0
  exact h0

/-- The private-to-private linear block `D : L →ₗ[ℂ] L` of a transducer `S`. -/
noncomputable def privateBlock (S : Transducer H L) : L →ₗ[ℂ] L where
  toFun v := WithLp.snd (S (WithLp.toLp 2 (0, v)))
  map_add' v₁ v₂ := by
    have h : WithLp.toLp 2 ((0 : H), v₁ + v₂) =
        WithLp.toLp 2 (0, v₁) + WithLp.toLp 2 (0, v₂) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (by simp) rfl
    rw [h, map_add]
    rfl
  map_smul' c v := by
    have h : WithLp.toLp 2 ((0 : H), c • v) = c • WithLp.toLp 2 (0, v) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (by simp) rfl
    rw [h, map_smul]
    rfl

private theorem privateBlock_apply (S : Transducer H L) (v : L) :
    privateBlock S v = WithLp.snd (S (WithLp.toLp 2 (0, v))) :=
  rfl

/-- The public-to-private linear block `C : H →ₗ[ℂ] L` of a transducer `S`. -/
noncomputable def publicToPrivateBlock (S : Transducer H L) : H →ₗ[ℂ] L where
  toFun ξ := WithLp.snd (S (WithLp.toLp 2 (ξ, 0)))
  map_add' ξ₁ ξ₂ := by
    have h : WithLp.toLp 2 (ξ₁ + ξ₂, (0 : L)) =
        WithLp.toLp 2 (ξ₁, 0) + WithLp.toLp 2 (ξ₂, 0) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (by simp)
    rw [h, map_add]
    rfl
  map_smul' c ξ := by
    have h : WithLp.toLp 2 (c • ξ, (0 : L)) = c • WithLp.toLp 2 (ξ, 0) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (by simp)
    rw [h, map_smul]
    rfl

private theorem publicToPrivateBlock_apply (S : Transducer H L) (ξ : H) :
    publicToPrivateBlock S ξ = WithLp.snd (S (WithLp.toLp 2 (ξ, 0))) :=
  rfl

/-- The subspace of private vectors fixed by the private block `D` of `S`. -/
noncomputable def fixedPrivateSubspace (S : Transducer H L) : Submodule ℂ L :=
  LinearMap.ker (LinearMap.id - privateBlock S)

theorem mem_fixedPrivateSubspace_iff (S : Transducer H L) (w : L) :
    w ∈ fixedPrivateSubspace S ↔ privateBlock S w = w := by
  simp only [fixedPrivateSubspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
  exact eq_comm

/-- Any private vector fixed by `privateBlock S` is actually fixed by `S` with zero public part. -/
theorem map_zero_of_mem_fixedPrivateSubspace {S : Transducer H L} {w : L}
    (hw : w ∈ fixedPrivateSubspace S) :
    S (WithLp.toLp 2 (0, w)) = WithLp.toLp 2 (0, w) := by
  have hD : WithLp.snd (S (WithLp.toLp 2 (0, w))) = w :=
    (mem_fixedPrivateSubspace_iff S w).mp hw
  have hnorm : ‖S (WithLp.toLp 2 (0, w))‖ ^ 2 = ‖WithLp.toLp 2 ((0 : H), w)‖ ^ 2 := by
    rw [S.norm_map]
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, hD] at hnorm
  change ‖WithLp.fst (S (WithLp.toLp 2 (0, w)))‖ ^ 2 + ‖w‖ ^ 2 =
      ‖(0 : H)‖ ^ 2 + ‖w‖ ^ 2 at hnorm
  have hfst_sq : ‖WithLp.fst (S (WithLp.toLp 2 (0, w)))‖ ^ 2 = 0 := by
    simpa using hnorm
  have hfst : WithLp.fst (S (WithLp.toLp 2 (0, w))) = 0 := by
    have h0 : ‖WithLp.fst (S (WithLp.toLp 2 (0, w)))‖ = 0 := by nlinarith
    exact norm_eq_zero.mp h0
  apply WithLp.ofLp_injective 2
  exact Prod.ext hfst hD

variable [FiniteDimensional ℂ L]

/-- Key existence lemma for Theorem 2 (`thm:introTransduce`): for finite-dimensional private space
`L`, every `ξ ∈ H` admits a transduced target `τ ∈ H` and catalyst `v ∈ L`. -/
theorem exists_isTransduction (S : Transducer H L) (ξ : H) :
    ∃ τ : H, ∃ v : L, IsTransduction S ξ τ v := by
  have : CompleteSpace L := FiniteDimensional.completeSpace ℂ L
  let T : L →ₗ[ℂ] L := LinearMap.id - privateBlock S
  have hmem : publicToPrivateBlock S ξ ∈ LinearMap.range T := by
    have horth : publicToPrivateBlock S ξ ∈ (LinearMap.ker (LinearMap.adjoint T))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hTw : LinearMap.adjoint T w = 0 := LinearMap.mem_ker.mp hw
      have hDw : LinearMap.adjoint (privateBlock S) w = w := by
        have hsub : w - LinearMap.adjoint (privateBlock S) w = 0 := by
          simpa [T, map_sub, LinearMap.adjoint_id] using hTw
        exact (sub_eq_zero.mp hsub).symm
      have hsymm_snd : WithLp.snd (S.symm (WithLp.toLp 2 (0, w))) = w := by
        apply ext_inner_right ℂ
        intro v
        have h1 : ⟪S.symm (WithLp.toLp 2 (0, w)), WithLp.toLp 2 ((0 : H), v)⟫_ℂ =
            ⟪WithLp.toLp 2 ((0 : H), w), S (WithLp.toLp 2 (0, v))⟫_ℂ := by
          simpa [S.apply_symm_apply] using
            (S.inner_map_map (S.symm (WithLp.toLp 2 (0, w))) (WithLp.toLp 2 (0, v))).symm
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h1
        simp only [inner_zero_right, zero_add, inner_zero_left] at h1
        calc
          ⟪WithLp.snd (S.symm (WithLp.toLp 2 (0, w))), v⟫_ℂ
              = ⟪w, privateBlock S v⟫_ℂ := h1
          _ = ⟪LinearMap.adjoint (privateBlock S) w, v⟫_ℂ :=
              (LinearMap.adjoint_inner_left (privateBlock S) v w).symm
          _ = ⟪w, v⟫_ℂ := by rw [hDw]
      have hsymm_eq : S.symm (WithLp.toLp 2 (0, w)) = WithLp.toLp 2 (0, w) := by
        have hnorm : ‖S.symm (WithLp.toLp 2 (0, w))‖ ^ 2 = ‖WithLp.toLp 2 ((0 : H), w)‖ ^ 2 := by
          rw [S.symm.norm_map]
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, hsymm_snd] at hnorm
        change ‖WithLp.fst (S.symm (WithLp.toLp 2 (0, w)))‖ ^ 2 + ‖w‖ ^ 2 =
            ‖(0 : H)‖ ^ 2 + ‖w‖ ^ 2 at hnorm
        have hfst : WithLp.fst (S.symm (WithLp.toLp 2 (0, w))) = 0 := by
          have hsq : ‖WithLp.fst (S.symm (WithLp.toLp 2 (0, w)))‖ ^ 2 = 0 := by
            simpa using hnorm
          exact norm_eq_zero.mp (by nlinarith)
        apply WithLp.ofLp_injective 2
        exact Prod.ext hfst hsymm_snd
      have hinner : ⟪WithLp.toLp 2 ((0 : H), w), S (WithLp.toLp 2 (ξ, 0))⟫_ℂ = 0 := by
        calc
          ⟪WithLp.toLp 2 ((0 : H), w), S (WithLp.toLp 2 (ξ, 0))⟫_ℂ
              = ⟪S (S.symm (WithLp.toLp 2 (0, w))), S (WithLp.toLp 2 (ξ, 0))⟫_ℂ := by
                rw [S.apply_symm_apply]
          _ = ⟪S.symm (WithLp.toLp 2 (0, w)), WithLp.toLp 2 (ξ, 0)⟫_ℂ :=
                S.inner_map_map _ _
          _ = ⟪WithLp.toLp 2 ((0 : H), w), WithLp.toLp 2 (ξ, 0)⟫_ℂ := by rw [hsymm_eq]
          _ = 0 := by simp [WithLp.prod_inner_apply]
      rw [WithLp.prod_inner_apply] at hinner
      simpa [publicToPrivateBlock_apply] using hinner
    rw [← LinearMap.orthogonal_range T, Submodule.orthogonal_orthogonal] at horth
    exact horth
  rcases LinearMap.mem_range.mp hmem with ⟨v, hv⟩
  refine ⟨WithLp.fst (S (WithLp.toLp 2 (ξ, v))), v, ?_⟩
  rw [isTransduction_iff]
  apply WithLp.ofLp_injective 2
  refine Prod.ext rfl ?_
  have hsplit : WithLp.toLp 2 (ξ, v) = WithLp.toLp 2 (ξ, 0) + WithLp.toLp 2 (0, v) := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (by simp) (by simp)
  have hsnd : WithLp.snd (S (WithLp.toLp 2 (ξ, v))) =
      publicToPrivateBlock S ξ + privateBlock S v := by
    rw [hsplit, map_add]
    rfl
  have hv' : v - privateBlock S v = publicToPrivateBlock S ξ := hv
  change WithLp.snd (S (WithLp.toLp 2 (ξ, v))) = v
  rw [hsnd, ← hv', sub_add_cancel]

/-- The uniquely specified transduced vector `τ(S, ξ) ∈ H` of Theorem 2
(`thm:introTransduce`, `main.tex:315-324`). -/
noncomputable def transduce (S : Transducer H L) (ξ : H) : H :=
  (exists_isTransduction S ξ).choose

/-- There exists a catalyst `v ∈ L` witnessing `S (ξ ⊕ v) = transduce S ξ ⊕ v`. -/
theorem exists_catalyst_transduce (S : Transducer H L) (ξ : H) :
    ∃ v : L, IsTransduction S ξ (transduce S ξ) v :=
  (exists_isTransduction S ξ).choose_spec

/-- Any transduction `S (ξ ⊕ v) = τ ⊕ v` uniquely determines `τ = transduce S ξ`. -/
theorem eq_transduce_of_isTransduction {S : Transducer H L} {ξ τ : H} {v : L}
    (h : IsTransduction S ξ τ v) : τ = transduce S ξ := by
  rcases exists_catalyst_transduce S ξ with ⟨v₀, hv₀⟩
  exact isTransduction_unique_target h hv₀

theorem transduces_iff_eq_transduce (S : Transducer H L) (ξ τ : H) :
    Transduces S ξ τ ↔ τ = transduce S ξ := by
  constructor
  · rintro ⟨v, hv⟩
    exact eq_transduce_of_isTransduction hv
  · rintro rfl
    exact exists_catalyst_transduce S ξ

/-- The induced unitary operator `ξ ↦ τ(S, ξ)` on the public space `H`
(`thm:introTransduce`, `main.tex:323`). -/
noncomputable def transduceEquiv (S : Transducer H L) : H ≃ₗᵢ[ℂ] H :=
  let lin : H →ₗ[ℂ] H :=
    { toFun := transduce S
      map_add' := fun ξ₁ ξ₂ ↦ by
        rcases exists_catalyst_transduce S ξ₁ with ⟨v₁, hv₁⟩
        rcases exists_catalyst_transduce S ξ₂ with ⟨v₂, hv₂⟩
        exact (eq_transduce_of_isTransduction (isTransduction_add hv₁ hv₂)).symm
      map_smul' := fun c ξ ↦ by
        rcases exists_catalyst_transduce S ξ with ⟨v, hv⟩
        exact (eq_transduce_of_isTransduction (isTransduction_smul c hv)).symm }
  have hbij : Function.Bijective lin := by
    refine ⟨?_, ?_⟩
    · intro ξ₁ ξ₂ h
      have hsub : transduce S (ξ₁ - ξ₂) = 0 := by
        rcases exists_catalyst_transduce S ξ₁ with ⟨v₁, hv₁⟩
        rcases exists_catalyst_transduce S ξ₂ with ⟨v₂, hv₂⟩
        have h0 := eq_transduce_of_isTransduction (isTransduction_sub hv₁ hv₂)
        change transduce S ξ₁ = transduce S ξ₂ at h
        rw [← h0, h, sub_self]
      rcases exists_catalyst_transduce S (ξ₁ - ξ₂) with ⟨v, hv⟩
      have hn := isTransduction_norm_eq hv
      rw [hsub, norm_zero] at hn
      exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)
    · intro τ
      rcases exists_isTransduction S.symm τ with ⟨ξ, v, h⟩
      refine ⟨ξ, ?_⟩
      have h' : IsTransduction S ξ τ v := by
        rw [isTransduction_iff] at h ⊢
        rw [← h, S.apply_symm_apply]
      exact (eq_transduce_of_isTransduction h').symm
  { toLinearEquiv := LinearEquiv.ofBijective lin hbij
    norm_map' := fun ξ ↦ by
      rcases exists_catalyst_transduce S ξ with ⟨v, hv⟩
      exact isTransduction_norm_eq hv }

@[simp]
theorem transduceEquiv_apply (S : Transducer H L) (ξ : H) :
    transduceEquiv S ξ = transduce S ξ := by
  rfl

/-- **Theorem 2** (`thm:introTransduce`, `main.tex:315-324`):
For every unitary `S` on `H ⊕ L` (with `L` finite-dimensional), every `ξ ∈ H` admits a unique
`τ ∈ H` and some catalyst `v ∈ L` with `S (ξ ⊕ v) = τ ⊕ v`, and the map `ξ ↦ τ` is unitary. -/
theorem introTransduce (S : Transducer H L) :
    ∃ U : H ≃ₗᵢ[ℂ] H,
      (∀ ξ : H, ∃ v : L, IsTransduction S ξ (U ξ) v) ∧
      (∀ ξ τ : H, (∃ v : L, IsTransduction S ξ τ v) → τ = U ξ) :=
  ⟨transduceEquiv S, fun ξ ↦ exists_catalyst_transduce S ξ,
    fun _ _ ⟨_, hv⟩ ↦ eq_transduce_of_isTransduction hv⟩

/-- The canonical minimum-norm catalyst `v(S, ξ) ∈ L`, obtained by projecting any catalyst onto
the orthogonal complement of `fixedPrivateSubspace S`. -/
noncomputable def catalyst (S : Transducer H L) (ξ : H) : L :=
  (fixedPrivateSubspace S)ᗮ.starProjection (exists_catalyst_transduce S ξ).choose

/-- The transduction complexity `W(S, ξ) = ‖v(S, ξ)‖^2` (`main.tex:328`). -/
noncomputable def transductionComplexity (S : Transducer H L) (ξ : H) : ℝ :=
  ‖catalyst S ξ‖ ^ 2

theorem catalyst_mem_orthogonal (S : Transducer H L) (ξ : H) :
    catalyst S ξ ∈ (fixedPrivateSubspace S)ᗮ :=
  Submodule.starProjection_apply_mem _ _

theorem isTransduction_catalyst (S : Transducer H L) (ξ : H) :
    IsTransduction S ξ (transduceEquiv S ξ) (catalyst S ξ) := by
  set v₀ := (exists_catalyst_transduce S ξ).choose
  have hv₀ : IsTransduction S ξ (transduce S ξ) v₀ :=
    (exists_catalyst_transduce S ξ).choose_spec
  set K := fixedPrivateSubspace S
  have hproj : v₀ - Kᗮ.starProjection v₀ ∈ K := by
    have hmem : v₀ - Kᗮ.starProjection v₀ ∈ Kᗮᗮ := Submodule.sub_starProjection_mem_orthogonal v₀
    rwa [Submodule.orthogonal_orthogonal] at hmem
  have hfix : IsTransduction S 0 0 (v₀ - Kᗮ.starProjection v₀) :=
    map_zero_of_mem_fixedPrivateSubspace hproj
  have hsub := isTransduction_sub hv₀ hfix
  simpa [catalyst, K, sub_zero, sub_sub_cancel] using hsub

/-- Any catalyst `v` for `S` on `ξ` has `‖v‖^2 ≥ transductionComplexity S ξ`. -/
theorem transductionComplexity_le_of_isTransduction {S : Transducer H L} {ξ τ : H} {v : L}
    (h : IsTransduction S ξ τ v) :
    transductionComplexity S ξ ≤ ‖v‖ ^ 2 := by
  have hτ : τ = transduceEquiv S ξ := eq_transduce_of_isTransduction h
  subst hτ
  have hcat := isTransduction_catalyst S ξ
  have hdiff := isTransduction_sub h hcat
  rw [sub_self, sub_self] at hdiff
  have hmem : v - catalyst S ξ ∈ fixedPrivateSubspace S := by
    rw [mem_fixedPrivateSubspace_iff, privateBlock_apply]
    rw [isTransduction_iff] at hdiff
    rw [hdiff]
    rfl
  have horth : ⟪catalyst S ξ, v - catalyst S ξ⟫_ℂ = 0 := by
    have hc := catalyst_mem_orthogonal S ξ
    rw [Submodule.mem_orthogonal] at hc
    exact (inner_eq_zero_symm).mp (hc (v - catalyst S ξ) hmem)
  have hpyth : ‖v‖ ^ 2 = ‖catalyst S ξ‖ ^ 2 + ‖v - catalyst S ξ‖ ^ 2 := by
    have hv : v = catalyst S ξ + (v - catalyst S ξ) := by abel
    conv_lhs => rw [hv]
    simpa only [sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (catalyst S ξ) (v - catalyst S ξ) horth
  unfold transductionComplexity
  nlinarith [sq_nonneg ‖v - catalyst S ξ‖]

theorem transductionComplexity_nonneg (S : Transducer H L) (ξ : H) :
    0 ≤ transductionComplexity S ξ :=
  sq_nonneg _

theorem transductionComplexity_eq_sInf (S : Transducer H L) (ξ : H) :
    transductionComplexity S ξ =
      sInf { r : ℝ | ∃ v : L, IsTransduction S ξ (transduceEquiv S ξ) v ∧ r = ‖v‖ ^ 2 } := by
  apply le_antisymm
  · apply le_csInf
    · exact ⟨‖catalyst S ξ‖ ^ 2, catalyst S ξ, isTransduction_catalyst S ξ, rfl⟩
    · rintro r ⟨v, hv, rfl⟩
      exact transductionComplexity_le_of_isTransduction hv
  · apply csInf_le
    · exact ⟨0, by rintro r ⟨_, _, rfl⟩; exact sq_nonneg _⟩
    · exact ⟨catalyst S ξ, isTransduction_catalyst S ξ, rfl⟩

end Core

/-! ### Quantum algorithm implementing a transducer (`thm:transducer`, `main.tex:332-341`) -/

section Compilation

variable {H L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The workspace `(ℂ^K ⊗ H) ⊕ L` used by the `K`-step transducer compilation algorithm,
represented concretely as `WithLp 2 (PiLp 2 (fun _ : Fin K ↦ H) × L)`. -/
public abbrev TransducerWorkspace (H L : Type*) (K : ℕ) :=
  WithLp 2 (PiLp 2 (fun _ : Fin K ↦ H) × L)

/-- Isometric embedding of the public space `H` into the `0`-th counter slot of
`TransducerWorkspace H L K`. -/
noncomputable def embedPublic {K : ℕ} (hK : 0 < K) :
    H →ₗᵢ[ℂ] TransducerWorkspace H L K where
  toLinearMap :=
    { toFun := fun ξ ↦
        WithLp.toLp 2 (WithLp.toLp 2 (fun j : Fin K ↦ if j = ⟨0, hK⟩ then ξ else 0), 0)
      map_add' := fun ξ₁ ξ₂ ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ (by simp)
        apply WithLp.ofLp_injective 2
        ext j
        by_cases hj : j = ⟨0, hK⟩ <;> simp [hj]
      map_smul' := fun c ξ ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ (by simp)
        apply WithLp.ofLp_injective 2
        ext j
        by_cases hj : j = ⟨0, hK⟩ <;> simp [hj] }
  norm_map' := fun ξ ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖WithLp.toLp 2 (fun j : Fin K ↦ if j = ⟨0, hK⟩ then ξ else 0)‖ ^ 2 +
        ‖(0 : L)‖ ^ 2 = ‖ξ‖ ^ 2
    rw [norm_zero, zero_pow (by norm_num), add_zero, PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ j : Fin K, ‖if j = ⟨0, hK⟩ then ξ else 0‖ ^ 2 =
        if j = ⟨0, hK⟩ then ‖ξ‖ ^ 2 else 0 := fun j ↦ by split_ifs <;> simp
    simp [hterm]

/-- Continuous projection extracting the `0`-th counter slot from `TransducerWorkspace H L K`. -/
noncomputable def projPublic {K : ℕ} (hK : 0 < K) :
    TransducerWorkspace H L K →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (WithLp.ofLp (WithLp.fst z)) ⟨0, hK⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun z ↦ by
      rw [one_mul]
      have h1 : ‖(WithLp.ofLp (WithLp.fst z)) ⟨0, hK⟩‖ ≤ ‖WithLp.fst z‖ :=
        PiLp.norm_apply_le (WithLp.fst z) ⟨0, hK⟩
      have h2 : ‖WithLp.fst z‖ ≤ ‖z‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        nlinarith [sq_nonneg ‖WithLp.snd z‖]
      exact h1.trans h2)

theorem projPublic_embedPublic {K : ℕ} (hK : 0 < K) (ξ : H) :
    projPublic (L := L) hK (embedPublic hK ξ) = ξ := by
  change (if (⟨0, hK⟩ : Fin K) = ⟨0, hK⟩ then ξ else 0) = ξ
  simp

theorem norm_projPublic_le {K : ℕ} (hK : 0 < K) (z : TransducerWorkspace H L K) :
    ‖projPublic hK z‖ ≤ ‖z‖ := by
  have h1 : ‖(WithLp.ofLp (WithLp.fst z)) ⟨0, hK⟩‖ ≤ ‖WithLp.fst z‖ :=
    PiLp.norm_apply_le (WithLp.fst z) ⟨0, hK⟩
  have h2 : ‖WithLp.fst z‖ ≤ ‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [sq_nonneg ‖WithLp.snd z‖]
  exact h1.trans h2

/-- Real Householder reflection vector `d = e_0 - u_K ∈ ℝ^K` mapping `e_0` to the uniform
superposition `u_K = (1/√K, …, 1/√K)`. -/
private noncomputable def prepVec (K : ℕ) (hK : 0 < K) (j : Fin K) : ℝ :=
  (if j = ⟨0, hK⟩ then (1 : ℝ) else 0) - (Real.sqrt K)⁻¹

private theorem prepVec_sum_sq (K : ℕ) (hK : 0 < K) :
    ∑ j : Fin K, (prepVec K hK j) ^ 2 = 2 * (1 - (Real.sqrt K)⁻¹) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsq : ((Real.sqrt K)⁻¹) ^ 2 = (K : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hKpos.le]
  calc
    ∑ j : Fin K, (prepVec K hK j) ^ 2
        = ∑ j : Fin K, ((if j = ⟨0, hK⟩ then (1 : ℝ) else 0) ^ 2 -
            2 * (if j = ⟨0, hK⟩ then (1 : ℝ) else 0) * (Real.sqrt K)⁻¹ +
            ((Real.sqrt K)⁻¹) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          unfold prepVec
          ring
    _ = (∑ j : Fin K, (if j = ⟨0, hK⟩ then (1 : ℝ) else 0) ^ 2) -
        (∑ j : Fin K, 2 * (if j = ⟨0, hK⟩ then (1 : ℝ) else 0) * (Real.sqrt K)⁻¹) +
        (∑ _j : Fin K, ((Real.sqrt K)⁻¹) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = 1 - 2 * (Real.sqrt K)⁻¹ + (K : ℝ) * (K : ℝ)⁻¹ := by
          have h1 : ∑ j : Fin K, (if j = ⟨0, hK⟩ then (1 : ℝ) else 0) ^ 2 = 1 := by
            simp
          have h2 : ∑ j : Fin K, 2 * (if j = ⟨0, hK⟩ then (1 : ℝ) else 0) * (Real.sqrt K)⁻¹ =
              2 * (Real.sqrt K)⁻¹ := by
            simp
          rw [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsq]
    _ = 2 * (1 - (Real.sqrt K)⁻¹) := by
          rw [mul_inv_cancel₀ hKpos.ne']
          ring

end Compilation

/-- Householder reflection on `PiLp 2 (fun _ : Fin K ↦ H)` sending the `0`-th coordinate embedding
`e_0 ⊗ ξ` to the uniform superposition `u_K ⊗ ξ`. -/
private noncomputable def prepCounter (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : ℕ) (hK : 0 < K) :
    PiLp 2 (fun _ : Fin K ↦ H) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin K ↦ H) := by
  by_cases h1 : K = 1
  · exact LinearIsometryEquiv.refl ℂ _
  · have hKgt1 : (1 : ℝ) < K := by exact_mod_cast (by omega : 1 < K)
    have hsqrt_gt1 : 1 < Real.sqrt K := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hinv_lt1 : (Real.sqrt K)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt1
    let d : Fin K → ℝ := prepVec K hK
    let α : ℝ := 2 / (∑ j : Fin K, (d j) ^ 2)
    have hsum_pos : 0 < ∑ j : Fin K, (d j) ^ 2 := by
      rw [prepVec_sum_sq K hK]
      linarith
    have hαsum : α * ∑ j : Fin K, (d j) ^ 2 = 2 := div_mul_cancel₀ 2 hsum_pos.ne'
    let f : PiLp 2 (fun _ : Fin K ↦ H) →ₗ[ℂ] PiLp 2 (fun _ : Fin K ↦ H) :=
      { toFun := fun x ↦ WithLp.toLp 2 fun j ↦
          WithLp.ofLp x j - ((α * d j : ℝ) : ℂ) • ∑ k : Fin K, ((d k : ℝ) : ℂ) • WithLp.ofLp x k
        map_add' := fun x y ↦ by
          apply WithLp.ofLp_injective 2
          ext j
          simp only [WithLp.ofLp_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
          abel
        map_smul' := fun c x ↦ by
          apply WithLp.ofLp_injective 2
          ext j
          simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_sub]
          congr 1
          have hsum_c : ∑ k : Fin K, ((d k : ℝ) : ℂ) • c • WithLp.ofLp x k =
              c • ∑ k : Fin K, ((d k : ℝ) : ℂ) • WithLp.ofLp x k := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
          rw [hsum_c, smul_comm] }
    have hfinv : ∀ x, f (f x) = x := by
      intro x
      set s : H := ∑ k : Fin K, ((d k : ℝ) : ℂ) • WithLp.ofLp x k
      have hsf : ∑ k : Fin K, ((d k : ℝ) : ℂ) • WithLp.ofLp (f x) k = -s := by
        have hterm : ∀ k : Fin K,
            ((d k : ℝ) : ℂ) • WithLp.ofLp (f x) k =
              ((d k : ℝ) : ℂ) • WithLp.ofLp x k - (((α * (d k) ^ 2 : ℝ) : ℂ) • s) := by
          intro k
          change ((d k : ℝ) : ℂ) • (WithLp.ofLp x k - ((α * d k : ℝ) : ℂ) • s) = _
          rw [smul_sub, smul_smul]
          congr 2
          push_cast
          ring
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
        have hcoeff : ∑ k : Fin K, ((α * (d k) ^ 2 : ℝ) : ℂ) = (2 : ℂ) := by
          have hr : ∑ k : Fin K, (α * (d k) ^ 2) = 2 := by
            rw [← Finset.mul_sum, hαsum]
          exact_mod_cast hr
        rw [hcoeff, two_smul]
        abel
      apply WithLp.ofLp_injective 2
      ext j
      change (WithLp.ofLp x j - ((α * d j : ℝ) : ℂ) • s) -
          ((α * d j : ℝ) : ℂ) • (∑ k : Fin K, ((d k : ℝ) : ℂ) • WithLp.ofLp (f x) k) =
        WithLp.ofLp x j
      rw [hsf, smul_neg, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := by
      intro x
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      set s : H := ∑ k : Fin K, ((d k : ℝ) : ℂ) • WithLp.ofLp x k
      have hre : ∀ j : Fin K,
          ‖WithLp.ofLp x j - ((α * d j : ℝ) : ℂ) • s‖ ^ 2 =
            ‖WithLp.ofLp x j‖ ^ 2 -
              2 * (α * d j) * RCLike.re ⟪WithLp.ofLp x j, s⟫_ℂ +
              (α * d j) ^ 2 * ‖s‖ ^ 2 := by
        intro j
        rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          sq_abs, inner_smul_right]
        have hconj : RCLike.re (((α * d j : ℝ) : ℂ) * ⟪WithLp.ofLp x j, s⟫_ℂ) =
            (α * d j) * RCLike.re ⟪WithLp.ofLp x j, s⟫_ℂ := by
          simp
        rw [hconj]
        ring
      have hsum_inner :
          ∑ j : Fin K, (α * d j) * RCLike.re ⟪WithLp.ofLp x j, s⟫_ℂ = α * ‖s‖ ^ 2 := by
        have hs : RCLike.re ⟪s, s⟫_ℂ = ∑ j : Fin K, d j * RCLike.re ⟪WithLp.ofLp x j, s⟫_ℂ := by
          calc
            RCLike.re ⟪s, s⟫_ℂ
                = RCLike.re (∑ j : Fin K, ⟪((d j : ℝ) : ℂ) • WithLp.ofLp x j, s⟫_ℂ) := by
                  rw [sum_inner]
            _ = ∑ j : Fin K, RCLike.re ⟪((d j : ℝ) : ℂ) • WithLp.ofLp x j, s⟫_ℂ := map_sum _ _ _
            _ = ∑ j : Fin K, d j * RCLike.re ⟪WithLp.ofLp x j, s⟫_ℂ := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [inner_smul_left]
                  simp
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hmid : ∑ j : Fin K, 2 * (α * d j) * RCLike.re ⟪WithLp.ofLp x j, s⟫_ℂ =
          2 * ∑ j : Fin K, (α * d j) * RCLike.re ⟪WithLp.ofLp x j, s⟫_ℂ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hlast : ∑ j : Fin K, (α * d j) ^ 2 * ‖s‖ ^ 2 =
          (α * (α * ∑ j : Fin K, (d j) ^ 2)) * ‖s‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      calc
        ∑ j : Fin K, ‖WithLp.ofLp (f x) j‖ ^ 2
            = ∑ j : Fin K, (‖WithLp.ofLp x j‖ ^ 2 -
                2 * (α * d j) * RCLike.re ⟪WithLp.ofLp x j, s⟫_ℂ +
                (α * d j) ^ 2 * ‖s‖ ^ 2) :=
              Finset.sum_congr rfl fun j _ ↦ hre j
        _ = (∑ j : Fin K, ‖WithLp.ofLp x j‖ ^ 2) -
              (∑ j : Fin K, 2 * (α * d j) * RCLike.re ⟪WithLp.ofLp x j, s⟫_ℂ) +
              (∑ j : Fin K, (α * d j) ^ 2 * ‖s‖ ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ j : Fin K, ‖WithLp.ofLp x j‖ ^ 2) -
              2 * (α * ‖s‖ ^ 2) + (α * (α * ∑ j : Fin K, (d j) ^ 2)) * ‖s‖ ^ 2 := by
            rw [hmid, hsum_inner, hlast]
        _ = ∑ j : Fin K, ‖WithLp.ofLp x j‖ ^ 2 := by
            rw [hαsum]
            ring
    exact
      { toLinearEquiv := LinearEquiv.ofBijective f
          ⟨fun x y h ↦ by simpa [hfinv] using congrArg f h, fun y ↦ ⟨f y, hfinv y⟩⟩
        norm_map' := hnorm }

private theorem prepCounter_single_zero (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K : ℕ) (hK : 0 < K) (ξ : H) :
    prepCounter H K hK
      (WithLp.toLp 2 (fun j : Fin K ↦ if j = ⟨0, hK⟩ then ξ else 0)) =
      WithLp.toLp 2 (fun _ : Fin K ↦ (((Real.sqrt K)⁻¹ : ℝ) : ℂ) • ξ) := by
  unfold prepCounter
  split_ifs with h1
  · subst h1
    apply WithLp.ofLp_injective 2
    ext j
    fin_cases j
    simp
  · apply WithLp.ofLp_injective 2
    ext j
    have hKgt1 : (1 : ℝ) < K := by exact_mod_cast (by omega : 1 < K)
    have hsqrt_gt1 : 1 < Real.sqrt K := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hden_ne : (1 : ℝ) - (Real.sqrt K)⁻¹ ≠ 0 := by
      have : (Real.sqrt K)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt1
      linarith
    have hsum : ∑ k : Fin K, ((prepVec K hK k : ℝ) : ℂ) • (if k = ⟨0, hK⟩ then ξ else 0) =
        ((1 - (Real.sqrt K)⁻¹ : ℝ) : ℂ) • ξ := by
      have hterm : ∀ k : Fin K,
          ((prepVec K hK k : ℝ) : ℂ) • (if k = ⟨0, hK⟩ then ξ else 0) =
            if k = ⟨0, hK⟩ then ((1 - (Real.sqrt K)⁻¹ : ℝ) : ℂ) • ξ else 0 := by
        intro k
        split_ifs with hk
        · subst hk; simp [prepVec]
        · simp
      simp [hterm]
    have hα : (2 / ∑ k : Fin K, (prepVec K hK k) ^ 2) * (1 - (Real.sqrt K)⁻¹) = 1 := by
      rw [prepVec_sum_sq K hK]
      field_simp [hden_ne]
    change (if j = ⟨0, hK⟩ then ξ else 0) -
        (((2 / ∑ k : Fin K, (prepVec K hK k) ^ 2) * prepVec K hK j : ℝ) : ℂ) •
          (∑ k : Fin K, ((prepVec K hK k : ℝ) : ℂ) • (if k = ⟨0, hK⟩ then ξ else 0)) =
        (((Real.sqrt K)⁻¹ : ℝ) : ℂ) • ξ
    rw [hsum, smul_smul]
    have hcoeff : (((2 / ∑ k : Fin K, (prepVec K hK k) ^ 2) * prepVec K hK j : ℝ) : ℂ) *
        ((1 - (Real.sqrt K)⁻¹ : ℝ) : ℂ) = (prepVec K hK j : ℂ) := by
      have hr : (2 / ∑ k : Fin K, (prepVec K hK k) ^ 2) * prepVec K hK j *
          (1 - (Real.sqrt K)⁻¹) = prepVec K hK j := by
        calc
          (2 / ∑ k : Fin K, (prepVec K hK k) ^ 2) * prepVec K hK j * (1 - (Real.sqrt K)⁻¹)
              = ((2 / ∑ k : Fin K, (prepVec K hK k) ^ 2) * (1 - (Real.sqrt K)⁻¹)) *
                prepVec K hK j := by ring
          _ = prepVec K hK j := by rw [hα, one_mul]
      exact_mod_cast hr
    rw [hcoeff]
    by_cases hj : j = ⟨0, hK⟩
    · subst hj
      simp only [↓reduceIte, prepVec, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      abel
    · simp only [hj, ↓reduceIte, prepVec, zero_sub, Complex.ofReal_neg, neg_smul, neg_neg]

/-- The `S`-independent state-preparation unitary on `TransducerWorkspace H L K` applying
`prepCounter` to the `ℂ^K ⊗ H` register and identity to `L`. -/
noncomputable def transducerPrep (H L : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (K : ℕ) (hK : 0 < K) :
    TransducerWorkspace H L K ≃ₗᵢ[ℂ] TransducerWorkspace H L K where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℂ _).trans
      ((LinearEquiv.prodCongr (prepCounter H K hK).toLinearEquiv (LinearEquiv.refl ℂ L)).trans
        (WithLp.linearEquiv 2 ℂ _).symm)
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp

/-- Cyclic successor permutation on `Fin K` (`j ↦ (j + 1) mod K`), well-defined for all `K`. -/
private def cyclicNext {K : ℕ} : Equiv.Perm (Fin K) where
  toFun j := ⟨(j.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  invFun j := ⟨(j.val + (K - 1)) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  left_inv j := by
    ext
    have hK : 0 < K := Nat.zero_lt_of_lt j.isLt
    change ((j.val + 1) % K + (K - 1)) % K = j.val
    rw [Nat.mod_add_mod]
    have hadd : j.val + 1 + (K - 1) = j.val + K := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  right_inv j := by
    ext
    have hK : 0 < K := Nat.zero_lt_of_lt j.isLt
    change ((j.val + (K - 1)) % K + 1) % K = j.val
    rw [Nat.mod_add_mod]
    have hadd : j.val + (K - 1) + 1 = j.val + K := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- The `S`-independent cyclic counter-shift unitary `(x, v) ↦ (fun j ↦ x (cyclicNext j), v)` on
`TransducerWorkspace H L K`. -/
noncomputable def transducerShift (H L : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (K : ℕ) :
    TransducerWorkspace H L K ≃ₗᵢ[ℂ] TransducerWorkspace H L K where
  toFun z := WithLp.toLp 2 (WithLp.toLp 2 fun j ↦ WithLp.ofLp (WithLp.fst z) (cyclicNext j),
    WithLp.snd z)
  invFun z := WithLp.toLp 2
    (WithLp.toLp 2 fun j ↦ WithLp.ofLp (WithLp.fst z) (cyclicNext.symm j), WithLp.snd z)
  left_inv z := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    apply WithLp.ofLp_injective 2
    ext j
    simp
  right_inv z := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    apply WithLp.ofLp_injective 2
    ext j
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖WithLp.toLp 2 (fun j ↦ WithLp.ofLp (WithLp.fst z) (cyclicNext j))‖ ^ 2 +
        ‖WithLp.snd z‖ ^ 2 = ‖WithLp.fst z‖ ^ 2 + ‖WithLp.snd z‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    congr 1
    exact Equiv.sum_comp cyclicNext (fun j ↦ ‖WithLp.ofLp (WithLp.fst z) j‖ ^ 2)

section CompilationMain

variable {H L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- Controlled application of `S` on the `0`-th counter slot paired with `L`, acting as the
identity on all slots `j ≠ 0`. -/
noncomputable def transducerCtrl0 {K : ℕ} (hK : 0 < K) (S : Transducer H L) :
    TransducerWorkspace H L K ≃ₗᵢ[ℂ] TransducerWorkspace H L K where
  toFun z :=
    let res := S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩, WithLp.snd z))
    WithLp.toLp 2
      (WithLp.toLp 2 fun j ↦
        if j = ⟨0, hK⟩ then WithLp.fst res else WithLp.ofLp (WithLp.fst z) j,
       WithLp.snd res)
  invFun z :=
    let res := S.symm (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩, WithLp.snd z))
    WithLp.toLp 2
      (WithLp.toLp 2 fun j ↦
        if j = ⟨0, hK⟩ then WithLp.fst res else WithLp.ofLp (WithLp.fst z) j,
       WithLp.snd res)
  left_inv z := by
    set res := S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩, WithLp.snd z))
    have hre : WithLp.toLp 2 (WithLp.fst res, WithLp.snd res) = res := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl rfl
    have h0 : S.symm (WithLp.toLp 2 (WithLp.fst res, WithLp.snd res)) =
        WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩, WithLp.snd z) := by
      rw [hre]
      exact S.symm_apply_apply _
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · apply WithLp.ofLp_injective 2
      ext j
      by_cases hj : j = ⟨0, hK⟩
      · subst hj
        change WithLp.fst (S.symm (WithLp.toLp 2 (WithLp.fst res, WithLp.snd res))) =
          WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩
        rw [h0]
        rfl
      · simp [hj]
    · change WithLp.snd (S.symm (WithLp.toLp 2 (WithLp.fst res, WithLp.snd res))) = WithLp.snd z
      rw [h0]
      rfl
  right_inv z := by
    set res := S.symm (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩, WithLp.snd z))
    have hre : WithLp.toLp 2 (WithLp.fst res, WithLp.snd res) = res := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl rfl
    have h0 : S (WithLp.toLp 2 (WithLp.fst res, WithLp.snd res)) =
        WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩, WithLp.snd z) := by
      rw [hre]
      exact S.apply_symm_apply _
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · apply WithLp.ofLp_injective 2
      ext j
      by_cases hj : j = ⟨0, hK⟩
      · subst hj
        change WithLp.fst (S (WithLp.toLp 2 (WithLp.fst res, WithLp.snd res))) =
          WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩
        rw [h0]
        rfl
      · simp [hj]
    · change WithLp.snd (S (WithLp.toLp 2 (WithLp.fst res, WithLp.snd res))) = WithLp.snd z
      rw [h0]
      rfl
  map_add' z₁ z₂ := by
    have hpair :
        WithLp.toLp 2 (WithLp.ofLp (WithLp.fst (z₁ + z₂)) ⟨0, hK⟩, WithLp.snd (z₁ + z₂)) =
        WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z₁) ⟨0, hK⟩, WithLp.snd z₁) +
        WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z₂) ⟨0, hK⟩, WithLp.snd z₂) := rfl
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · apply WithLp.ofLp_injective 2
      ext j
      by_cases hj : j = ⟨0, hK⟩
      · subst hj
        change WithLp.fst (S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst (z₁ + z₂)) ⟨0, hK⟩,
            WithLp.snd (z₁ + z₂)))) =
          WithLp.fst (S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z₁) ⟨0, hK⟩, WithLp.snd z₁))) +
          WithLp.fst (S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z₂) ⟨0, hK⟩, WithLp.snd z₂)))
        rw [hpair, map_add]
        rfl
      · simp [hj]
    · change WithLp.snd (S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst (z₁ + z₂)) ⟨0, hK⟩,
          WithLp.snd (z₁ + z₂)))) =
        WithLp.snd (S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z₁) ⟨0, hK⟩, WithLp.snd z₁))) +
        WithLp.snd (S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z₂) ⟨0, hK⟩, WithLp.snd z₂)))
      rw [hpair, map_add]
      rfl
  map_smul' c z := by
    have hpair :
        WithLp.toLp 2 (WithLp.ofLp (WithLp.fst (c • z)) ⟨0, hK⟩, WithLp.snd (c • z)) =
        c • WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩, WithLp.snd z) := rfl
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · apply WithLp.ofLp_injective 2
      ext j
      by_cases hj : j = ⟨0, hK⟩
      · subst hj
        change WithLp.fst (S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst (c • z)) ⟨0, hK⟩,
            WithLp.snd (c • z)))) =
          c • WithLp.fst (S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩, WithLp.snd z)))
        rw [hpair, map_smul]
        rfl
      · simp [hj]
    · change WithLp.snd (S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst (c • z)) ⟨0, hK⟩,
          WithLp.snd (c • z)))) =
        c • WithLp.snd (S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩, WithLp.snd z)))
      rw [hpair, map_smul]
      rfl
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    set res := S (WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩, WithLp.snd z))
    change ‖WithLp.toLp 2 (fun j ↦ if j = ⟨0, hK⟩ then WithLp.fst res
        else WithLp.ofLp (WithLp.fst z) j)‖ ^ 2 + ‖WithLp.snd res‖ ^ 2 =
      ‖WithLp.fst z‖ ^ 2 + ‖WithLp.snd z‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hres : ‖WithLp.fst res‖ ^ 2 + ‖WithLp.snd res‖ ^ 2 =
        ‖WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩‖ ^ 2 + ‖WithLp.snd z‖ ^ 2 := by
      have hn : ‖res‖ ^ 2 = ‖WithLp.toLp 2 (WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩,
          WithLp.snd z)‖ ^ 2 := by
        rw [S.norm_map]
      simpa [WithLp.prod_norm_sq_eq_of_L2] using hn
    have hsplit1 :
        ∑ j : Fin K, ‖if j = ⟨0, hK⟩ then WithLp.fst res
          else WithLp.ofLp (WithLp.fst z) j‖ ^ 2 =
        ‖WithLp.fst res‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase (⟨0, hK⟩ : Fin K), ‖WithLp.ofLp (WithLp.fst z) j‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hK⟩ : Fin K))]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_erase.mp hj).1]
    have hsplit2 :
        ∑ j : Fin K, ‖WithLp.ofLp (WithLp.fst z) j‖ ^ 2 =
        ‖WithLp.ofLp (WithLp.fst z) ⟨0, hK⟩‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase (⟨0, hK⟩ : Fin K), ‖WithLp.ofLp (WithLp.fst z) j‖ ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hK⟩ : Fin K))).symm
    rw [hsplit1, hsplit2]
    linarith

/-- `m`-fold iteration of a unitary operator `U` (defined recursively so `iterUnitary 0 U = 1`
and `iterUnitary (m + 1) U = (iterUnitary m U).trans U`). -/
noncomputable def iterUnitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ℕ → (E ≃ₗᵢ[ℂ] E) → (E ≃ₗᵢ[ℂ] E)
  | 0, _ => LinearIsometryEquiv.refl ℂ E
  | m + 1, U => (iterUnitary m U).trans U

@[simp]
theorem iterUnitary_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (x : E) : iterUnitary 0 U x = x := by
  rfl

@[simp]
theorem iterUnitary_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (m : ℕ) (U : E ≃ₗᵢ[ℂ] E) (x : E) : iterUnitary (m + 1) U x = U (iterUnitary m U x) := by
  rfl

/-- The explicit `K`-step transducer compilation algorithm (`thm:transducer`, `main.tex:332-341`):
applies `transducerPrep`, then `K` iterations of `transducerCtrl0 S` followed by `transducerShift`,
and finally `transducerPrep.symm`. It uses exactly `K` controlled applications of `S` and `K + 2`
`S`-independent elementary unitaries. -/
noncomputable def transducerAlgorithm (K : ℕ) (hK : 0 < K) (S : Transducer H L) :
    TransducerWorkspace H L K ≃ₗᵢ[ℂ] TransducerWorkspace H L K :=
  (transducerPrep H L K hK).trans
    ((iterUnitary K ((transducerCtrl0 hK S).trans (transducerShift H L K))).trans
      (transducerPrep H L K hK).symm)

private theorem transducerStep_ideal_iter {K : ℕ} (hK : 0 < K) {S : Transducer H L}
    {ξ τ : H} {v : L} (h : IsTransduction S ξ τ v) (m : ℕ) (hm : m ≤ K) :
    iterUnitary m ((transducerCtrl0 hK S).trans (transducerShift H L K))
      (WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ ξ), v)) =
    WithLp.toLp 2
      (WithLp.toLp 2 (fun j : Fin K ↦ if j.val < K - m then ξ else τ), v) := by
  induction m with
  | zero =>
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    apply WithLp.ofLp_injective 2
    ext j
    simp [j.isLt]
  | succ m ih =>
    rw [iterUnitary_succ, ih (Nat.le_of_succ_le hm)]
    have h0lt : 0 < K - m := by omega
    have hs : S (WithLp.toLp 2 (if (0 : ℕ) < K - m then ξ else τ, v)) = WithLp.toLp 2 (τ, v) := by
      simp only [h0lt, ↓reduceIte]
      exact (isTransduction_iff S ξ τ v).mp h
    have hctrl :
        transducerCtrl0 hK S
          (WithLp.toLp 2
            (WithLp.toLp 2 (fun j : Fin K ↦ if j.val < K - m then ξ else τ), v)) =
        WithLp.toLp 2
          (WithLp.toLp 2 (fun j : Fin K ↦
            if j = ⟨0, hK⟩ then τ else if j.val < K - m then ξ else τ), v) := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · apply WithLp.ofLp_injective 2
        ext j
        change (if j = ⟨0, hK⟩ then
            WithLp.fst (S (WithLp.toLp 2 (if (0 : ℕ) < K - m then ξ else τ, v)))
          else if j.val < K - m then ξ else τ) = _
        rw [hs]
        rfl
      · change WithLp.snd (S (WithLp.toLp 2 (if (0 : ℕ) < K - m then ξ else τ, v))) = v
        rw [hs]
        rfl
    change transducerShift H L K (transducerCtrl0 hK S _) = _
    rw [hctrl]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    apply WithLp.ofLp_injective 2
    ext j
    change (if cyclicNext j = ⟨0, hK⟩ then τ else if (cyclicNext j).val < K - m then ξ else τ) =
      if j.val < K - (m + 1) then ξ else τ
    by_cases hlt : j.val + 1 < K
    · have hnext : (cyclicNext j).val = j.val + 1 := Nat.mod_eq_of_lt hlt
      have hne : cyclicNext j ≠ ⟨0, hK⟩ := by
        intro heq
        have hv : (cyclicNext j).val = 0 := congrArg Fin.val heq
        rw [hnext] at hv
        omega
      rw [ite_eq_right_iff.mpr (fun hc ↦ (hne hc).elim), hnext]
      by_cases hcond : j.val + 1 < K - m
      · have hcond' : j.val < K - (m + 1) := by omega
        simp [hcond, hcond']
      · have hcond' : ¬ j.val < K - (m + 1) := by omega
        simp [hcond, hcond']
    · have hjmax : j.val + 1 = K := by omega
      have hnext : (cyclicNext j).val = 0 := by
        change (j.val + 1) % K = 0
        rw [hjmax, Nat.mod_self]
      have heq : cyclicNext j = ⟨0, hK⟩ := Fin.ext hnext
      have hcond' : ¬ j.val < K - (m + 1) := by omega
      simp [heq, hcond']

/-- Quantitative error bound for the transducer compilation algorithm with any catalyst `v`. -/
theorem transducerAlgorithm_error_of_isTransduction {K : ℕ} (hK : 0 < K)
    {S : Transducer H L} {ξ τ : H} {v : L} (h : IsTransduction S ξ τ v) :
    ‖transducerAlgorithm K hK S (embedPublic hK ξ) - embedPublic hK τ‖ ≤
      2 * Real.sqrt (‖v‖ ^ 2 / K) := by
  set c : ℂ := (((Real.sqrt K)⁻¹ : ℝ) : ℂ)
  have hc_norm : ‖c‖ = (Real.sqrt K)⁻¹ := by simp [c]
  have hprep_in :
      transducerPrep H L K hK (embedPublic hK ξ) =
        WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • ξ), 0) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    exact prepCounter_single_zero H K hK ξ
  have hprep_out :
      transducerPrep H L K hK (embedPublic hK τ) =
        WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • τ), 0) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    exact prepCounter_single_zero H K hK τ
  let stepU := iterUnitary K ((transducerCtrl0 hK S).trans (transducerShift H L K))
  have hideal :
      stepU (WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • ξ), c • v)) =
        WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • τ), c • v) := by
    have hsmul := isTransduction_smul c h
    have hiter := transducerStep_ideal_iter hK hsmul K (le_refl K)
    simpa [stepU] using hiter
  have hdist_ideal :
      ‖stepU (WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • ξ), 0)) -
          WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • τ), c • v)‖ =
        ‖c • v‖ := by
    rw [← hideal, ← map_sub, stepU.norm_map]
    have hdiff :
        WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • ξ), (0 : L)) -
          WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • ξ), c • v) =
        WithLp.toLp 2 (0, -(c • v)) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (sub_self _) (zero_sub _)
    rw [hdiff, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hdist_zero :
      ‖WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • τ), c • v) -
          WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • τ), 0)‖ =
        ‖c • v‖ := by
    have hdiff :
        WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • τ), c • v) -
          WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • τ), 0) =
        WithLp.toLp 2 (0, c • v) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (sub_self _) (sub_zero _)
    rw [hdiff, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hnorm_cv : ‖c • v‖ = Real.sqrt (‖v‖ ^ 2 / K) := by
    rw [norm_smul, hc_norm, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      div_eq_inv_mul]
  calc
    ‖transducerAlgorithm K hK S (embedPublic hK ξ) - embedPublic hK τ‖
        = ‖(transducerPrep H L K hK).symm
            (stepU (transducerPrep H L K hK (embedPublic hK ξ)) -
              transducerPrep H L K hK (embedPublic hK τ))‖ := by
          rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
          rfl
    _ = ‖stepU (WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • ξ), 0)) -
          WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • τ), 0)‖ := by
          rw [LinearIsometryEquiv.norm_map, hprep_in, hprep_out]
    _ ≤ ‖stepU (WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • ξ), 0)) -
          WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • τ), c • v)‖ +
        ‖WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • τ), c • v) -
          WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ↦ c • τ), 0)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = 2 * Real.sqrt (‖v‖ ^ 2 / K) := by
          rw [hdist_ideal, hdist_zero, hnorm_cv]
          ring

/-- **Theorem 3** (`thm:transducer`, `main.tex:332-341`), full workspace-state error bound:
running `transducerAlgorithm K hK S` on `embedPublic hK ξ` yields a state within
`2 * √(W(S, ξ) / K)` of `embedPublic hK (transduceEquiv S ξ)`. -/
theorem transducer_compilation_error [FiniteDimensional ℂ L] {K : ℕ} (hK : 0 < K)
    (S : Transducer H L) (ξ : H) :
    ‖transducerAlgorithm K hK S (embedPublic hK ξ) - embedPublic hK (transduceEquiv S ξ)‖ ≤
      2 * Real.sqrt (transductionComplexity S ξ / K) :=
  transducerAlgorithm_error_of_isTransduction hK (isTransduction_catalyst S ξ)

/-- Projected output error bound in `H` for Theorem 3 (`thm:transducer`, `main.tex:332-341`). -/
theorem transducer_compilation_proj_error [FiniteDimensional ℂ L] {K : ℕ} (hK : 0 < K)
    (S : Transducer H L) (ξ : H) :
    ‖projPublic hK (transducerAlgorithm K hK S (embedPublic hK ξ)) - transduceEquiv S ξ‖ ≤
      2 * Real.sqrt (transductionComplexity S ξ / K) := by
  calc
    ‖projPublic hK (transducerAlgorithm K hK S (embedPublic hK ξ)) - transduceEquiv S ξ‖
        = ‖projPublic hK
            (transducerAlgorithm K hK S (embedPublic hK ξ) -
              embedPublic hK (transduceEquiv S ξ))‖ := by
          rw [map_sub, projPublic_embedPublic]
    _ ≤ ‖transducerAlgorithm K hK S (embedPublic hK ξ) -
          embedPublic hK (transduceEquiv S ξ)‖ := norm_projPublic_le hK _
    _ ≤ 2 * Real.sqrt (transductionComplexity S ξ / K) :=
          transducer_compilation_error hK S ξ

/-- **Theorem 3** (`thm:transducer`, `main.tex:332-341`), bundled existential statement:
for fixed spaces `H`, `L` (with `L` finite-dimensional) and `K > 0`, there exist `S`-independent
unitaries `P` and `T` on `TransducerWorkspace H L K` such that the algorithm
`P.trans ((iterUnitary K ((transducerCtrl0 hK S).trans T)).trans P.symm)` (using `K` controlled
applications of `S` and `K + 2` elementary operations) approximates `τ(S, ξ)` to within
`2 * √(W(S, ξ) / K)` uniformly over all transducers `S` and initial states `ξ ∈ H`. -/
theorem transducer_thm [FiniteDimensional ℂ L] (K : ℕ) (hK : 0 < K) :
    ∃ (P T : TransducerWorkspace H L K ≃ₗᵢ[ℂ] TransducerWorkspace H L K),
      ∀ (S : Transducer H L) (ξ : H),
        let out := (P.trans ((iterUnitary K ((transducerCtrl0 hK S).trans T)).trans P.symm))
          (embedPublic hK ξ)
        ‖out - embedPublic hK (transduceEquiv S ξ)‖ ≤
          2 * Real.sqrt (transductionComplexity S ξ / K) ∧
        ‖projPublic hK out - transduceEquiv S ξ‖ ≤
          2 * Real.sqrt (transductionComplexity S ξ / K) :=
  ⟨transducerPrep H L K hK, transducerShift H L K, fun S ξ ↦
    ⟨transducer_compilation_error hK S ξ, transducer_compilation_proj_error hK S ξ⟩⟩

end CompilationMain

end Papers.arxiv_2404_19476

end
