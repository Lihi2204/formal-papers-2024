module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin D. Stubbs, Simon Becker, Lin Lin, "On
   the Hartree-Fock Ground State Manifold in Magic Angle Twisted Graphene Systems",
   arXiv:2403.19890 (v1), https://arxiv.org/abs/2403.19890. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2403_19890.HartreeFockEnergy

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Projection.Gap

/-!
# Generalized Ferromagnetism and Uniform Filling

This module formalizes generalized ferromagnetism and uniform momentum-space filling for
half-filled Hartree-Fock ground states of frustration-free flat-band interacting (FBI)
Hamiltonians under the Brillouin-zone grid connectivity condition.

## Main declarations

- `Papers.arxiv_2403_19890.exists_isUnit_mul_eq_of_rank_eq`: two square matrices of equal rank
  over a field are related by left and right multiplication by invertible matrices.
- `Papers.arxiv_2403_19890.isUnit_formFactorGrid_of_norm_proj_sub_lt_one`,
  `Papers.arxiv_2403_19890.exists_recip_formFactor_isUnit`: full-rank form factor lemma when
  `‖Π(k) - Π(k')‖ < 1`.
- `Papers.arxiv_2403_19890.ferromagnetic_step`,
  `Papers.arxiv_2403_19890.ferromagnetic_path_transport`: single-step momentum-block transport
  and inductive transport along a Brillouin-zone path with consecutive projector gaps `< 1`.
- `Papers.arxiv_2403_19890.pseudo_ferromagnetism_diag`,
  `Papers.arxiv_2403_19890.block_diag_eq_of_comm_formFactor`,
  `Papers.arxiv_2403_19890.rank_block_shift_eq`,
  `Papers.arxiv_2403_19890.block_eq_zero_iff_shift`,
  `Papers.arxiv_2403_19890.pseudo_ferromagnetism`: generalized ferromagnetism for diagonal and
  off-diagonal momentum blocks, commutator invariance of constant diagonal blocks, and shift
  invariance of block rank.
- `Papers.arxiv_2403_19890.uniform_filling`,
  `Papers.arxiv_2403_19890.trace_block_diag_eq_M`: uniform filling `Tr(P(k, k)) = Tr(P(k', k'))`
  and exact half-filling block trace `Tr(P(k, k)) = M`.

## Source correspondence

Formalizes Section 4 (`sec:pseudo-ferr-flat`), including Proposition 1
(`prop:pseudo-ferromagnetism`, `eq:symmetry`), Corollary 1 (`coro:uniform-filling`), Lemma 4.1
(`lem:full-rank`, citing Lemma 7.1 of Becker-Lin-Stubbs 2023), single-step transport
(`eq:fbi-ferromagnetic`), and path transport (`eq:ferromagnetic-calc`) of `arXiv:2403.19890v1`.

## Formalization Notes

All statements in Section 4 hold unconditionally as stated. In the proof of
`prop:pseudo-ferromagnetism` (`eq:ferromagnetic-calc`), choosing `G_i` along a path `{k_i}` so
that `Λ_{k_i}(δ_i + G_i)` is invertible guarantees invertibility of the left product `B₁` (with
factor order `(Λ_{k_1} ⋯ Λ_{k_{L-1}})⁻¹`), whereas for off-diagonal blocks `Δ = k₂ - k₁ ≠ 0` the
shifted factor `Λ_{k_i + Δ}(δ_i + G_i)` need not be invertible for the same `G_i`. Applying path
transport in both directions nonetheless yields `rank(P(k₁ + q, k₂ + q)) = rank(P(k₁, k₂))`, from
which invertible equivalence factors `B_{k₁}(q)` and `B_{k₂}(q)` in `eq:symmetry` follow over `ℂ`.
-/

public section

open scoped InnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2403_19890

section RankEquivalence

private lemma permMatrix_mul {K m : Type*} [Semiring K] [Fintype m] [DecidableEq m]
    (σ : m ≃ m) (M : Matrix m m K) :
    (1 : Matrix m m K).submatrix σ id * M = M.submatrix σ id := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (σ i)]
  · simp [Matrix.one_apply]
  · intro x hx
    simp [Ne.symm hx]

private lemma mul_permMatrix {K m : Type*} [Semiring K] [Fintype m] [DecidableEq m]
    (M : Matrix m m K) (σ : m ≃ m) :
    M * (1 : Matrix m m K).submatrix id σ = M.submatrix id σ := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (σ j)]
  · simp [Matrix.one_apply]
  · intro x hx
    simp [hx]

private lemma isUnit_permMatrix_left {K m : Type*} [Semiring K] [Fintype m] [DecidableEq m]
    (σ : m ≃ m) : IsUnit ((1 : Matrix m m K).submatrix σ id) := by
  refine ⟨⟨(1 : Matrix m m K).submatrix σ id, (1 : Matrix m m K).submatrix σ.symm id, ?_, ?_⟩, rfl⟩
  · rw [permMatrix_mul]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, σ.symm_apply_apply]
    rfl
  · rw [permMatrix_mul]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, σ.apply_symm_apply]
    rfl

private lemma isUnit_permMatrix_right {K m : Type*} [Semiring K] [Fintype m] [DecidableEq m]
    (σ : m ≃ m) : IsUnit ((1 : Matrix m m K).submatrix id σ) := by
  refine ⟨⟨(1 : Matrix m m K).submatrix id σ, (1 : Matrix m m K).submatrix id σ.symm, ?_, ?_⟩, rfl⟩
  · rw [mul_permMatrix]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, σ.apply_symm_apply]
    rfl
  · rw [mul_permMatrix]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, σ.symm_apply_apply]
    rfl

/-- Two square matrices over a field of equal rank are related by left and right multiplication
by invertible matrices: `A = U⁻¹ * B * W`. -/
theorem exists_isUnit_mul_eq_of_rank_eq {K m : Type*} [Field K] [Fintype m] [DecidableEq m]
    {A B : Matrix m m K} (h : A.rank = B.rank) :
    ∃ U W : Matrix m m K, IsUnit U ∧ IsUnit W ∧ A = U⁻¹ * B * W := by
  rcases Matrix.exists_rank_normal_form A with ⟨V₁, U₁, e₁, hV₁, hU₁, hA⟩
  rcases Matrix.exists_rank_normal_form B with ⟨V₂, U₂, e₂, hV₂, hU₂, hB⟩
  let τ : Fin A.rank ⊕ Fin (Fintype.card m - A.rank) ≃
      Fin B.rank ⊕ Fin (Fintype.card m - B.rank) :=
    (finCongr h).sumCongr (finCongr (congrArg (Fintype.card m - ·) h))
  let σ : m ≃ m := e₁.trans (τ.trans e₂.symm)
  let Pσ : Matrix m m K := (1 : Matrix m m K).submatrix σ id
  let Qσ : Matrix m m K := (1 : Matrix m m K).submatrix id σ
  have hnorm : V₁ * A * U₁ = Pσ * (V₂ * B * U₂) * Qσ := by
    rw [permMatrix_mul, mul_permMatrix]
    ext i j
    have heq₁ := congrFun (congrFun hA i) j
    have heq₂ := congrFun (congrFun hB (σ i)) (σ j)
    simp only [Matrix.submatrix_apply, id_eq] at heq₁ heq₂ ⊢
    rw [heq₁, heq₂]
    have hσi : e₂ (σ i) = τ (e₁ i) := e₂.apply_symm_apply (τ (e₁ i))
    have hσj : e₂ (σ j) = τ (e₁ j) := e₂.apply_symm_apply (τ (e₁ j))
    rw [hσi, hσj]
    rcases e₁ i with i₁ | i₂ <;> rcases e₁ j with j₁ | j₂
    · simp only [τ, Equiv.sumCongr_apply, Sum.map_inl, Matrix.fromBlocks_apply₁₁,
        Matrix.one_apply, finCongr_apply, Fin.ext_iff, Fin.val_cast]
    · simp [τ]
    · simp [τ]
    · simp [τ]
  have hV₁d : IsUnit V₁.det := (Matrix.isUnit_iff_isUnit_det V₁).mp hV₁
  have hU₁d : IsUnit U₁.det := (Matrix.isUnit_iff_isUnit_det U₁).mp hU₁
  let L : Matrix m m K := V₁⁻¹ * Pσ * V₂
  let W : Matrix m m K := U₂ * Qσ * U₁⁻¹
  have hL : IsUnit L :=
    ((Matrix.isUnit_nonsing_inv_iff.mpr hV₁).mul (isUnit_permMatrix_left σ)).mul hV₂
  have hW : IsUnit W :=
    (hU₂.mul (isUnit_permMatrix_right σ)).mul (Matrix.isUnit_nonsing_inv_iff.mpr hU₁)
  have hLd : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  refine ⟨L⁻¹, W, Matrix.isUnit_nonsing_inv_iff.mpr hL, hW, ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv L hLd]
  calc A = V₁⁻¹ * (V₁ * A * U₁) * U₁⁻¹ := by
          rw [Matrix.mul_assoc V₁ A U₁, Matrix.nonsing_inv_mul_cancel_left _ _ hV₁d,
            Matrix.mul_nonsing_inv_cancel_right _ _ hU₁d]
    _ = V₁⁻¹ * (Pσ * (V₂ * B * U₂) * Qσ) * U₁⁻¹ := by rw [hnorm]
    _ = L * B * W := by simp only [L, W, Matrix.mul_assoc]

end RankEquivalence

section FullRankFormFactor

universe u

variable {M nkx nky : ℕ}
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- If the operator-norm distance between the flat-band projections at `k` and `k'` is strictly
less than `1`, then the form factor matrix `Λ_k(lift(k') - lift(k))` is invertible. -/
theorem isUnit_formFactorGrid_of_norm_proj_sub_lt_one
    {S : FlatBandSystem M nkx nky ℋ} {k k' : KGrid nkx nky}
    (h : ‖S.flatBandProj k - S.flatBandProj k'‖ < 1) :
    IsUnit (S.formFactorGrid k (liftKGrid nkx nky k' - liftKGrid nkx nky k)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro c₁ c₂ hc
  suffices hzero : ∀ c : Fin (2 * M) → ℂ,
      S.formFactorGrid k (liftKGrid nkx nky k' - liftKGrid nkx nky k) *ᵥ c = 0 → c = 0 by
    refine sub_eq_zero.mp (hzero (c₁ - c₂) ?_)
    rw [Matrix.mulVec_sub, hc, sub_self]
  intro c hc0
  let p := liftKGrid nkx nky k
  let p' := liftKGrid nkx nky k'
  let x : ℋ := ∑ n : Fin (2 * M), c n • S.bloch n p'
  have hx_mem : x ∈ S.flatBandSubspace k' := by
    rw [S.flatBandSubspace_def]
    exact Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ (c n) (Submodule.subset_span ⟨n, rfl⟩)
  have hinner_zero : ∀ m : Fin (2 * M), ⟪S.bloch m p, x⟫_ℂ = 0 := by
    intro m
    have hm := congrFun hc0 m
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, S.formFactorGrid_def,
      S.formFactor_apply, add_sub_cancel] at hm
    dsimp only [p, p', x]
    rw [inner_sum]
    calc ∑ n : Fin (2 * M), ⟪S.bloch m (liftKGrid nkx nky k),
            c n • S.bloch n (liftKGrid nkx nky k')⟫_ℂ
        = ∑ n : Fin (2 * M),
            ⟪S.bloch m (liftKGrid nkx nky k), S.bloch n (liftKGrid nkx nky k')⟫_ℂ * c n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [inner_smul_right, mul_comm]
      _ = 0 := hm
  have hx_orth : x ∈ (S.flatBandSubspace k)ᗮ := by
    rw [Submodule.mem_orthogonal, S.flatBandSubspace_def]
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨m, rfl⟩
      exact hinner_zero m
    · exact inner_zero_left x
    · intro u₁ u₂ _ _ h₁ h₂
      rw [inner_add_left, h₁, h₂, add_zero]
    · intro a u₁ _ h₁
      rw [inner_smul_left, h₁, mul_zero]
  have hgap : Submodule.directedProjectionGap
      (S.flatBandSubspace k') (S.flatBandSubspace k) < 1 := by
    refine (Submodule.directedProjectionGap_le_projectionGap _ _).trans_lt ?_
    rw [Submodule.projectionGap_comm, Submodule.projectionGap_def,
      ← S.flatBandProj_def, ← S.flatBandProj_def]
    exact h
  have hdisj := Submodule.disjoint_orthogonal_of_directedProjectionGap_lt_one _ _ hgap
  have hx0 : x = 0 := Submodule.disjoint_def.mp hdisj x hx_mem hx_orth
  exact funext (Fintype.linearIndependent_iff.mp (S.bloch_orthonormal p').linearIndependent c hx0)

/-- If the flat-band projections at `k` and `k'` satisfy `‖Π(k) - Π(k')‖ < 1`, then there exists a
reciprocal lattice vector `G ∈ Γ*` such that `Λ_k((k' - k) + G)` is invertible. -/
theorem exists_recip_formFactor_isUnit [NeZero nkx] [NeZero nky]
    {S : FlatBandSystem M nkx nky ℋ} {k k' : KGrid nkx nky}
    (h : ‖S.flatBandProj k - S.flatBandProj k'‖ < 1) :
    ∃ G : ℤ × ℤ,
      IsUnit (S.formFactorGrid k (liftKGrid nkx nky (k' - k) + recipLift nkx nky G)) := by
  have hunit := isUnit_formFactorGrid_of_norm_proj_sub_lt_one h
  rcases exists_recipLift_sub_liftKGrid nkx nky
      (liftKGrid nkx nky k' - liftKGrid nkx nky k) with ⟨G, hG⟩
  rw [map_sub, toKGrid_liftKGrid, toKGrid_liftKGrid] at hG
  exact ⟨G, hG ▸ hunit⟩

end FullRankFormFactor

section FerromagnetismAndUniformFilling

universe u

variable {M nkx nky : ℕ} [NeZero nkx] [NeZero nky]
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Single-step momentum-block transport for a Hartree-Fock ground state: whenever `Λ_k(q')` is
invertible, `P(k + q', k' + q') = Λ_k(q')⁻¹ P(k, k') Λ_{k'}(q')`. -/
theorem ferromagnetic_step
    {S : FlatBandSystem M nkx nky ℋ} {V : CoulombPotential S}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) {k : KGrid nkx nky} {q' : ℤ × ℤ}
    (hUnit : IsUnit (S.formFactorGrid k q')) (k' : KGrid nkx nky) :
    block P (k + toKGrid nkx nky q') (k' + toKGrid nkx nky q') =
      (S.formFactorGrid k q')⁻¹ * block P k k' * S.formFactorGrid k' q' := by
  have hcomm := ((isHFGroundState_iff_trace_and_comm S V P).mp hP).2.2.2.2 q'
  have hblk := sub_eq_zero.mp ((comm_shiftedFormFactor_iff_block S P q').mp hcomm k k')
  have hdet : IsUnit (S.formFactorGrid k q').det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  calc block P (k + toKGrid nkx nky q') (k' + toKGrid nkx nky q')
      = (S.formFactorGrid k q')⁻¹ *
          (S.formFactorGrid k q' *
            block P (k + toKGrid nkx nky q') (k' + toKGrid nkx nky q')) := by
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
    _ = (S.formFactorGrid k q')⁻¹ * (block P k k' * S.formFactorGrid k' q') := by
        rw [hblk]
    _ = (S.formFactorGrid k q')⁻¹ * block P k k' * S.formFactorGrid k' q' := by
        rw [Matrix.mul_assoc]

/-- Inductive transport of momentum blocks `P(k_i, k_i + Δ)` of a Hartree-Fock ground state along a
finite Brillouin-zone path whose consecutive projector differences have norm `< 1`. -/
theorem ferromagnetic_path_transport
    {S : FlatBandSystem M nkx nky ℋ} {V : CoulombPotential S}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) (Δ : KGrid nkx nky) {L : ℕ}
    (path : Fin (L + 1) → KGrid nkx nky)
    (hpath : ∀ i : Fin L,
      ‖S.flatBandProj (path i.succ) - S.flatBandProj (path i.castSucc)‖ < 1) :
    ∃ B₁ B₂ : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ,
      IsUnit B₁ ∧
      block P (path (Fin.last L)) (path (Fin.last L) + Δ) =
        B₁⁻¹ * block P (path 0) (path 0 + Δ) * B₂ ∧
      (Δ = 0 → B₂ = B₁) ∧
      ∀ X : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ,
        (∀ (k' : KGrid nkx nky) (q' : ℤ × ℤ),
          X * S.formFactorGrid k' q' = S.formFactorGrid k' q' * X) →
        X * B₁ = B₁ * X := by
  induction L with
  | zero =>
    refine ⟨1, 1, isUnit_one, ?_, fun _ ↦ rfl, fun X _ ↦ by simp⟩
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    have hinv1 : (1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_left_inv (Matrix.one_mul 1)
    rw [hlast, hinv1, Matrix.one_mul, Matrix.mul_one]
  | succ L ih =>
    let path' : Fin (L + 1) → KGrid nkx nky := fun j ↦ path j.castSucc
    have hpath' : ∀ j : Fin L,
        ‖S.flatBandProj (path' j.succ) - S.flatBandProj (path' j.castSucc)‖ < 1 := by
      intro j
      have hsucc : j.succ.castSucc = j.castSucc.succ := by
        ext
        simp [Fin.val_succ, Fin.val_castSucc]
      dsimp only [path']
      rw [hsucc]
      exact hpath j.castSucc
    rcases ih path' hpath' with ⟨B₁', B₂', hB₁', htrans', hΔ', hcomm'⟩
    have h0_eq : path' 0 = path 0 := rfl
    rw [h0_eq] at htrans'
    set k₁ := path (Fin.last L).castSucc
    set k₂ := path (Fin.last (L + 1))
    have hstep_norm : ‖S.flatBandProj k₁ - S.flatBandProj k₂‖ < 1 := by
      rw [norm_sub_rev]
      have hsucc_last : (Fin.last L : Fin (L + 1)).succ = Fin.last (L + 1) := by
        ext
        simp
      simpa only [k₁, k₂, hsucc_last] using hpath (Fin.last L)
    set q' : ℤ × ℤ := liftKGrid nkx nky k₂ - liftKGrid nkx nky k₁
    have hΛ₁ : IsUnit (S.formFactorGrid k₁ q') :=
      isUnit_formFactorGrid_of_norm_proj_sub_lt_one hstep_norm
    set Λ₁ := S.formFactorGrid k₁ q'
    set Λ₂ := S.formFactorGrid (k₁ + Δ) q'
    have hq'_grid : toKGrid nkx nky q' = k₂ - k₁ := by
      rw [map_sub, toKGrid_liftKGrid, toKGrid_liftKGrid]
    have hk₁_shift : k₁ + toKGrid nkx nky q' = k₂ := by
      rw [hq'_grid, add_sub_cancel]
    have hk₁Δ_shift : k₁ + Δ + toKGrid nkx nky q' = k₂ + Δ := by
      rw [hq'_grid]
      abel
    have hstep_eq := ferromagnetic_step hP hΛ₁ (k₁ + Δ)
    rw [hk₁_shift, hk₁Δ_shift] at hstep_eq
    have hinv_mul : (B₁' * Λ₁)⁻¹ = Λ₁⁻¹ * B₁'⁻¹ := by
      have hB₁'d : IsUnit B₁'.det := (Matrix.isUnit_iff_isUnit_det B₁').mp hB₁'
      have hΛ₁d : IsUnit Λ₁.det := (Matrix.isUnit_iff_isUnit_det Λ₁).mp hΛ₁
      refine Matrix.inv_eq_left_inv ?_
      calc Λ₁⁻¹ * B₁'⁻¹ * (B₁' * Λ₁)
          = Λ₁⁻¹ * (B₁'⁻¹ * B₁') * Λ₁ := by simp only [Matrix.mul_assoc]
        _ = Λ₁⁻¹ * Λ₁ := by rw [Matrix.nonsing_inv_mul B₁' hB₁'d, Matrix.mul_one]
        _ = 1 := Matrix.nonsing_inv_mul Λ₁ hΛ₁d
    refine ⟨B₁' * Λ₁, B₂' * Λ₂, hB₁'.mul hΛ₁, ?_, ?_, ?_⟩
    · calc block P k₂ (k₂ + Δ)
          = Λ₁⁻¹ * block P k₁ (k₁ + Δ) * Λ₂ := hstep_eq
        _ = Λ₁⁻¹ * (B₁'⁻¹ * block P (path 0) (path 0 + Δ) * B₂') * Λ₂ := by
          rw [← htrans']
        _ = (B₁' * Λ₁)⁻¹ * block P (path 0) (path 0 + Δ) * (B₂' * Λ₂) := by
          rw [hinv_mul]
          simp only [Matrix.mul_assoc]
    · intro hΔ0
      subst hΔ0
      rw [hΔ' rfl]
      dsimp only [Λ₁, Λ₂]
      rw [add_zero]
    · intro X hX
      calc X * (B₁' * Λ₁) = (X * B₁') * Λ₁ := (Matrix.mul_assoc X B₁' Λ₁).symm
        _ = (B₁' * X) * Λ₁ := by rw [hcomm' X hX]
        _ = B₁' * (X * Λ₁) := Matrix.mul_assoc B₁' X Λ₁
        _ = B₁' * (Λ₁ * X) := by rw [hX k₁ q']
        _ = B₁' * Λ₁ * X := (Matrix.mul_assoc B₁' Λ₁ X).symm

/-- Diagonal generalized ferromagnetism: under the grid connectivity assumption, every diagonal
momentum block `P(k + q, k + q)` of a Hartree-Fock ground state is conjugate to `P(k, k)` by an
invertible matrix `B`. -/
theorem pseudo_ferromagnetism_diag
    {S : FlatBandSystem M nkx nky ℋ} {V : CoulombPotential S}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) (hGrid : S.GridAssumption)
    (k q : KGrid nkx nky) :
    ∃ B : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ,
      IsUnit B ∧ block P (k + q) (k + q) = B⁻¹ * block P k k * B := by
  rcases S.gridAssumption_iff.mp hGrid k (k + q) with ⟨L, path, h0, hlast, hstep⟩
  rcases ferromagnetic_path_transport hP 0 path hstep with ⟨B₁, B₂, hB₁, htrans, hΔ, _⟩
  rw [h0, hlast, add_zero, add_zero, hΔ rfl] at htrans
  exact ⟨B₁, hB₁, htrans⟩

/-- If a diagonal block `P(k₀, k₀)` of a Hartree-Fock ground state commutes with every form factor
matrix `Λ_{k'}(q')`, then under the grid connectivity assumption `P(k, k) = P(k₀, k₀)` for all
`k ∈ K`. -/
theorem block_diag_eq_of_comm_formFactor
    {S : FlatBandSystem M nkx nky ℋ} {V : CoulombPotential S}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) (hGrid : S.GridAssumption)
    {k₀ : KGrid nkx nky}
    (hcomm : ∀ (k' : KGrid nkx nky) (q' : ℤ × ℤ),
      block P k₀ k₀ * S.formFactorGrid k' q' = S.formFactorGrid k' q' * block P k₀ k₀)
    (k : KGrid nkx nky) :
    block P k k = block P k₀ k₀ := by
  rcases S.gridAssumption_iff.mp hGrid k₀ k with ⟨L, path, h0, hlast, hstep⟩
  rcases ferromagnetic_path_transport hP 0 path hstep with ⟨B₁, B₂, hB₁, htrans, hΔ, hX⟩
  rw [h0, hlast, add_zero, add_zero, hΔ rfl] at htrans
  have hB₁d : IsUnit B₁.det := (Matrix.isUnit_iff_isUnit_det B₁).mp hB₁
  rw [htrans, Matrix.mul_assoc, hX (block P k₀ k₀) hcomm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul B₁ hB₁d, Matrix.one_mul]

private lemma rank_block_shift_le
    {S : FlatBandSystem M nkx nky ℋ} {V : CoulombPotential S}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) (hGrid : S.GridAssumption)
    (k₁ k₂ q : KGrid nkx nky) :
    (block P (k₁ + q) (k₂ + q)).rank ≤ (block P k₁ k₂).rank := by
  rcases S.gridAssumption_iff.mp hGrid k₁ (k₁ + q) with ⟨L, path, h0, hlast, hstep⟩
  rcases ferromagnetic_path_transport hP (k₂ - k₁) path hstep with ⟨B₁, B₂, _, htrans, _, _⟩
  have h1 : k₁ + (k₂ - k₁) = k₂ := add_sub_cancel k₁ k₂
  have h2 : k₁ + q + (k₂ - k₁) = k₂ + q := by abel
  rw [h0, hlast, h1, h2] at htrans
  rw [htrans]
  exact (Matrix.rank_mul_le_left _ B₂).trans (Matrix.rank_mul_le_right B₁⁻¹ _)

/-- Under the grid connectivity assumption, simultaneous momentum translation preserves the rank of
every momentum block of a Hartree-Fock ground state: `rank(P(k₁ + q, k₂ + q)) = rank(P(k₁, k₂))`. -/
theorem rank_block_shift_eq
    {S : FlatBandSystem M nkx nky ℋ} {V : CoulombPotential S}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) (hGrid : S.GridAssumption)
    (k₁ k₂ q : KGrid nkx nky) :
    (block P (k₁ + q) (k₂ + q)).rank = (block P k₁ k₂).rank := by
  refine le_antisymm (rank_block_shift_le hP hGrid k₁ k₂ q) ?_
  have hrev := rank_block_shift_le hP hGrid (k₁ + q) (k₂ + q) (-q)
  rwa [add_neg_cancel_right, add_neg_cancel_right] at hrev

private lemma block_shift_eq_zero_of_eq_zero
    {S : FlatBandSystem M nkx nky ℋ} {V : CoulombPotential S}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) (hGrid : S.GridAssumption)
    {k₁ k₂ : KGrid nkx nky} (h0 : block P k₁ k₂ = 0) (q : KGrid nkx nky) :
    block P (k₁ + q) (k₂ + q) = 0 := by
  rcases S.gridAssumption_iff.mp hGrid k₁ (k₁ + q) with ⟨L, path, hp0, hplast, hstep⟩
  rcases ferromagnetic_path_transport hP (k₂ - k₁) path hstep with ⟨B₁, B₂, _, htrans, _, _⟩
  have h1 : k₁ + (k₂ - k₁) = k₂ := add_sub_cancel k₁ k₂
  have h2 : k₁ + q + (k₂ - k₁) = k₂ + q := by abel
  rw [hp0, hplast, h1, h2, h0, Matrix.mul_zero, Matrix.zero_mul] at htrans
  exact htrans

/-- Simultaneous momentum translation preserves vanishing of momentum blocks of a Hartree-Fock
ground state under the grid connectivity assumption. -/
theorem block_eq_zero_iff_shift
    {S : FlatBandSystem M nkx nky ℋ} {V : CoulombPotential S}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) (hGrid : S.GridAssumption)
    (k₁ k₂ q : KGrid nkx nky) :
    block P (k₁ + q) (k₂ + q) = 0 ↔ block P k₁ k₂ = 0 := by
  constructor
  · intro h
    have hrev := block_shift_eq_zero_of_eq_zero hP hGrid h (-q)
    rwa [add_neg_cancel_right, add_neg_cancel_right] at hrev
  · exact fun h ↦ block_shift_eq_zero_of_eq_zero hP hGrid h q

/-- Generalized ferromagnetism: for any Hartree-Fock ground state `P` under the grid connectivity
assumption and any `k₁, k₂ ∈ K`, there exists a family of invertible matrices
`{B_k(q) : k, q ∈ K}` such that `P(k₁ + q, k₂ + q) = B_{k₁}(q)⁻¹ P(k₁, k₂) B_{k₂}(q)` for all
`q ∈ K`. -/
theorem pseudo_ferromagnetism
    {S : FlatBandSystem M nkx nky ℋ} {V : CoulombPotential S}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) (hGrid : S.GridAssumption)
    (k₁ k₂ : KGrid nkx nky) :
    ∃ B : KGrid nkx nky → KGrid nkx nky → Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ,
      (∀ k q, IsUnit (B k q)) ∧
        ∀ q : KGrid nkx nky,
          block P (k₁ + q) (k₂ + q) = (B k₁ q)⁻¹ * block P k₁ k₂ * B k₂ q := by
  classical
  by_cases hk : k₁ = k₂
  · subst hk
    choose U hU hEq using fun q ↦ pseudo_ferromagnetism_diag hP hGrid k₁ q
    refine ⟨fun k q ↦ if k = k₁ then U q else 1, fun k q ↦ ?_, fun q ↦ ?_⟩
    · dsimp only
      split_ifs
      · exact hU q
      · exact isUnit_one
    · simp only [↓reduceIte]
      exact hEq q
  · have hrank : ∀ q : KGrid nkx nky,
        (block P (k₁ + q) (k₂ + q)).rank = (block P k₁ k₂).rank :=
      fun q ↦ rank_block_shift_eq hP hGrid k₁ k₂ q
    choose U W hU hW hEq using fun q ↦ exists_isUnit_mul_eq_of_rank_eq (hrank q)
    refine ⟨fun k q ↦ if k = k₁ then U q else if k = k₂ then W q else 1,
      fun k q ↦ ?_, fun q ↦ ?_⟩
    · dsimp only
      split_ifs
      · exact hU q
      · exact hW q
      · exact isUnit_one
    · have hk21 : k₂ ≠ k₁ := Ne.symm hk
      simp only [↓reduceIte, hk21]
      exact hEq q

/-- Uniform filling: for any Hartree-Fock ground state `P` under the grid connectivity assumption,
`Tr(P(k, k)) = Tr(P(k', k'))` for all `k, k' ∈ K`. -/
theorem uniform_filling
    {S : FlatBandSystem M nkx nky ℋ} {V : CoulombPotential S}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) (hGrid : S.GridAssumption)
    (k k' : KGrid nkx nky) :
    (block P k k).trace = (block P k' k').trace := by
  rcases pseudo_ferromagnetism_diag hP hGrid k' (k - k') with ⟨B, hB, hEq⟩
  rw [add_sub_cancel] at hEq
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  rw [hEq, Matrix.trace_mul_comm (B⁻¹ * block P k' k') B, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv B hBd, Matrix.one_mul]

private lemma trace_eq_sum_block_diag
    (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    P.trace = ∑ k : KGrid nkx nky, (block P k k).trace := by
  simp only [Matrix.trace, Matrix.diag, block_apply]
  rw [Fintype.sum_equiv modeIndexEquiv (fun x : ModeIndex M nkx nky ↦ P x x)
    (fun p ↦ P ⟨p.1, p.2⟩ ⟨p.1, p.2⟩) (fun _ ↦ by simp), Fintype.sum_prod_type_right]

/-- Every momentum block `P(k, k)` of a Hartree-Fock ground state under the grid connectivity
assumption has trace `M`. -/
theorem trace_block_diag_eq_M
    {S : FlatBandSystem M nkx nky ℋ} {V : CoulombPotential S}
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) (hGrid : S.GridAssumption)
    (k : KGrid nkx nky) :
    (block P k k).trace = (M : ℂ) := by
  have hPtr : P.trace = ((M * nkx * nky : ℕ) : ℂ) :=
    ((isHFGroundState_iff_trace_and_comm S V P).mp hP).2.2.1
  have hsum : P.trace = ((nkx * nky : ℕ) : ℂ) * (block P k k).trace := by
    rw [trace_eq_sum_block_diag]
    have hconst : ∑ k' : KGrid nkx nky, (block P k' k').trace =
        ∑ _k' : KGrid nkx nky, (block P k k).trace :=
      Finset.sum_congr rfl fun k' _ ↦ uniform_filling hP hGrid k' k
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card,
      nsmul_eq_mul]
  have hne : ((nkx * nky : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne nkx) (NeZero.ne nky))
  apply mul_left_cancel₀ hne
  rw [← hsum, hPtr]
  push_cast
  ring

end FerromagnetismAndUniformFilling

end Papers.arxiv_2403_19890
