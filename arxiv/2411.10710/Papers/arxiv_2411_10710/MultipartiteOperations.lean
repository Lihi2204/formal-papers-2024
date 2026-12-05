module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar,
   "Local Operations in Multiparty Quantum Systems", arXiv:2411.10710 (v1),
   https://arxiv.org/abs/2411.10710v1.
   Original paper copyright (c) 2024 Mithilesh Kumar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_10710.MultipartiteTensor
public import Papers.arxiv_2411_10710.SchmidtAndDensity

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Local Operations and Measurement Simulation in Multipartite Systems ($N \ge 3$)

This module proves the necessary and sufficient orthogonality condition for simulating local
operations and complete quantum measurements on Schmidt-decomposable $N$-partite states with
$N \ge 3$ over heterogeneous party Hilbert spaces `H : Fin N → Type u`, together with explicit
$3$-qubit witnesses showing both non-simulability without orthogonality and non-vacuity of the
repaired simulation theorem (`arXiv:2411.10710v1`, Theorem 2).

## Main declarations

- `Papers.arxiv_2411_10710.multipartite_localOp_simulable_iff`: on an $N$-partite ($N \ge 3$)
  Schmidt-decomposable state over heterogeneous party spaces `H : Fin N → Type u`, a local operator
  `B` at site `q` is simulable by some local operator `A` at site `p ≠ q` and local unitaries iff
  `B` maps the Schmidt vectors `{u q l}` to pairwise orthogonal vectors.
- `Papers.arxiv_2411_10710.multipartite_complete_measurement_simulation`: any complete
  measurement `{M_j}` at site `q` whose Kraus operators map `{u q l}` to pairwise orthogonal
  vectors is simulable by a complete measurement `{L_j}` at site `p ≠ q` and outcome-dependent
  local unitaries.
- `Papers.arxiv_2411_10710.multipartite_measurement_non_simulable_counterexample`: explicit
  $3$-qubit counterexample showing that an unrestricted projective measurement on a normalized
  Schmidt-decomposable state cannot be simulated by another party and local unitaries.
- `Papers.arxiv_2411_10710.exists_multipartite_measurement_simulation_witness`: explicit $3$-qubit
  positive non-vacuity witness with distinct positive Schmidt coefficients and nontrivial Kraus
  operators satisfying every hypothesis of `multipartite_complete_measurement_simulation`.

## Source correspondence

- `main.tex` (`arXiv:2411.10710v1`, lines 181–209): Theorem 2.

## Formalization Notes

- In `arXiv:2411.10710v1` (lines 181–209), the normalization equations omit the $-1/2$ exponent,
  and unrestricted simulation up to local unitaries requires $N = 2$ (for $N \ge 3$, simulation
  holds iff the local operator maps the target party's Schmidt vectors to pairwise orthogonal
  vectors); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_10710

open scoped InnerProductSpace TensorProduct

section MultipartiteSimulation

universe u

private noncomputable def sitePurity {N : ℕ} {H : Fin N → Type u} {ι : Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    [Fintype ι] (m : Fin N) (e : OrthonormalBasis ι ℂ (H m)) (ϕ : MultiTensor H) : ℝ :=
  ∑ a : ι, ∑ b : ι, ‖⟪ϕ, localMultiOp m
    (InnerProductSpace.rankOne ℂ (e a) (e b) : H m →ₗ[ℂ] H m) ϕ⟫_ℂ‖ ^ 2

private lemma factorMultiMap_update_linear :
    ∀ {N : ℕ} {H : Fin N → Type u}
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
      (p : Fin N) (f : ∀ m, H m →ₗ[ℂ] H m) (A B : H p →ₗ[ℂ] H p) (c : ℂ),
      factorMultiMap (Function.update f p (A + B)) =
        factorMultiMap (Function.update f p A) + factorMultiMap (Function.update f p B) ∧
      factorMultiMap (Function.update f p (c • A)) =
        c • factorMultiMap (Function.update f p A)
  | 0, _, _, _, p, _, _, _, _ => Fin.elim0 p
  | 1, _, _, _, p, f, A, B, c => by
    have hp : p = 0 := Subsingleton.elim p 0
    subst hp
    change Function.update f 0 (A + B) 0 =
        Function.update f 0 A 0 + Function.update f 0 B 0 ∧
      Function.update f 0 (c • A) 0 = c • Function.update f 0 A 0
    simp
  | n + 2, H, _, _, p, f, A, B, c => by
    refine Fin.cases (fun A0 B0 ↦ ?_) (fun p' Ap Bp ↦ ?_) p A B
    · have hsucc (T : H 0 →ₗ[ℂ] H 0) :
          (fun i : Fin (n + 1) ↦ Function.update f 0 T i.succ) =
            fun i : Fin (n + 1) ↦ f i.succ := by
        ext i; simp [Fin.succ_ne_zero]
      have hmap (T : H 0 →ₗ[ℂ] H 0) :
          factorMultiMap (Function.update f 0 T) =
            TensorProduct.map T
              (factorMultiMap (H := fun i : Fin (n + 1) ↦ H i.succ)
                (fun i : Fin (n + 1) ↦ f i.succ)) := by
        change TensorProduct.map (Function.update f 0 T 0)
            (factorMultiMap (H := fun i : Fin (n + 1) ↦ H i.succ)
              (fun i : Fin (n + 1) ↦ Function.update f 0 T i.succ)) = _
        rw [Function.update_self, hsucc]
      rw [hmap (A0 + B0), hmap A0, hmap B0, hmap (c • A0)]
      exact ⟨TensorProduct.map_add_left _ _ _, TensorProduct.map_smul_left _ _ _⟩
    · obtain ⟨hadd, hsmul⟩ :=
        factorMultiMap_update_linear (H := fun i : Fin (n + 1) ↦ H i.succ)
          p' (fun i : Fin (n + 1) ↦ f i.succ) Ap Bp c
      have hsucc (T : H p'.succ →ₗ[ℂ] H p'.succ) :
          (fun i : Fin (n + 1) ↦ Function.update f p'.succ T i.succ) =
            Function.update (fun i : Fin (n + 1) ↦ f i.succ) p' T := by
        ext i; by_cases hi : i = p'
        · subst hi; simp
        · simp [hi]
      have h0 (T : H p'.succ →ₗ[ℂ] H p'.succ) : Function.update f p'.succ T 0 = f 0 :=
        Function.update_of_ne (Fin.succ_ne_zero p').symm _ _
      have hmap (T : H p'.succ →ₗ[ℂ] H p'.succ) :
          factorMultiMap (Function.update f p'.succ T) =
            TensorProduct.map (f 0)
              (factorMultiMap (H := fun i : Fin (n + 1) ↦ H i.succ)
                (Function.update (fun i : Fin (n + 1) ↦ f i.succ) p' T)) := by
        change TensorProduct.map (Function.update f p'.succ T 0)
            (factorMultiMap (H := fun i : Fin (n + 1) ↦ H i.succ)
              (fun i : Fin (n + 1) ↦ Function.update f p'.succ T i.succ)) = _
        rw [h0, hsucc]
      rw [hmap (Ap + Bp), hmap Ap, hmap Bp, hmap (c • Ap), hadd, hsmul]
      exact ⟨TensorProduct.map_add_right _ _ _, TensorProduct.map_smul_right _ _ _⟩

private lemma localMultiOp_sum {N : ℕ} {H : Fin N → Type u} {ι : Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (p : Fin N) (s : Finset ι) (g : ι → (H p →ₗ[ℂ] H p)) :
    localMultiOp p (∑ i ∈ s, g i) = ∑ i ∈ s, localMultiOp p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : (0 : H p →ₗ[ℂ] H p) = (0 : ℂ) • (0 : H p →ₗ[ℂ] H p) := by simp
    rw [localMultiOp_def, h0,
      (factorMultiMap_update_linear p (fun m ↦ (LinearMap.id : H m →ₗ[ℂ] H m)) 0 0 0).2, zero_smul]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, localMultiOp_def,
      (factorMultiMap_update_linear p (fun m ↦ (LinearMap.id : H m →ₗ[ℂ] H m))
        (g a) (∑ i ∈ s, g i) 1).1,
      ← localMultiOp_def, ← localMultiOp_def, ih]

private lemma localMultiOp_rankOne_sum_basis {N : ℕ} {H : Fin N → Type u} {ι : Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)] [Fintype ι]
    (m : Fin N) (e : OrthonormalBasis ι ℂ (H m)) (x y : H m) :
    localMultiOp m (InnerProductSpace.rankOne ℂ x y : H m →ₗ[ℂ] H m) =
      ∑ a : ι, ∑ b : ι, (⟪e a, x⟫_ℂ * ⟪y, e b⟫_ℂ) •
        localMultiOp m (InnerProductSpace.rankOne ℂ (e a) (e b) : H m →ₗ[ℂ] H m) := by
  have hrank :
      (InnerProductSpace.rankOne ℂ x y : H m →ₗ[ℂ] H m) =
        ∑ a : ι, ∑ b : ι, (⟪e a, x⟫_ℂ * ⟪y, e b⟫_ℂ) •
          (InnerProductSpace.rankOne ℂ (e a) (e b) : H m →ₗ[ℂ] H m) := by
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply]
    calc
      ⟪y, z⟫_ℂ • x
          = (∑ b : ι, ⟪y, e b⟫_ℂ * ⟪e b, z⟫_ℂ) • (∑ a : ι, ⟪e a, x⟫_ℂ • e a) := by
            rw [e.sum_inner_mul_inner]
            nth_rw 1 [← e.sum_repr' x]
      _ = ∑ a : ι, ∑ b : ι, (⟪e a, x⟫_ℂ * ⟪y, e b⟫_ℂ) • (⟪e b, z⟫_ℂ • e a) := by
            rw [Finset.sum_smul, Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [smul_smul, smul_smul]
            congr 1
            ring
  rw [hrank, localMultiOp_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [localMultiOp_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [localMultiOp_def, localMultiOp_def]
  exact (factorMultiMap_update_linear m (fun k ↦ (LinearMap.id : H k →ₗ[ℂ] H k))
    (InnerProductSpace.rankOne ℂ (e a) (e b) : H m →ₗ[ℂ] H m) 0 _).2

private lemma sum_sq_norm_linear_orthonormal {ι₁ ι₂ E : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e₁ : OrthonormalBasis ι₁ ℂ E) (e₂ : OrthonormalBasis ι₂ ℂ E) (v : ι₁ → ℂ) :
    ∑ d : ι₂, ‖∑ b : ι₁, ⟪e₂ d, e₁ b⟫_ℂ * v b‖ ^ 2 = ∑ b : ι₁, ‖v b‖ ^ 2 := by
  classical
  let x : E := ∑ b : ι₁, v b • e₁ b
  have hleft (d : ι₂) : ⟪e₂ d, x⟫_ℂ = ∑ b : ι₁, ⟪e₂ d, e₁ b⟫_ℂ * v b := by
    simp only [x, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hright : ‖x‖ ^ 2 = ∑ b : ι₁, ‖v b‖ ^ 2 := by
    have h1 := e₁.sum_sq_norm_inner_right x
    have hcoeff (a : ι₁) : ⟪e₁ a, x⟫_ℂ = v a := by
      simp [x, inner_sum, inner_smul_right, orthonormal_iff_ite.mp e₁.orthonormal]
    simp_rw [hcoeff] at h1
    exact h1.symm
  calc
    ∑ d : ι₂, ‖∑ b : ι₁, ⟪e₂ d, e₁ b⟫_ℂ * v b‖ ^ 2
        = ∑ d : ι₂, ‖⟪e₂ d, x⟫_ℂ‖ ^ 2 := by simp_rw [← hleft]
    _ = ‖x‖ ^ 2 := e₂.sum_sq_norm_inner_right x
    _ = ∑ b : ι₁, ‖v b‖ ^ 2 := hright

private lemma sitePurity_basis_indep {N : ℕ} {H : Fin N → Type u} {ι₁ ι₂ : Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    [Fintype ι₁] [Fintype ι₂]
    (m : Fin N) (e₁ : OrthonormalBasis ι₁ ℂ (H m)) (e₂ : OrthonormalBasis ι₂ ℂ (H m))
    (ϕ : MultiTensor H) :
    sitePurity m e₁ ϕ = sitePurity m e₂ ϕ := by
  let F : ι₁ → ι₁ → ℂ := fun a b ↦
    ⟪ϕ, localMultiOp m (InnerProductSpace.rankOne ℂ (e₁ a) (e₁ b) : H m →ₗ[ℂ] H m) ϕ⟫_ℂ
  let G : ι₂ → ι₂ → ℂ := fun c d ↦
    ⟪ϕ, localMultiOp m (InnerProductSpace.rankOne ℂ (e₂ c) (e₂ d) : H m →ₗ[ℂ] H m) ϕ⟫_ℂ
  have hG_expand (c d : ι₂) :
      G c d = ∑ b : ι₁, ⟪e₂ d, e₁ b⟫_ℂ * (∑ a : ι₁, ⟪e₁ a, e₂ c⟫_ℂ * F a b) := by
    simp only [G, localMultiOp_rankOne_sum_basis m e₁ (e₂ c) (e₂ d),
      LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right, F]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hstep1 (c : ι₂) :
      ∑ d : ι₂, ‖G c d‖ ^ 2 = ∑ b : ι₁, ‖∑ a : ι₁, ⟪e₁ a, e₂ c⟫_ℂ * F a b‖ ^ 2 := by
    simp_rw [hG_expand c]
    exact sum_sq_norm_linear_orthonormal e₁ e₂ (fun b ↦ ∑ a : ι₁, ⟪e₁ a, e₂ c⟫_ℂ * F a b)
  have hstep2 (b : ι₁) :
      ∑ c : ι₂, ‖∑ a : ι₁, ⟪e₁ a, e₂ c⟫_ℂ * F a b‖ ^ 2 = ∑ a : ι₁, ‖F a b‖ ^ 2 := by
    have hconj (c : ι₂) :
        ‖∑ a : ι₁, ⟪e₁ a, e₂ c⟫_ℂ * F a b‖ =
          ‖∑ a : ι₁, ⟪e₂ c, e₁ a⟫_ℂ * starRingEnd ℂ (F a b)‖ := by
      rw [← Complex.norm_conj, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_mul, inner_conj_symm]
    simp_rw [hconj]
    simpa only [Complex.norm_conj] using
      sum_sq_norm_linear_orthonormal e₁ e₂ (fun a ↦ starRingEnd ℂ (F a b))
  calc
    sitePurity m e₁ ϕ = ∑ a : ι₁, ∑ b : ι₁, ‖F a b‖ ^ 2 := rfl
    _ = ∑ b : ι₁, ∑ a : ι₁, ‖F a b‖ ^ 2 := Finset.sum_comm
    _ = ∑ b : ι₁, ∑ c : ι₂, ‖∑ a : ι₁, ⟪e₁ a, e₂ c⟫_ℂ * F a b‖ ^ 2 := by
      simp_rw [← hstep2]
    _ = ∑ c : ι₂, ∑ b : ι₁, ‖∑ a : ι₁, ⟪e₁ a, e₂ c⟫_ℂ * F a b‖ ^ 2 := Finset.sum_comm
    _ = ∑ c : ι₂, ∑ d : ι₂, ‖G c d‖ ^ 2 := by simp_rw [← hstep1]
    _ = sitePurity m e₂ ϕ := rfl

private lemma factorMultiMap_id :
    ∀ {N : ℕ} {H : Fin N → Type u}
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)],
      factorMultiMap (fun m : Fin N ↦ (LinearMap.id : H m →ₗ[ℂ] H m)) = LinearMap.id
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | n + 2, H, _, _ => by
    have ih :
        factorMultiMap (H := fun i : Fin (n + 1) ↦ H i.succ)
          (fun m : Fin (n + 1) ↦ (LinearMap.id : H m.succ →ₗ[ℂ] H m.succ)) = LinearMap.id :=
      factorMultiMap_id (N := n + 1)
    change (TensorProduct.map (LinearMap.id : H 0 →ₗ[ℂ] H 0)
        (factorMultiMap (H := fun i : Fin (n + 1) ↦ H i.succ)
          (fun m : Fin (n + 1) ↦ (LinearMap.id : H m.succ →ₗ[ℂ] H m.succ))) :
      H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ) →ₗ[ℂ]
        H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ)) = LinearMap.id
    rw [ih]
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]

private lemma factorMultiMap_comp :
    ∀ {N : ℕ} {H : Fin N → Type u}
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
      (f g : ∀ m, H m →ₗ[ℂ] H m),
      factorMultiMap f ∘ₗ factorMultiMap g = factorMultiMap (fun i ↦ f i ∘ₗ g i)
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _ => rfl
  | n + 2, H, _, _, f, g => by
    let f' : ∀ i : Fin (n + 1), H i.succ →ₗ[ℂ] H i.succ := fun i ↦ f i.succ
    let g' : ∀ i : Fin (n + 1), H i.succ →ₗ[ℂ] H i.succ := fun i ↦ g i.succ
    have ih := factorMultiMap_comp (H := fun i : Fin (n + 1) ↦ H i.succ) f' g'
    change (TensorProduct.map (f 0)
        (factorMultiMap (H := fun i : Fin (n + 1) ↦ H i.succ) f') :
        H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ) →ₗ[ℂ]
          H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ)) ∘ₗ
      (TensorProduct.map (g 0)
        (factorMultiMap (H := fun i : Fin (n + 1) ↦ H i.succ) g') :
        H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ) →ₗ[ℂ]
          H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ)) =
      (TensorProduct.map (f 0 ∘ₗ g 0)
        (factorMultiMap (H := fun i : Fin (n + 1) ↦ H i.succ) (fun i ↦ f' i ∘ₗ g' i)) :
        H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ) →ₗ[ℂ]
          H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ))
    rw [← ih, ← TensorProduct.map_comp]

private lemma factorMultiUnitary_symm_eq {N : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (U : ∀ m, H m ≃ₗᵢ[ℂ] H m) :
    (factorMultiUnitary U).symm = factorMultiUnitary (fun i ↦ (U i).symm) := by
  apply LinearIsometryEquiv.ext
  intro z
  rw [LinearIsometryEquiv.symm_apply_eq]
  have hcomp : (factorMultiUnitary U).toLinearMap ∘ₗ
      (factorMultiUnitary (fun i ↦ (U i).symm)).toLinearMap = LinearMap.id := by
    rw [toLinearMap_factorMultiUnitary, toLinearMap_factorMultiUnitary, factorMultiMap_comp]
    have hid : (fun i : Fin N ↦ (U i).toLinearMap ∘ₗ (U i).symm.toLinearMap) =
        fun m ↦ (LinearMap.id : H m →ₗ[ℂ] H m) := by
      ext i x; simp
    rw [hid, factorMultiMap_id]
  exact (DFunLike.congr_fun hcomp z).symm

private lemma conj_localMultiOp_rankOne {N : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (U : ∀ m, H m ≃ₗᵢ[ℂ] H m) (m : Fin N) (x y : H m) (ϕ : MultiTensor H) :
    (factorMultiUnitary U).symm
        (localMultiOp m (InnerProductSpace.rankOne ℂ (U m x) (U m y) : H m →ₗ[ℂ] H m)
          (factorMultiUnitary U ϕ)) =
      localMultiOp m (InnerProductSpace.rankOne ℂ x y : H m →ₗ[ℂ] H m) ϕ := by
  rw [factorMultiUnitary_symm_eq]
  have hcomp :
      (factorMultiUnitary (fun i ↦ (U i).symm)).toLinearMap ∘ₗ
          localMultiOp m (InnerProductSpace.rankOne ℂ (U m x) (U m y) : H m →ₗ[ℂ] H m) ∘ₗ
          (factorMultiUnitary U).toLinearMap =
        localMultiOp m (InnerProductSpace.rankOne ℂ x y : H m →ₗ[ℂ] H m) := by
    rw [toLinearMap_factorMultiUnitary, toLinearMap_factorMultiUnitary,
      localMultiOp_def, localMultiOp_def, factorMultiMap_comp, factorMultiMap_comp]
    congr 1
    ext i z
    by_cases hi : i = m
    · subst hi
      simp [(U i).inner_map_map, map_smul]
    · simp [hi]
  exact DFunLike.congr_fun hcomp ϕ

private lemma sitePurity_factorMultiUnitary {N : ℕ} {H : Fin N → Type u} {ι : Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)] [Fintype ι]
    (m : Fin N) (e : OrthonormalBasis ι ℂ (H m)) (U : ∀ k, H k ≃ₗᵢ[ℂ] H k)
    (ϕ : MultiTensor H) :
    sitePurity m e (factorMultiUnitary U ϕ) = sitePurity m e ϕ := by
  have heq : sitePurity m (e.map (U m)) (factorMultiUnitary U ϕ) = sitePurity m e ϕ := by
    simp only [sitePurity, OrthonormalBasis.map_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hconj :
        ⟪factorMultiUnitary U ϕ,
            localMultiOp m (InnerProductSpace.rankOne ℂ (U m (e a)) (U m (e b)) : H m →ₗ[ℂ] H m)
              (factorMultiUnitary U ϕ)⟫_ℂ =
          ⟪ϕ, localMultiOp m (InnerProductSpace.rankOne ℂ (e a) (e b) : H m →ₗ[ℂ] H m) ϕ⟫_ℂ := by
      rw [← conj_localMultiOp_rankOne U m (e a) (e b) ϕ, LinearIsometryEquiv.inner_map_eq_flip]
    rw [hconj]
  rw [← heq]
  exact sitePurity_basis_indep m e (e.map (U m)) (factorMultiUnitary U ϕ)

private lemma inner_schmidt_local_rankOne_other {N r : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (hN : 3 ≤ N) (p m : Fin N) (hpm : m ≠ p) (lam : Fin r → ℝ)
    (u : ∀ k, Fin r → H k) (hu : ∀ k, Orthonormal ℂ (u k)) (A : H p →ₗ[ℂ] H p)
    (x y : H m) {ψ : MultiTensor H}
    (hψ : ψ = ∑ l : Fin r, (lam l : ℂ) • pureMultiTensor (fun k ↦ u k l)) :
    ⟪localMultiOp p A ψ,
        localMultiOp m (InnerProductSpace.rankOne ℂ x y : H m →ₗ[ℂ] H m) (localMultiOp p A ψ)⟫_ℂ =
      ∑ l : Fin r, (lam l ^ 2 : ℂ) * ⟪A (u p l), A (u p l)⟫_ℂ * (⟪u m l, x⟫_ℂ * ⟪y, u m l⟫_ℂ) := by
  have h1 : 1 ≤ N := by omega
  let φ := localMultiOp p A ψ
  have hφ :
      φ = ∑ l : Fin r, (lam l : ℂ) •
        pureMultiTensor (Function.update (fun k ↦ u k l) p (A (u p l))) := by
    simp only [φ, hψ, map_sum, map_smul, localMultiOp_pureMultiTensor h1]
  have hrhs :
      localMultiOp m (InnerProductSpace.rankOne ℂ x y : H m →ₗ[ℂ] H m) φ =
        ∑ l : Fin r, (lam l : ℂ) •
          pureMultiTensor (Function.update
            (Function.update (fun k ↦ u k l) p (A (u p l))) m (⟪y, u m l⟫_ℂ • x)) := by
    rw [hφ, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, localMultiOp_pureMultiTensor h1]
    simp [hpm]
  change ⟪φ, localMultiOp m (InnerProductSpace.rankOne ℂ x y : H m →ₗ[ℂ] H m) φ⟫_ℂ = _
  rw [hrhs]
  nth_rw 1 [hφ]
  rw [inner_schmidt_local_sum h1]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  have hterm (l₂ : Fin r) :
      (lam l₂ : ℂ) * ((lam l₁ : ℂ) *
        ∏ i : Fin N, ⟪Function.update (fun k ↦ u k l₁) p (A (u p l₁)) i,
          Function.update (Function.update (fun k ↦ u k l₂) p (A (u p l₂))) m
            (⟪y, u m l₂⟫_ℂ • x) i⟫_ℂ) =
        if l₁ = l₂ then (lam l₁ ^ 2 : ℂ) * ⟪A (u p l₁), A (u p l₁)⟫_ℂ *
          (⟪u m l₁, x⟫_ℂ * ⟪y, u m l₁⟫_ℂ) else 0 := by
    by_cases hl : l₁ = l₂
    · subst hl
      simp only [↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      have hm_mem : m ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpm, Finset.mem_univ m⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase p) _ hm_mem]
      have hrest :
          (∏ i ∈ (Finset.univ.erase p).erase m,
              ⟪Function.update (fun k ↦ u k l₁) p (A (u p l₁)) i,
                Function.update (Function.update (fun k ↦ u k l₁) p (A (u p l₁))) m
                  (⟪y, u m l₁⟫_ℂ • x) i⟫_ℂ) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have him : i ≠ m := (Finset.mem_erase.mp hi).1
        have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hi1 : ⟪u i l₁, u i l₁⟫_ℂ = 1 := by
          rw [orthonormal_iff_ite.mp (hu i) l₁ l₁]; simp
        simp only [Function.update_of_ne him, Function.update_of_ne hip, hi1]
      simp [hpm, hpm.symm, hrest, inner_smul_right]
      ring
    · simp only [hl, ↓reduceIte]
      have hk : ∃ k : Fin N, k ≠ p ∧ k ≠ m := by
        have hlt : ({p, m} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
          have : ({p, m} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
          simpa [Finset.card_univ] using lt_of_le_of_lt this (by omega)
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨k, by simpa using hk⟩
      rcases hk with ⟨k, hkp, hkm⟩
      have hprod0 :
          (∏ i : Fin N, ⟪Function.update (fun k' ↦ u k' l₁) p (A (u p l₁)) i,
              Function.update (Function.update (fun k' ↦ u k' l₂) p (A (u p l₂))) m
                (⟪y, u m l₂⟫_ℂ • x) i⟫_ℂ) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp [hkp, hkm, orthonormal_iff_ite.mp (hu k) l₁ l₂, hl]
      rw [hprod0, mul_zero, mul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma inner_schmidt_local_rankOne_self {N r : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (hN : 2 ≤ N) (q : Fin N) (lam : Fin r → ℝ)
    (u : ∀ k, Fin r → H k) (hu : ∀ k, Orthonormal ℂ (u k)) (B : H q →ₗ[ℂ] H q)
    (x y : H q) {ψ : MultiTensor H}
    (hψ : ψ = ∑ l : Fin r, (lam l : ℂ) • pureMultiTensor (fun k ↦ u k l)) :
    ⟪localMultiOp q B ψ,
        localMultiOp q (InnerProductSpace.rankOne ℂ x y : H q →ₗ[ℂ] H q) (localMultiOp q B ψ)⟫_ℂ =
      ∑ l : Fin r, (lam l ^ 2 : ℂ) * (⟪B (u q l), x⟫_ℂ * ⟪y, B (u q l)⟫_ℂ) := by
  have h1 : 1 ≤ N := by omega
  let φ := localMultiOp q B ψ
  have hφ :
      φ = ∑ l : Fin r, (lam l : ℂ) •
        pureMultiTensor (Function.update (fun k ↦ u k l) q (B (u q l))) := by
    simp only [φ, hψ, map_sum, map_smul, localMultiOp_pureMultiTensor h1]
  have hrhs :
      localMultiOp q (InnerProductSpace.rankOne ℂ x y : H q →ₗ[ℂ] H q) φ =
        ∑ l : Fin r, (lam l : ℂ) •
          pureMultiTensor (Function.update (fun k ↦ u k l) q (⟪y, B (u q l)⟫_ℂ • x)) := by
    rw [hφ, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, localMultiOp_pureMultiTensor h1]
    simp
  change ⟪φ, localMultiOp q (InnerProductSpace.rankOne ℂ x y : H q →ₗ[ℂ] H q) φ⟫_ℂ = _
  rw [hrhs]
  nth_rw 1 [hφ]
  rw [inner_schmidt_local_sum h1]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  have hterm (l₂ : Fin r) :
      (lam l₂ : ℂ) * ((lam l₁ : ℂ) *
        ∏ i : Fin N, ⟪Function.update (fun k ↦ u k l₁) q (B (u q l₁)) i,
          Function.update (fun k ↦ u k l₂) q (⟪y, B (u q l₂)⟫_ℂ • x) i⟫_ℂ) =
        if l₁ = l₂ then (lam l₁ ^ 2 : ℂ) * (⟪B (u q l₁), x⟫_ℂ * ⟪y, B (u q l₁)⟫_ℂ) else 0 := by
    rw [prod_update_inner_of_orthonormal hN q hu (B (u q l₁)) (⟪y, B (u q l₂)⟫_ℂ • x) l₁ l₂]
    by_cases hl : l₁ = l₂
    · subst hl
      simp only [↓reduceIte, inner_smul_right]
      ring
    · simp [hl]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sitePurity_sum_rankOne {N r : ℕ} {H : Fin N → Type u} {ι : Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)] [Fintype ι]
    (m : Fin N) (e : OrthonormalBasis ι ℂ (H m)) (ϕ : MultiTensor H)
    (c : Fin r → ℝ) (w : Fin r → H m)
    (hinner : ∀ a b : ι,
      ⟪ϕ, localMultiOp m (InnerProductSpace.rankOne ℂ (e a) (e b) : H m →ₗ[ℂ] H m) ϕ⟫_ℂ =
        ∑ l : Fin r, (c l : ℂ) * (⟪w l, e a⟫_ℂ * ⟪e b, w l⟫_ℂ)) :
    sitePurity m e ϕ = ∑ l₁ : Fin r, ∑ l₂ : Fin r, c l₁ * c l₂ * ‖⟪w l₁, w l₂⟫_ℂ‖ ^ 2 := by
  let S : H m →ₗ[ℂ] H m :=
    ∑ l : Fin r, (c l : ℂ) • (InnerProductSpace.rankOne ℂ (w l) (w l) : H m →ₗ[ℂ] H m)
  have hS_inner (a b : ι) :
      ⟪ϕ, localMultiOp m (InnerProductSpace.rankOne ℂ (e a) (e b) : H m →ₗ[ℂ] H m) ϕ⟫_ℂ =
        ⟪e b, S (e a)⟫_ℂ := by
    rw [hinner a b]
    simp only [S, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right]
  have hsumC :
      ((∑ a : ι, ‖S (e a)‖ ^ 2 : ℝ) : ℂ) =
        ∑ l₁ : Fin r, ∑ l₂ : Fin r,
          ((c l₁ * c l₂ * ‖⟪w l₁, w l₂⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hexp (a : ι) :
        ((‖S (e a)‖ ^ 2 : ℝ) : ℂ) =
          ∑ l₁ : Fin r, ∑ l₂ : Fin r,
            (c l₁ : ℂ) * (c l₂ : ℂ) * ⟪w l₁, w l₂⟫_ℂ * (⟪w l₂, e a⟫_ℂ * ⟪e a, w l₁⟫_ℂ) := by
      have hsq : ((‖S (e a)‖ ^ 2 : ℝ) : ℂ) = ⟪S (e a), S (e a)⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        norm_cast
      rw [hsq]
      simp only [S, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      simp_rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
      rw [inner_conj_symm (e a) (w l₁)]
      ring
    calc
      ∑ a : ι, ((‖S (e a)‖ ^ 2 : ℝ) : ℂ)
          = ∑ a : ι, ∑ l₁ : Fin r, ∑ l₂ : Fin r,
              (c l₁ : ℂ) * (c l₂ : ℂ) * ⟪w l₁, w l₂⟫_ℂ *
                (⟪w l₂, e a⟫_ℂ * ⟪e a, w l₁⟫_ℂ) := Finset.sum_congr rfl fun a _ ↦ hexp a
      _ = ∑ l₁ : Fin r, ∑ a : ι, ∑ l₂ : Fin r,
            (c l₁ : ℂ) * (c l₂ : ℂ) * ⟪w l₁, w l₂⟫_ℂ *
              (⟪w l₂, e a⟫_ℂ * ⟪e a, w l₁⟫_ℂ) := Finset.sum_comm
      _ = ∑ l₁ : Fin r, ∑ l₂ : Fin r, ∑ a : ι,
            (c l₁ : ℂ) * (c l₂ : ℂ) * ⟪w l₁, w l₂⟫_ℂ *
              (⟪w l₂, e a⟫_ℂ * ⟪e a, w l₁⟫_ℂ) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l₁ : Fin r, ∑ l₂ : Fin r,
            ((c l₁ * c l₂ * ‖⟪w l₁, w l₂⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
            have hfac :
                (∑ a : ι, (c l₁ : ℂ) * (c l₂ : ℂ) * ⟪w l₁, w l₂⟫_ℂ *
                    (⟪w l₂, e a⟫_ℂ * ⟪e a, w l₁⟫_ℂ)) =
                  (c l₁ : ℂ) * (c l₂ : ℂ) * ⟪w l₁, w l₂⟫_ℂ *
                    ∑ a : ι, ⟪w l₂, e a⟫_ℂ * ⟪e a, w l₁⟫_ℂ := by
              rw [Finset.mul_sum]
            rw [hfac, e.sum_inner_mul_inner, mul_assoc]
            have hconj : ⟪w l₁, w l₂⟫_ℂ * ⟪w l₂, w l₁⟫_ℂ =
                ((‖⟪w l₁, w l₂⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              rw [← inner_conj_symm (w l₂) (w l₁), Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.ofReal_pow]
            rw [hconj]
            push_cast
            ring
  have hre := congrArg Complex.re hsumC
  simp only [sitePurity, hS_inner]
  simp_rw [e.sum_sq_norm_inner_right]
  rw [Complex.ofReal_sum, Complex.re_sum] at hre
  have hre' : ∑ a : ι, ((‖S (e a)‖ ^ 2 : ℝ) : ℂ).re =
      ∑ l₁ : Fin r, (∑ l₂ : Fin r, ((c l₁ * c l₂ * ‖⟪w l₁, w l₂⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re := by
    simpa only [Complex.re_sum] using hre
  simpa only [Complex.re_sum, Complex.ofReal_re] using hre'

private lemma sitePurity_schmidt_other {N r : ℕ} {H : Fin N → Type u} {ι : Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)] [Fintype ι]
    (hN : 3 ≤ N) (p m : Fin N) (e : OrthonormalBasis ι ℂ (H m)) (hpm : m ≠ p)
    (lam : Fin r → ℝ) (u : ∀ k, Fin r → H k)
    (hu : ∀ k, Orthonormal ℂ (u k)) (A : H p →ₗ[ℂ] H p) {ψ : MultiTensor H}
    (hψ : ψ = ∑ l : Fin r, (lam l : ℂ) • pureMultiTensor (fun k ↦ u k l)) :
    sitePurity m e (localMultiOp p A ψ) =
      ∑ l : Fin r, lam l ^ 4 * ‖A (u p l)‖ ^ 4 := by
  rw [sitePurity_sum_rankOne m e (localMultiOp p A ψ) (fun l ↦ lam l ^ 2 * ‖A (u p l)‖ ^ 2)
    (fun l ↦ u m l) fun a b ↦ by
      rw [inner_schmidt_local_rankOne_other hN p m hpm lam u hu A (e a) (e b) hψ]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hn : ⟪A (u p l), A (u p l)⟫_ℂ = ((‖A (u p l)‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        norm_cast
      rw [hn]
      push_cast
      ring]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  have hterm (l₂ : Fin r) :
      lam l₁ ^ 2 * ‖A (u p l₁)‖ ^ 2 * (lam l₂ ^ 2 * ‖A (u p l₂)‖ ^ 2) * ‖⟪u m l₁, u m l₂⟫_ℂ‖ ^ 2 =
        if l₁ = l₂ then lam l₁ ^ 4 * ‖A (u p l₁)‖ ^ 4 else 0 := by
    by_cases hl : l₁ = l₂
    · subst hl
      have hn : ‖u m l₁‖ = 1 := (hu m).1 l₁
      simp [hn]
      ring
    · simp [orthonormal_iff_ite.mp (hu m) l₁ l₂, hl]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sitePurity_schmidt_self {N r : ℕ} {H : Fin N → Type u} {ι : Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)] [Fintype ι]
    (hN : 2 ≤ N) (q : Fin N) (e : OrthonormalBasis ι ℂ (H q))
    (lam : Fin r → ℝ) (u : ∀ k, Fin r → H k)
    (hu : ∀ k, Orthonormal ℂ (u k)) (B : H q →ₗ[ℂ] H q) {ψ : MultiTensor H}
    (hψ : ψ = ∑ l : Fin r, (lam l : ℂ) • pureMultiTensor (fun k ↦ u k l)) :
    sitePurity q e (localMultiOp q B ψ) =
      ∑ l₁ : Fin r, ∑ l₂ : Fin r,
        lam l₁ ^ 2 * lam l₂ ^ 2 * ‖⟪B (u q l₁), B (u q l₂)⟫_ℂ‖ ^ 2 :=
  sitePurity_sum_rankOne q e (localMultiOp q B ψ) (fun l ↦ lam l ^ 2) (fun l ↦ B (u q l))
    fun a b ↦ by
      rw [inner_schmidt_local_rankOne_self hN q lam u hu B (e a) (e b) hψ]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      push_cast
      rfl

private lemma exists_localUnitary_simul_of_orth {N r : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    [∀ m, FiniteDimensional ℂ (H m)]
    (h1 : 1 ≤ N) {p q : Fin N} (hpq : p ≠ q)
    (lam : Fin r → ℝ) (u : ∀ m, Fin r → H m) (hu : ∀ m, Orthonormal ℂ (u m))
    (B : H q →ₗ[ℂ] H q) (A : H p →ₗ[ℂ] H p)
    (horth : ∀ ⦃l₁ l₂ : Fin r⦄, l₁ ≠ l₂ → ⟪B (u q l₁), B (u q l₂)⟫_ℂ = 0)
    (hA : ∀ l : Fin r, A (u p l) = (‖B (u q l)‖ : ℂ) • u p l)
    {ψ : MultiTensor H}
    (hψ : ψ = ∑ l : Fin r, (lam l : ℂ) • pureMultiTensor (fun m ↦ u m l)) :
    ∃ U : ∀ m, H m ≃ₗᵢ[ℂ] H m,
      localMultiOp q B ψ = factorMultiUnitary U (localMultiOp p A ψ) := by
  classical
  let w : Fin r → H q := fun l ↦
    if B (u q l) = 0 then 0 else (‖B (u q l)‖ : ℂ)⁻¹ • B (u q l)
  let nzIdx := {l : Fin r // B (u q l) ≠ 0}
  let m := Fintype.card nzIdx
  let eNz : Fin m ≃ nzIdx := (Fintype.equivFin nzIdx).symm
  let wNz : Fin m → H q := fun i ↦ w (eNz i).1
  have hwNz_orth : Orthonormal ℂ wNz := by
    rw [orthonormal_iff_ite]
    intro i₁ i₂
    by_cases hi : i₁ = i₂
    · subst hi
      have hne : B (u q (eNz i₁).1) ≠ 0 := (eNz i₁).2
      simp [wNz, w, hne, norm_smul]
    · have hne_l : (eNz i₁).1 ≠ (eNz i₂).1 := fun h ↦ hi (eNz.injective (Subtype.ext h))
      simp [wNz, w, (eNz i₁).2, (eNz i₂).2, inner_smul_left, inner_smul_right,
        horth hne_l, hi]
  obtain ⟨kW, obW, hobW⟩ := exists_orthonormalBasis_of_orthonormal hwNz_orth
  let uqNz : Fin m → H q := fun i ↦ u q (eNz i).1
  have huqNz_orth : Orthonormal ℂ uqNz :=
    (hu q).comp _ (Subtype.val_injective.comp eNz.injective)
  obtain ⟨kU, obU, hobU⟩ := exists_orthonormalBasis_of_orthonormal huqNz_orth
  have hcard : kU = kW := by
    have h1U := Module.finrank_eq_card_basis obU.toBasis
    have h1W := Module.finrank_eq_card_basis obW.toBasis
    simp only [Fintype.card_sum, Fintype.card_fin] at h1U h1W
    omega
  let eFin : Fin m ⊕ Fin kU ≃ Fin m ⊕ Fin kW := Equiv.sumCongr (Equiv.refl _) (finCongr hcard)
  let U_q : H q ≃ₗᵢ[ℂ] H q := obU.equiv obW eFin
  have hUq_apply (l : Fin r) (hl : B (u q l) ≠ 0) : U_q (u q l) = w l := by
    let j : nzIdx := ⟨l, hl⟩
    let i : Fin m := eNz.symm j
    have hi : uqNz i = u q l := by simp [uqNz, i, j]
    calc
      U_q (u q l) = U_q (obU (Sum.inl i)) := by rw [hobU, hi]
      _ = obW (eFin (Sum.inl i)) := obU.equiv_apply_basis obW eFin (Sum.inl i)
      _ = w l := by simp [eFin, hobW, wNz, i, j]
  let U : ∀ k, H k ≃ₗᵢ[ℂ] H k :=
    Function.update (fun k ↦ LinearIsometryEquiv.refl ℂ (H k)) q U_q
  refine ⟨U, ?_⟩
  rw [hψ]
  simp only [map_sum, map_smul, localMultiOp_pureMultiTensor h1,
    factorMultiUnitary_pureMultiTensor h1]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  by_cases hl : B (u q l) = 0
  · have hl0 : (‖B (u q l)‖ : ℂ) = 0 := by simp [hl]
    have hA0 : A (u p l) = 0 := by rw [hA l, hl0, zero_smul]
    rw [pureMultiTensor_eq_zero_of_apply_eq_zero q _ (by simp [hl]),
      pureMultiTensor_eq_zero_of_apply_eq_zero p _ (by simp [hpq, hA0, U])]
  · have hU_eq :
        (fun i : Fin N ↦ U i (Function.update (fun m ↦ u m l) p (A (u p l)) i)) =
          Function.update (Function.update (fun m ↦ u m l) p ((‖B (u q l)‖ : ℂ) • u p l))
            q (w l) := by
      ext i
      by_cases hiq : i = q
      · subst hiq; simp [U, hpq.symm, hUq_apply l hl]
      · by_cases hip : i = p
        · subst hip; simp [U, hiq, hA l]
        · simp [U, hiq, hip]
    have hB_eq : B (u q l) = (‖B (u q l)‖ : ℂ) • w l := by
      simp [w, hl, smul_smul]
    rw [hU_eq]
    calc
      pureMultiTensor (Function.update (fun m ↦ u m l) q (B (u q l)))
          = pureMultiTensor (Function.update (fun m ↦ u m l) q ((‖B (u q l)‖ : ℂ) • w l)) := by
            nth_rw 1 [hB_eq]
      _ = (‖B (u q l)‖ : ℂ) • pureMultiTensor (Function.update (fun m ↦ u m l) q (w l)) :=
          pureMultiTensor_update_smul q (fun m ↦ u m l) _ (w l)
      _ = pureMultiTensor
            (Function.update (Function.update (fun m ↦ u m l) q (w l)) p
              ((‖B (u q l)‖ : ℂ) • u p l)) := by
          have hup : Function.update (fun m ↦ u m l) q (w l) =
              Function.update (Function.update (fun m ↦ u m l) q (w l)) p (u p l) := by
            ext i
            by_cases hip : i = p
            · subst hip; simp [Function.update_of_ne hpq]
            · simp [hip]
          calc
            (‖B (u q l)‖ : ℂ) • pureMultiTensor (Function.update (fun m ↦ u m l) q (w l))
                = (‖B (u q l)‖ : ℂ) • pureMultiTensor
                    (Function.update (Function.update (fun m ↦ u m l) q (w l)) p (u p l)) := by
                  rw [← hup]
            _ = pureMultiTensor
                  (Function.update (Function.update (fun m ↦ u m l) q (w l)) p
                    ((‖B (u q l)‖ : ℂ) • u p l)) :=
                (pureMultiTensor_update_smul p (Function.update (fun m ↦ u m l) q (w l)) _
                  (u p l)).symm
      _ = pureMultiTensor
            (Function.update (Function.update (fun m ↦ u m l) p ((‖B (u q l)‖ : ℂ) • u p l))
              q (w l)) := by
          congr 1
          exact (Function.update_comm hpq _ _ _).symm

/-- **Necessary and sufficient condition for $N \ge 3$ local-operator simulation**: on an
$N$-partite system with $N \ge 3$ over heterogeneous party spaces `H : Fin N → Type u` and a
Schmidt-decomposable state $\psi$, a local operator $B$ at site $q$ can be simulated by some local
operator $A$ at site $p \ne q$ together with local unitaries if and only if $B$ maps the Schmidt
vectors $\{u_{q,l}\}$ to pairwise orthogonal vectors. -/
theorem multipartite_localOp_simulable_iff {N r : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    [∀ m, FiniteDimensional ℂ (H m)]
    (hN : 3 ≤ N) {p q : Fin N} (hpq : p ≠ q)
    (lam : Fin r → ℝ) (hlam : ∀ l, 0 < lam l)
    (u : ∀ m, Fin r → H m) (hu : ∀ m, Orthonormal ℂ (u m))
    (B : H q →ₗ[ℂ] H q) {ψ : MultiTensor H}
    (hψ : ψ = ∑ l : Fin r, (lam l : ℂ) • pureMultiTensor (fun m ↦ u m l)) :
    (∃ (A : H p →ₗ[ℂ] H p) (U : ∀ m, H m ≃ₗᵢ[ℂ] H m),
        localMultiOp q B ψ = factorMultiUnitary U (localMultiOp p A ψ)) ↔
      (∀ ⦃l₁ l₂ : Fin r⦄, l₁ ≠ l₂ → ⟪B (u q l₁), B (u q l₂)⟫_ℂ = 0) := by
  have h2 : 2 ≤ N := by omega
  have h1 : 1 ≤ N := by omega
  constructor
  · rintro ⟨A, U, hEq⟩
    have hc : ∃ c : Fin N, c ≠ p ∧ c ≠ q := by
      have hlt : ({p, q} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
        have : ({p, q} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
        simpa [Finset.card_univ] using lt_of_le_of_lt this (by omega)
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨c, by simpa using hc⟩
    rcases hc with ⟨c, hcp, hcq⟩
    let eq := stdOrthonormalBasis ℂ (H q)
    let ec := stdOrthonormalBasis ℂ (H c)
    have hp_q := congrArg (sitePurity q eq) hEq
    have hp_c := congrArg (sitePurity c ec) hEq
    rw [sitePurity_factorMultiUnitary, sitePurity_schmidt_other hN p q eq hpq.symm lam u hu A hψ,
      sitePurity_schmidt_self h2 q eq lam u hu B hψ] at hp_q
    rw [sitePurity_factorMultiUnitary, sitePurity_schmidt_other hN p c ec hcp lam u hu A hψ,
      sitePurity_schmidt_other hN q c ec hcq lam u hu B hψ] at hp_c
    have hdiff := hp_q.trans hp_c.symm
    have hsplit :
        (∑ l₁ : Fin r, ∑ l₂ : Fin r, lam l₁ ^ 2 * lam l₂ ^ 2 * ‖⟪B (u q l₁), B (u q l₂)⟫_ℂ‖ ^ 2) =
          (∑ l : Fin r, lam l ^ 4 * ‖B (u q l)‖ ^ 4) +
            ∑ l₁ : Fin r, ∑ l₂ ∈ Finset.univ.erase l₁,
              lam l₁ ^ 2 * lam l₂ ^ 2 * ‖⟪B (u q l₁), B (u q l₂)⟫_ℂ‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [add_comm, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ l₁),
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp only [Complex.coe_algebraMap, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      ring
    rw [hsplit, add_eq_left] at hdiff
    have hnonneg :
        ∀ l₁ ∈ (Finset.univ : Finset (Fin r)),
          0 ≤ ∑ l₂ ∈ Finset.univ.erase l₁,
            lam l₁ ^ 2 * lam l₂ ^ 2 * ‖⟪B (u q l₁), B (u q l₂)⟫_ℂ‖ ^ 2 := fun l₁ _ ↦
      Finset.sum_nonneg fun l₂ _ ↦ by positivity
    have hzero1 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
    intro l₁ l₂ hne
    have hzero2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp
      (hzero1 l₁ (Finset.mem_univ l₁)) l₂ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l₂⟩)
    have hpos : 0 < lam l₁ ^ 2 * lam l₂ ^ 2 := mul_pos (sq_pos_of_pos (hlam l₁))
      (sq_pos_of_pos (hlam l₂))
    have hnorm0 : ‖⟪B (u q l₁), B (u q l₂)⟫_ℂ‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hzero2).resolve_left hpos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  · intro horth
    let A : H p →ₗ[ℂ] H p :=
      ∑ l : Fin r, (‖B (u q l)‖ : ℂ) •
        (InnerProductSpace.rankOne ℂ (u p l) (u p l) : H p →ₗ[ℂ] H p)
    have hA (l : Fin r) : A (u p l) = (‖B (u q l)‖ : ℂ) • u p l := by
      simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply]
      have hterm (l' : Fin r) :
          (‖B (u q l')‖ : ℂ) • (⟪u p l', u p l⟫_ℂ • u p l') =
            if l' = l then (‖B (u q l)‖ : ℂ) • u p l else 0 := by
        by_cases hl' : l' = l
        · subst hl'
          rw [orthonormal_iff_ite.mp (hu p) l' l']
          simp
        · rw [orthonormal_iff_ite.mp (hu p) l' l]
          simp [hl']
      simp_rw [hterm]
      simp
    obtain ⟨U, hU⟩ := exists_localUnitary_simul_of_orth h1 hpq lam u hu B A horth hA hψ
    exact ⟨A, U, hU⟩

/-- **Complete measurement simulation for $N \ge 3$**: on an $N$-partite system with $N \ge 3$ over
heterogeneous party spaces `H : Fin N → Type u` and a Schmidt-decomposable state $\psi$, any
complete measurement $\{M_j\}_{j \in J}$ at party $q$ whose Kraus operators map the Schmidt vectors
$\{u_{q,l}\}$ to pairwise orthogonal vectors can be simulated by a complete measurement
$\{L_j\}_{j \in J}$ at party $p \ne q$ together with outcome-dependent local unitaries $U_j$. -/
theorem multipartite_complete_measurement_simulation {N r : ℕ} {H : Fin N → Type u} {J : Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    [∀ m, FiniteDimensional ℂ (H m)]
    [Fintype J] [Nonempty J]
    (hN : 3 ≤ N) {p q : Fin N} (hpq : p ≠ q)
    (lam : Fin r → ℝ) (u : ∀ m, Fin r → H m) (hu : ∀ m, Orthonormal ℂ (u m))
    (M : J → (H q →ₗ[ℂ] H q)) (hM_comp : IsCompleteMeasurement M)
    (hM_orth : ∀ j ⦃l₁ l₂ : Fin r⦄, l₁ ≠ l₂ → ⟪M j (u q l₁), M j (u q l₂)⟫_ℂ = 0)
    {ψ : MultiTensor H}
    (hψ : ψ = ∑ l : Fin r, (lam l : ℂ) • pureMultiTensor (fun m ↦ u m l)) :
    ∃ (L : J → (H p →ₗ[ℂ] H p)) (U : J → ∀ m, H m ≃ₗᵢ[ℂ] H m),
      IsCompleteMeasurement L ∧
      ∀ j, localMultiOp q (M j) ψ = factorMultiUnitary (U j) (localMultiOp p (L j) ψ) := by
  classical
  have h1 : 1 ≤ N := by omega
  have hnorm_sum (l : Fin r) : ∑ j : J, ‖M j (u q l)‖ ^ 2 = 1 := by
    have h1_op := DFunLike.congr_fun ((isCompleteMeasurement_iff M).mp hM_comp) (u q l)
    have hinner : ⟪u q l, (∑ j : J, LinearMap.adjoint (M j) ∘ₗ M j) (u q l)⟫_ℂ = 1 := by
      rw [h1_op, one_apply_eq_self, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      have hn : ‖u q l‖ = 1 := (hu q).1 l
      simp [hn]
    have hsumC : (∑ j : J, ((‖M j (u q l)‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, inner_sum,
        LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
        Complex.coe_algebraMap] at hinner
      simpa only [← Complex.ofReal_pow] using hinner
    have hre := congrArg Complex.re hsumC
    rw [Complex.re_sum] at hre
    simpa only [Complex.ofReal_re, Complex.one_re] using hre
  let j₀ : J := Classical.arbitrary J
  let P_perp : H p →ₗ[ℂ] H p :=
    1 - ∑ l : Fin r, (InnerProductSpace.rankOne ℂ (u p l) (u p l) : H p →ₗ[ℂ] H p)
  let L_base : J → H p →ₗ[ℂ] H p := fun j ↦
    ∑ l : Fin r, (‖M j (u q l)‖ : ℂ) •
      (InnerProductSpace.rankOne ℂ (u p l) (u p l) : H p →ₗ[ℂ] H p)
  let L : J → H p →ₗ[ℂ] H p := fun j ↦ if j = j₀ then L_base j + P_perp else L_base j
  have hP_perp_apply (l : Fin r) : P_perp (u p l) = 0 := by
    simp only [P_perp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.sum_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    have hsum : (∑ l' : Fin r, ⟪u p l', u p l⟫_ℂ • u p l') = u p l := by
      have hterm (l' : Fin r) : ⟪u p l', u p l⟫_ℂ • u p l' = if l' = l then u p l else 0 := by
        by_cases hl : l' = l
        · subst hl
          rw [orthonormal_iff_ite.mp (hu p) l' l']
          simp
        · rw [orthonormal_iff_ite.mp (hu p) l' l]
          simp [hl]
      simp_rw [hterm]
      simp
    rw [hsum, sub_self]
  have hP_perp_adj : LinearMap.adjoint P_perp = P_perp := by
    rw [LinearMap.ext_iff]
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [LinearMap.adjoint_inner_left]
    simp only [P_perp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.sum_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_sub_left,
      inner_sub_right, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      inner_conj_symm]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hP_perp_idem : P_perp ∘ₗ P_perp = P_perp := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, P_perp, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.sum_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      map_sub, map_sum, map_smul]
    have hsum_eq :
        (∑ l : Fin r, ⟪u p l, x⟫_ℂ • ∑ l' : Fin r, ⟪u p l', u p l⟫_ℂ • u p l') =
          ∑ l : Fin r, ⟪u p l, x⟫_ℂ • u p l := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      have hterm (l' : Fin r) : ⟪u p l', u p l⟫_ℂ • u p l' = if l' = l then u p l else 0 := by
        by_cases hl : l' = l
        · subst hl; rw [orthonormal_iff_ite.mp (hu p) l' l']; simp
        · rw [orthonormal_iff_ite.mp (hu p) l' l]; simp [hl]
      simp_rw [hterm]
      simp
    have hsum_sub :
        (∑ l : Fin r, ⟪u p l, x⟫_ℂ • u p l -
            ∑ l : Fin r, ⟪u p l, x⟫_ℂ • ∑ l' : Fin r, ⟪u p l', u p l⟫_ℂ • u p l') = 0 := by
      rw [hsum_eq, sub_self]
    have hdist :
        (∑ x_1 : Fin r, ⟪u p x_1, x⟫_ℂ •
            (u p x_1 - ∑ d : Fin r, ⟪u p d, u p x_1⟫_ℂ • u p d)) =
          (∑ l : Fin r, ⟪u p l, x⟫_ℂ • u p l) -
            ∑ l : Fin r, ⟪u p l, x⟫_ℂ • ∑ l' : Fin r, ⟪u p l', u p l⟫_ℂ • u p l' := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [sub_sub, hdist, hsum_sub, add_zero]
  have hadj_r (l : Fin r) :
      LinearMap.adjoint (InnerProductSpace.rankOne ℂ (u p l) (u p l) : H p →ₗ[ℂ] H p) =
        (InnerProductSpace.rankOne ℂ (u p l) (u p l) : H p →ₗ[ℂ] H p) :=
    adjoint_rankOne_linearMap (u p l) (u p l)
  have hL_base_orth (j : J) : LinearMap.adjoint (L_base j) ∘ₗ P_perp = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, L_base, map_sum, map_smulₛₗ,
      LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hsym : P_perp.IsSymmetric := fun y z ↦ by
      rw [← LinearMap.adjoint_inner_left, hP_perp_adj]
    have hzero : ⟪u p l, P_perp x⟫_ℂ = 0 := by
      rw [← hsym, hP_perp_apply l, inner_zero_left]
    simp [hadj_r l, hzero]
  have hP_L_base_orth (j : J) : P_perp ∘ₗ L_base j = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, L_base, LinearMap.sum_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      map_sum, map_smul, hP_perp_apply, smul_zero, Finset.sum_const_zero]
  have hL_comp : IsCompleteMeasurement L := by
    rw [isCompleteMeasurement_iff]
    have hadj_L_base (j : J) :
        LinearMap.adjoint (L_base j) ∘ₗ L_base j =
          ∑ l : Fin r, (‖M j (u q l)‖ ^ 2 : ℂ) •
            (InnerProductSpace.rankOne ℂ (u p l) (u p l) : H p →ₗ[ℂ] H p) := by
      refine LinearMap.ext fun x ↦ ?_
      have hLbase_adj :
          LinearMap.adjoint (L_base j) =
            ∑ l₁ : Fin r, (‖M j (u q l₁)‖ : ℂ) •
              (InnerProductSpace.rankOne ℂ (u p l₁) (u p l₁) : H p →ₗ[ℂ] H p) := by
        simp only [L_base, map_sum, map_smulₛₗ, Complex.conj_ofReal, hadj_r]
      rw [LinearMap.comp_apply, hLbase_adj]
      simp only [L_base, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply]
      calc
        ∑ l₁ : Fin r, (‖M j (u q l₁)‖ : ℂ) •
            ⟪u p l₁, ∑ l₂ : Fin r, (‖M j (u q l₂)‖ : ℂ) • (⟪u p l₂, x⟫_ℂ • u p l₂)⟫_ℂ • u p l₁
            = ∑ l₁ : Fin r,
                (∑ l₂ : Fin r, (‖M j (u q l₁)‖ : ℂ) *
                  ((‖M j (u q l₂)‖ : ℂ) * ⟪u p l₂, x⟫_ℂ * ⟪u p l₁, u p l₂⟫_ℂ)) • u p l₁ := by
              refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
              simp only [inner_sum, inner_smul_right, Finset.sum_smul, Finset.smul_sum, smul_smul,
                mul_assoc]
        _ = ∑ l₁ : Fin r, (‖M j (u q l₁)‖ ^ 2 : ℂ) • ⟪u p l₁, x⟫_ℂ • u p l₁ := by
              refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
              have hterm' (l₂ : Fin r) :
                  (‖M j (u q l₁)‖ : ℂ) *
                      ((‖M j (u q l₂)‖ : ℂ) * ⟪u p l₂, x⟫_ℂ * ⟪u p l₁, u p l₂⟫_ℂ) =
                    if l₁ = l₂ then (‖M j (u q l₁)‖ ^ 2 : ℂ) * ⟪u p l₁, x⟫_ℂ else 0 := by
                by_cases hl : l₁ = l₂
                · subst hl
                  rw [orthonormal_iff_ite.mp (hu p) l₁ l₁]
                  simp; ring
                · rw [orthonormal_iff_ite.mp (hu p) l₁ l₂]
                  simp [hl]
              simp_rw [hterm']
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul]
    have hterm_j (j : J) :
        LinearMap.adjoint (L j) ∘ₗ L j =
          (LinearMap.adjoint (L_base j) ∘ₗ L_base j) + if j = j₀ then P_perp else 0 := by
      by_cases hj : j = j₀
      · subst hj
        simp only [L, ↓reduceIte, map_add, LinearMap.add_comp, LinearMap.comp_add,
          hP_perp_adj, hP_perp_idem, hL_base_orth, hP_L_base_orth, add_zero, zero_add]
      · simp [L, hj]
    simp_rw [hterm_j, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left_iff.mpr
      (fun h ↦ False.elim (h (Finset.mem_univ j₀))), hadj_L_base]
    rw [Finset.sum_comm]
    have hsum_proj :
        (∑ l : Fin r, ∑ j : J, (‖M j (u q l)‖ ^ 2 : ℂ) •
            (InnerProductSpace.rankOne ℂ (u p l) (u p l) : H p →ₗ[ℂ] H p)) =
          ∑ l : Fin r, (InnerProductSpace.rankOne ℂ (u p l) (u p l) : H p →ₗ[ℂ] H p) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_smul]
      have h1c : (∑ j : J, (‖M j (u q l)‖ ^ 2 : ℂ)) = 1 := by exact_mod_cast hnorm_sum l
      rw [h1c, one_smul]
    rw [hsum_proj]
    simp [P_perp]
  have hsim : ∀ j : J, ∃ U_j : ∀ m, H m ≃ₗᵢ[ℂ] H m,
      localMultiOp q (M j) ψ = factorMultiUnitary U_j (localMultiOp p (L j) ψ) := by
    intro j
    have hL_apply (l : Fin r) : L j (u p l) = (‖M j (u q l)‖ : ℂ) • u p l := by
      have hbase : L_base j (u p l) = (‖M j (u q l)‖ : ℂ) • u p l := by
        simp only [L_base, LinearMap.sum_apply, LinearMap.smul_apply,
          ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
        have hterm (l' : Fin r) :
            (‖M j (u q l')‖ : ℂ) • (⟪u p l', u p l⟫_ℂ • u p l') =
              if l' = l then (‖M j (u q l)‖ : ℂ) • u p l else 0 := by
          by_cases hl' : l' = l
          · subst hl'
            rw [orthonormal_iff_ite.mp (hu p) l' l']
            simp
          · rw [orthonormal_iff_ite.mp (hu p) l' l]
            simp [hl']
        simp_rw [hterm]
        simp
      by_cases hj : j = j₀
      · subst hj
        simp [L, hP_perp_apply l, hbase]
      · simp [L, hj, hbase]
    exact exists_localUnitary_simul_of_orth h1 hpq lam u hu (M j) (L j) (hM_orth j) hL_apply hψ
  choose U hU using hsim
  exact ⟨L, U, hL_comp, hU⟩

end MultipartiteSimulation

section ConcreteWitnesses

/-- **Counterexample showing measurement non-simulability for $N = 3$**: on the tripartite qubit
space `MultiTensor (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 2))`, the Schmidt-decomposable normalized
state `ψ = (3/5) |000⟩ + (4/5) |111⟩` and the projective rank-1 measurement `{|v₊⟩⟨v₊|, |v₋⟩⟨v₋|}`
of Bob fail to be simulable by Alice and local unitaries. -/
theorem multipartite_measurement_non_simulable_counterexample :
    ∃ (ψ : MultiTensor (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 2)))
      (B : Fin 2 → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))),
      QuantumInformation.IsNormalizedState ψ ∧
      IsSchmidtDecomposable ψ ∧
      IsCompleteMeasurement B ∧
      ¬ ∃ (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
          (U : ∀ _ : Fin 3, EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)),
        localMultiOp (1 : Fin 3) (B 0) ψ =
          factorMultiUnitary U (localMultiOp (0 : Fin 3) A ψ) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let H : Fin 3 → Type := fun _ ↦ E
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let c : ℝ := 1 / Real.sqrt 2
  have hc_sq : c ^ 2 = 1 / 2 := by
    simp only [c, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let v0 : E := (c : ℂ) • e 0 + (c : ℂ) • e 1
  let v1 : E := (c : ℂ) • e 0 - (c : ℂ) • e 1
  let lam : Fin 2 → ℝ := ![3 / 5, 4 / 5]
  let u : ∀ m : Fin 3, Fin 2 → H m := fun _ l ↦ e l
  let ψ : MultiTensor H := ∑ l : Fin 2, (lam l : ℂ) • pureMultiTensor (fun m ↦ u m l)
  let B : Fin 2 → (E →ₗ[ℂ] E) := fun j ↦ match j with
    | 0 => (InnerProductSpace.rankOne ℂ v0 v0).toLinearMap
    | 1 => (InnerProductSpace.rankOne ℂ v1 v1).toLinearMap
  have hc2_c : (c : ℂ) * (c : ℂ) = 1 / 2 := by
    have hcr : c * c = 1 / 2 := by simpa [sq] using hc_sq
    simpa [Complex.ofReal_mul] using congrArg (fun x : ℝ ↦ (x : ℂ)) hcr
  have hv_orth : ⟪v0, v1⟫_ℂ = 0 ∧ ⟪v0, v0⟫_ℂ = 1 ∧ ⟪v1, v1⟫_ℂ = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [v0, v1, inner_add_left, inner_sub_right, inner_smul_left,
        inner_smul_right, orthonormal_iff_ite.mp e.orthonormal, Complex.conj_ofReal,
        Fin.reduceEq, ↓reduceIte]
      ring
    · simp only [v0, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal, Complex.conj_ofReal]
      norm_num
      linear_combination (2 : ℂ) * hc2_c
    · simp only [v1, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal, Complex.conj_ofReal]
      norm_num
      linear_combination (2 : ℂ) * hc2_c
  have hnorm : QuantumInformation.IsNormalizedState ψ := by
    have hinner : ⟪ψ, ψ⟫_ℂ = 1 := by
      simp only [ψ, Fin.sum_univ_two, lam, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, inner_pureMultiTensor (by omega : 1 ≤ 3), u, Fin.prod_univ_three,
        orthonormal_iff_ite.mp e.orthonormal, Complex.conj_ofReal]
      norm_num
    have hnorm2 : (‖ψ‖ ^ 2 : ℂ) = 1 :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ).symm.trans hinner
    have hnorm2_r : ‖ψ‖ ^ 2 = 1 := by exact_mod_cast hnorm2
    rw [QuantumInformation.isNormalizedState_iff, ← Real.sqrt_sq (norm_nonneg ψ), hnorm2_r,
      Real.sqrt_one]
  have hschmidt : IsSchmidtDecomposable ψ :=
    (isSchmidtDecomposable_iff ψ).mpr
      ⟨2, lam, u, fun l ↦ by fin_cases l <;> norm_num [lam], fun _ ↦ e.orthonormal, rfl⟩
  have h_v0_i (i : Fin 2) : ⟪v0, e i⟫_ℂ = (c : ℂ) := by
    dsimp only [v0]
    simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal]
    fin_cases i
    · change (c : ℂ) * ⟪e 0, e 0⟫_ℂ + (c : ℂ) * ⟪e 1, e 0⟫_ℂ = (c : ℂ)
      rw [orthonormal_iff_ite.mp e.orthonormal 0 0, orthonormal_iff_ite.mp e.orthonormal 1 0]
      simp
    · change (c : ℂ) * ⟪e 0, e 1⟫_ℂ + (c : ℂ) * ⟪e 1, e 1⟫_ℂ = (c : ℂ)
      rw [orthonormal_iff_ite.mp e.orthonormal 0 1, orthonormal_iff_ite.mp e.orthonormal 1 1]
      simp
  have h_v1_0 : ⟪v1, e 0⟫_ℂ = (c : ℂ) := by
    dsimp only [v1]
    simp only [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    rw [orthonormal_iff_ite.mp e.orthonormal 0 0, orthonormal_iff_ite.mp e.orthonormal 1 0]
    simp
  have h_v1_1 : ⟪v1, e 1⟫_ℂ = -(c : ℂ) := by
    dsimp only [v1]
    simp only [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
    rw [orthonormal_iff_ite.mp e.orthonormal 0 1, orthonormal_iff_ite.mp e.orthonormal 1 1]
    simp
  have hcomp : IsCompleteMeasurement B := by
    rw [isCompleteMeasurement_iff, Fin.sum_univ_two]
    apply e.toBasis.ext
    intro i
    have hadj (w : E) :
        LinearMap.adjoint (InnerProductSpace.rankOne ℂ w w : E →ₗ[ℂ] E) =
          (InnerProductSpace.rankOne ℂ w w : E →ₗ[ℂ] E) := adjoint_rankOne_linearMap w w
    change (LinearMap.adjoint (B 0) ∘ₗ B 0 + LinearMap.adjoint (B 1) ∘ₗ B 1) (e i) =
      (1 : E →ₗ[ℂ] E) (e i)
    simp only [B, LinearMap.add_apply, LinearMap.comp_apply, hadj,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    have hv0_ei : ⟪v0, e i⟫_ℂ = (c : ℂ) := h_v0_i i
    rw [hv0_ei, one_apply_eq_self]
    fin_cases i
    · change ⟪v0, (c : ℂ) • v0⟫_ℂ • v0 + ⟪v1, ⟪v1, e 0⟫_ℂ • v1⟫_ℂ • v1 = e 0
      rw [h_v1_0, inner_smul_right, inner_smul_right, hv_orth.2.1, hv_orth.2.2, mul_one]
      dsimp only [v0, v1]
      simp only [smul_add, smul_sub, smul_smul, hc2_c]
      module
    · change ⟪v0, (c : ℂ) • v0⟫_ℂ • v0 + ⟪v1, ⟪v1, e 1⟫_ℂ • v1⟫_ℂ • v1 = e 1
      rw [h_v1_1, inner_smul_right, inner_smul_right, hv_orth.2.1, hv_orth.2.2, mul_one, mul_one]
      dsimp only [v0, v1]
      simp only [smul_add, smul_sub, smul_smul, neg_mul, hc2_c]
      module
  refine ⟨ψ, B, hnorm, hschmidt, hcomp, ?_⟩
  rw [multipartite_localOp_simulable_iff (H := H) (by omega : 3 ≤ 3) (by decide : (0 : Fin 3) ≠ 1)
    lam (fun l ↦ by fin_cases l <;> norm_num [lam]) u (fun _ ↦ e.orthonormal) (B 0) rfl]
  intro horth
  have h01 := horth (by decide : (0 : Fin 2) ≠ 1)
  have hv0_0 : ⟪v0, u 1 0⟫_ℂ = (c : ℂ) := h_v0_i 0
  have hv0_1 : ⟪v0, u 1 1⟫_ℂ = (c : ℂ) := h_v0_i 1
  simp only [B, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, hv0_0, hv0_1,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, hv_orth.2.1, mul_one] at h01
  rw [hc2_c] at h01
  norm_num at h01

/-- **Positive non-vacuity witness for $N = 3$**: on the heterogeneous tripartite system
`MultiTensor (fun m : Fin 3 ↦ EuclideanSpace ℂ (Fin (m.1 + 2)))` (`ℂ²` on site `0`, `ℂ³` on site
`1`, and `ℂ⁴` on site `2`), there exists a normalized entangled Schmidt-decomposable state `ψ` of
Schmidt rank `2` with distinct positive Schmidt coefficients and a nontrivial complete measurement
`M` at Bob's site `1` (`M 0 ≠ 0`, `M 1 ≠ 0`, `M 0 ≠ 1`) simulated by a complete measurement `L` at
Alice's site `0` and local unitaries `U`. -/
theorem exists_multipartite_measurement_simulation_witness :
    let H : Fin 3 → Type := fun m ↦ EuclideanSpace ℂ (Fin (m.1 + 2))
    ∃ (ψ : MultiTensor H) (lam : Fin 2 → ℝ) (u : ∀ m, Fin 2 → H m)
      (M : Fin 2 → (H 1 →ₗ[ℂ] H 1)) (L : Fin 2 → (H 0 →ₗ[ℂ] H 0))
      (U : Fin 2 → ∀ m, H m ≃ₗᵢ[ℂ] H m),
      QuantumInformation.IsNormalizedState ψ ∧
      (∀ l, 0 < lam l) ∧ lam 0 ≠ lam 1 ∧
      (∀ m, Orthonormal ℂ (u m)) ∧
      ψ = ∑ l : Fin 2, (lam l : ℂ) • pureMultiTensor (fun m ↦ u m l) ∧
      IsSchmidtDecomposable ψ ∧
      M 0 ≠ 0 ∧ M 1 ≠ 0 ∧ M 0 ≠ 1 ∧
      IsCompleteMeasurement M ∧
      IsCompleteMeasurement L ∧
      (∀ j, localMultiOp (1 : Fin 3) (M j) ψ =
        factorMultiUnitary (U j) (localMultiOp (0 : Fin 3) (L j) ψ)) := by
  dsimp only
  let H : Fin 3 → Type := fun m ↦ EuclideanSpace ℂ (Fin (m.1 + 2))
  let eb (m : Fin 3) := EuclideanSpace.basisFun (Fin (m.1 + 2)) ℂ
  let lam : Fin 2 → ℝ := ![3 / 5, 4 / 5]
  let u : ∀ m : Fin 3, Fin 2 → H m := fun m l ↦ eb m ⟨l.1, by omega⟩
  have hu : ∀ m : Fin 3, Orthonormal ℂ (u m) := fun m ↦
    (eb m).orthonormal.comp _ fun a b hab ↦
      Fin.ext (by simpa using congrArg Fin.val hab)
  let ψ : MultiTensor H := ∑ l : Fin 2, (lam l : ℂ) • pureMultiTensor (fun m ↦ u m l)
  let eB : OrthonormalBasis (Fin 3) ℂ (H 1) := eb 1
  let M : Fin 2 → (H 1 →ₗ[ℂ] H 1) := fun j ↦ match j with
    | 0 => (InnerProductSpace.rankOne ℂ (eB 1) (eB 0)).toLinearMap +
            (InnerProductSpace.rankOne ℂ (eB 2) (eB 2)).toLinearMap
    | 1 => (InnerProductSpace.rankOne ℂ (eB 0) (eB 1)).toLinearMap
  have hnorm : QuantumInformation.IsNormalizedState ψ := by
    have hinner : ⟪ψ, ψ⟫_ℂ = 1 := by
      simp only [ψ, Fin.sum_univ_two, lam, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, inner_pureMultiTensor (by omega : 1 ≤ 3), Fin.prod_univ_three,
        orthonormal_iff_ite.mp (hu 0), orthonormal_iff_ite.mp (hu 1),
        orthonormal_iff_ite.mp (hu 2), Complex.conj_ofReal]
      norm_num
    have hnorm2 : (‖ψ‖ ^ 2 : ℂ) = 1 :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ).symm.trans hinner
    have hnorm2_r : ‖ψ‖ ^ 2 = 1 := by exact_mod_cast hnorm2
    rw [QuantumInformation.isNormalizedState_iff, ← Real.sqrt_sq (norm_nonneg ψ), hnorm2_r,
      Real.sqrt_one]
  have hlam : ∀ l, 0 < lam l := fun l ↦ by fin_cases l <;> norm_num [lam]
  have hlam_ne : lam 0 ≠ lam 1 := by norm_num [lam]
  have hschmidt : IsSchmidtDecomposable ψ :=
    (isSchmidtDecomposable_iff ψ).mpr ⟨2, lam, u, hlam, hu, rfl⟩
  have hM0_ne0 : M 0 ≠ 0 := by
    intro h0
    have h := congrArg (fun T : H 1 →ₗ[ℂ] H 1 ↦ ⟪eB 1, T (eB 0)⟫_ℂ) h0
    simp [M, orthonormal_iff_ite.mp eB.orthonormal] at h
  have hM1_ne0 : M 1 ≠ 0 := by
    intro h0
    have h := congrArg (fun T : H 1 →ₗ[ℂ] H 1 ↦ ⟪eB 0, T (eB 1)⟫_ℂ) h0
    simp [M] at h
  have hM0_ne1 : M 0 ≠ 1 := by
    intro h1
    have h := congrArg (fun T : H 1 →ₗ[ℂ] H 1 ↦ ⟪eB 0, T (eB 0)⟫_ℂ) h1
    change ⟪eB 0, M 0 (eB 0)⟫_ℂ = ⟪eB 0, eB 0⟫_ℂ at h
    simp [M, orthonormal_iff_ite.mp eB.orthonormal] at h
  have hM_comp : IsCompleteMeasurement M := by
    rw [isCompleteMeasurement_iff, Fin.sum_univ_two]
    apply eB.toBasis.ext
    intro i
    have hadj (x y : H 1) :
        LinearMap.adjoint (InnerProductSpace.rankOne ℂ x y : H 1 →ₗ[ℂ] H 1) =
          (InnerProductSpace.rankOne ℂ y x : H 1 →ₗ[ℂ] H 1) := adjoint_rankOne_linearMap x y
    change (LinearMap.adjoint (M 0) ∘ₗ M 0 + LinearMap.adjoint (M 1) ∘ₗ M 1) (eB i) =
      (1 : H 1 →ₗ[ℂ] H 1) (eB i)
    fin_cases i <;>
      simp [M, hadj, orthonormal_iff_ite.mp eB.orthonormal]
  have hM_orth : ∀ j ⦃l₁ l₂ : Fin 2⦄, l₁ ≠ l₂ → ⟪M j (u 1 l₁), M j (u 1 l₂)⟫_ℂ = 0 := by
    intro j l₁ l₂ hne
    fin_cases j <;> fin_cases l₁ <;> fin_cases l₂ <;>
      simp_all [M, u, eB, orthonormal_iff_ite.mp (eb 1).orthonormal]
  obtain ⟨L, U, hL_comp, hsim⟩ :=
    multipartite_complete_measurement_simulation (H := H) (by omega : 3 ≤ 3)
      (by decide : (0 : Fin 3) ≠ 1) lam u hu M hM_comp hM_orth rfl
  exact ⟨ψ, lam, u, M, L, U, hnorm, hlam, hlam_ne, hu, rfl, hschmidt,
    hM0_ne0, hM1_ne0, hM0_ne1, hM_comp, hL_comp, hsim⟩

end ConcreteWitnesses

end Papers.arxiv_2411_10710
