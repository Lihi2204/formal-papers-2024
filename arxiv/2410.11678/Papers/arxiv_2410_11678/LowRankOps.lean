module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v1), https://arxiv.org/abs/2410.11678, DOI:
   https://doi.org/10.1007/JHEP10(2025)058. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11678.SubrepKernels

/-!
# Low-Rank Differential Operators and the $(2,1)$ Hook Subrepresentation

This module formalizes the ten $\mathrm{SO}(d)$-irreducible low-rank Gauss-law differential
operators of Section 4.3 (`Table 2` / `\label{table:low_rank}`) and the $(2,1)$ hook
subrepresentation of Erica Bertolini and Hyungrok Kim, *"Strings as Hyper-Fractons"*
(`arXiv:2410.11678v1`), proved under standard Lean axioms:

* `Papers.arxiv_2410_11678.lowRankOp_scalarGrad`, `lowRankOp_scalarLaplacian`,
  `lowRankOp_scalarTracelessHessian`, `lowRankOp_vectorDiv`, `lowRankOp_vectorCurl`,
  `lowRankOp_vectorTracelessSym`, `lowRankOp_vectorLaplacian`, `lowRankOp_vectorTracelessDiv`,
  `lowRankOp_vectorTracelessSym2`, and `lowRankOp_vectorHook`: all ten $\mathrm{SO}(d)$-irreducible
  Gauss-law differential operators with at most two spatial derivatives and electric field rank at
  most one.
* `Papers.arxiv_2410_11678.hookProjector`, `irrepHookTensor`,
  `hookProjector_mem_irrepHookTensor`, `lowRankOp_vectorHook_isIrrepHook`, and
  `irrepHookTensor_eq_bot_of_le_two`: the $(2,1)$ hook subrepresentation
  $\square^{\wedge 2}\vee\square \le \square^{\otimes 3}$, its projector
  $Y_{\square^{\wedge 2}\vee\square}$, and sharpness of the dimension threshold $d \ge 3$
  ($\square^{\wedge 2}\vee\square = 0$ for $d \le 2$).
* `Papers.arxiv_2410_11678.tracelessSym2_mem_tracelessSymTensor`,
  `antisymmetrize2_mem_altTensor`, and `lowRankOp_*_mem`: target-subrepresentation membership
  lemmas for the tensor-valued low-rank operators.

## Source correspondence

* Section 4.3 (`forme-frattoniche2.tex`, lines 432–469): definition of the ten irreducible
  low-rank Gauss-law operators and
  the $(2,1)$ hook subrepresentation.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. Low-rank differential operators (`Table 2`) and the $(2,1)$ hook subrepresentation -/

/-- Scalar gradient Gauss-law operator $\partial^i E = \rho^i$. -/
noncomputable def lowRankOp_scalarGrad (d : ℕ) (E : Space d → ℝ) (x : Space d) (i : Fin d) : ℝ :=
  partialDeriv d i E x

@[simp]
theorem lowRankOp_scalarGrad_apply (d : ℕ) (E : Space d → ℝ) (x : Space d) (i : Fin d) :
    lowRankOp_scalarGrad d E x i = partialDeriv d i E x := by
  unfold lowRankOp_scalarGrad; rfl

/-- Scalar Laplacian Gauss-law operator $\Delta E = \rho$. -/
noncomputable def lowRankOp_scalarLaplacian (d : ℕ) (E : Space d → ℝ) (x : Space d) : ℝ :=
  laplacianField d E x

@[simp]
theorem lowRankOp_scalarLaplacian_apply (d : ℕ) (E : Space d → ℝ) (x : Space d) :
    lowRankOp_scalarLaplacian d E x = laplacianField d E x := by
  unfold lowRankOp_scalarLaplacian; rfl

/-- Scalar traceless-Hessian Gauss-law operator
$\partial^{\langle i}\partial^{j\rangle} E = \rho^{ij}$. -/
noncomputable def lowRankOp_scalarTracelessHessian (d : ℕ) (E : Space d → ℝ) (x : Space d) :
    Tensor d 2 :=
  tracelessSym2 d (fun idx ↦ partialDeriv d (idx 0) (partialDeriv d (idx 1) E) x)

@[simp]
theorem lowRankOp_scalarTracelessHessian_apply (d : ℕ) (E : Space d → ℝ) (x : Space d)
    (idx : Fin 2 → Fin d) :
    lowRankOp_scalarTracelessHessian d E x idx =
      tracelessSym2 d (fun p ↦ partialDeriv d (p 0) (partialDeriv d (p 1) E) x) idx := by
  unfold lowRankOp_scalarTracelessHessian; rfl

/-- Vector divergence (Maxwell) Gauss-law operator $\partial_i E^i = \rho$. -/
noncomputable def lowRankOp_vectorDiv (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, partialDeriv d i (fun y ↦ E y i) x

@[simp]
theorem lowRankOp_vectorDiv_apply (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d) :
    lowRankOp_vectorDiv d E x = ∑ i : Fin d, partialDeriv d i (fun y ↦ E y i) x := by
  unfold lowRankOp_vectorDiv; rfl

/-- Vector exterior-derivative (curl) Gauss-law operator $\partial^{[i} E^{j]} = \rho^{ij}$. -/
noncomputable def lowRankOp_vectorCurl (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d) :
    Tensor d 2 :=
  antisymmetrize2 d (fun idx ↦ partialDeriv d (idx 0) (fun y ↦ E y (idx 1)) x)

@[simp]
theorem lowRankOp_vectorCurl_apply (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d)
    (idx : Fin 2 → Fin d) :
    lowRankOp_vectorCurl d E x idx =
      antisymmetrize2 d (fun p ↦ partialDeriv d (p 0) (fun y ↦ E y (p 1)) x) idx := by
  unfold lowRankOp_vectorCurl; rfl

/-- Vector traceless-symmetric-gradient Gauss-law operator
$\partial^{\langle i} E^{j\rangle} = \rho^{ij}$. -/
noncomputable def lowRankOp_vectorTracelessSym (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d) :
    Tensor d 2 :=
  tracelessSym2 d (fun idx ↦ partialDeriv d (idx 0) (fun y ↦ E y (idx 1)) x)

@[simp]
theorem lowRankOp_vectorTracelessSym_apply (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d)
    (idx : Fin 2 → Fin d) :
    lowRankOp_vectorTracelessSym d E x idx =
      tracelessSym2 d (fun p ↦ partialDeriv d (p 0) (fun y ↦ E y (p 1)) x) idx := by
  unfold lowRankOp_vectorTracelessSym; rfl

/-- Vector Laplacian Gauss-law operator $\Delta E^i = \rho^i$. -/
noncomputable def lowRankOp_vectorLaplacian (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d)
    (i : Fin d) : ℝ :=
  laplacianField d (fun y ↦ E y i) x

@[simp]
theorem lowRankOp_vectorLaplacian_apply (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d)
    (i : Fin d) :
    lowRankOp_vectorLaplacian d E x i = laplacianField d (fun y ↦ E y i) x := by
  unfold lowRankOp_vectorLaplacian; rfl

/-- Vector contracted traceless-Hessian Gauss-law operator
$\partial^{\langle i}\partial^{j\rangle} E_j = \rho^i$. -/
noncomputable def lowRankOp_vectorTracelessDiv (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d)
    (i : Fin d) : ℝ :=
  ∑ j : Fin d,
    (tracelessSym2 d
      (fun idx ↦ partialDeriv d (idx 0) (partialDeriv d (idx 1) (fun y ↦ E y j)) x)) ![i, j]

@[simp]
theorem lowRankOp_vectorTracelessDiv_apply (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d)
    (i : Fin d) :
    lowRankOp_vectorTracelessDiv d E x i =
      ∑ j : Fin d,
        (tracelessSym2 d
          (fun idx ↦ partialDeriv d (idx 0) (partialDeriv d (idx 1) (fun y ↦ E y j)) x))
          ![i, j] := by
  unfold lowRankOp_vectorTracelessDiv; rfl

/-- Rank-3 totally traceless symmetric second-gradient Gauss-law operator
$\partial^{\langle i}\partial^j E^{k\rangle} = \rho^{ijk}$. -/
noncomputable def lowRankOp_vectorTracelessSym2 (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d) :
    Tensor d 3 :=
  tracelessSym3 d
    (fun idx ↦ partialDeriv d (idx 0) (partialDeriv d (idx 1) (fun y ↦ E y (idx 2))) x)

@[simp]
theorem lowRankOp_vectorTracelessSym2_apply (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d)
    (idx : Fin 3 → Fin d) :
    lowRankOp_vectorTracelessSym2 d E x idx =
      tracelessSym3 d
        (fun p ↦ partialDeriv d (p 0) (partialDeriv d (p 1) (fun y ↦ E y (p 2))) x) idx := by
  unfold lowRankOp_vectorTracelessSym2; rfl

/-- Linear projector $Y_{\square^{\wedge 2}\vee\square} : \square^{\otimes 3} \to
\square^{\wedge 2} \vee \square$ onto the $\mathrm{SO}(d)$-irreducible $(2,1)$ hook
subrepresentation (symmetric in the first two indices, satisfying the cyclic Jacobi/hook identity,
and metric-traceless on all three index pairs). -/
noncomputable def hookProjector (d : ℕ) : Tensor d 3 →ₗ[ℝ] Tensor d 3 where
  toFun T :=
    let H : Tensor d 3 := fun idx ↦
      tracelessSym2 d (fun p ↦ T ![p 0, p 1, idx 2]) ![idx 0, idx 1]
    let v : Fin d → ℝ := fun k ↦ ∑ a : Fin d, H ![a, k, a]
    fun idx ↦
      (1 / 3 : ℝ) *
        (2 * H ![idx 0, idx 1, idx 2] - H ![idx 1, idx 2, idx 0] - H ![idx 2, idx 0, idx 1]) +
      (1 / (3 * ((d : ℝ) - 1))) *
        ((if idx 0 = idx 1 then 2 * v (idx 2) else 0) -
         (if idx 1 = idx 2 then v (idx 0) else 0) -
         (if idx 2 = idx 0 then v (idx 1) else 0))
  map_add' T₁ T₂ := by
    ext idx
    have hH : ∀ a b c : Fin d,
        tracelessSym2 d (fun p ↦ T₁ ![p 0, p 1, c] + T₂ ![p 0, p 1, c]) ![a, b] =
          tracelessSym2 d (fun p ↦ T₁ ![p 0, p 1, c]) ![a, b] +
            tracelessSym2 d (fun p ↦ T₂ ![p 0, p 1, c]) ![a, b] := fun a b c ↦ by
      change tracelessSym2 d ((fun p ↦ T₁ ![p 0, p 1, c]) + (fun p ↦ T₂ ![p 0, p 1, c]))
        ![a, b] = _
      rw [map_add, Pi.add_apply]
    dsimp only [Pi.add_apply]
    simp_rw [hH, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' c T := by
    ext idx
    have hH : ∀ a b k : Fin d,
        tracelessSym2 d (fun p ↦ c * T ![p 0, p 1, k]) ![a, b] =
          c * tracelessSym2 d (fun p ↦ T ![p 0, p 1, k]) ![a, b] := fun a b k ↦ by
      change tracelessSym2 d (c • (fun p ↦ T ![p 0, p 1, k])) ![a, b] = _
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [hH, ← Finset.mul_sum]
    split_ifs <;> ring

@[simp]
theorem hookProjector_apply (d : ℕ) (T : Tensor d 3) (idx : Fin 3 → Fin d) :
    hookProjector d T idx =
      let H : Tensor d 3 := fun q ↦
        tracelessSym2 d (fun p ↦ T ![p 0, p 1, q 2]) ![q 0, q 1]
      let v : Fin d → ℝ := fun k ↦ ∑ a : Fin d, H ![a, k, a]
      (1 / 3 : ℝ) *
        (2 * H ![idx 0, idx 1, idx 2] - H ![idx 1, idx 2, idx 0] - H ![idx 2, idx 0, idx 1]) +
      (1 / (3 * ((d : ℝ) - 1))) *
        ((if idx 0 = idx 1 then 2 * v (idx 2) else 0) -
         (if idx 1 = idx 2 then v (idx 0) else 0) -
         (if idx 2 = idx 0 then v (idx 1) else 0)) := by
  unfold hookProjector; rfl

/-- Hook-projected second-gradient Gauss-law operator
$(Y_{\square^{\wedge 2}\vee\square})^{ijk}_{i'j'k'}
\partial^{\langle i'}\partial^{j'\rangle} E^{k'} = \rho^{ijk}$. -/
noncomputable def lowRankOp_vectorHook (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d) :
    Tensor d 3 :=
  hookProjector d
    (fun idx ↦ partialDeriv d (idx 0) (partialDeriv d (idx 1) (fun y ↦ E y (idx 2))) x)

@[simp]
theorem lowRankOp_vectorHook_apply (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d)
    (idx : Fin 3 → Fin d) :
    lowRankOp_vectorHook d E x idx =
      let H : Tensor d 3 := fun q ↦
        tracelessSym2 d
          (fun p ↦ partialDeriv d (p 0) (partialDeriv d (p 1) (fun y ↦ E y (q 2))) x)
          ![q 0, q 1]
      let v : Fin d → ℝ := fun k ↦ ∑ a : Fin d, H ![a, k, a]
      (1 / 3 : ℝ) *
        (2 * H ![idx 0, idx 1, idx 2] - H ![idx 1, idx 2, idx 0] - H ![idx 2, idx 0, idx 1]) +
      (1 / (3 * ((d : ℝ) - 1))) *
        ((if idx 0 = idx 1 then 2 * v (idx 2) else 0) -
         (if idx 1 = idx 2 then v (idx 0) else 0) -
         (if idx 2 = idx 0 then v (idx 1) else 0)) := by
  unfold lowRankOp_vectorHook hookProjector; rfl

/-- Submodule $\square^{\wedge 2} \vee \square \le \square^{\otimes 3}$ of totally traceless
rank-$3$ tensors of $(2,1)$ hook symmetry (symmetric in the first two indices, satisfying the
cyclic hook identity $T^{ijk} + T^{jki} + T^{kij} = 0$, and metric-traceless on all three index
pairs). -/
def irrepHookTensor (d : ℕ) : Submodule ℝ (Tensor d 3) where
  carrier :=
    {T | (∀ i j k : Fin d, T ![i, j, k] = T ![j, i, k]) ∧
      (∀ i j k : Fin d, T ![i, j, k] + T ![j, k, i] + T ![k, i, j] = 0) ∧
      (∀ k : Fin d, ∑ a : Fin d, T ![a, a, k] = 0) ∧
      (∀ j : Fin d, ∑ a : Fin d, T ![a, j, a] = 0) ∧
      (∀ i : Fin d, ∑ a : Fin d, T ![i, a, a] = 0)}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' {T₁ T₂} h₁ h₂ := by
    rcases h₁ with ⟨hs₁, hc₁, h01_₁, h02_₁, h12_₁⟩
    rcases h₂ with ⟨hs₂, hc₂, h01_₂, h02_₂, h12_₂⟩
    refine ⟨fun i j k ↦ by simp [hs₁ i j k, hs₂ i j k],
      fun i j k ↦ by dsimp only [Pi.add_apply]; linarith [hc₁ i j k, hc₂ i j k],
      fun k ↦ by simp [Finset.sum_add_distrib, h01_₁ k, h01_₂ k],
      fun j ↦ by simp [Finset.sum_add_distrib, h02_₁ j, h02_₂ j],
      fun i ↦ by simp [Finset.sum_add_distrib, h12_₁ i, h12_₂ i]⟩
  smul_mem' c {T} h := by
    rcases h with ⟨hs, hc, h01, h02, h12⟩
    refine ⟨fun i j k ↦ by simp [hs i j k], fun i j k ↦ ?_,
      fun k ↦ by simp [← Finset.mul_sum, h01 k],
      fun j ↦ by simp [← Finset.mul_sum, h02 j],
      fun i ↦ by simp [← Finset.mul_sum, h12 i]⟩
    dsimp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * hc i j k

@[simp]
theorem mem_irrepHookTensor_iff {d : ℕ} {T : Tensor d 3} :
    T ∈ irrepHookTensor d ↔
      (∀ i j k : Fin d, T ![i, j, k] = T ![j, i, k]) ∧
      (∀ i j k : Fin d, T ![i, j, k] + T ![j, k, i] + T ![k, i, j] = 0) ∧
      (∀ k : Fin d, ∑ a : Fin d, T ![a, a, k] = 0) ∧
      (∀ j : Fin d, ∑ a : Fin d, T ![a, j, a] = 0) ∧
      (∀ i : Fin d, ∑ a : Fin d, T ![i, a, a] = 0) := by
  unfold irrepHookTensor; rfl

private theorem hookProjector_isIrrepHook {d : ℕ} (hd : 2 ≤ d) (T : Tensor d 3) :
    (∀ i j k : Fin d, hookProjector d T ![i, j, k] = hookProjector d T ![j, i, k]) ∧
    (∀ i j k : Fin d,
      hookProjector d T ![i, j, k] + hookProjector d T ![j, k, i] +
        hookProjector d T ![k, i, j] = 0) ∧
    (∀ k : Fin d, ∑ a : Fin d, hookProjector d T ![a, a, k] = 0) ∧
    (∀ j : Fin d, ∑ a : Fin d, hookProjector d T ![a, j, a] = 0) ∧
    (∀ i : Fin d, ∑ a : Fin d, hookProjector d T ![i, a, a] = 0) := by
  have : NeZero d := ⟨by omega⟩
  set H : Tensor d 3 := fun q ↦ tracelessSym2 d (fun p ↦ T ![p 0, p 1, q 2]) ![q 0, q 1]
  set v : Fin d → ℝ := fun k ↦ ∑ a : Fin d, H ![a, k, a]
  have hH_sym : ∀ u w k : Fin d, H ![u, w, k] = H ![w, u, k] := by
    intro u w k
    simp only [H, tracelessSym2_apply, symmetrize_rank2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    by_cases huw : u = w
    · subst huw; rfl
    · simp only [huw, Ne.symm huw, ↓reduceIte]; ring
  have hH_tr : ∀ k : Fin d, ∑ a : Fin d, H ![a, a, k] = 0 := by
    intro k
    have hmem := (mem_tracelessSymTensor_add_two_iff.1
      (tracelessSym2_mem (fun p ↦ T ![p 0, p 1, k]))).2
    have h0 := congrFun hmem Fin.elim0
    simp only [traceContract_apply, Pi.zero_apply] at h0
    have hcons : ∀ a : Fin d, (Fin.cons a (Fin.cons a Fin.elim0) : Fin 2 → Fin d) = ![a, a] := by
      intro a; ext r; fin_cases r <;> rfl
    simpa only [H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hcons] using h0
  have hv_alt : ∀ k : Fin d, ∑ a : Fin d, H ![k, a, a] = v k :=
    fun k ↦ Finset.sum_congr rfl fun a _ ↦ hH_sym k a a
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsym : ∀ i j k : Fin d, hookProjector d T ![i, j, k] = hookProjector d T ![j, i, k] := by
    intro i j k
    simp only [hookProjector_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    change (1 / 3 : ℝ) * (2 * H ![i, j, k] - H ![j, k, i] - H ![k, i, j]) +
        (1 / (3 * ((d : ℝ) - 1))) * ((if i = j then 2 * v k else 0) -
          (if j = k then v i else 0) - (if k = i then v j else 0)) =
      (1 / 3 : ℝ) * (2 * H ![j, i, k] - H ![i, k, j] - H ![k, j, i]) +
        (1 / (3 * ((d : ℝ) - 1))) * ((if j = i then 2 * v k else 0) -
          (if i = k then v j else 0) - (if k = j then v i else 0))
    rw [hH_sym j i k, hH_sym i k j, hH_sym k j i]
    have e1 : (if j = i then 2 * v k else 0) = (if i = j then 2 * v k else 0) := by
      simp only [eq_comm]
    have e2 : (if i = k then v j else 0) = (if k = i then v j else 0) := by simp only [eq_comm]
    have e3 : (if k = j then v i else 0) = (if j = k then v i else 0) := by simp only [eq_comm]
    rw [e1, e2, e3]; ring
  have hcyc : ∀ i j k : Fin d,
      hookProjector d T ![i, j, k] + hookProjector d T ![j, k, i] +
        hookProjector d T ![k, i, j] = 0 := by
    intro i j k
    simp only [hookProjector_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    change
      ((1 / 3 : ℝ) * (2 * H ![i, j, k] - H ![j, k, i] - H ![k, i, j]) +
        (1 / (3 * ((d : ℝ) - 1))) * ((if i = j then 2 * v k else 0) -
          (if j = k then v i else 0) - (if k = i then v j else 0))) +
      ((1 / 3 : ℝ) * (2 * H ![j, k, i] - H ![k, i, j] - H ![i, j, k]) +
        (1 / (3 * ((d : ℝ) - 1))) * ((if j = k then 2 * v i else 0) -
          (if k = i then v j else 0) - (if i = j then v k else 0))) +
      ((1 / 3 : ℝ) * (2 * H ![k, i, j] - H ![i, j, k] - H ![j, k, i]) +
        (1 / (3 * ((d : ℝ) - 1))) * ((if k = i then 2 * v j else 0) -
          (if i = j then v k else 0) - (if j = k then v i else 0))) = 0
    split_ifs <;> ring
  have htr01 : ∀ k : Fin d, ∑ a : Fin d, hookProjector d T ![a, a, k] = 0 := by
    intro k
    have hterm : ∀ a : Fin d,
        hookProjector d T ![a, a, k] =
          (1 / 3 : ℝ) * (2 * H ![a, a, k] - H ![a, k, a] - H ![k, a, a]) +
            (1 / (3 * ((d : ℝ) - 1))) *
              (2 * v k - (if a = k then v a else 0) - (if k = a then v a else 0)) := fun a ↦ by
      simp only [hookProjector_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h2H : (∑ a : Fin d, 2 * H ![a, a, k]) = 2 * ∑ a : Fin d, H ![a, a, k] :=
      (Finset.mul_sum _ _ _).symm
    have htr_v : (∑ a : Fin d, H ![a, k, a]) = v k := rfl
    rw [h2H, hH_tr k, htr_v, hv_alt k, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp [hd1]; ring
  have htr02 : ∀ j : Fin d, ∑ a : Fin d, hookProjector d T ![a, j, a] = 0 := by
    intro j
    have hterm : ∀ a : Fin d,
        hookProjector d T ![a, j, a] =
          (1 / 3 : ℝ) * (2 * H ![a, j, a] - H ![j, a, a] - H ![a, a, j]) +
            (1 / (3 * ((d : ℝ) - 1))) *
              ((if a = j then 2 * v a else 0) - (if j = a then v a else 0) - v j) := fun a ↦ by
      simp only [hookProjector_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h2v : (∑ a : Fin d, 2 * H ![a, j, a]) = 2 * v j := (Finset.mul_sum _ _ _).symm
    rw [h2v, hv_alt j, hH_tr j, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp [hd1]; ring
  refine ⟨hsym, hcyc, htr01, htr02, fun i ↦ ?_⟩
  simp_rw [hsym i _ _]
  exact htr02 i

/-- For every spatial dimension $d$, `hookProjector d T` lies in `irrepHookTensor d`. -/
theorem hookProjector_mem_irrepHookTensor (d : ℕ) (T : Tensor d 3) :
    hookProjector d T ∈ irrepHookTensor d := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with rfl | rfl | hd
  · rw [mem_irrepHookTensor_iff]
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun k ↦ Fin.elim0 k,
      fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
  · have hzero : hookProjector 1 T = 0 := by
      have hH0 : ∀ a b c : Fin 1,
          tracelessSym2 1 (fun p ↦ T ![p 0, p 1, c]) ![a, b] = 0 := by
        intro a b c
        have ha : a = 0 := Subsingleton.elim _ _
        have hb : b = 0 := Subsingleton.elim _ _
        rw [ha, hb, tracelessSym2_apply, symmetrize_rank2]
        simp only [↓reduceIte, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        ring
      ext idx
      simp [hookProjector_apply, hH0]
    rw [hzero]
    exact (irrepHookTensor 1).zero_mem
  · exact mem_irrepHookTensor_iff.2 (hookProjector_isIrrepHook hd T)

/-- For $d \ge 2$, `lowRankOp_vectorHook` is symmetric in its first two indices, satisfies the
cyclic hook identity, and is totally traceless on all three index pairs. -/
theorem lowRankOp_vectorHook_isIrrepHook {d : ℕ} (hd : 2 ≤ d)
    (E : Space d → Fin d → ℝ) (x : Space d) :
    (∀ i j k : Fin d,
      lowRankOp_vectorHook d E x ![i, j, k] = lowRankOp_vectorHook d E x ![j, i, k]) ∧
    (∀ i j k : Fin d,
      lowRankOp_vectorHook d E x ![i, j, k] +
        lowRankOp_vectorHook d E x ![j, k, i] +
        lowRankOp_vectorHook d E x ![k, i, j] = 0) ∧
    (∀ k : Fin d, ∑ a : Fin d, lowRankOp_vectorHook d E x ![a, a, k] = 0) ∧
    (∀ j : Fin d, ∑ a : Fin d, lowRankOp_vectorHook d E x ![a, j, a] = 0) ∧
    (∀ i : Fin d, ∑ a : Fin d, lowRankOp_vectorHook d E x ![i, a, a] = 0) :=
  hookProjector_isIrrepHook hd _

/-- **Dimension sharpness for the $(2,1)$ hook representation**: in spatial dimension $d \le 2$,
the traceless hook submodule $\square^{\wedge 2}\vee\square$ (`irrepHookTensor d`) vanishes
identically ($\dim(\square^{\wedge 2}\vee\square) = d(d^2 - 4)/3 = 0$). -/
theorem irrepHookTensor_eq_bot_of_le_two {d : ℕ} (hd : d ≤ 2) :
    irrepHookTensor d = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro T hT
  rcases mem_irrepHookTensor_iff.1 hT with ⟨_, hcyc, htr01, htr02, htr12⟩
  have hdiag : ∀ a : Fin d, T ![a, a, a] = 0 := fun a ↦ by linarith [hcyc a a a]
  ext idx
  have hidx : idx = ![idx 0, idx 1, idx 2] := by ext r; fin_cases r <;> rfl
  rw [hidx, Pi.zero_apply]
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
  · exact Fin.elim0 (idx 0)
  · rw [Subsingleton.elim (idx 0) 0, Subsingleton.elim (idx 1) 0, Subsingleton.elim (idx 2) 0]
    exact hdiag 0
  · have h01 : ∀ k : Fin 2, T ![0, 0, k] + T ![1, 1, k] = 0 :=
      fun k ↦ by simpa [Fin.sum_univ_two] using htr01 k
    have h02 : ∀ j : Fin 2, T ![0, j, 0] + T ![1, j, 1] = 0 :=
      fun j ↦ by simpa [Fin.sum_univ_two] using htr02 j
    have h12 : ∀ i : Fin 2, T ![i, 0, 0] + T ![i, 1, 1] = 0 :=
      fun i ↦ by simpa [Fin.sum_univ_two] using htr12 i
    have hall : ∀ i j k : Fin 2, T ![i, j, k] = 0 := by
      intro i j k
      have hfin : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun r ↦ by fin_cases r <;> simp
      rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl <;>
        rcases hfin k with rfl | rfl <;>
        linarith [hdiag 0, hdiag 1, h01 0, h01 1, h02 0, h02 1, h12 0, h12 1]
    exact hall (idx 0) (idx 1) (idx 2)

/-- For every spatial dimension $d$, `tracelessSym2 d T` lies in `tracelessSymTensor d 2`. -/
theorem tracelessSym2_mem_tracelessSymTensor (d : ℕ) (T : Tensor d 2) :
    tracelessSym2 d T ∈ tracelessSymTensor d 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · convert (tracelessSymTensor 0 2).zero_mem
    ext idx; exact Fin.elim0 (idx 0)
  · have : NeZero d := ⟨by omega⟩
    exact tracelessSym2_mem T

/-- For every spatial dimension $d$, `antisymmetrize2 d T` lies in `altTensor d 2`. -/
theorem antisymmetrize2_mem_altTensor (d : ℕ) (T : Tensor d 2) :
    antisymmetrize2 d T ∈ altTensor d 2 := by
  intro σ idx
  have hidx : idx = ![idx 0, idx 1] := by ext r; fin_cases r <;> rfl
  have hcomp : (idx ∘ Equiv.swap (0 : Fin 2) 1) = ![idx 1, idx 0] := by
    ext r; fin_cases r <;> rfl
  have huniv : σ ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by
    have hall : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [← hall]; exact Finset.mem_univ σ
  rcases Finset.mem_insert.1 huniv with rfl | hswap
  · have h1 : idx ∘ ⇑(1 : Equiv.Perm (Fin 2)) = idx := rfl
    rw [h1]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
  · rw [Finset.mem_singleton.1 hswap]
    have hsgn : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
    rw [hcomp]
    conv_rhs => rw [hidx]
    rw [antisymmetrize2_apply, antisymmetrize2_apply, hsgn]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    ring

/-- `lowRankOp_scalarTracelessHessian` takes values in `tracelessSymTensor d 2`. -/
theorem lowRankOp_scalarTracelessHessian_mem (d : ℕ) (E : Space d → ℝ) (x : Space d) :
    lowRankOp_scalarTracelessHessian d E x ∈ tracelessSymTensor d 2 := by
  unfold lowRankOp_scalarTracelessHessian
  exact tracelessSym2_mem_tracelessSymTensor d _

/-- `lowRankOp_vectorCurl` takes values in `altTensor d 2`. -/
theorem lowRankOp_vectorCurl_mem (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d) :
    lowRankOp_vectorCurl d E x ∈ altTensor d 2 := by
  unfold lowRankOp_vectorCurl
  exact antisymmetrize2_mem_altTensor d _

/-- `lowRankOp_vectorTracelessSym` takes values in `tracelessSymTensor d 2`. -/
theorem lowRankOp_vectorTracelessSym_mem (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d) :
    lowRankOp_vectorTracelessSym d E x ∈ tracelessSymTensor d 2 := by
  unfold lowRankOp_vectorTracelessSym
  exact tracelessSym2_mem_tracelessSymTensor d _

/-- `lowRankOp_vectorTracelessSym2` takes values in `tracelessSymTensor d 3`. -/
theorem lowRankOp_vectorTracelessSym2_mem (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d) :
    lowRankOp_vectorTracelessSym2 d E x ∈ tracelessSymTensor d 3 := by
  unfold lowRankOp_vectorTracelessSym2
  exact tracelessSym3_mem d _

/-- `lowRankOp_vectorHook` takes values in `irrepHookTensor d`. -/
theorem lowRankOp_vectorHook_mem (d : ℕ) (E : Space d → Fin d → ℝ) (x : Space d) :
    lowRankOp_vectorHook d E x ∈ irrepHookTensor d := by
  unfold lowRankOp_vectorHook
  exact hookProjector_mem_irrepHookTensor d _

end Papers.arxiv_2410_11678
