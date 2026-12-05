module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Shiozaki, "A discrete formulation for
   three-dimensional winding number", arXiv:2403.05291 (v3), https://arxiv.org/abs/2403.05291,
   DOI: https://doi.org/10.21468/SciPostPhysCore.9.2.026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05291.FormsAndPrimitive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Gauge Invariance of $B_\theta$ and Transition 1-Forms $\alpha_{\theta_1, \theta_2}$

Formalization of Eqs. (8)–(12) from Shiozaki (2024):
- Degenerate-block trace decompositions `twoFormQ_eq_sum_blockTr` and `twoFormR_eq_sum_blockTr`,
  and gauge invariance of $Q$, $R_\theta$, and $B_\theta$ under $\gamma \mapsto \gamma W$ for
  $W \in U(N)$ commuting with $\Lambda$ (`twoFormQ_gauge_inv`, `twoFormR_gauge_inv`,
  `twoFormB_gauge_inv`, Eqs. (8)–(9));
- Spectral projector `spectralProjector` ($P_{\theta_1, \theta_2}$, Eq. (12)), transition 1-forms
  `transOneForm` ($\alpha_{\theta_1, \theta_2}$, Eq. (11)), and the transition exactness relation
  $B_{\theta_1} - B_{\theta_2} = \mathrm{d}\alpha_{\theta_1, \theta_2}$
  (`twoFormB_sub_twoFormB_eq_mextDeriv`, Eq. (10));
- Explicit $2 \times 2$ unitary family `exists_counterexample_transOneForm_firstLine`
  demonstrating that the first printed expression of Eq. (11) with $\gamma^{-1}\mathrm{d}\gamma$
  differs from the exact eigenframe / $\mathrm{d}\gamma\,\gamma^{-1}$ transition 1-form whenever
  $\gamma$ does not commute with $P_{\theta_1, \theta_2}$.

All results are proven under standard Lean axioms inside `namespace Papers.arxiv_2403_05291`.
-/

public section

namespace Papers.arxiv_2403_05291

open Complex Matrix
open scoped Bundle Manifold ContDiff Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

section FormsOnManifolds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
private abbrev UGrp (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ

private lemma unitary_star_eq_inv {N : ℕ} (u : UGrp N) : star (u : Mat N) = (u : Mat N)⁻¹ :=
  (Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp u.2)).symm

private lemma unitary_inv_mul_self {N : ℕ} (u : UGrp N) : (u : Mat N)⁻¹ * (u : Mat N) = 1 := by
  rw [← unitary_star_eq_inv]; exact Matrix.UnitaryGroup.star_mul_self u

private lemma unitary_isUnit {N : ℕ} (u : UGrp N) : IsUnit (u : Mat N) :=
  ⟨⟨u, star (u : Mat N), Matrix.mem_unitaryGroup_iff.mp u.2,
    Matrix.UnitaryGroup.star_mul_self u⟩, rfl⟩

/-! ### 4. Degenerate-Block Trace Decomposition and Gauge Invariance (Eqs. (8)–(9)) -/

/-- An $N \times N$ complex matrix $W$ commutes with the diagonal eigenvalue assignment $\Lambda$ if
$W_{ij} = 0$ whenever $\Lambda_i \neq \Lambda_j$. -/
def CommutesWithDiag {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (Λ : Fin N → ℂ) : Prop :=
  ∀ i j : Fin N, Λ i ≠ Λ j → W i j = 0

/-- Definitional unfolding of `CommutesWithDiag`. -/
theorem commutesWithDiag_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (Λ : Fin N → ℂ) :
    CommutesWithDiag W Λ ↔ ∀ i j : Fin N, Λ i ≠ Λ j → W i j = 0 := Iff.rfl

/-- `CommutesWithDiag W Λ` holds iff $W$ commutes with `Matrix.diagonal Λ`. -/
theorem commutesWithDiag_iff_commute {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (Λ : Fin N → ℂ) :
    CommutesWithDiag W Λ ↔ Commute W (Matrix.diagonal Λ) := by
  rw [Commute, SemiconjBy]
  constructor
  · intro h; ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : Λ i = Λ j
    · rw [hij, mul_comm]
    · simp [h i j hij]
  · intro h i j hij
    have h1 := congrFun (congrFun h i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    have hsub : (Λ j - Λ i) * W i j = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hij))

/-- The degenerate eigenvalue index block $\{i : \mathrm{Fin}\,N \mid \Lambda_i = c\}$. -/
noncomputable def eigenBlock {N : ℕ} (Λ : Fin N → ℂ) (c : ℂ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ Λ i = c

/-- Membership in `eigenBlock`. -/
@[simp] theorem mem_eigenBlock {N : ℕ} (Λ : Fin N → ℂ) (c : ℂ) (i : Fin N) :
    i ∈ eigenBlock Λ c ↔ Λ i = c := by simp [eigenBlock]

/-- Diagonal orthogonal projection $P_J$ onto an index block $J \subseteq \mathrm{Fin}\,N$. -/
noncomputable def blockProj {N : ℕ} (J : Finset (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ if i ∈ J then (1 : ℂ) else 0

/-- Definitional unfolding of `blockProj`. -/
theorem blockProj_def {N : ℕ} (J : Finset (Fin N)) :
    blockProj J = Matrix.diagonal fun i ↦ if i ∈ J then (1 : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `blockProj`. -/
@[simp] theorem blockProj_apply {N : ℕ} (J : Finset (Fin N)) (i j : Fin N) :
    blockProj J i j = if i = j then (if i ∈ J then (1 : ℂ) else 0) else 0 := by
  simp [blockProj_def, Matrix.diagonal_apply]

/-- The block-projected connection 1-form $A_{JK} = P_J (\gamma^{-1}\mathrm{d}\gamma) P_K$
between index blocks $J, K \subseteq \mathrm{Fin}\,N$ (Eqs. (8)–(9)). -/
noncomputable def blockConnForm (I : ModelWithCorners ℝ E H) {N : ℕ}
    (γ : M → Matrix.unitaryGroup (Fin N) ℂ) (J K : Finset (Fin N)) :
    MatrixForm I M N 1 :=
  matWedge (TauCeti.RoughForm.ofFunction I fun _ : M ↦ blockProj J)
    (matWedge (maurerCartanForm I fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ))
      (TauCeti.RoughForm.ofFunction I fun _ : M ↦ blockProj K))

/-- Definitional unfolding of `blockConnForm`. -/
theorem blockConnForm_def {N : ℕ} (γ : M → Matrix.unitaryGroup (Fin N) ℂ)
    (J K : Finset (Fin N)) :
    blockConnForm I γ J K =
      matWedge (TauCeti.RoughForm.ofFunction I fun _ : M ↦ blockProj J)
        (matWedge (maurerCartanForm I fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ))
          (TauCeti.RoughForm.ofFunction I fun _ : M ↦ blockProj K)) := by rfl

/-- Evaluation of `blockConnForm` on a single tangent vector:
$(A_{JK})_x(v) = P_J (\gamma^{-1}\mathrm{d}\gamma)_x(v) P_K$. -/
@[simp] theorem blockConnForm_apply_single {N : ℕ} (γ : M → Matrix.unitaryGroup (Fin N) ℂ)
    (J K : Finset (Fin N)) (x : M) (v : TangentSpace I x) :
    blockConnForm I γ J K x ![v] =
      blockProj J *
        maurerCartanForm I (fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x ![v] *
        blockProj K := by
  rw [blockConnForm_def, matWedge_apply_zero_left, matWedge_apply_zero_right,
    TauCeti.RoughForm.ofFunction_apply, TauCeti.RoughForm.ofFunction_apply, mul_assoc]; rfl

/-- Diagonal-block square trace vanishes: $\mathrm{Tr}_J[A_{JJ} \wedge A_{JJ}] = 0$
(excluding $I = J$ in Eqs. (8)–(9)). -/
theorem trForm_matWedge_blockConnForm_self {N : ℕ}
    (γ : M → Matrix.unitaryGroup (Fin N) ℂ) (J : Finset (Fin N)) :
    trForm (matWedge (blockConnForm I γ J J) (blockConnForm I γ J J)) = 0 :=
  trForm_matWedge_self_one (blockConnForm I γ J J)

private lemma commute_blockProj_eigenBlock {N : ℕ} {W : Mat N}
    {Λ : Fin N → ℂ} (hW : CommutesWithDiag W Λ) (c : ℂ) :
    Commute W (blockProj (eigenBlock Λ c)) := by
  ext i j
  simp only [Matrix.mul_apply, blockProj_apply, mem_eigenBlock, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases hij : Λ i = Λ j
  · simp [hij]
  · simp [hW i j hij]

private lemma blockProj_eigenBlock_mul_of_ne {N : ℕ} {Λ : Fin N → ℂ}
    {A : Mat N} (hA : CommutesWithDiag A Λ) {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) :
    blockProj (eigenBlock Λ c₁) * A * blockProj (eigenBlock Λ c₂) = 0 := by
  ext i j
  simp only [Matrix.mul_apply, blockProj_apply, mem_eigenBlock, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.zero_apply]
  split_ifs with h1 h2
  · exact hA i j (by rw [h1, h2]; exact hc)
  · rfl
  · rfl

private lemma commutesWithDiag_mvfderiv {N : ℕ} {W : M → Mat N} {Λ : M → Fin N → ℂ} {x : M}
    (hΛ_cont : ∀ n, ContinuousAt (fun y ↦ Λ y n) x)
    (hcomm : ∀ y, CommutesWithDiag (W y) (Λ y)) (v : TangentSpace I x) :
    CommutesWithDiag (mvfderiv I W x v) (Λ x) := by
  classical
  intro i j hij
  have heq : (fun y ↦ W y i j) =ᶠ[nhds x] fun _ ↦ (0 : ℂ) := by
    have hopen : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
    filter_upwards [((hΛ_cont i).prodMk (hΛ_cont j)).preimage_mem_nhds (hopen.mem_nhds hij)]
      with y hy using hcomm y i j hy
  have hderiv : mvfderiv I (fun y ↦ W y i j) x v = 0 := by
    rw [heq.mvfderiv_eq]; change mvfderiv I (0 : M → ℂ) x v = 0; simp
  by_cases hW_diff : MDifferentiableAt I 𝓘(ℝ, Mat N) W x
  · let proj : Mat N →L[ℝ] ℂ :=
      { toLinearMap :=
          { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        cont := (continuous_apply_apply i j).comp continuous_id }
    change mvfderiv I (proj ∘ W) x v = 0 at hderiv
    rw [mvfderiv_comp x proj.differentiableAt.mdifferentiableAt hW_diff,
      ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_mfderiv_apply,
      proj.hasFDerivAt.hasMFDerivAt.mfderiv] at hderiv
    exact hderiv
  · rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_zero_of_not_mdifferentiableAt hW_diff]; rfl

private lemma maurerCartanForm_mul_unitary {N : ℕ} {γ W : M → UGrp N} {x : M}
    (hγ : MDifferentiableAt I 𝓘(ℝ, Mat N) (fun y ↦ (γ y : Mat N)) x)
    (hW : MDifferentiableAt I 𝓘(ℝ, Mat N) (fun y ↦ (W y : Mat N)) x) (v : TangentSpace I x) :
    maurerCartanForm I (fun y ↦ (γ y : Mat N) * (W y : Mat N)) x ![v] =
      star (W x : Mat N) * maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] * (W x : Mat N) +
        maurerCartanForm I (fun y ↦ (W y : Mat N)) x ![v] := by
  rw [maurerCartanForm_apply_single, maurerCartanForm_apply_single, maurerCartanForm_apply_single,
    mvfderiv_mat_mul hγ hW v, Matrix.mul_inv_rev, ← unitary_star_eq_inv (W x), mul_add,
    ← mul_assoc, ← mul_assoc, mul_assoc (star (W x : Mat N)) _ (γ x : Mat N),
    unitary_inv_mul_self (γ x), mul_one, mul_assoc (star (W x : Mat N))]

private lemma blockConnForm_gauge_offDiag {N : ℕ} {γ W : M → UGrp N} {Λ : M → Fin N → ℂ} {x : M}
    (hγ : MDifferentiableAt I 𝓘(ℝ, Mat N) (fun y ↦ (γ y : Mat N)) x)
    (hW : MDifferentiableAt I 𝓘(ℝ, Mat N) (fun y ↦ (W y : Mat N)) x)
    (hΛ_cont : ∀ n, ContinuousAt (fun y ↦ Λ y n) x)
    (hcomm : ∀ y, CommutesWithDiag (W y : Mat N) (Λ y))
    {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) (v : TangentSpace I x) :
    blockConnForm I (fun y ↦ γ y * W y) (eigenBlock (Λ x) c₁) (eigenBlock (Λ x) c₂) x ![v] =
      star (W x : Mat N) *
        blockConnForm I γ (eigenBlock (Λ x) c₁) (eigenBlock (Λ x) c₂) x ![v] * (W x : Mat N) := by
  have hAW_comm : CommutesWithDiag
      (maurerCartanForm I (fun y ↦ (W y : Mat N)) x ![v]) (Λ x) := by
    intro i j hij
    rw [maurerCartanForm_apply_single, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : Λ x i = Λ x k
    · rw [commutesWithDiag_mvfderiv hΛ_cont hcomm v k j (hik ▸ hij), mul_zero]
    · have hstar : ((W x : Mat N)⁻¹) i k = 0 := by
        rw [← unitary_star_eq_inv (W x), Matrix.star_apply,
          hcomm x k i (Ne.symm hik), star_zero]
      rw [hstar, zero_mul]
  have hP₁ := commute_blockProj_eigenBlock (hcomm x) c₁
  have hP₂ := commute_blockProj_eigenBlock (hcomm x) c₂
  have hstarP : star (blockProj (eigenBlock (Λ x) c₁)) = blockProj (eigenBlock (Λ x) c₁) := by
    ext i j; simp only [Matrix.star_apply, blockProj_apply]; split_ifs <;> simp_all
  have hP₁_star : star (W x : Mat N) * blockProj (eigenBlock (Λ x) c₁) =
      blockProj (eigenBlock (Λ x) c₁) * star (W x : Mat N) := by
    simpa only [star_mul, hstarP] using congrArg star hP₁.symm
  simp only [blockConnForm_apply_single, Submonoid.coe_mul]
  rw [maurerCartanForm_mul_unitary hγ hW v, mul_add, add_mul,
    blockProj_eigenBlock_mul_of_ne hAW_comm hc, add_zero]
  calc blockProj (eigenBlock (Λ x) c₁) *
        (star (W x : Mat N) *
          maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] * (W x : Mat N)) *
        blockProj (eigenBlock (Λ x) c₂)
      = (blockProj (eigenBlock (Λ x) c₁) * star (W x : Mat N)) *
          maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] *
          ((W x : Mat N) * blockProj (eigenBlock (Λ x) c₂)) := by simp only [mul_assoc]
    _ = (star (W x : Mat N) * blockProj (eigenBlock (Λ x) c₁)) *
          maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] *
          (blockProj (eigenBlock (Λ x) c₂) * (W x : Mat N)) := by rw [hP₁_star, hP₂]
    _ = star (W x : Mat N) *
          (blockProj (eigenBlock (Λ x) c₁) *
            maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] *
            blockProj (eigenBlock (Λ x) c₂)) * (W x : Mat N) := by simp only [mul_assoc]

/-- Diagonal-block gauge transformation law
$A_{II}(\gamma W) = W_I^\dagger A_{II}(\gamma) W_I + W_I^{-1} \mathrm{d}W_I$ (Eq. (8)–(9)). -/
theorem blockConnForm_gauge_diag {N : ℕ} {γ W : M → Matrix.unitaryGroup (Fin N) ℂ}
    {Λ : M → Fin N → ℂ} {x : M}
    (hγ : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ)
      (fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x)
    (hW : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ)
      (fun y ↦ (W y : Matrix (Fin N) (Fin N) ℂ)) x)
    (hcomm : ∀ y, CommutesWithDiag (W y : Matrix (Fin N) (Fin N) ℂ) (Λ y))
    (c : ℂ) (v : TangentSpace I x) :
    blockConnForm I (fun y ↦ γ y * W y) (eigenBlock (Λ x) c) (eigenBlock (Λ x) c) x ![v] =
      star (W x : Matrix (Fin N) (Fin N) ℂ) *
        blockConnForm I γ (eigenBlock (Λ x) c) (eigenBlock (Λ x) c) x ![v] *
        (W x : Matrix (Fin N) (Fin N) ℂ) +
      blockProj (eigenBlock (Λ x) c) *
        maurerCartanForm I (fun y ↦ (W y : Matrix (Fin N) (Fin N) ℂ)) x ![v] *
        blockProj (eigenBlock (Λ x) c) := by
  have hP := commute_blockProj_eigenBlock (hcomm x) c
  have hstarP : star (blockProj (eigenBlock (Λ x) c)) = blockProj (eigenBlock (Λ x) c) := by
    ext i j; simp only [Matrix.star_apply, blockProj_apply]; split_ifs <;> simp_all
  have hP_star : star (W x : Mat N) * blockProj (eigenBlock (Λ x) c) =
      blockProj (eigenBlock (Λ x) c) * star (W x : Mat N) := by
    simpa only [star_mul, hstarP] using congrArg star hP.symm
  simp only [blockConnForm_apply_single, Submonoid.coe_mul]
  rw [maurerCartanForm_mul_unitary hγ hW v, mul_add, add_mul]
  congr 1
  calc blockProj (eigenBlock (Λ x) c) *
        (star (W x : Mat N) *
          maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] * (W x : Mat N)) *
        blockProj (eigenBlock (Λ x) c)
      = (blockProj (eigenBlock (Λ x) c) * star (W x : Mat N)) *
          maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] *
          ((W x : Mat N) * blockProj (eigenBlock (Λ x) c)) := by simp only [mul_assoc]
    _ = (star (W x : Mat N) * blockProj (eigenBlock (Λ x) c)) *
          maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] *
          (blockProj (eigenBlock (Λ x) c) * (W x : Mat N)) := by rw [hP_star, hP]
    _ = star (W x : Mat N) *
          (blockProj (eigenBlock (Λ x) c) *
            maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] *
            blockProj (eigenBlock (Λ x) c)) * (W x : Mat N) := by simp only [mul_assoc]

/-- Unified block gauge transformation law
$A_{IJ}(\gamma W) = W_I^\dagger A_{IJ}(\gamma) W_J + \delta_{IJ} W_I^{-1} \mathrm{d}W_I$. -/
theorem blockConnForm_gauge {N : ℕ} {γ W : M → Matrix.unitaryGroup (Fin N) ℂ}
    {Λ : M → Fin N → ℂ} {x : M}
    (hγ : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ)
      (fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x)
    (hW : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ)
      (fun y ↦ (W y : Matrix (Fin N) (Fin N) ℂ)) x)
    (hΛ_cont : ∀ n, ContinuousAt (fun y ↦ Λ y n) x)
    (hcomm : ∀ y, CommutesWithDiag (W y : Matrix (Fin N) (Fin N) ℂ) (Λ y))
    (c₁ c₂ : ℂ) (v : TangentSpace I x) :
    blockConnForm I (fun y ↦ γ y * W y) (eigenBlock (Λ x) c₁) (eigenBlock (Λ x) c₂) x ![v] =
      star (W x : Matrix (Fin N) (Fin N) ℂ) *
        blockConnForm I γ (eigenBlock (Λ x) c₁) (eigenBlock (Λ x) c₂) x ![v] *
        (W x : Matrix (Fin N) (Fin N) ℂ) +
      if c₁ = c₂ then
        blockProj (eigenBlock (Λ x) c₁) *
          maurerCartanForm I (fun y ↦ (W y : Matrix (Fin N) (Fin N) ℂ)) x ![v] *
          blockProj (eigenBlock (Λ x) c₁)
      else 0 := by
  by_cases hc : c₁ = c₂
  · subst hc
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact blockConnForm_gauge_diag hγ hW hcomm c₁ v
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, add_zero]
    exact blockConnForm_gauge_offDiag hγ hW hΛ_cont hcomm hc v

private lemma trForm_blockWedge_apply_single {N : ℕ}
    (γ : M → UGrp N) (J K : Finset (Fin N)) (x : M) (v w : TangentSpace I x) :
    trForm (matWedge (blockConnForm I γ J K) (blockConnForm I γ K J)) x ![v, w] =
      ∑ i ∈ J, ∑ j ∈ K,
        (maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] i j *
          maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![w] j i -
         maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![w] i j *
          maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] j i) := by
  let Av := maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v]
  let Aw := maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![w]
  have hterm : ∀ (X Y : Mat N),
      Matrix.trace ((blockProj J * X * blockProj K) * (blockProj K * Y * blockProj J)) =
        ∑ i ∈ J, ∑ j ∈ K, X i j * Y j i := by
    intro X Y
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockProj_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    trans ∑ i : Fin N, if i ∈ J then (∑ j ∈ K, X i j * Y j i) else 0
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ J
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        trans ∑ j : Fin N, if j ∈ K then X i j * Y j i else 0
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ K <;> simp [hi, hj]
        · exact (Finset.sum_ite_mem Finset.univ K (fun j ↦ X i j * Y j i)).trans (by simp)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · exact (Finset.sum_ite_mem Finset.univ J (fun i ↦ ∑ j ∈ K, X i j * Y j i)).trans (by simp)
  rw [trForm_apply, matWedge_apply_one_one, blockConnForm_apply_single,
    blockConnForm_apply_single, blockConnForm_apply_single, blockConnForm_apply_single,
    Matrix.trace_sub, hterm Av Aw, hterm Aw Av, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]

private lemma sum_eigenBlock_offDiag {N : ℕ}
    (γ : M → UGrp N) (Λ : Fin N → ℂ) (w₀ : ℂ → ℂ → ℂ) (x : M) (v w : TangentSpace I x) :
    (∑ i : Fin N, ∑ j : Fin N,
        (maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] i j *
          maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![w] j i -
         maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![w] i j *
          maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v] j i) *
          w₀ (Λ i) (Λ j)) =
      ∑ c₁ ∈ Finset.univ.image Λ, ∑ c₂ ∈ (Finset.univ.image Λ).erase c₁,
        trForm (matWedge (blockConnForm I γ (eigenBlock Λ c₁) (eigenBlock Λ c₂))
          (blockConnForm I γ (eigenBlock Λ c₂) (eigenBlock Λ c₁))) x ![v, w] * w₀ c₁ c₂ := by
  let Av := maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![v]
  let Aw := maurerCartanForm I (fun y ↦ (γ y : Mat N)) x ![w]
  let f : Fin N → Fin N → ℂ := fun i j ↦ (Av i j * Aw j i - Aw i j * Av j i) * w₀ (Λ i) (Λ j)
  have hfib : ∀ g : Fin N → ℂ,
      ∑ c ∈ Finset.univ.image Λ, ∑ i ∈ eigenBlock Λ c, g i = ∑ i : Fin N, g i :=
    fun g ↦ Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) g
  have hLHS : (∑ i : Fin N, ∑ j : Fin N, f i j) =
      ∑ c₁ ∈ Finset.univ.image Λ, ∑ c₂ ∈ Finset.univ.image Λ,
        ∑ i ∈ eigenBlock Λ c₁, ∑ j ∈ eigenBlock Λ c₂, f i j := by
    rw [← hfib]; refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    trans ∑ i ∈ eigenBlock Λ c₁, ∑ j : Fin N, f i j
    · rfl
    · simp_rw [← hfib]; rw [Finset.sum_comm]
  rw [hLHS]; refine Finset.sum_congr rfl fun c₁ hc₁ ↦ ?_
  rw [← Finset.sum_erase_add _ _ hc₁]
  have hdiag : ∑ i ∈ eigenBlock Λ c₁, ∑ j ∈ eigenBlock Λ c₁, f i j = 0 := by
    have hswap : ∑ i ∈ eigenBlock Λ c₁, ∑ j ∈ eigenBlock Λ c₁, f i j =
        ∑ i ∈ eigenBlock Λ c₁, ∑ j ∈ eigenBlock Λ c₁, f j i := Finset.sum_comm
    have hsum2 : (∑ i ∈ eigenBlock Λ c₁, ∑ j ∈ eigenBlock Λ c₁, f i j) +
        (∑ i ∈ eigenBlock Λ c₁, ∑ j ∈ eigenBlock Λ c₁, f j i) = 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [f, (mem_eigenBlock Λ c₁ i).mp hi, (mem_eigenBlock Λ c₁ j).mp hj]; ring
    rw [← hswap] at hsum2; exact add_self_eq_zero.mp hsum2
  rw [hdiag, add_zero]; refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
  rw [trForm_blockWedge_apply_single, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [f, (mem_eigenBlock Λ c₁ i).mp hi, (mem_eigenBlock Λ c₂ j).mp hj, Av, Aw]

/-- **Block-Trace Formula for $Q$ (Eq. (8))**:
$Q = \frac{1}{4\pi} \sum_{I \neq J} \mathrm{Tr}_I[A_{IJ} \wedge A_{JI}] \lambda_J
\lambda_I^{-1}$. -/
theorem twoFormQ_eq_sum_blockTr {N : ℕ}
    (γ : M → Matrix.unitaryGroup (Fin N) ℂ) (Λ : M → Fin N → ℂ)
    (x : M) (v w : TangentSpace I x) :
    twoFormQ I γ Λ x ![v, w] =
      (1 / (4 * Real.pi) : ℝ) •
        ∑ c₁ ∈ Finset.univ.image (Λ x), ∑ c₂ ∈ (Finset.univ.image (Λ x)).erase c₁,
          trForm (matWedge (blockConnForm I γ (eigenBlock (Λ x) c₁) (eigenBlock (Λ x) c₂))
            (blockConnForm I γ (eigenBlock (Λ x) c₂) (eigenBlock (Λ x) c₁))) x ![v, w] *
          (c₂ * c₁⁻¹) := by
  rw [← sum_eigenBlock_offDiag γ (Λ x) (fun a b ↦ b * a⁻¹) x v w, twoFormQ_apply]; congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- **Block-Trace Formula for $R_\theta$ (Eq. (9))**:
$R_\theta = \frac{1}{2\pi} \sum_{I \neq J} \mathrm{Tr}_I[A_{IJ} \wedge A_{JI}]
\log_\theta \lambda_I$. -/
theorem twoFormR_eq_sum_blockTr {N : ℕ} (θ : ℝ)
    (γ : M → Matrix.unitaryGroup (Fin N) ℂ) (Λ : M → Fin N → ℂ)
    (x : M) (v w : TangentSpace I x) :
    twoFormR I θ γ Λ x ![v, w] =
      (1 / (2 * Real.pi) : ℝ) •
        ∑ c₁ ∈ Finset.univ.image (Λ x), ∑ c₂ ∈ (Finset.univ.image (Λ x)).erase c₁,
          trForm (matWedge (blockConnForm I γ (eigenBlock (Λ x) c₁) (eigenBlock (Λ x) c₂))
            (blockConnForm I γ (eigenBlock (Λ x) c₂) (eigenBlock (Λ x) c₁))) x ![v, w] *
          branchLog θ c₁ := by
  rw [← sum_eigenBlock_offDiag γ (Λ x) (fun a _ ↦ branchLog θ a) x v w, twoFormR_apply]; congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.mul_apply, diagBranchLog_apply,
    matWedge_apply_one_one, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma trForm_blockWedge_gauge_offDiag {N : ℕ}
    {γ W : M → UGrp N} {Λ : M → Fin N → ℂ} {x : M}
    (hγ : MDifferentiableAt I 𝓘(ℝ, Mat N) (fun y ↦ (γ y : Mat N)) x)
    (hW : MDifferentiableAt I 𝓘(ℝ, Mat N) (fun y ↦ (W y : Mat N)) x)
    (hΛ_cont : ∀ n, ContinuousAt (fun y ↦ Λ y n) x)
    (hcomm : ∀ y, CommutesWithDiag (W y : Mat N) (Λ y))
    {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) (v w : TangentSpace I x) :
    trForm (matWedge (blockConnForm I (fun y ↦ γ y * W y) (eigenBlock (Λ x) c₁)
        (eigenBlock (Λ x) c₂))
      (blockConnForm I (fun y ↦ γ y * W y) (eigenBlock (Λ x) c₂)
        (eigenBlock (Λ x) c₁))) x ![v, w] =
    trForm (matWedge (blockConnForm I γ (eigenBlock (Λ x) c₁) (eigenBlock (Λ x) c₂))
      (blockConnForm I γ (eigenBlock (Λ x) c₂) (eigenBlock (Λ x) c₁))) x ![v, w] := by
  let Wx := (W x : Mat N)
  have hmul : Wx * star Wx = 1 := Matrix.mem_unitaryGroup_iff.mp (W x).2
  have hconj : ∀ X Y : Mat N,
      Matrix.trace ((star Wx * X * Wx) * (star Wx * Y * Wx)) = Matrix.trace (X * Y) := fun X Y ↦ by
    calc Matrix.trace ((star Wx * X * Wx) * (star Wx * Y * Wx))
        = Matrix.trace (star Wx * (X * (Wx * star Wx) * Y) * Wx) := by simp only [mul_assoc]
      _ = Matrix.trace (Wx * (star Wx * (X * Y))) := by rw [hmul, mul_one, Matrix.trace_mul_comm]
      _ = Matrix.trace (X * Y) := by rw [← mul_assoc Wx, hmul, one_mul]
  rw [trForm_apply, matWedge_apply_one_one, trForm_apply, matWedge_apply_one_one,
    blockConnForm_gauge_offDiag hγ hW hΛ_cont hcomm hc v,
    blockConnForm_gauge_offDiag hγ hW hΛ_cont hcomm hc w,
    blockConnForm_gauge_offDiag hγ hW hΛ_cont hcomm hc.symm w,
    blockConnForm_gauge_offDiag hγ hW hΛ_cont hcomm hc.symm v,
    Matrix.trace_sub, Matrix.trace_sub, hconj, hconj]

/-- **Gauge Invariance of $Q$**: Under $\gamma \mapsto \gamma W$ where $W : M \to U(N)$ commutes
with $\Lambda$, $Q$ is invariant. -/
theorem twoFormQ_gauge_inv {N : ℕ}
    {γ W : M → Matrix.unitaryGroup (Fin N) ℂ} {Λ : M → Fin N → ℂ} {x : M}
    (hγ : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ)
      (fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x)
    (hW : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ)
      (fun y ↦ (W y : Matrix (Fin N) (Fin N) ℂ)) x)
    (hΛ_cont : ∀ n, ContinuousAt (fun y ↦ Λ y n) x)
    (hcomm : ∀ y, CommutesWithDiag (W y : Matrix (Fin N) (Fin N) ℂ) (Λ y)) :
    twoFormQ I (fun y ↦ γ y * W y) Λ x = twoFormQ I γ Λ x := by
  apply ContinuousAlternatingMap.ext; intro u
  have hu : u = ![u 0, u 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hu, twoFormQ_eq_sum_blockTr, twoFormQ_eq_sum_blockTr]; congr 1
  refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ hc₂ ↦ ?_
  rw [trForm_blockWedge_gauge_offDiag hγ hW hΛ_cont hcomm (Finset.ne_of_mem_erase hc₂).symm]

/-- **Gauge Invariance of $R_\theta$**: Under $\gamma \mapsto \gamma W$ where $W : M \to U(N)$
commutes with $\Lambda$, $R_\theta$ is invariant. -/
theorem twoFormR_gauge_inv {N : ℕ} (θ : ℝ)
    {γ W : M → Matrix.unitaryGroup (Fin N) ℂ} {Λ : M → Fin N → ℂ} {x : M}
    (hγ : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ)
      (fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x)
    (hW : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ)
      (fun y ↦ (W y : Matrix (Fin N) (Fin N) ℂ)) x)
    (hΛ_cont : ∀ n, ContinuousAt (fun y ↦ Λ y n) x)
    (hcomm : ∀ y, CommutesWithDiag (W y : Matrix (Fin N) (Fin N) ℂ) (Λ y)) :
    twoFormR I θ (fun y ↦ γ y * W y) Λ x = twoFormR I θ γ Λ x := by
  apply ContinuousAlternatingMap.ext; intro u
  have hu : u = ![u 0, u 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hu, twoFormR_eq_sum_blockTr, twoFormR_eq_sum_blockTr]; congr 1
  refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ hc₂ ↦ ?_
  rw [trForm_blockWedge_gauge_offDiag hγ hW hΛ_cont hcomm (Finset.ne_of_mem_erase hc₂).symm]

/-- **Gauge Invariance of $B_\theta$**: Under $\gamma \mapsto \gamma W$ where $W : M \to U(N)$
commutes with $\Lambda$, $B_\theta = Q + R_\theta$ is invariant. -/
theorem twoFormB_gauge_inv {N : ℕ} (θ : ℝ)
    {γ W : M → Matrix.unitaryGroup (Fin N) ℂ} {Λ : M → Fin N → ℂ} {x : M}
    (hγ : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ)
      (fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x)
    (hW : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ)
      (fun y ↦ (W y : Matrix (Fin N) (Fin N) ℂ)) x)
    (hΛ_cont : ∀ n, ContinuousAt (fun y ↦ Λ y n) x)
    (hcomm : ∀ y, CommutesWithDiag (W y : Matrix (Fin N) (Fin N) ℂ) (Λ y)) :
    twoFormB I θ (fun y ↦ γ y * W y) Λ x = twoFormB I θ γ Λ x := by
  ext u; simp only [twoFormB_apply]
  rw [twoFormQ_gauge_inv hγ hW hΛ_cont hcomm, twoFormR_gauge_inv θ hγ hW hΛ_cont hcomm]

/-! ### 5. Transition 1-Form $\alpha_{\theta_1, \theta_2}$ and Exactness
$B_{\theta_1} - B_{\theta_2} = \mathrm{d}\alpha_{\theta_1, \theta_2}$ (Eqs. (10)–(12)) -/

/-- Orthogonal spectral projector $P_{\theta_1, \theta_2} = \gamma D_{\theta_1, \theta_2}
\gamma^\dagger = \sum_{\min(\theta_1,\theta_2) < \arg_0 \lambda_n < \max(\theta_1,\theta_2)}
u_n u_n^\dagger$ (Eq. (12)). -/
noncomputable def spectralProjector {N : ℕ} (θ₁ θ₂ : ℝ)
    (γ : Matrix.unitaryGroup (Fin N) ℂ) (Λ : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (γ : Matrix (Fin N) (Fin N) ℂ) * spectralIndicatorDiag θ₁ θ₂ Λ *
    star (γ : Matrix (Fin N) (Fin N) ℂ)

/-- Definitional unfolding of `spectralProjector`. -/
theorem spectralProjector_def {N : ℕ} (θ₁ θ₂ : ℝ)
    (γ : Matrix.unitaryGroup (Fin N) ℂ) (Λ : Fin N → ℂ) :
    spectralProjector θ₁ θ₂ γ Λ =
      (γ : Matrix (Fin N) (Fin N) ℂ) * spectralIndicatorDiag θ₁ θ₂ Λ *
        star (γ : Matrix (Fin N) (Fin N) ℂ) := by rfl

/-- Entrywise expansion $P_{\theta_1, \theta_2} = \sum_n \mathbf{1}_{\min(\theta_1,\theta_2) <
\arg_0 \lambda_n < \max(\theta_1,\theta_2)} u_n u_n^\dagger$. -/
@[simp] theorem spectralProjector_apply {N : ℕ} (θ₁ θ₂ : ℝ)
    (γ : Matrix.unitaryGroup (Fin N) ℂ) (Λ : Fin N → ℂ) (i j : Fin N) :
    spectralProjector θ₁ θ₂ γ Λ i j =
      ∑ n : Fin N,
        (if min θ₁ θ₂ < branchArg 0 (Λ n) ∧ branchArg 0 (Λ n) < max θ₁ θ₂ then 1 else 0) *
          ((γ : Matrix (Fin N) (Fin N) ℂ) i n * star ((γ : Matrix (Fin N) (Fin N) ℂ) j n)) := by
  simp only [spectralProjector_def, Matrix.mul_apply, spectralIndicatorDiag_apply,
    Matrix.star_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp] theorem spectralProjector_self {N : ℕ} (θ : ℝ)
    (γ : Matrix.unitaryGroup (Fin N) ℂ) (Λ : Fin N → ℂ) :
    spectralProjector θ θ γ Λ = 0 := by simp [spectralProjector_def]

theorem spectralProjector_symm {N : ℕ} (θ₁ θ₂ : ℝ)
    (γ : Matrix.unitaryGroup (Fin N) ℂ) (Λ : Fin N → ℂ) :
    spectralProjector θ₂ θ₁ γ Λ = spectralProjector θ₁ θ₂ γ Λ := by
  simp [spectralProjector_def, spectralIndicatorDiag_symm]

/-- Cyclic trace identity $\mathrm{Tr}[P_{\theta_1, \theta_2} \, \mathrm{d}\gamma \, \gamma^{-1}]
= \mathrm{Tr}[D_{\theta_1, \theta_2} \, \gamma^{-1} \, \mathrm{d}\gamma]$ connecting the
projector and eigenframe forms of Eq. (11). -/
theorem trace_spectralProjector_mul_dgamma_gamma_inv {N : ℕ} (θ₁ θ₂ : ℝ)
    (γ : Matrix.unitaryGroup (Fin N) ℂ) (Λ : Fin N → ℂ) (dγ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (spectralProjector θ₁ θ₂ γ Λ * (dγ * star (γ : Matrix (Fin N) (Fin N) ℂ))) =
      Matrix.trace (spectralIndicatorDiag θ₁ θ₂ Λ *
        (star (γ : Matrix (Fin N) (Fin N) ℂ) * dγ)) := by
  rw [spectralProjector_def,
    show ((γ : Mat N) * spectralIndicatorDiag θ₁ θ₂ Λ * star (γ : Mat N)) *
      (dγ * star (γ : Mat N)) = ((γ : Mat N) * (spectralIndicatorDiag θ₁ θ₂ Λ *
      (star (γ : Mat N) * dγ))) * star (γ : Mat N) by simp only [mul_assoc],
    Matrix.trace_mul_comm, ← mul_assoc (star (γ : Mat N)),
    Matrix.UnitaryGroup.star_mul_self γ, one_mul]

/-- The transition 1-form
$\alpha_{\theta_1, \theta_2} = -i\,\mathrm{sgn}(\theta_1 - \theta_2) \mathrm{Tr}[D_{\theta_1,
\theta_2} \gamma^{-1}\mathrm{d}\gamma] = -i\,\mathrm{sgn}(\theta_1 - \theta_2)
\sum_{\min(\theta_1,\theta_2) < \arg_0 \lambda_n < \max(\theta_1,\theta_2)} u_n^\dagger
\mathrm{d}u_n$ (Eq. (11)). Note that $\mathrm{Tr}[D_{\theta_1,\theta_2}\gamma^{-1}\mathrm{d}\gamma]
= \mathrm{Tr}[P_{\theta_1,\theta_2}\mathrm{d}\gamma\,\gamma^{-1}]$. -/
noncomputable def transOneForm (I : ModelWithCorners ℝ E H) {N : ℕ} (θ₁ θ₂ : ℝ)
    (γ : M → Matrix.unitaryGroup (Fin N) ℂ) (Λ : M → Fin N → ℂ) :
    TauCeti.RoughForm I M ℂ 1 :=
  (-Complex.I * Real.sign (θ₁ - θ₂)) •
    trForm (matWedge
      (TauCeti.RoughForm.ofFunction I fun x ↦ spectralIndicatorDiag θ₁ θ₂ (Λ x))
      (maurerCartanForm I fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ)))

/-- Definitional unfolding of `transOneForm`. -/
theorem transOneForm_def {N : ℕ} (θ₁ θ₂ : ℝ) (γ : M → Matrix.unitaryGroup (Fin N) ℂ)
    (Λ : M → Fin N → ℂ) :
    transOneForm I θ₁ θ₂ γ Λ = (-Complex.I * Real.sign (θ₁ - θ₂)) •
      trForm (matWedge
        (TauCeti.RoughForm.ofFunction I fun x ↦ spectralIndicatorDiag θ₁ θ₂ (Λ x))
        (maurerCartanForm I fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ))) := by rfl

/-- Pointwise evaluation of `transOneForm`. -/
@[simp] theorem transOneForm_apply {N : ℕ} (θ₁ θ₂ : ℝ) (γ : M → Matrix.unitaryGroup (Fin N) ℂ)
    (Λ : M → Fin N → ℂ) (x : M) (v : TangentSpace I x) :
    transOneForm I θ₁ θ₂ γ Λ x ![v] =
      (-Complex.I * Real.sign (θ₁ - θ₂)) *
        Matrix.trace (spectralIndicatorDiag θ₁ θ₂ (Λ x) *
          maurerCartanForm I (fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x ![v]) := by
  rw [transOneForm_def, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, trForm_apply,
    matWedge_apply_zero_left, TauCeti.RoughForm.ofFunction_apply, smul_eq_mul]; congr 4

/-- Eigenframe Berry-connection sum representation of `transOneForm` (second line of Eq. (11)):
$\alpha_{\theta_1, \theta_2} = -i\,\mathrm{sgn}(\theta_1 - \theta_2)
\sum_{\min(\theta_1,\theta_2) < \arg_0 \lambda_n < \max(\theta_1,\theta_2)} u_n^\dagger
\mathrm{d}u_n$. -/
theorem transOneForm_apply_eq_sum {N : ℕ} (θ₁ θ₂ : ℝ) (γ : M → Matrix.unitaryGroup (Fin N) ℂ)
    (Λ : M → Fin N → ℂ) (x : M) (v : TangentSpace I x) :
    transOneForm I θ₁ θ₂ γ Λ x ![v] =
      (-Complex.I * Real.sign (θ₁ - θ₂)) *
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦
            min θ₁ θ₂ < branchArg 0 (Λ x n) ∧ branchArg 0 (Λ x n) < max θ₁ θ₂),
          maurerCartanForm I (fun y ↦ (γ y : Matrix (Fin N) (Fin N) ℂ)) x ![v] n n := by
  rw [transOneForm_apply]; congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, spectralIndicatorDiag_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact (Finset.sum_filter _ _).symm

@[simp] theorem transOneForm_self {N : ℕ} (θ : ℝ) (γ : M → Matrix.unitaryGroup (Fin N) ℂ)
    (Λ : M → Fin N → ℂ) : transOneForm I θ θ γ Λ = 0 := by
  ext x v; have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, transOneForm_apply]; simp

theorem transOneForm_skew {N : ℕ} (θ₁ θ₂ : ℝ) (γ : M → Matrix.unitaryGroup (Fin N) ℂ)
    (Λ : M → Fin N → ℂ) : transOneForm I θ₂ θ₁ γ Λ = -transOneForm I θ₁ θ₂ γ Λ := by
  ext x v; have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, Pi.neg_apply, ContinuousAlternatingMap.neg_apply, transOneForm_apply,
    transOneForm_apply, spectralIndicatorDiag_symm, ← neg_sub θ₁ θ₂, Real.sign_neg]
  push_cast; ring

/-- If no eigenvalue angle $\arg_0 \lambda_n(x)$ lies strictly between $\theta_1$ and $\theta_2$,
then $\alpha_{\theta_1, \theta_2}$ vanishes at $x$ (Section II.A). -/
theorem transOneForm_at_eq_zero_of_disjoint {N : ℕ} {θ₁ θ₂ : ℝ}
    (γ : M → Matrix.unitaryGroup (Fin N) ℂ) (Λ : M → Fin N → ℂ) {x : M}
    (hdisj : ∀ n : Fin N, ¬ (min θ₁ θ₂ < branchArg 0 (Λ x n) ∧
      branchArg 0 (Λ x n) < max θ₁ θ₂)) :
    transOneForm I θ₁ θ₂ γ Λ x = 0 := by
  ext v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, transOneForm_apply_eq_sum]
  have hfilt : (Finset.univ.filter fun n : Fin N ↦
      min θ₁ θ₂ < branchArg 0 (Λ x n) ∧ branchArg 0 (Λ x n) < max θ₁ θ₂) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun n _ ↦ hdisj n
  rw [hfilt]; simp

/-- If at every point no eigenvalue lies strictly between $\theta_1$ and $\theta_2$, then
$\alpha_{\theta_1, \theta_2} = 0$ identically (Section II.A). -/
theorem transOneForm_eq_zero_of_disjoint {N : ℕ} {θ₁ θ₂ : ℝ}
    (γ : M → Matrix.unitaryGroup (Fin N) ℂ) (Λ : M → Fin N → ℂ)
    (hdisj : ∀ x (n : Fin N), ¬ (min θ₁ θ₂ < branchArg 0 (Λ x n) ∧
      branchArg 0 (Λ x n) < max θ₁ θ₂)) :
    transOneForm I θ₁ θ₂ γ Λ = 0 := by
  funext x; exact transOneForm_at_eq_zero_of_disjoint γ Λ (hdisj x)

/-- **Transition Exactness Formula (Eq. (10))**: For $0 \le \theta_1, \theta_2 < 2\pi$ on an
open patch $U$ where $g(x) = \gamma(x) \Lambda(x) \gamma(x)^\dagger$ exhibits both a
$\theta_1$-gap and a $\theta_2$-gap, $B_{\theta_1} - B_{\theta_2} = \mathrm{d}\alpha_{\theta_1,
\theta_2}$. -/
theorem twoFormB_sub_twoFormB_eq_mextDeriv [IsManifold I 2 M] {N : ℕ} {θ₁ θ₂ : ℝ}
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁₂ : θ₁ < 2 * Real.pi) (hθ₂₀ : 0 ≤ θ₂) (hθ₂₂ : θ₂ < 2 * Real.pi)
    {g : M → Matrix (Fin N) (Fin N) ℂ} {γ : M → Matrix.unitaryGroup (Fin N) ℂ}
    {Λ : M → Fin N → ℂ} {U : Set M} (hU : IsOpen U)
    (hg_eq : ∀ x ∈ U, g x = (γ x : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (Λ x) *
      star (γ x : Matrix (Fin N) (Fin N) ℂ))
    (hγ : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) 2
      fun x ↦ (γ x : Matrix (Fin N) (Fin N) ℂ))
    (hΛ : ∀ n, ContMDiff I 𝓘(ℝ, ℂ) 2 fun x ↦ Λ x n)
    (hΛ_norm : ∀ x ∈ U, ∀ n, ‖Λ x n‖ = 1)
    (hgap₁ : ∀ x ∈ U, HasThetaGap (g x) θ₁)
    (hgap₂ : ∀ x ∈ U, HasThetaGap (g x) θ₂) :
    ∀ x ∈ U, twoFormB I θ₁ γ Λ x - twoFormB I θ₂ γ Λ x =
      TauCeti.mextDeriv (transOneForm I θ₁ θ₂ γ Λ) x := by
  intro x hxU
  by_cases hθ_eq : θ₁ = θ₂
  · subst hθ_eq; simp
  let γM : M → Mat N := fun y ↦ (γ y : Mat N)
  let A := maurerCartanForm I γM
  let P : M → Mat N := fun y ↦ spectralIndicatorDiag θ₁ θ₂ (Λ y)
  have hcut₁ : ∀ y ∈ U, ∀ n, Λ y n ∉ branchCutRay θ₁ := fun y hy n ↦
    not_mem_branchCutRay_of_norm_eq_one (hΛ_norm y hy n) <|
      (hasThetaGap_conj_unitary_iff (γ y) (Λ y) θ₁).mp (by rw [← hg_eq y hy]; exact hgap₁ y hy) n
  have hcut₂ : ∀ y ∈ U, ∀ n, Λ y n ∉ branchCutRay θ₂ := fun y hy n ↦
    not_mem_branchCutRay_of_norm_eq_one (hΛ_norm y hy n) <|
      (hasThetaGap_conj_unitary_iff (γ y) (Λ y) θ₂).mp (by rw [← hg_eq y hy]; exact hgap₂ y hy) n
  have hsgn_ne : Real.sign (θ₁ - θ₂) ≠ 0 := by
    rcases lt_or_gt_of_ne hθ_eq with hlt | hgt
    · rw [Real.sign_of_neg (sub_neg.mpr hlt)]; norm_num
    · rw [Real.sign_of_pos (sub_pos.mpr hgt)]; norm_num
  set c : ℂ := 2 * Real.pi * Complex.I * Real.sign (θ₁ - θ₂)
  have hc_ne : c ≠ 0 := by
    simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Complex.I_ne_zero, hsgn_ne, or_self, not_false_eq_true]
  have hP_eq : ∀ y ∈ U, P y = c⁻¹ • (diagBranchLog θ₁ (Λ y) - diagBranchLog θ₂ (Λ y)) := by
    intro y hy
    have hdiff := diagBranchLog_sub_diagBranchLog_of_norm_eq_one hθ₁₀ hθ₁₂ hθ₂₀ hθ₂₂ fun n ↦
      ⟨hΛ_norm y hy n,
       (hasThetaGap_conj_unitary_iff (γ y) (Λ y) θ₁).mp (by rw [← hg_eq y hy]; exact hgap₁ y hy) n,
       (hasThetaGap_conj_unitary_iff (γ y) (Λ y) θ₂).mp (by rw [← hg_eq y hy]; exact hgap₂ y hy) n⟩
    change diagBranchLog θ₁ (Λ y) - diagBranchLog θ₂ (Λ y) = c • P y at hdiff
    rw [hdiff, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have hP_germ : P =ᶠ[nhds x] fun y ↦ c⁻¹ • (diagBranchLog θ₁ (Λ y) - diagBranchLog θ₂ (Λ y)) := by
    filter_upwards [hU.mem_nhds hxU] with y hy; exact hP_eq y hy
  have hL₁_c2 := contMDiffAt_diagBranchLog θ₁ Λ x (fun n ↦ hΛ n x) (hcut₁ x hxU)
  have hL₂_c2 := contMDiffAt_diagBranchLog θ₂ Λ x (fun n ↦ hΛ n x) (hcut₂ x hxU)
  let smulC : Mat N →L[ℝ] Mat N :=
    { toLinearMap :=
        { toFun := fun X ↦ c⁻¹ • X, map_add' := fun X Y ↦ smul_add c⁻¹ X Y
          map_smul' := fun r X ↦ by simp [smul_comm r c⁻¹] }
      cont := continuous_const_smul c⁻¹ }
  have hP_c2 : ContMDiffAt I 𝓘(ℝ, Mat N) 2 P x :=
    (smulC.contMDiffAt.comp x (hL₁_c2.sub hL₂_c2)).congr_of_eventuallyEq hP_germ
  have hP_md : MDifferentiableAt I 𝓘(ℝ, Mat N) P x := hP_c2.mdifferentiableAt (by norm_num)
  have hdP_zero : ∀ v : TangentSpace I x, mvfderiv I P x v = 0 := by
    intro v
    have hsub_md : MDifferentiableAt I 𝓘(ℝ, Mat N)
        ((fun y ↦ diagBranchLog θ₁ (Λ y)) - fun y ↦ diagBranchLog θ₂ (Λ y)) x :=
      (hL₁_c2.mdifferentiableAt (by norm_num)).sub (hL₂_c2.mdifferentiableAt (by norm_num))
    rw [hP_germ.mvfderiv_eq]
    change mvfderiv I
      (smulC ∘ ((fun y ↦ diagBranchLog θ₁ (Λ y)) - fun y ↦ diagBranchLog θ₂ (Λ y))) x v = 0
    rw [smulC.mvfderiv_comp_apply hsub_md v,
      mvfderiv_sub (hL₁_c2.mdifferentiableAt (by norm_num))
        (hL₂_c2.mdifferentiableAt (by norm_num)),
      sub_apply,
      mvfderiv_diagBranchLog θ₁ Λ x (fun n ↦ (hΛ n x).mdifferentiableAt (by norm_num))
        (hcut₁ x hxU) v,
      mvfderiv_diagBranchLog θ₂ Λ x (fun n ↦ (hΛ n x).mdifferentiableAt (by norm_num))
        (hcut₂ x hxU) v,
      sub_self, map_zero]
  have hA_smooth : TauCeti.IsSmoothForm I 1 A :=
    isSmoothForm_maurerCartanForm hγ (fun y ↦ unitary_isUnit (γ y))
  have hA_md : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] Mat N))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] Mat N) y (A y)) x :=
    (hA_smooth.contMDiff x).mdifferentiableAt one_ne_zero
  have hdA : TauCeti.mextDeriv A = -matWedge A A :=
    mextDeriv_maurerCartanForm hγ (fun y ↦ unitary_isUnit (γ y))
  have hP0_md := TauCeti.mdifferentiableAt_ofFunction hP_md
  rw [transOneForm_def, TauCeti.mextDeriv_smul, Pi.smul_apply,
    mextDeriv_trForm_at (mdifferentiableAt_matWedge hP0_md hA_md)]
  ext u
  have hu : u = ![u 0, u 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hu, ContinuousAlternatingMap.sub_apply, twoFormB_apply, twoFormB_apply,
    add_sub_add_left_eq_sub, twoFormR_apply, twoFormR_apply,
    ContinuousAlternatingMap.smul_apply, trForm_apply,
    mextDeriv_matWedge_at hP0_md hA_md ![u 0, u 1], hdA]
  simp only [Function.comp_def, Fin.cast_eq_self]
  have heta2 : (fun x_1 ↦ ![u 0, u 1] x_1) = ![u 0, u 1] := rfl
  rw [heta2, matWedge_apply_one_one, matWedge_apply_one_one, matWedge_apply_zero_left,
    TauCeti.mextDeriv_ofFunction_apply, TauCeti.mextDeriv_ofFunction_apply,
    ← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    hdP_zero (u 0), hdP_zero (u 1), zero_mul, zero_mul, sub_self, zero_add,
    pow_zero, one_smul, TauCeti.RoughForm.ofFunction_apply, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, mul_neg, Matrix.trace_neg]
  simp only [Algebra.smul_def, ← mul_sub, ← Matrix.trace_sub, ← sub_mul]
  rw [diagBranchLog_sub_diagBranchLog_of_norm_eq_one hθ₁₀ hθ₁₂ hθ₂₀ hθ₂₂ fun n ↦
    ⟨hΛ_norm x hxU n,
     (hasThetaGap_conj_unitary_iff (γ x) (Λ x) θ₁).mp (by rw [← hg_eq x hxU]; exact hgap₁ x hxU) n,
     (hasThetaGap_conj_unitary_iff (γ x) (Λ x) θ₂).mp (by rw [← hg_eq x hxU]; exact hgap₂ x hxU) n⟩]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Fin.cast_eq_self]
  rw [heta2, matWedge_apply_one_one]
  dsimp only [P, A, γM]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  norm_cast

end FormsOnManifolds

/-! ### 6. Counterexample to the First Printed Expression of Eq. (11) -/

private noncomputable def counterexampleGammaMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (Real.cos t : ℂ) * Complex.exp (Complex.I * t)
    | 0, 1 => -(Real.sin t : ℂ)
    | 1, 0 => (Real.sin t : ℂ) * Complex.exp (Complex.I * t)
    | 1, 1 => (Real.cos t : ℂ)

private noncomputable def counterexampleGammaDerivMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (-(Real.sin t : ℂ) + Complex.I * (Real.cos t : ℂ)) * Complex.exp (Complex.I * t)
    | 0, 1 => -(Real.cos t : ℂ)
    | 1, 0 => ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) * Complex.exp (Complex.I * t)
    | 1, 1 => -(Real.sin t : ℂ)

private lemma star_exp_I_mul_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [mul_comm]

private lemma counterexampleGammaMat_mem_unitary (t : ℝ) :
    counterexampleGammaMat t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hcs : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have hexp : star (Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (t : ℂ)) = 1 :=
    star_exp_I_mul_ofReal t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.star_apply, counterexampleGammaMat, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.one_apply, Complex.star_def, map_mul, map_neg,
      Complex.conj_ofReal, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
  · have hstep : (Real.cos t : ℂ) * (starRingEnd ℂ) (Complex.exp (Complex.I * (t : ℂ))) *
          ((Real.cos t : ℂ) * Complex.exp (Complex.I * (t : ℂ))) +
        (Real.sin t : ℂ) * (starRingEnd ℂ) (Complex.exp (Complex.I * (t : ℂ))) *
          ((Real.sin t : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =
        ((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) *
          (star (Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (t : ℂ))) := by
      simp only [Complex.star_def]
      ring
    rw [hstep, hcs, hexp, mul_one]
  · ring
  · ring
  · calc -(Real.sin t : ℂ) * -(Real.sin t : ℂ) + (Real.cos t : ℂ) * (Real.cos t : ℂ)
      = (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 := by ring
    _ = 1 := hcs

private noncomputable def counterexampleGamma (t : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨counterexampleGammaMat t, counterexampleGammaMat_mem_unitary t⟩

private noncomputable def ofMat2CLM : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap

private lemma contMDiff_counterexampleGamma :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) 2 counterexampleGammaMat := by
  rw [contMDiff_iff_contDiff]
  have hcos : ContDiff ℝ 2 (fun t : ℝ ↦ (Real.cos t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.of_le le_top)
  have hsin : ContDiff ℝ 2 (fun t : ℝ ↦ (Real.sin t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.of_le le_top)
  have hexp : ContDiff ℝ 2 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) :=
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hpi : ContDiff ℝ 2 (fun t i j ↦ counterexampleGammaMat t i j) := by
    refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [counterexampleGammaMat, Matrix.of_apply]
    · exact hcos.mul hexp
    · exact hsin.neg
    · exact hsin.mul hexp
    · exact hcos
  exact ofMat2CLM.contDiff.comp hpi

private lemma mvfderiv_counterexampleGamma (t : ℝ) :
    mvfderiv 𝓘(ℝ, ℝ) counterexampleGammaMat t (1 : ℝ) = counterexampleGammaDerivMat t := by
  have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t := by
    simpa using (Real.hasDerivAt_cos t).ofReal_comp
  have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) (Real.cos t : ℂ) t := by
    simpa using (Real.hasDerivAt_sin t).ofReal_comp
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
    exact ((Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).comp t hlin).congr_deriv (mul_comm _ _)
  have hentry : ∀ i j, HasDerivAt (fun s : ℝ ↦ counterexampleGammaMat s i j)
      (counterexampleGammaDerivMat t i j) t := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact (hcos.mul hexp).congr_deriv (by simp [counterexampleGammaDerivMat]; ring)
    · exact hsin.neg
    · exact (hsin.mul hexp).congr_deriv (by simp [counterexampleGammaDerivMat]; ring)
    · exact hcos
  have hpi : HasFDerivAt (fun s i j ↦ counterexampleGammaMat s i j)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.toSpanSingleton ℝ (counterexampleGammaDerivMat t i j)) t :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hentry i j).hasFDerivAt
  have hmat : HasFDerivAt counterexampleGammaMat
      (ofMat2CLM.comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.toSpanSingleton ℝ (counterexampleGammaDerivMat t i j))) t :=
    ofMat2CLM.hasFDerivAt.comp t hpi
  let v : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
  change mvfderiv 𝓘(ℝ, ℝ) counterexampleGammaMat t v = _
  rw [mvfderiv_apply_eq_mfderiv_apply, hmat.hasMFDerivAt.mfderiv]
  ext i j
  change (1 : ℝ) • counterexampleGammaDerivMat t i j = _
  exact one_smul ℝ _

private noncomputable def counterexampleLambda (_ : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)),
    Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ))]

private lemma counterexampleLambda_zero : counterexampleLambda 0 0 = Complex.I := by
  change Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I
  rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

private lemma counterexampleLambda_one : counterexampleLambda 0 1 = -Complex.I := by
  change Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I
  have hsplit : Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

/-- **Counterexample to the First Printed Expression of Eq. (11)**:
In Shiozaki (2024), Eq. (11) writes
$\alpha_{\theta_1,\theta_2} = -i\,\mathrm{sgn}(\theta_1-\theta_2)\,\mathrm{Tr}[P_{\theta_1,\theta_2}
\gamma^{-1}\mathrm{d}\gamma] = -i\,\mathrm{sgn}(\theta_1-\theta_2)
\sum_{\min(\theta_1,\theta_2)<\arg\lambda_n<\max(\theta_1,\theta_2)} u_n^\dagger \mathrm{d}u_n$.
While the second expression (`transOneForm`, equivalently with $\mathrm{d}\gamma\,\gamma^{-1}$)
satisfies $B_{\theta_1} - B_{\theta_2} = \mathrm{d}\alpha_{\theta_1,\theta_2}$
(`twoFormB_sub_twoFormB_eq_mextDeriv`), the first expression with $\gamma^{-1}\mathrm{d}\gamma$
disagrees whenever $\gamma$ does not commute with $P_{\theta_1,\theta_2}$: for
$\gamma(t) = \begin{pmatrix}\cos t & -\sin t \\ \sin t & \cos t\end{pmatrix}
\begin{pmatrix}e^{it} & 0 \\ 0 & 1\end{pmatrix}$, $\Lambda(t) = \mathrm{diag}(i, -i)$,
$\theta_1 = \pi$, and $\theta_2 = 0$, at $t = \pi/2$ and $v = 1$ the first expression evaluates to
$0$ whereas `transOneForm` evaluates to $1 \neq 0$. -/
theorem exists_counterexample_transOneForm_firstLine :
    ∃ (θ₁ θ₂ : ℝ) (γ : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) (Λ : ℝ → Fin 2 → ℂ),
      (0 ≤ θ₁ ∧ θ₁ < 2 * Real.pi) ∧
      (0 ≤ θ₂ ∧ θ₂ < 2 * Real.pi) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) 2
        (fun t ↦ (γ t : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ n, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 2 (fun t ↦ Λ t n)) ∧
      (∀ t n, ‖Λ t n‖ = 1) ∧
      (∀ t, HasThetaGap ((γ t : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (Λ t) *
        star (γ t : Matrix (Fin 2) (Fin 2) ℂ)) θ₁) ∧
      (∀ t, HasThetaGap ((γ t : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (Λ t) *
        star (γ t : Matrix (Fin 2) (Fin 2) ℂ)) θ₂) ∧
      (-Complex.I * Real.sign (θ₁ - θ₂)) *
          Matrix.trace (spectralProjector θ₁ θ₂ (γ (Real.pi / 2)) (Λ (Real.pi / 2)) *
            maurerCartanForm 𝓘(ℝ, ℝ)
              (fun t ↦ (γ t : Matrix (Fin 2) (Fin 2) ℂ)) (Real.pi / 2) ![(1 : ℝ)]) = 0 ∧
      transOneForm 𝓘(ℝ, ℝ) θ₁ θ₂ γ Λ (Real.pi / 2) ![(1 : ℝ)] = 1 ∧
      transOneForm 𝓘(ℝ, ℝ) θ₁ θ₂ γ Λ (Real.pi / 2) ![(1 : ℝ)] ≠ 0 := by
  refine ⟨Real.pi, 0, counterexampleGamma, counterexampleLambda,
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
    ⟨le_rfl, Real.two_pi_pos⟩,
    contMDiff_counterexampleGamma,
    fun _ ↦ contMDiff_const, ?_, ?_, ?_, ?_⟩
  · intro t n
    fin_cases n
    · change ‖Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))‖ = 1
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · change ‖Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ))‖ = 1
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · intro t
    rw [hasThetaGap_conj_unitary_iff]
    intro n
    have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    fin_cases n
    · change counterexampleLambda 0 0 ≠ Complex.exp (Complex.I * (Real.pi : ℂ))
      rw [counterexampleLambda_zero, hexp_pi]
      intro h; have := congrArg Complex.im h; simp at this
    · change counterexampleLambda 0 1 ≠ Complex.exp (Complex.I * (Real.pi : ℂ))
      rw [counterexampleLambda_one, hexp_pi]
      intro h; have := congrArg Complex.im h; simp at this
  · intro t
    rw [hasThetaGap_conj_unitary_iff]
    intro n
    fin_cases n
    · change counterexampleLambda 0 0 ≠ Complex.exp (Complex.I * (0 : ℝ))
      rw [counterexampleLambda_zero]
      simp [Complex.ext_iff]
    · change counterexampleLambda 0 1 ≠ Complex.exp (Complex.I * (0 : ℝ))
      rw [counterexampleLambda_one]
      simp [Complex.ext_iff]
  · have hpi2_nonneg : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hpi2_lt : Real.pi / 2 < 2 * Real.pi := by linarith [Real.pi_pos]
    have h3pi2_nonneg : 0 ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
    have h3pi2_lt : 3 * Real.pi / 2 < 2 * Real.pi := by linarith [Real.pi_pos]
    have harg0 : branchArg 0 (counterexampleLambda (Real.pi / 2) 0) = Real.pi / 2 :=
      branchArg_zero_eq_exp_I_mul hpi2_nonneg hpi2_lt
    have harg1 : branchArg 0 (counterexampleLambda (Real.pi / 2) 1) = 3 * Real.pi / 2 :=
      branchArg_zero_eq_exp_I_mul h3pi2_nonneg h3pi2_lt
    have hD00 : spectralIndicatorDiag Real.pi 0 (counterexampleLambda (Real.pi / 2)) 0 0 = 1 := by
      simp only [spectralIndicatorDiag_apply, ↓reduceIte, harg0,
        min_eq_right Real.pi_pos.le, max_eq_left Real.pi_pos.le]
      exact ite_eq_left_iff.mpr fun h ↦
        absurd ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h
    have hD11 : spectralIndicatorDiag Real.pi 0 (counterexampleLambda (Real.pi / 2)) 1 1 = 0 := by
      simp only [spectralIndicatorDiag_apply, ↓reduceIte, harg1,
        min_eq_right Real.pi_pos.le, max_eq_left Real.pi_pos.le]
      exact ite_eq_right_iff.mpr fun h ↦ by linarith [h.2, Real.pi_pos]
    have hD : spectralIndicatorDiag Real.pi 0 (counterexampleLambda (Real.pi / 2)) =
        Matrix.diagonal ![1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact hD00
      · simp [spectralIndicatorDiag_apply]
      · simp [spectralIndicatorDiag_apply]
      · exact hD11
    have hexp_half : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
      rw [show Complex.I * ((Real.pi : ℂ) / 2) = (Real.pi / 2 : ℂ) * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I]
    have hγ_val : (counterexampleGamma (Real.pi / 2) : Mat 2) =
        Matrix.of fun i j ↦ match i, j with
          | 0, 0 => (0 : ℂ) | 0, 1 => -1 | 1, 0 => Complex.I | 1, 1 => 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [counterexampleGamma, counterexampleGammaMat, Real.cos_pi_div_two,
          Real.sin_pi_div_two, hexp_half]
    have hdγ_val : counterexampleGammaDerivMat (Real.pi / 2) =
        Matrix.of fun i j ↦ match i, j with
          | 0, 0 => -Complex.I | 0, 1 => (0 : ℂ) | 1, 0 => -1 | 1, 1 => -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [counterexampleGammaDerivMat, Real.cos_pi_div_two, Real.sin_pi_div_two, hexp_half]
    let v : TangentSpace 𝓘(ℝ, ℝ) (Real.pi / 2) := (1 : ℝ)
    have hv_eq : (![(1 : ℝ)] : Fin 1 → TangentSpace 𝓘(ℝ, ℝ) (Real.pi / 2)) = ![v] := rfl
    have hA_val : maurerCartanForm 𝓘(ℝ, ℝ) (fun t ↦ (counterexampleGamma t : Mat 2))
        (Real.pi / 2) ![v] =
        Matrix.of fun i j ↦ match i, j with
          | 0, 0 => Complex.I | 0, 1 => Complex.I | 1, 0 => Complex.I | 1, 1 => (0 : ℂ) := by
      rw [maurerCartanForm_apply_single]
      have hinv : (counterexampleGammaMat (Real.pi / 2))⁻¹ =
          star (counterexampleGamma (Real.pi / 2) : Mat 2) :=
        (unitary_star_eq_inv (counterexampleGamma (Real.pi / 2))).symm
      change (counterexampleGammaMat (Real.pi / 2))⁻¹ *
        mvfderiv 𝓘(ℝ, ℝ) counterexampleGammaMat (Real.pi / 2) (1 : ℝ) = _
      rw [hinv, hγ_val, mvfderiv_counterexampleGamma, hdγ_val]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    have hP_val : spectralProjector Real.pi 0
        (counterexampleGamma (Real.pi / 2)) (counterexampleLambda (Real.pi / 2)) =
        Matrix.of fun i j ↦ match i, j with
          | 0, 0 => (0 : ℂ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 := by
      rw [spectralProjector_def, hγ_val, hD]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    have hsgn : Real.sign (Real.pi - 0) = 1 := by
      rw [sub_zero, Real.sign_of_pos Real.pi_pos]
    have hfirst : (-Complex.I * Real.sign (Real.pi - 0)) *
        Matrix.trace (spectralProjector Real.pi 0
          (counterexampleGamma (Real.pi / 2)) (counterexampleLambda (Real.pi / 2)) *
          maurerCartanForm 𝓘(ℝ, ℝ) (fun t ↦ (counterexampleGamma t : Mat 2))
            (Real.pi / 2) ![v]) = 0 := by
      rw [hP_val, hA_val]
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    have htrans : transOneForm 𝓘(ℝ, ℝ) Real.pi 0 counterexampleGamma counterexampleLambda
        (Real.pi / 2) ![v] = 1 := by
      rw [transOneForm_apply, hD, hA_val, hsgn]
      simp [Matrix.trace, Fin.sum_univ_two]
    rw [hv_eq]
    exact ⟨hfirst, htrans, by rw [htrans]; exact one_ne_zero⟩

/-- On the one-dimensional manifold `ℝ`, every differential 2-form vanishes identically, so
`twoFormB 𝓘(ℝ, ℝ) θ γ Λ = 0` for all `θ`, `γ`, and `Λ` (hence a nontrivial 2-form witness
requires a base manifold of dimension at least `2`, such as `ℝ × ℝ`). -/
theorem twoFormB_real_eq_zero {N : ℕ} (θ : ℝ)
    (γ : ℝ → Matrix.unitaryGroup (Fin N) ℂ) (Λ : ℝ → Fin N → ℂ) :
    twoFormB 𝓘(ℝ, ℝ) θ γ Λ = 0 := by
  funext t
  apply ContinuousAlternatingMap.ext
  intro v
  let vr : Fin 2 → ℝ := v
  let e : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
  have hv : v = fun i : Fin 2 ↦ vr i • e :=
    funext fun i ↦ ((smul_eq_mul (vr i) (1 : ℝ)).trans (mul_one (vr i))).symm
  rw [hv, ContinuousAlternatingMap.map_smul_univ]
  have h01 : (fun _ : Fin 2 ↦ e) 0 = (fun _ : Fin 2 ↦ e) 1 := rfl
  rw [(twoFormB 𝓘(ℝ, ℝ) θ γ Λ t).map_eq_zero_of_eq _ h01 (i := 0) (j := 1) (by decide), smul_zero]
  rfl

private noncomputable def witnessRotXMat (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (Real.cos x : ℂ)
    | 0, 1 => -(Real.sin x : ℂ)
    | 1, 0 => (Real.sin x : ℂ)
    | 1, 1 => (Real.cos x : ℂ)

private noncomputable def witnessRotYMat (y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (Real.cos y : ℂ)
    | 0, 1 => Complex.I * (Real.sin y : ℂ)
    | 1, 0 => Complex.I * (Real.sin y : ℂ)
    | 1, 1 => (Real.cos y : ℂ)

private lemma witnessRotXMat_mem_unitary (x : ℝ) :
    witnessRotXMat x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hcs : (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.star_apply, witnessRotXMat, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.one_apply, Complex.star_def, map_neg, Complex.conj_ofReal,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
  · calc (Real.cos x : ℂ) * (Real.cos x : ℂ) + (Real.sin x : ℂ) * (Real.sin x : ℂ)
      = (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 := by ring
    _ = 1 := hcs
  · ring
  · ring
  · calc -(Real.sin x : ℂ) * -(Real.sin x : ℂ) + (Real.cos x : ℂ) * (Real.cos x : ℂ)
      = (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 := by ring
    _ = 1 := hcs

private lemma witnessRotYMat_mem_unitary (y : ℝ) :
    witnessRotYMat y ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hcs : (Real.cos y : ℂ) ^ 2 + (Real.sin y : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq y
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.star_apply, witnessRotYMat, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.one_apply, Complex.star_def, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
  · calc (Real.cos y : ℂ) * (Real.cos y : ℂ) +
        (-Complex.I * (Real.sin y : ℂ)) * (Complex.I * (Real.sin y : ℂ))
      = (Real.cos y : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin y : ℂ) ^ 2 := by ring
    _ = (Real.cos y : ℂ) ^ 2 + (Real.sin y : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    _ = 1 := hcs
  · ring
  · ring
  · calc (-Complex.I * (Real.sin y : ℂ)) * (Complex.I * (Real.sin y : ℂ)) +
        (Real.cos y : ℂ) * (Real.cos y : ℂ)
      = (Real.cos y : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin y : ℂ) ^ 2 := by ring
    _ = (Real.cos y : ℂ) ^ 2 + (Real.sin y : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    _ = 1 := hcs

private noncomputable def witnessGamma (p : ℝ × ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨witnessRotXMat p.1, witnessRotXMat_mem_unitary p.1⟩ *
    ⟨witnessRotYMat p.2, witnessRotYMat_mem_unitary p.2⟩

private noncomputable def witnessWMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I, 1]

private lemma witnessWMat_mem_unitary : witnessWMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessWMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]

private noncomputable def witnessW (_ : ℝ × ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨witnessWMat, witnessWMat_mem_unitary⟩

private noncomputable def witnessAx : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => 0

private noncomputable def witnessAy : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0

private lemma contMDiff_witnessGamma :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) 2
      (fun p ↦ (witnessGamma p : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [contMDiff_iff_contDiff]
  have hcosX : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (Real.cos p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((Real.contDiff_cos.of_le le_top).comp contDiff_fst)
  have hsinX : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (Real.sin p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((Real.contDiff_sin.of_le le_top).comp contDiff_fst)
  have hcosY : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (Real.cos p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((Real.contDiff_cos.of_le le_top).comp contDiff_snd)
  have hsinY : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (Real.sin p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((Real.contDiff_sin.of_le le_top).comp contDiff_snd)
  have hX : ∀ i k : Fin 2, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ witnessRotXMat p.1 i k) := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp only [witnessRotXMat, Matrix.of_apply]
    · exact hcosX
    · exact hsinX.neg
    · exact hsinX
    · exact hcosX
  have hY : ∀ k j : Fin 2, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ witnessRotYMat p.2 k j) := by
    intro k j
    fin_cases k <;> fin_cases j <;> simp only [witnessRotYMat, Matrix.of_apply]
    · exact hcosY
    · exact contDiff_const.mul hsinY
    · exact contDiff_const.mul hsinY
    · exact hcosY
  have hpi : ContDiff ℝ 2 (fun (p : ℝ × ℝ) (i j : Fin 2) ↦
      (witnessGamma p : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
    refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
    have hmul : (fun p : ℝ × ℝ ↦ (witnessGamma p : Matrix (Fin 2) (Fin 2) ℂ) i j) =
        fun p : ℝ × ℝ ↦ ∑ k : Fin 2, witnessRotXMat p.1 i k * witnessRotYMat p.2 k j := by
      funext p
      simp [witnessGamma, Matrix.mul_apply]
    rw [hmul]
    exact ContDiff.sum fun k _ ↦ (hX i k).mul (hY k j)
  exact ofMat2CLM.contDiff.comp hpi

private lemma hasDerivAt_witnessRotXMat_zero :
    HasDerivAt witnessRotXMat witnessAx 0 := by
  have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (0 : ℂ) 0 := by
    simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) (1 : ℂ) 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have hentry : ∀ i j, HasDerivAt (fun s : ℝ ↦ witnessRotXMat s i j) (witnessAx i j) 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hcos
    · exact hsin.neg
    · exact hsin
    · exact hcos
  have hpi : HasFDerivAt (fun s i j ↦ witnessRotXMat s i j)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.toSpanSingleton ℝ (witnessAx i j)) 0 :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hentry i j).hasFDerivAt
  have hmat := ofMat2CLM.hasFDerivAt.comp 0 hpi
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hmat.congr_fderiv ?_
  ext u
  simp [ContinuousLinearMap.toSpanSingleton_apply]
  rfl

private lemma hasDerivAt_witnessRotYMat_zero :
    HasDerivAt witnessRotYMat witnessAy 0 := by
  have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (0 : ℂ) 0 := by
    simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have hsin : HasDerivAt (fun s : ℝ ↦ Complex.I * (Real.sin s : ℂ)) Complex.I 0 := by
    simpa using ((Real.hasDerivAt_sin 0).ofReal_comp).const_mul Complex.I
  have hentry : ∀ i j, HasDerivAt (fun s : ℝ ↦ witnessRotYMat s i j) (witnessAy i j) 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hcos
    · exact hsin
    · exact hsin
    · exact hcos
  have hpi : HasFDerivAt (fun s i j ↦ witnessRotYMat s i j)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.toSpanSingleton ℝ (witnessAy i j)) 0 :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hentry i j).hasFDerivAt
  have hmat := ofMat2CLM.hasFDerivAt.comp 0 hpi
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hmat.congr_fderiv ?_
  ext u
  simp [ContinuousLinearMap.toSpanSingleton_apply]
  rfl

/-- Unconditional non-vacuity witness for `twoFormB_gauge_inv` and
`twoFormB_sub_twoFormB_eq_mextDeriv` on the 2-dimensional manifold `ℝ × ℝ` (`𝓘(ℝ, ℝ × ℝ)`),
where `twoFormB 𝓘(ℝ, ℝ × ℝ) θ₁ γ Λ ≠ 0`, `W p ≠ 1` commutes with `Λ p`, and both gauge
invariance and the transition exactness formula hold globally. -/
theorem nonvacuity_twoFormB_gauge_inv_and_trans :
    ∃ (θ₁ θ₂ : ℝ) (γ W : (ℝ × ℝ) → Matrix.unitaryGroup (Fin 2) ℂ)
      (Λ : (ℝ × ℝ) → Fin 2 → ℂ),
      θ₁ ≠ θ₂ ∧
      (0 ≤ θ₁ ∧ θ₁ < 2 * Real.pi) ∧
      (0 ≤ θ₂ ∧ θ₂ < 2 * Real.pi) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) 2
        (fun p ↦ (γ p : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) 2
        (fun p ↦ (W p : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 2 (fun p ↦ Λ p n)) ∧
      (∀ p, W p ≠ 1) ∧
      (∀ p, CommutesWithDiag (W p : Matrix (Fin 2) (Fin 2) ℂ) (Λ p)) ∧
      (∀ p n, ‖Λ p n‖ = 1) ∧
      (∀ p, HasThetaGap ((γ p : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (Λ p) *
        star (γ p : Matrix (Fin 2) (Fin 2) ℂ)) θ₁) ∧
      (∀ p, HasThetaGap ((γ p : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (Λ p) *
        star (γ p : Matrix (Fin 2) (Fin 2) ℂ)) θ₂) ∧
      twoFormB 𝓘(ℝ, ℝ × ℝ) θ₁ γ Λ ≠ 0 ∧
      twoFormB 𝓘(ℝ, ℝ × ℝ) θ₁ (fun p ↦ γ p * W p) Λ = twoFormB 𝓘(ℝ, ℝ × ℝ) θ₁ γ Λ ∧
      (∀ p, twoFormB 𝓘(ℝ, ℝ × ℝ) θ₁ γ Λ p - twoFormB 𝓘(ℝ, ℝ × ℝ) θ₂ γ Λ p =
        TauCeti.mextDeriv (transOneForm 𝓘(ℝ, ℝ × ℝ) θ₁ θ₂ γ Λ) p) := by
  let Λ : (ℝ × ℝ) → Fin 2 → ℂ := fun _ ↦ ![Complex.I, -Complex.I]
  have hθ₁₀ : 0 ≤ Real.pi := Real.pi_pos.le
  have hθ₁₂ : Real.pi < 2 * Real.pi := by linarith [Real.pi_pos]
  have hθ₂₀ : (0 : ℝ) ≤ 0 := le_rfl
  have hθ₂₂ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hW_cd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Mat 2) 2 (fun p ↦ (witnessW p : Mat 2)) :=
    contMDiff_const
  have hΛ_cd : ∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 2 (fun p ↦ Λ p n) := fun _ ↦ contMDiff_const
  have hW_ne : ∀ p, witnessW p ≠ 1 := by
    intro p h1
    have h00 : (witnessW p : Mat 2) 0 0 = (1 : Mat 2) 0 0 :=
      congrFun (congrFun (congrArg Subtype.val h1) 0) 0
    simp [witnessW, witnessWMat, Complex.ext_iff] at h00
  have hcomm : ∀ p, CommutesWithDiag (witnessW p : Mat 2) (Λ p) := by
    intro p i j hij
    fin_cases i <;> fin_cases j <;> simp_all [witnessW, witnessWMat, Λ]
  have hΛ_norm : ∀ p n, ‖Λ p n‖ = 1 := by
    intro p n
    fin_cases n <;> simp [Λ]
  have hgap₁ : ∀ p, HasThetaGap ((witnessGamma p : Mat 2) * Matrix.diagonal (Λ p) *
      star (witnessGamma p : Mat 2)) Real.pi := by
    intro p
    rw [hasThetaGap_conj_unitary_iff]
    intro n
    have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    fin_cases n
    · change Complex.I ≠ Complex.exp (Complex.I * (Real.pi : ℂ))
      rw [hexp_pi]
      intro h; have := congrArg Complex.im h; simp at this
    · change -Complex.I ≠ Complex.exp (Complex.I * (Real.pi : ℂ))
      rw [hexp_pi]
      intro h; have := congrArg Complex.im h; simp at this
  have hgap₂ : ∀ p, HasThetaGap ((witnessGamma p : Mat 2) * Matrix.diagonal (Λ p) *
      star (witnessGamma p : Mat 2)) 0 := by
    intro p
    rw [hasThetaGap_conj_unitary_iff]
    intro n
    fin_cases n
    · change Complex.I ≠ Complex.exp (Complex.I * (0 : ℝ))
      simp [Complex.ext_iff]
    · change -Complex.I ≠ Complex.exp (Complex.I * (0 : ℝ))
      simp [Complex.ext_iff]
  have hB_ne : twoFormB 𝓘(ℝ, ℝ × ℝ) Real.pi witnessGamma Λ ≠ 0 := by
    intro hB0
    let p₀ : ℝ × ℝ := (0, 0)
    let v₀ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p₀ := (1, 0)
    let v₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p₀ := (0, 1)
    have hev := DFunLike.congr_fun (congrFun hB0 p₀) ![v₀, v₁]
    have h0_val : ((0 : TauCeti.RoughForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℂ 2) p₀) ![v₀, v₁] = 0 := rfl
    rw [h0_val, twoFormB_apply] at hev
    have hX0 : witnessRotXMat 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessRotXMat]
    have hY0 : witnessRotYMat 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessRotYMat]
    have hγ0 : (witnessGamma p₀ : Mat 2) = 1 := by
      simp [p₀, witnessGamma, hX0, hY0]
    have hγ0_inv : (witnessGamma p₀ : Mat 2)⁻¹ = 1 := by
      rw [hγ0, inv_one]
    have hfd : HasFDerivAt (fun p : ℝ × ℝ ↦ (witnessGamma p : Mat 2))
        ((ContinuousLinearMap.toSpanSingleton ℝ witnessAx).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) +
         (ContinuousLinearMap.toSpanSingleton ℝ witnessAy).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) p₀ := by
      have hfx : HasFDerivAt (fun p : ℝ × ℝ ↦ witnessRotXMat p.1)
          ((ContinuousLinearMap.toSpanSingleton ℝ witnessAx).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ)) p₀ :=
        (show HasFDerivAt witnessRotXMat
          (ContinuousLinearMap.toSpanSingleton ℝ witnessAx) p₀.1 from
          hasDerivAt_witnessRotXMat_zero.hasFDerivAt).comp p₀
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hfy : HasFDerivAt (fun p : ℝ × ℝ ↦ witnessRotYMat p.2)
          ((ContinuousLinearMap.toSpanSingleton ℝ witnessAy).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) p₀ :=
        (show HasFDerivAt witnessRotYMat
          (ContinuousLinearMap.toSpanSingleton ℝ witnessAy) p₀.2 from
          hasDerivAt_witnessRotYMat_zero.hasFDerivAt).comp p₀
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hmul := hfx.mul' hfy
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
      change witnessRotXMat 0 * (u.2 • witnessAy) + (u.1 • witnessAx) * witnessRotYMat 0 =
        u.1 • witnessAx + u.2 • witnessAy
      rw [hX0, hY0, one_mul, mul_one, add_comm]
    have hAx : maurerCartanForm 𝓘(ℝ, ℝ × ℝ) (fun p ↦ (witnessGamma p : Mat 2))
        p₀ ![v₀] = witnessAx := by
      rw [maurerCartanForm_apply_single, hγ0_inv, one_mul]
      change mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ ↦ (witnessGamma p : Mat 2)) p₀ v₀ = _
      rw [mvfderiv_apply_eq_mfderiv_apply, hfd.hasMFDerivAt.mfderiv]
      change (1 : ℝ) • witnessAx + (0 : ℝ) • witnessAy = witnessAx
      rw [one_smul, zero_smul, add_zero]
    have hAy : maurerCartanForm 𝓘(ℝ, ℝ × ℝ) (fun p ↦ (witnessGamma p : Mat 2))
        p₀ ![v₁] = witnessAy := by
      rw [maurerCartanForm_apply_single, hγ0_inv, one_mul]
      change mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ ↦ (witnessGamma p : Mat 2)) p₀ v₁ = _
      rw [mvfderiv_apply_eq_mfderiv_apply, hfd.hasMFDerivAt.mfderiv]
      change (0 : ℝ) • witnessAx + (1 : ℝ) • witnessAy = witnessAy
      rw [zero_smul, one_smul, zero_add]
    have hQ0 : twoFormQ 𝓘(ℝ, ℝ × ℝ) witnessGamma Λ p₀ ![v₀, v₁] = 0 := by
      rw [twoFormQ_apply, hAx, hAy]
      have htr : Matrix.trace
          ((witnessAx * Matrix.diagonal (Λ p₀)) *
            (witnessAy * Matrix.diagonal fun n ↦ (Λ p₀ n)⁻¹) -
           (witnessAy * Matrix.diagonal (Λ p₀)) *
            (witnessAx * Matrix.diagonal fun n ↦ (Λ p₀ n)⁻¹)) = 0 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.diagonal_apply, Fin.sum_univ_two, witnessAx, witnessAy, Λ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_ne_one, one_ne_zero, ↓reduceIte]
        ring_nf
      rw [htr, smul_zero]
    have harg0 : branchArg Real.pi (Λ p₀ 0) = 5 * Real.pi / 2 := by
      have hz0 : branchArg 0 (Λ p₀ 0) = Real.pi / 2 := by
        have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
          rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
            push_cast; ring, Complex.exp_pi_div_two_mul_I]
        change branchArg 0 Complex.I = Real.pi / 2
        rw [← hexp]
        exact branchArg_zero_eq_exp_I_mul (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rw [branchArg_eq_branchArg_zero_add_two_pi_of_lt hθ₁₂ (by rw [hz0]; linarith [Real.pi_pos]),
        hz0]
      ring
    have harg1 : branchArg Real.pi (Λ p₀ 1) = 3 * Real.pi / 2 := by
      have hz1 : branchArg 0 (Λ p₀ 1) = 3 * Real.pi / 2 := by
        have hexp : Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
          have hsplit : Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) =
              (Real.pi : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
          rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
          ring
        change branchArg 0 (-Complex.I) = 3 * Real.pi / 2
        rw [← hexp]
        exact branchArg_zero_eq_exp_I_mul (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rw [branchArg_eq_branchArg_zero_of_le hθ₁₀ (by rw [hz1]; linarith [Real.pi_pos]), hz1]
    have hDlog : diagBranchLog Real.pi (Λ p₀) =
        Matrix.diagonal ![Complex.I * (5 * Real.pi / 2), Complex.I * (3 * Real.pi / 2)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [diagBranchLog_apply, branchLog_def, Matrix.diagonal_apply,
          Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
      · have hn0 : ‖Λ p₀ 0‖ = 1 := hΛ_norm p₀ 0
        rw [hn0, Real.log_one, Complex.ofReal_zero, zero_add, harg0]
        push_cast; rfl
      · have hn1 : ‖Λ p₀ 1‖ = 1 := hΛ_norm p₀ 1
        rw [hn1, Real.log_one, Complex.ofReal_zero, zero_add, harg1]
        push_cast; rfl
    have hR1 : twoFormR 𝓘(ℝ, ℝ × ℝ) Real.pi witnessGamma Λ p₀ ![v₀, v₁] = 1 := by
      rw [twoFormR_apply, matWedge_apply_one_one, hAx, hAy, hDlog]
      have htr : Matrix.trace
          (Matrix.diagonal ![Complex.I * (5 * Real.pi / 2), Complex.I * (3 * Real.pi / 2)] *
            (witnessAx * witnessAy - witnessAy * witnessAx)) = 2 * Real.pi := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.diagonal_apply, Fin.sum_univ_two, witnessAx, witnessAy, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_ne_one, one_ne_zero, ↓reduceIte]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [htr, Algebra.smul_def]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
      norm_num
    rw [hQ0, hR1, zero_add] at hev
    exact one_ne_zero hev
  have hgauge : twoFormB 𝓘(ℝ, ℝ × ℝ) Real.pi (fun p ↦ witnessGamma p * witnessW p) Λ =
      twoFormB 𝓘(ℝ, ℝ × ℝ) Real.pi witnessGamma Λ := by
    funext p
    exact twoFormB_gauge_inv Real.pi
      ((contMDiff_witnessGamma p).mdifferentiableAt (by norm_num))
      ((hW_cd p).mdifferentiableAt (by norm_num))
      (fun n ↦ (hΛ_cd n p).continuousAt) hcomm
  have htrans : ∀ p, twoFormB 𝓘(ℝ, ℝ × ℝ) Real.pi witnessGamma Λ p -
      twoFormB 𝓘(ℝ, ℝ × ℝ) 0 witnessGamma Λ p =
      TauCeti.mextDeriv (transOneForm 𝓘(ℝ, ℝ × ℝ) Real.pi 0 witnessGamma Λ) p := by
    intro p
    exact twoFormB_sub_twoFormB_eq_mextDeriv hθ₁₀ hθ₁₂ hθ₂₀ hθ₂₂ isOpen_univ
      (fun _ _ ↦ rfl) contMDiff_witnessGamma hΛ_cd
      (fun q _ n ↦ hΛ_norm q n) (fun q _ ↦ hgap₁ q) (fun q _ ↦ hgap₂ q) p (Set.mem_univ p)
  exact ⟨Real.pi, 0, witnessGamma, witnessW, Λ, Real.pi_ne_zero, ⟨hθ₁₀, hθ₁₂⟩, ⟨hθ₂₀, hθ₂₂⟩,
    contMDiff_witnessGamma, hW_cd, hΛ_cd, hW_ne, hcomm, hΛ_norm, hgap₁, hgap₂,
    hB_ne, hgauge, htrans⟩

end Papers.arxiv_2403_05291
