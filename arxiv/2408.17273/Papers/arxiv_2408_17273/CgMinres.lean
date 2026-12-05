module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bressan, Massimiliano Martinelli,
   Giancarlo Sangalli, "Overlapping subspaces and singular systems with application to
   Isogeometric Analysis", arXiv:2408.17273, https://arxiv.org/abs/2408.17273v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17273.Defs

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Preconditioned Conjugate Gradient and MINRES Equivalence on Extended Singular Systems

Formalizes Subsection 3.1 (`CG and MINRES`) of Andrea Bressan, Massimiliano Martinelli, and
Giancarlo Sangalli, *Overlapping subspaces and singular systems with application to Isogeometric
Analysis* (`arXiv:2408.17273v1`, `DD28_arXiv.tex`, lines 399–512).

## Main declarations

* `Papers.arxiv_2408_17273.primalEnergyNorm`, `Papers.arxiv_2408_17273.dualEnergyNorm`,
  `Papers.arxiv_2408_17273.primalEnergyNorm_extendedOp`,
  `Papers.arxiv_2408_17273.dualEnergyNorm_dualMap_sumOp`,
  `Papers.arxiv_2408_17273.extendedOp_sub_extendedRhs`: operator-induced norms and pull-backs.
* `Papers.arxiv_2408_17273.disjoint_range_comp_dualMap_ker_sumOp`,
  `Papers.arxiv_2408_17273.krylovSubspace_extendedPrecondOp_le_range`,
  `Papers.arxiv_2408_17273.injOn_sumOp_krylovSubspace`,
  `Papers.arxiv_2408_17273.krylovSubspaceEquiv`: Krylov subspace isomorphism.
* `Papers.arxiv_2408_17273.cgIterate`, `Papers.arxiv_2408_17273.extendedCgIterate`,
  `Papers.arxiv_2408_17273.existsUnique_cgIterate_minimizer`,
  `Papers.arxiv_2408_17273.existsUnique_extendedCgIterate_minimizer`,
  `Papers.arxiv_2408_17273.pcgRecIterate`, `Papers.arxiv_2408_17273.extendedPcgRecIterate`,
  `Papers.arxiv_2408_17273.sumOp_extendedPcgRecIterate`,
  `Papers.arxiv_2408_17273.pcgRecIterate_eq_cgIterate`,
  `Papers.arxiv_2408_17273.thm_krylov_iteration_cg`: variational and algorithmic PCG equivalence.
* `Papers.arxiv_2408_17273.minresIterate`, `Papers.arxiv_2408_17273.extendedMinresIterate`,
  `Papers.arxiv_2408_17273.existsUnique_minresIterate_minimizer`,
  `Papers.arxiv_2408_17273.existsUnique_extendedMinresIterate_minimizer`,
  `Papers.arxiv_2408_17273.thm_krylov_iteration_minres`: preconditioned MINRES equivalence.

## Source correspondence

* `DD28_arXiv.tex` (`arXiv:2408.17273v1`), Subsection 3.1:
  * Norms & Krylov isomorphism (`\label{eq:sym-pos-A}`–`\label{eq:sym-B}`, lines 400–409,
    449–463, 505–509): `primalEnergyNorm`,
    `dualEnergyNorm`, `primalEnergyNorm_extendedOp`, `dualEnergyNorm_dualMap_sumOp`,
    `extendedOp_sub_extendedRhs`, `krylovSubspaceEquiv`.
  * Theorem 2 (`\label{thm:krylov-iteration-CG}`, lines 413–466):
    `existsUnique_primalEnergyNorm_minimizer`,
    `cgIterate`, `extendedCgIterate`, `pcgRecIterate`, `extendedPcgRecIterate`,
    `thm_krylov_iteration_cg`.
  * Theorem 3 (`\label{eq:sym-A}`, lines 468–511): `minresIterate`,
    `extendedMinresIterate`, `thm_krylov_iteration_minres`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_17273

/-! ### 1. Operator-Induced Norms, Variational Minimizers, and Abstract PCG Recurrence -/

section AbstractNormsAndPcg
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Seminorm $\|v\|_A = \sqrt{\langle A v, v \rangle}$ associated with $A : W \to W^*$. -/
noncomputable def primalEnergyNorm (A : W →ₗ[ℝ] Module.Dual ℝ W) (v : W) : ℝ := Real.sqrt (A v v)

section PrimalBasic
variable (A : W →ₗ[ℝ] Module.Dual ℝ W)
theorem primalEnergyNorm_def (v : W) : primalEnergyNorm A v = Real.sqrt (A v v) := rfl
@[simp, grind =] theorem primalEnergyNorm_zero : primalEnergyNorm A 0 = 0 := by
  simp [primalEnergyNorm_def]
theorem primalEnergyNorm_nonneg (v : W) : 0 ≤ primalEnergyNorm A v := Real.sqrt_nonneg _
@[simp, grind =] theorem primalEnergyNorm_neg (v : W) :
    primalEnergyNorm A (-v) = primalEnergyNorm A v := by simp [primalEnergyNorm_def]
/-- Scalar homogeneity $\|c \cdot v\|_A = |c| \, \|v\|_A$ of `primalEnergyNorm`. -/
theorem primalEnergyNorm_smul (c : ℝ) (v : W) :
    primalEnergyNorm A (c • v) = |c| * primalEnergyNorm A v := by
  simp only [primalEnergyNorm_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
end PrimalBasic

theorem sq_primalEnergyNorm {A : W →ₗ[ℝ] Module.Dual ℝ W} {v : W} (hv : 0 ≤ A v v) :
    primalEnergyNorm A v ^ 2 = A v v := Real.sq_sqrt hv

private lemma bilinear_add_self {A : W →ₗ[ℝ] Module.Dual ℝ W} (hAsym : IsPrimalSelfAdjoint A)
    (u v : W) : A (u + v) (u + v) = A u u + 2 * A u v + A v v := by
  simp only [map_add, LinearMap.add_apply, (isPrimalSelfAdjoint_def A).mp hAsym v u]; ring
private lemma bilinear_sub_self {A : W →ₗ[ℝ] Module.Dual ℝ W} (hAsym : IsPrimalSelfAdjoint A)
    (u v : W) : A (u - v) (u - v) = A u u - 2 * A u v + A v v := by
  simp only [map_sub, LinearMap.sub_apply, (isPrimalSelfAdjoint_def A).mp hAsym v u]; ring

/-- Cauchy--Schwarz inequality $|\langle A u, v \rangle| \le \|u\|_A \|v\|_A$. -/
theorem abs_apply_le_primalEnergyNorm_mul {A : W →ₗ[ℝ] Module.Dual ℝ W}
    (hAsym : IsPrimalSelfAdjoint A) (hApsd : ∀ w : W, 0 ≤ A w w) (u v : W) :
    |A u v| ≤ primalEnergyNorm A u * primalEnergyNorm A v := by
  have hd : discrim (A v v) (2 * A u v) (A u u) ≤ 0 := discrim_le_zero fun t ↦ by
    have h := hApsd (u + t • v); rw [bilinear_add_self hAsym] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h; linarith
  have hsq : (A u v) ^ 2 ≤ (primalEnergyNorm A u * primalEnergyNorm A v) ^ 2 := by
    rw [mul_pow, sq_primalEnergyNorm (hApsd u), sq_primalEnergyNorm (hApsd v)]; rw [discrim] at hd
    linarith
  have hnn := mul_nonneg (primalEnergyNorm_nonneg A u) (primalEnergyNorm_nonneg A v)
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hnn] using Real.sqrt_le_sqrt hsq

/-- Triangle inequality $\|u + v\|_A \le \|u\|_A + \|v\|_A$ for `primalEnergyNorm`. -/
theorem primalEnergyNorm_add_le {A : W →ₗ[ℝ] Module.Dual ℝ W}
    (hAsym : IsPrimalSelfAdjoint A) (hApsd : ∀ w : W, 0 ≤ A w w) (u v : W) :
    primalEnergyNorm A (u + v) ≤ primalEnergyNorm A u + primalEnergyNorm A v := by
  have hcs := (le_abs_self _).trans (abs_apply_le_primalEnergyNorm_mul hAsym hApsd u v)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (primalEnergyNorm_nonneg A u)
    (primalEnergyNorm_nonneg A v), ?_⟩
  rw [bilinear_add_self hAsym, add_sq, sq_primalEnergyNorm (hApsd u),
    sq_primalEnergyNorm (hApsd v)]; linarith

/-- For coercive $A : W \to W^*$, $\|v\|_A = 0$ holds if and only if $v = 0$. -/
theorem primalEnergyNorm_eq_zero_iff {A : W →ₗ[ℝ] Module.Dual ℝ W} (hA : IsPrimalCoercive A)
    (v : W) : primalEnergyNorm A v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by rw [hv, primalEnergyNorm_zero]⟩
  by_contra hv; rw [primalEnergyNorm_def] at h0
  linarith [Real.sqrt_pos.mpr ((isPrimalCoercive_def A).mp hA v hv)]

private def dualAsPrimal (B : Module.Dual ℝ W →ₗ[ℝ] W) :
    Module.Dual ℝ W →ₗ[ℝ] Module.Dual ℝ (Module.Dual ℝ W) := Module.Dual.eval ℝ W ∘ₗ B

/-- Seminorm $\|g\|_B = \sqrt{\langle B g, g \rangle}$ associated with $B : W^* \to W$. -/
noncomputable def dualEnergyNorm (B : Module.Dual ℝ W →ₗ[ℝ] W) (g : Module.Dual ℝ W) : ℝ :=
  Real.sqrt (g (B g))

section DualBasic
variable (B : Module.Dual ℝ W →ₗ[ℝ] W)
theorem dualEnergyNorm_def (g : Module.Dual ℝ W) : dualEnergyNorm B g = Real.sqrt (g (B g)) := rfl
@[simp, grind =] theorem dualEnergyNorm_zero : dualEnergyNorm B 0 = 0 := by
  simp [dualEnergyNorm_def]
@[simp, grind =] theorem dualEnergyNorm_neg (g : Module.Dual ℝ W) :
    dualEnergyNorm B (-g) = dualEnergyNorm B g := by simp [dualEnergyNorm_def]
/-- Scalar homogeneity $\|c \cdot g\|_B = |c| \, \|g\|_B$ of `dualEnergyNorm`. -/
theorem dualEnergyNorm_smul (c : ℝ) (g : Module.Dual ℝ W) :
    dualEnergyNorm B (c • g) = |c| * dualEnergyNorm B g :=
  primalEnergyNorm_smul (dualAsPrimal B) c g
end DualBasic

/-- Cauchy--Schwarz inequality $|\langle B g, h \rangle| \le \|g\|_B \|h\|_B$. -/
theorem abs_apply_le_dualEnergyNorm_mul {B : Module.Dual ℝ W →ₗ[ℝ] W}
    (hBsym : IsDualSelfAdjoint B) (hBpsd : ∀ k : Module.Dual ℝ W, 0 ≤ k (B k))
    (g h : Module.Dual ℝ W) : |h (B g)| ≤ dualEnergyNorm B g * dualEnergyNorm B h :=
  abs_apply_le_primalEnergyNorm_mul ((isPrimalSelfAdjoint_def (dualAsPrimal B)).mpr
    fun x y ↦ (isDualSelfAdjoint_def B).mp hBsym x y) hBpsd g h

/-- Triangle inequality $\|g + h\|_B \le \|g\|_B + \|h\|_B$ for `dualEnergyNorm`. -/
theorem dualEnergyNorm_add_le {B : Module.Dual ℝ W →ₗ[ℝ] W}
    (hBsym : IsDualSelfAdjoint B) (hBpsd : ∀ k : Module.Dual ℝ W, 0 ≤ k (B k))
    (g h : Module.Dual ℝ W) : dualEnergyNorm B (g + h) ≤ dualEnergyNorm B g + dualEnergyNorm B h :=
  primalEnergyNorm_add_le ((isPrimalSelfAdjoint_def (dualAsPrimal B)).mpr
    fun x y ↦ (isDualSelfAdjoint_def B).mp hBsym x y) hBpsd g h

/-- For coercive $B : W^* \to W$, $\|g\|_B = 0$ holds if and only if $g = 0$. -/
theorem dualEnergyNorm_eq_zero_iff {B : Module.Dual ℝ W →ₗ[ℝ] W} (hB : IsDualCoercive B)
    (g : Module.Dual ℝ W) : dualEnergyNorm B g = 0 ↔ g = 0 :=
  primalEnergyNorm_eq_zero_iff ((isPrimalCoercive_def (dualAsPrimal B)).mpr
    fun x hx ↦ (isDualCoercive_def B).mp hB x hx) g

private lemma epsilon_subtype_iff {U : Submodule ℝ W} {Q : W → Prop} {x₀ : W} (hx₀ : x₀ ∈ U)
    (hiff : ∀ x ∈ U, Q x ↔ x = x₀) (x : W) :
    (x ∈ U ∧ Q x) ↔ x = (Classical.epsilon (fun y : ↥U ↦ Q y.1)).1 := by
  have heps := Classical.epsilon_spec (p := fun y : ↥U ↦ Q y.1) ⟨⟨x₀, hx₀⟩, (hiff x₀ hx₀).mpr rfl⟩
  rw [(hiff _ (Subtype.prop _)).mp heps]
  exact ⟨fun ⟨hx, hQ⟩ ↦ (hiff x hx).mp hQ, fun h ↦ h ▸ ⟨hx₀, (hiff x₀ hx₀).mpr rfl⟩⟩
private lemma epsilon_subtype_of_existsUnique {U : Submodule ℝ W} {Q : W → Prop}
    (h : ∃! x₀ : W, x₀ ∈ U ∧ Q x₀) (x : W) :
    (x ∈ U ∧ Q x) ↔ x = (Classical.epsilon (fun y : ↥U ↦ Q y.1)).1 := by
  obtain ⟨x₀, ⟨hx₀, hQx₀⟩, hunique⟩ := h
  exact epsilon_subtype_iff hx₀
    (fun w hw ↦ ⟨fun hQw ↦ hunique w ⟨hw, hQw⟩, fun hwx ↦ hwx ▸ hQx₀⟩) x

/-- Galerkin orthogonality characterization of $A$-energy minimizers in $U \le W$. -/
theorem primalEnergyNorm_sub_le_iff_orthog {A : W →ₗ[ℝ] Module.Dual ℝ W}
    (hAsym : IsPrimalSelfAdjoint A) (hApos : IsPrimalCoercive A)
    (U : Submodule ℝ W) (u : W) {v₀ : W} (hv₀ : v₀ ∈ U) :
    (∀ v ∈ U, primalEnergyNorm A (u - v₀) ≤ primalEnergyNorm A (u - v)) ↔
      ∀ z ∈ U, A (u - v₀) z = 0 := by
  refine ⟨fun hmin z hz ↦ ?_, fun horth v hv ↦ ?_⟩
  · by_contra hne
    have hzz : 0 < A z z := (isPrimalCoercive_def A).mp hApos z fun h0 ↦ hne (by rw [h0, map_zero])
    set t : ℝ := A (u - v₀) z / A z z
    have hsq := (Real.sqrt_le_sqrt_iff (hApos.apply_self_nonneg _)).mp
      (hmin (v₀ + t • z) (U.add_mem hv₀ (U.smul_mem t hz)))
    rw [show u - (v₀ + t • z) = (u - v₀) - t • z by abel,
      bilinear_sub_self hAsym (u - v₀) (t • z)] at hsq
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hsq
    have hc : A (u - v₀) (u - v₀) - 2 * (t * A (u - v₀) z) + t * (t * A z z) =
        A (u - v₀) (u - v₀) - (A (u - v₀) z) ^ 2 / A z z := by
      simp only [t]; field_simp [hzz.ne']; ring
    rw [hc] at hsq; linarith [div_pos (sq_pos_of_ne_zero hne) hzz]
  · have hpyth : A (u - v) (u - v) = A (u - v₀) (u - v₀) + A (v - v₀) (v - v₀) := by
      rw [show u - v = (u - v₀) - (v - v₀) by abel, bilinear_sub_self hAsym (u - v₀) (v - v₀),
        horth (v - v₀) (U.sub_mem hv hv₀)]; ring
    exact Real.sqrt_le_sqrt (by linarith [hApos.apply_self_nonneg (v - v₀)])

private lemma existsUnique_subtype_galerkin {A : W →ₗ[ℝ] Module.Dual ℝ W}
    (hApos : IsPrimalCoercive A) (U : Submodule ℝ W) [FiniteDimensional ℝ U]
    (g : Module.Dual ℝ W) : ∃! y : ↥U, ∀ z : ↥U, A (y : W) (z : W) = g (z : W) := by
  let AU : ↥U →ₗ[ℝ] Module.Dual ℝ ↥U := U.subtype.dualMap ∘ₗ A ∘ₗ U.subtype
  have hAU : IsPrimalCoercive AU := (isPrimalCoercive_def AU).mpr fun y hy ↦
    (isPrimalCoercive_def A).mp hApos (y : W) (Subtype.coe_ne_coe.mpr hy)
  obtain ⟨y₀, hy₀, hunique⟩ :=
    (bijective_of_isPrimalCoercive hAU).existsUnique (U.subtype.dualMap g)
  exact ⟨y₀, fun z ↦ LinearMap.congr_fun hy₀ z, fun y hy ↦ hunique y (LinearMap.ext hy)⟩

/-- Unique existence of the variational $A$-energy minimizer in a finite-dimensional $U \le W$. -/
theorem existsUnique_primalEnergyNorm_minimizer {A : W →ₗ[ℝ] Module.Dual ℝ W}
    (hAsym : IsPrimalSelfAdjoint A) (hApos : IsPrimalCoercive A)
    (U : Submodule ℝ W) [FiniteDimensional ℝ U] (u : W) :
    ∃! v₀ : W, v₀ ∈ U ∧ ∀ v ∈ U, primalEnergyNorm A (u - v₀) ≤ primalEnergyNorm A (u - v) := by
  obtain ⟨y₀, hy₀, hunique⟩ := existsUnique_subtype_galerkin hApos U (A u)
  have horth₀ : ∀ z ∈ U, A (u - (y₀ : W)) z = 0 := fun z hz ↦ by
    rw [map_sub, LinearMap.sub_apply, hy₀ ⟨z, hz⟩, sub_self]
  refine ⟨(y₀ : W), ⟨y₀.2, (primalEnergyNorm_sub_le_iff_orthog hAsym hApos U u y₀.2).mpr horth₀⟩,
    fun v₁ ⟨hv₁, hmin₁⟩ ↦ congr_arg Subtype.val (hunique ⟨v₁, hv₁⟩ fun z ↦ ?_)⟩
  have h := (primalEnergyNorm_sub_le_iff_orthog hAsym hApos U u hv₁).mp hmin₁ z.1 z.2
  rw [map_sub, LinearMap.sub_apply] at h; linarith

/-- Step-$s$ triple $(u_s, r_s, p_s)$ of the standard 3-vector preconditioned CG recurrence. -/
noncomputable def pcgState (A : W →ₗ[ℝ] Module.Dual ℝ W) (B : Module.Dual ℝ W →ₗ[ℝ] W)
    (f : Module.Dual ℝ W) : ℕ → W × Module.Dual ℝ W × W
  | 0 => (0, f, B f)
  | s + 1 =>
    let st := pcgState A B f s
    let α := st.2.1 (B st.2.1) / A st.2.2 st.2.2
    let r' := st.2.1 - α • A st.2.2
    (st.1 + α • st.2.2, r', B r' + (r' (B r') / st.2.1 (B st.2.1)) • st.2.2)

private lemma map_krylovSubspace_le_succ (T : Module.End ℝ W) (b : W) (k : ℕ) :
    (T.krylovSubspace b k).map T ≤ T.krylovSubspace b (k + 1) := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩; dsimp only; rw [← mul_apply_eq_comp, ← pow_succ']
  exact T.pow_apply_mem_krylovSubspace b (Nat.succ_lt_succ hj)
private lemma krylovSubspace_succ_le {T : Module.End ℝ W} {b : W} {k : ℕ} {P : Submodule ℝ W}
    (hb : b ∈ P) (hT : (T.krylovSubspace b k).map T ≤ P) : T.krylovSubspace b (k + 1) ≤ P := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨_ | j, hj, rfl⟩
  · simpa using hb
  · refine hT ⟨(T ^ j) b, T.pow_apply_mem_krylovSubspace b (Nat.lt_of_succ_lt_succ hj), ?_⟩
    dsimp only; rw [pow_succ', mul_apply_eq_comp]

private lemma pcgState_residual_and_krylov (A : W →ₗ[ℝ] Module.Dual ℝ W)
    (B : Module.Dual ℝ W →ₗ[ℝ] W) (f : Module.Dual ℝ W) : ∀ s : ℕ,
      let st := pcgState A B f s
      st.2.1 = f - A st.1 ∧ st.1 ∈ Module.End.krylovSubspace (B ∘ₗ A) (B f) s ∧
        st.2.2 ∈ Module.End.krylovSubspace (B ∘ₗ A) (B f) (s + 1)
  | 0 => ⟨by simp [pcgState], by simp [pcgState], Module.End.mem_krylovSubspace_self (le_refl 1)⟩
  | s + 1 => by
    obtain ⟨hr, hu_mem, hp_mem⟩ := pcgState_residual_and_krylov A B f s
    let T : Module.End ℝ W := B ∘ₗ A
    have hu' : (pcgState A B f (s + 1)).1 ∈ T.krylovSubspace (B f) (s + 1) :=
      Submodule.add_mem _ (T.krylovSubspace_mono (B f) (Nat.le_succ s) hu_mem)
        (Submodule.smul_mem _ _ hp_mem)
    have hr' : (pcgState A B f (s + 1)).2.1 = f - A (pcgState A B f (s + 1)).1 := by
      dsimp only [pcgState]; rw [hr, map_add, map_smul]; abel
    have hBr' : B (pcgState A B f (s + 1)).2.1 ∈ T.krylovSubspace (B f) (s + 2) := by
      rw [hr', map_sub]; exact Submodule.sub_mem _ (Module.End.mem_krylovSubspace_self (by omega))
        (map_krylovSubspace_le_succ T (B f) (s + 1) ⟨(pcgState A B f (s + 1)).1, hu', rfl⟩)
    exact ⟨hr', hu', Submodule.add_mem _ hBr'
      (Submodule.smul_mem _ _ (T.krylovSubspace_mono (B f) (Nat.le_succ (s + 1)) hp_mem))⟩

private lemma pcgState_invariants {A : W →ₗ[ℝ] Module.Dual ℝ W} (hAsym : IsPrimalSelfAdjoint A)
    (hApos : IsPrimalCoercive A) {B : Module.Dual ℝ W →ₗ[ℝ] W} (hBsym : IsDualSelfAdjoint B)
    (hBpos : IsDualCoercive B) (f : Module.Dual ℝ W) :
    ∀ k : ℕ, (∀ j < k, (pcgState A B f j).2.1 ≠ 0) →
      (∀ i j, i < j → j ≤ k → A (pcgState A B f j).2.2 (pcgState A B f i).2.2 = 0) ∧
      (∀ i j, i < j → j ≤ k → (pcgState A B f j).2.1 (pcgState A B f i).2.2 = 0) ∧
      (∀ i ≤ k, (pcgState A B f i).2.1 (pcgState A B f i).2.2 =
        (pcgState A B f i).2.1 (B (pcgState A B f i).2.1)) ∧
      Module.End.krylovSubspace (B ∘ₗ A) (B f) k ≤
        Submodule.span ℝ ((fun i : ℕ ↦ (pcgState A B f i).2.2) '' Set.Iio k)
  | 0, _ => ⟨fun _ _ hij hj ↦ by omega, fun _ _ hij hj ↦ by omega,
      fun i hi ↦ Nat.le_zero.mp hi ▸ rfl, by simp⟩
  | m + 1, hnz => by
    obtain ⟨hO2, hO3, hdiag, hK_le⟩ := pcgState_invariants hAsym hApos hBsym hBpos f m
      fun j hj ↦ hnz j (Nat.lt_succ_of_lt hj)
    let r := fun i ↦ (pcgState A B f i).2.1; let p := fun i ↦ (pcgState A B f i).2.2
    let α := fun i ↦ r i (B (r i)) / A (p i) (p i)
    have hstep : ∀ i ≤ m, 0 < r i (B (r i)) ∧ 0 < A (p i) (p i) ∧
        A (p i) = (α i)⁻¹ • (r i - r (i + 1)) := fun i hi ↦ by
      have hBr := (isDualCoercive_def B).mp hBpos (r i) (hnz i (Nat.lt_succ_of_le hi))
      have hp0 : p i ≠ 0 := fun h0 ↦ by
        have hd := hdiag i hi; change r i (p i) = _ at hd; simp [h0] at hd; linarith
      have hAp := (isPrimalCoercive_def A).mp hApos (p i) hp0; refine ⟨hBr, hAp, ?_⟩
      change A (p i) = (α i)⁻¹ • (r i - (r i - α i • A (p i)))
      rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ (div_ne_zero hBr.ne' hAp.ne'), one_smul]
    have hr_p : ∀ i ≤ m, r (m + 1) (p i) = 0 := fun i hi ↦ by
      change (r m - α m • A (p m)) (p i) = 0
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le hi with him | rfl
      · rw [hO3 i m him le_rfl, hO2 i m him le_rfl, mul_zero, sub_zero]
      · rw [hdiag i le_rfl, div_mul_cancel₀ _ (hstep i le_rfl).2.1.ne', sub_self]
    have hr_Br : ∀ i ≤ m, r (m + 1) (B (r i)) = 0 := by
      rintro (_ | n) hi; · exact hr_p 0 hi
      have h1 := hr_p (n + 1) hi; change r (m + 1) (B (r (n + 1)) + _ • p n) = 0 at h1
      rw [map_add, map_smul, smul_eq_mul, hr_p n (by omega), mul_zero, add_zero] at h1; exact h1
    have hdiag_s : r (m + 1) (p (m + 1)) = r (m + 1) (B (r (m + 1))) := by
      change r (m + 1) (B (r (m + 1)) + _ • p m) = _
      rw [map_add, map_smul, smul_eq_mul, hr_p m le_rfl, mul_zero, add_zero]
    have hAp_s : ∀ i ≤ m, A (p (m + 1)) (p i) = 0 := fun i hi ↦ by
      rw [(isPrimalSelfAdjoint_def A).mp hAsym (p (m + 1)) (p i)]
      change A (p i) (B (r (m + 1)) + (r (m + 1) (B (r (m + 1))) / r m (B (r m))) • p m) = 0
      rw [map_add, map_smul, smul_eq_mul, (hstep i hi).2.2, LinearMap.smul_apply,
        LinearMap.sub_apply, smul_eq_mul, (isDualSelfAdjoint_def B).mp hBsym (r (m + 1)) (r i),
        (isDualSelfAdjoint_def B).mp hBsym (r (m + 1)) (r (i + 1)), hr_Br i hi]
      rcases lt_or_eq_of_le hi with him | rfl
      · rw [hr_Br (i + 1) him, ← (hstep i hi).2.2, (isPrimalSelfAdjoint_def A).mp hAsym (p i) (p m),
          hO2 i m him le_rfl]; ring
      · obtain ⟨hrm_pos, hApp_pos, hApm⟩ := hstep i le_rfl
        rw [← hApm]; simp only [α]; field_simp [hrm_pos.ne', hApp_pos.ne']; ring
    let P : Submodule ℝ W := Submodule.span ℝ (p '' Set.Iio (m + 1))
    have hp_mem : ∀ i < m + 1, p i ∈ P := fun i hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩
    have hBr_mem : ∀ i < m + 1, B (r i) ∈ P := by
      rintro (_ | n) hn; · exact hp_mem 0 hn
      have hp_eq : B (r (n + 1)) = p (n + 1) - (r (n + 1) (B (r (n + 1))) / r n (B (r n))) • p n :=
        by dsimp only [r, p, pcgState]; abel
      rw [hp_eq]; exact P.sub_mem (hp_mem (n + 1) hn) (P.smul_mem _ (hp_mem n (by omega)))
    have hK_s : Module.End.krylovSubspace (B ∘ₗ A) (B f) (m + 1) ≤ P := by
      refine krylovSubspace_succ_le (T := B ∘ₗ A) (hp_mem 0 (Nat.succ_pos m))
        ((Submodule.map_mono hK_le).trans ?_)
      rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      dsimp only; rw [LinearMap.comp_apply, (hstep i (Nat.le_of_lt hi)).2.2, map_smul, map_sub]
      exact P.smul_mem _ (P.sub_mem (hBr_mem i (Nat.lt_succ_of_lt hi))
        (hBr_mem (i + 1) (Nat.succ_lt_succ hi)))
    exact ⟨fun i j hij hj ↦ (lt_or_eq_of_le hj).elim (fun h ↦ hO2 i j hij (Nat.le_of_lt_succ h))
        fun h ↦ h ▸ hAp_s i (by omega),
      fun i j hij hj ↦ (lt_or_eq_of_le hj).elim (fun h ↦ hO3 i j hij (Nat.le_of_lt_succ h))
        fun h ↦ h ▸ hr_p i (by omega),
      fun i hi ↦ (lt_or_eq_of_le hi).elim (fun h ↦ hdiag i (Nat.le_of_lt_succ h))
        fun h ↦ h ▸ hdiag_s, hK_s⟩
end AbstractNormsAndPcg

/-! ### 2. Pull-Back Identities, Krylov Isomorphism, and Preconditioned CG / MINRES Equivalence -/

section OverlappingKrylov
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

private abbrev pKrylov (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i)
    (f : Module.Dual ℝ V) (s : ℕ) : Submodule ℝ V :=
  (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) s
private abbrev eKrylov (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i)
    (f : Module.Dual ℝ V) (s : ℕ) : Submodule ℝ (ExtendedSpace V_i) :=
  (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s

section DefinitionsAndPullbacks
variable (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
  (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i) (f : Module.Dual ℝ V) (s : ℕ)

/-- Primal energy pull-back identity $\|\underline{v}\|_{\underline{A}} = \|S \underline{v}\|_A$. -/
theorem primalEnergyNorm_extendedOp (wv : ExtendedSpace V_i) :
    primalEnergyNorm (extendedOp V_i A) wv = primalEnergyNorm A (sumOp V_i wv) := by
  rw [primalEnergyNorm_def, primalEnergyNorm_def, extendedOp_apply_apply]

/-- Dual energy pull-back identity $\|S^* g\|_{\underline{B}} = \|g\|_B$. -/
theorem dualEnergyNorm_dualMap_sumOp (g : Module.Dual ℝ V) :
    dualEnergyNorm wB ((sumOp V_i).dualMap g) = dualEnergyNorm (inducedPrecond V_i wB) g := by
  rw [dualEnergyNorm_def, dualEnergyNorm_def, inducedPrecond_apply, LinearMap.dualMap_apply,
    extendedRhs_def]

/-- Residual pull-back $\underline{A}\underline{v} - \underline{f} = S^*(A S \underline{v} - f)$. -/
theorem extendedOp_sub_extendedRhs (wv : ExtendedSpace V_i) :
    extendedOp V_i A wv - extendedRhs V_i f = (sumOp V_i).dualMap (A (sumOp V_i wv) - f) := by
  rw [extendedOp_def, extendedRhs_def, map_sub, LinearMap.comp_apply, LinearMap.comp_apply]

/-- Containment of $K_s(\underline{T}, \underline{B}\underline{f})$ in
$\mathrm{range}(\underline{B} S^*)$. -/
theorem krylovSubspace_extendedPrecondOp_le_range :
    (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s ≤
      LinearMap.range (wB ∘ₗ (sumOp V_i).dualMap) := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨_ | j, -, rfl⟩
  · dsimp only; rw [pow_zero, one_apply_eq_self, extendedRhs_def]; exact ⟨f, rfl⟩
  · dsimp only; rw [pow_succ', mul_apply_eq_comp, extendedPrecondOp_def, extendedOp_def]
    exact ⟨A (sumOp V_i ((extendedPrecondOp V_i A wB ^ j) (wB (extendedRhs V_i f)))), rfl⟩

/-- Step-$s$ variational preconditioned Conjugate Gradient iterate $u_s \in K_s(T, B f)$ on $V$. -/
noncomputable def cgIterate : V :=
  let K := (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) s
  (Classical.epsilon (fun y : ↥K ↦ ∀ z ∈ K, A (y : V) z = f z)).1
theorem cgIterate_mem_krylovSubspace :
    cgIterate V_i A wB f s ∈ (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) s := by
  dsimp only [cgIterate]; exact Subtype.prop _

/-- Step-$s$ variational preconditioned CG iterate
$\underline{u}_s \in K_s(\underline{T}, \underline{B}\underline{f})$ on $\underline{V}$. -/
noncomputable def extendedCgIterate : ExtendedSpace V_i :=
  let wK := (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s
  (Classical.epsilon (fun wy : ↥wK ↦ ∀ wz ∈ wK,
    extendedOp V_i A (wy : ExtendedSpace V_i) wz = extendedRhs V_i f wz)).1
theorem extendedCgIterate_mem_krylovSubspace : extendedCgIterate V_i A wB f s ∈
    (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s := by
  dsimp only [extendedCgIterate]; exact Subtype.prop _

/-- Step-$s$ iterate of the explicit 3-vector preconditioned CG recurrence on $V$. -/
noncomputable def pcgRecIterate : V := (pcgState A (inducedPrecond V_i wB) f s).1

/-- Step-$s$ iterate of the explicit 3-vector preconditioned CG recurrence on $\underline{V}$. -/
noncomputable def extendedPcgRecIterate : ExtendedSpace V_i :=
  (pcgState (extendedOp V_i A) wB (extendedRhs V_i f) s).1

private lemma pcgState_intertwine : ∀ k : ℕ,
    let wst := pcgState (extendedOp V_i A) wB (extendedRhs V_i f) k
    let st := pcgState A (inducedPrecond V_i wB) f k
    sumOp V_i wst.1 = st.1 ∧ wst.2.1 = (sumOp V_i).dualMap st.2.1 ∧ sumOp V_i wst.2.2 = st.2.2
  | 0 => ⟨map_zero (sumOp V_i), extendedRhs_def V_i f, (inducedPrecond_apply V_i wB f).symm⟩
  | k + 1 => by
    obtain ⟨hu, hr, hp⟩ := pcgState_intertwine k; dsimp only [pcgState]
    set wst := pcgState (extendedOp V_i A) wB (extendedRhs V_i f) k
    set st := pcgState A (inducedPrecond V_i wB) f k
    have hB : ∀ g, ((sumOp V_i).dualMap g) (wB ((sumOp V_i).dualMap g)) =
        g (inducedPrecond V_i wB g) := fun g ↦ by
      rw [LinearMap.dualMap_apply, inducedPrecond_apply, extendedRhs_def]
    have hrr : wst.2.1 (wB wst.2.1) = st.2.1 (inducedPrecond V_i wB st.2.1) := by rw [hr, hB]
    have hα : wst.2.1 (wB wst.2.1) / extendedOp V_i A wst.2.2 wst.2.2 =
        st.2.1 (inducedPrecond V_i wB st.2.1) / A st.2.2 st.2.2 := by
      rw [hrr, extendedOp_apply_apply, hp]
    set r' := st.2.1 - (st.2.1 (inducedPrecond V_i wB st.2.1) / A st.2.2 st.2.2) • A st.2.2
    have hr' : wst.2.1 - (wst.2.1 (wB wst.2.1) / extendedOp V_i A wst.2.2 wst.2.2) •
        extendedOp V_i A wst.2.2 = (sumOp V_i).dualMap r' := by
      rw [hα, hr, extendedOp_def, map_sub, map_smul, LinearMap.comp_apply, LinearMap.comp_apply, hp]
    refine ⟨by rw [map_add, map_smul, hu, hp, hα], hr', ?_⟩
    rw [hr', map_add, map_smul, hB, hrr, hp, inducedPrecond_apply, extendedRhs_def]

/-- Exact intertwining $S \underline{u}_s^{\mathrm{PCG}} = u_s^{\mathrm{PCG}}$ at every step $s$. -/
theorem sumOp_extendedPcgRecIterate :
    sumOp V_i (extendedPcgRecIterate V_i A wB f s) = pcgRecIterate V_i A wB f s :=
  (pcgState_intertwine V_i A wB f s).1

/-- Step-$s$ preconditioned MINRES iterate $u_s \in K_s(T, B f)$ on $V$. -/
noncomputable def minresIterate : V :=
  let K := (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) s
  (Classical.epsilon (fun y : ↥K ↦ ∀ v ∈ K,
    dualEnergyNorm (inducedPrecond V_i wB) (A (y : V) - f) ≤
      dualEnergyNorm (inducedPrecond V_i wB) (A v - f))).1
theorem minresIterate_mem_krylovSubspace : minresIterate V_i A wB f s ∈
    (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) s := by
  dsimp only [minresIterate]; exact Subtype.prop _

/-- Step-$s$ preconditioned MINRES iterate
$\underline{u}_s \in K_s(\underline{T}, \underline{B}\underline{f})$ on $\underline{V}$. -/
noncomputable def extendedMinresIterate : ExtendedSpace V_i :=
  let wK := (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s
  (Classical.epsilon (fun wy : ↥wK ↦ ∀ wv ∈ wK,
    dualEnergyNorm wB (extendedOp V_i A (wy : ExtendedSpace V_i) - extendedRhs V_i f) ≤
      dualEnergyNorm wB (extendedOp V_i A wv - extendedRhs V_i f))).1
theorem extendedMinresIterate_mem_krylovSubspace : extendedMinresIterate V_i A wB f s ∈
    (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s := by
  dsimp only [extendedMinresIterate]; exact Subtype.prop _
end DefinitionsAndPullbacks

section KrylovIso
variable (V_i : ι → Submodule ℝ V) (A : V →ₗ[ℝ] Module.Dual ℝ V)
  {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}

/-- When $\underline{B}$ is coercive, $\mathrm{range}(\underline{B} S^*)$ intersects $\ker S$
trivially. -/
theorem disjoint_range_comp_dualMap_ker_sumOp (hwB : IsDualCoercive wB) :
    Disjoint (LinearMap.range (wB ∘ₗ (sumOp V_i).dualMap)) (LinearMap.ker (sumOp V_i)) := by
  rw [Submodule.disjoint_def]; rintro wv ⟨g, rfl⟩ hker; simp only [LinearMap.comp_apply] at hker ⊢
  set wg : Module.Dual ℝ (ExtendedSpace V_i) := (sumOp V_i).dualMap g
  have hwg0 : wg = 0 := by
    by_contra hne; have hpos := (isDualCoercive_def wB).mp hwB wg hne
    rw [LinearMap.dualMap_apply, LinearMap.mem_ker.mp hker, map_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [hwg0, map_zero]

/-- Injectivity of $S$ on $K_s(\underline{T}, \underline{B}\underline{f})$ when $\underline{B}$ is
coercive. -/
theorem injOn_sumOp_krylovSubspace (hwB : IsDualCoercive wB) (f : Module.Dual ℝ V) (s : ℕ) :
    Set.InjOn (sumOp V_i)
      ((extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s) := by
  intro wu hwu wv hwv heq
  have hker : wu - wv ∈ LinearMap.ker (sumOp V_i) := by
    rw [LinearMap.mem_ker, map_sub, heq, sub_self]
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp (disjoint_range_comp_dualMap_ker_sumOp V_i hwB) _
    (krylovSubspace_extendedPrecondOp_le_range V_i A wB f s (Submodule.sub_mem _ hwu hwv)) hker)

/-- Canonical $\mathbb{R}$-linear isomorphism $K_s(\underline{T}, \underline{B}\underline{f})
\simeq_{\mathbb{R}} K_s(T, B f)$ induced by restricting $S$ when $\underline{B}$ is coercive. -/
noncomputable def krylovSubspaceEquiv (hwB : IsDualCoercive wB) (f : Module.Dual ℝ V) (s : ℕ) :
    ↥((extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s) ≃ₗ[ℝ]
      ↥((precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) s) :=
  LinearEquiv.ofBijective
    { toFun := fun wv ↦ ⟨sumOp V_i wv.1, by
        rw [krylovSubspace_precondOp_eq_map]; exact Submodule.mem_map_of_mem wv.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (sumOp V_i) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (sumOp V_i) _ _) }
    ⟨fun wu wv h ↦
        Subtype.ext (injOn_sumOp_krylovSubspace V_i A hwB f s wu.2 wv.2 (congr_arg Subtype.val h)),
      fun v ↦ by
        have hv : (v : V) ∈ (eKrylov V_i A wB f s).map (sumOp V_i) := by
          rw [← krylovSubspace_precondOp_eq_map]; exact v.2
        rcases Submodule.mem_map.mp hv with ⟨wv, hwv, heq⟩; exact ⟨⟨wv, hwv⟩, Subtype.ext heq⟩⟩

@[grind =] theorem coe_krylovSubspaceEquiv_apply (hwB : IsDualCoercive wB)
    (f : Module.Dual ℝ V) (s : ℕ)
    (wv : ↥((extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s)) :
    (krylovSubspaceEquiv V_i A hwB f s wv : V) = sumOp V_i (wv : ExtendedSpace V_i) := rfl

@[grind =] theorem sumOp_krylovSubspaceEquiv_symm_apply (hwB : IsDualCoercive wB)
    (f : Module.Dual ℝ V) (s : ℕ)
    (v : ↥((precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) s)) :
    sumOp V_i ((krylovSubspaceEquiv V_i A hwB f s).symm v : ExtendedSpace V_i) = (v : V) :=
  congr_arg Subtype.val ((krylovSubspaceEquiv V_i A hwB f s).apply_symm_apply v)
end KrylovIso

variable {V_i : ι → Submodule ℝ V} {A : V →ₗ[ℝ] Module.Dual ℝ V}
  {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}

private lemma pullback_krylov_epsilon (hwBpos : IsDualCoercive wB) {f : Module.Dual ℝ V} {s : ℕ}
    {wQ : ExtendedSpace V_i → Prop} {it : V} (hit : it ∈ pKrylov V_i A wB f s)
    (hwQ : ∀ w ∈ eKrylov V_i A wB f s, wQ w ↔ sumOp V_i w = it) :
    let wit := (Classical.epsilon (fun wy : ↥(eKrylov V_i A wB f s) ↦ wQ wy.1)).1
    sumOp V_i wit = it ∧ ∀ wv₀, (wv₀ ∈ eKrylov V_i A wB f s ∧ wQ wv₀) ↔ wv₀ = wit := by
  intro wit; let wx := (krylovSubspaceEquiv V_i A hwBpos f s).symm ⟨it, hit⟩
  have hS : sumOp V_i wx.1 = it := sumOp_krylovSubspaceEquiv_symm_apply ..
  have hiff : ∀ w ∈ eKrylov V_i A wB f s, wQ w ↔ w = wx.1 := fun w hw ↦ (hwQ w hw).trans
    ⟨fun h ↦ injOn_sumOp_krylovSubspace V_i A hwBpos f s hw wx.2 (h.trans hS.symm),
      fun h ↦ by rw [h, hS]⟩
  have hwit := epsilon_subtype_iff (U := eKrylov V_i A wB f s) (Q := wQ) wx.2 hiff
  have heq : wx.1 = wit := (hwit wx.1).mp ⟨wx.2, (hiff wx.1 wx.2).mpr rfl⟩
  exact ⟨by rw [← heq, hS], hwit⟩

private lemma pullback_krylov_le_iff (hwBpos : IsDualCoercive wB) {f : Module.Dual ℝ V} {s : ℕ}
    (N : V → ℝ) (wN : ExtendedSpace V_i → ℝ)
    (hpull : ∀ wv : ExtendedSpace V_i, wN wv = N (sumOp V_i wv)) {it : V}
    (hminV : ∀ v₀ : V, (v₀ ∈ pKrylov V_i A wB f s ∧ ∀ v ∈ pKrylov V_i A wB f s, N v₀ ≤ N v) ↔
      v₀ = it) {w : ExtendedSpace V_i} (hw : w ∈ eKrylov V_i A wB f s) :
    (∀ wv ∈ eKrylov V_i A wB f s, wN w ≤ wN wv) ↔ sumOp V_i w = it := by
  let e := krylovSubspaceEquiv V_i A hwBpos f s
  refine ⟨fun h ↦ (hminV (sumOp V_i w)).mp ⟨(e ⟨w, hw⟩).2, fun v hv ↦ ?_⟩, fun h wv hwv ↦ ?_⟩
  · have hv' := h (e.symm ⟨v, hv⟩).1 (e.symm ⟨v, hv⟩).2
    rwa [hpull, hpull, sumOp_krylovSubspaceEquiv_symm_apply] at hv'
  · rw [hpull, hpull, h]; exact ((hminV it).mpr rfl).2 _ (e ⟨wv, hwv⟩).2

private lemma normalOp_props (hV : (⨆ i : ι, V_i i) = ⊤)
    (hAbij : Function.Bijective A) (hAsym : IsPrimalSelfAdjoint A)
    (hwBsym : IsDualSelfAdjoint wB) (hwBpos : IsDualCoercive wB) :
    let M : V →ₗ[ℝ] Module.Dual ℝ V := A ∘ₗ inducedPrecond V_i wB ∘ₗ A
    IsPrimalSelfAdjoint M ∧ IsPrimalCoercive M ∧ ∀ {u : V} {f : Module.Dual ℝ V}, A u = f →
      ∀ w : V, dualEnergyNorm (inducedPrecond V_i wB) (A w - f) = primalEnergyNorm M (u - w) := by
  refine ⟨(isPrimalSelfAdjoint_def _).mpr fun v w ↦ ?_,
    (isPrimalCoercive_def _).mpr fun v hv ↦ ?_, fun {u} {f} hu w ↦ ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [(isPrimalSelfAdjoint_def A).mp hAsym _ w,
      (isDualSelfAdjoint_def _).mp (isDualSelfAdjoint_inducedPrecond V_i hwBsym) (A v) (A w),
      (isPrimalSelfAdjoint_def A).mp hAsym v _]
  · simp only [LinearMap.comp_apply]; rw [(isPrimalSelfAdjoint_def A).mp hAsym _ v]
    exact (isDualCoercive_def _).mp (isDualCoercive_inducedPrecond hV hwBpos) (A v)
      fun h0 ↦ hv (hAbij.1 (by simpa using h0))
  · rw [show A w - f = -A (u - w) by rw [map_sub, hu, neg_sub], dualEnergyNorm_neg,
      dualEnergyNorm_def, primalEnergyNorm_def]
    simp only [LinearMap.comp_apply, (isPrimalSelfAdjoint_def A).mp hAsym _ (u - w)]

variable [FiniteDimensional ℝ V]

private lemma cgIterate_galerkin_iff (hApos : IsPrimalCoercive A) (f : Module.Dual ℝ V) (s : ℕ)
    (v₀ : V) : (v₀ ∈ pKrylov V_i A wB f s ∧ ∀ z ∈ pKrylov V_i A wB f s, A v₀ z = f z) ↔
      v₀ = cgIterate V_i A wB f s := by
  obtain ⟨y₀, hy₀, hunique⟩ := existsUnique_subtype_galerkin hApos (pKrylov V_i A wB f s) f
  dsimp only [cgIterate, pKrylov]
  exact epsilon_subtype_iff (U := pKrylov V_i A wB f s)
    (Q := fun v ↦ ∀ z ∈ pKrylov V_i A wB f s, A v z = f z) y₀.2
    (fun w hw ↦ ⟨fun h ↦ congr_arg Subtype.val (hunique ⟨w, hw⟩ fun z ↦ h z.1 z.2),
      fun h z hz ↦ h ▸ hy₀ ⟨z, hz⟩⟩) v₀

private lemma cgIterate_minimizer_of_eq_on (hAsym : IsPrimalSelfAdjoint A)
    (hApos : IsPrimalCoercive A) (f : Module.Dual ℝ V) (s : ℕ) {u : V}
    (hu : ∀ z ∈ pKrylov V_i A wB f s, A u z = f z) (v₀ : V) :
    (v₀ ∈ pKrylov V_i A wB f s ∧
      ∀ v ∈ pKrylov V_i A wB f s, primalEnergyNorm A (u - v₀) ≤ primalEnergyNorm A (u - v)) ↔
      v₀ = cgIterate V_i A wB f s := by
  refine (and_congr_right fun hv₀ ↦ (primalEnergyNorm_sub_le_iff_orthog hAsym hApos _ u hv₀).trans
    (forall₂_congr fun z hz ↦ ?_)).trans (cgIterate_galerkin_iff hApos f s v₀)
  rw [map_sub, LinearMap.sub_apply, hu z hz, sub_eq_zero, eq_comm]

/-- Unique variational optimality of `cgIterate` on $K_s(T, B f)$ for $A u = f$. -/
theorem existsUnique_cgIterate_minimizer (V_i : ι → Submodule ℝ V)
    (hAsym : IsPrimalSelfAdjoint A) (hApos : IsPrimalCoercive A)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i)
    (f : Module.Dual ℝ V) (s : ℕ) {u : V} (hu : A u = f) (v₀ : V) :
    (v₀ ∈ (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) s ∧
      ∀ v ∈ (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) s,
        primalEnergyNorm A (u - v₀) ≤ primalEnergyNorm A (u - v)) ↔
      v₀ = cgIterate V_i A wB f s :=
  cgIterate_minimizer_of_eq_on hAsym hApos f s (fun _ _ ↦ by rw [hu]) v₀

private lemma sumOp_extendedCgIterate_aux (hApos : IsPrimalCoercive A) (hwBpos : IsDualCoercive wB)
    (f : Module.Dual ℝ V) (s : ℕ) :
    sumOp V_i (extendedCgIterate V_i A wB f s) = cgIterate V_i A wB f s := by
  let e := krylovSubspaceEquiv V_i A hwBpos f s; dsimp only [extendedCgIterate]
  refine (pullback_krylov_epsilon hwBpos (cgIterate_mem_krylovSubspace V_i A wB f s)
    (wQ := fun w ↦ ∀ wz ∈ eKrylov V_i A wB f s, extendedOp V_i A w wz = extendedRhs V_i f wz)
    fun w hw ↦ ⟨fun h ↦ (cgIterate_galerkin_iff hApos f s _).mp ⟨(e ⟨w, hw⟩).2, fun z hz ↦ ?_⟩,
      fun h wz hwz ↦ ?_⟩).1
  · have hz' := h (e.symm ⟨z, hz⟩).1 (e.symm ⟨z, hz⟩).2
    rwa [extendedOp_apply_apply, extendedRhs_apply, sumOp_krylovSubspaceEquiv_symm_apply] at hz'
  · rw [extendedOp_apply_apply, extendedRhs_apply, h]
    exact ((cgIterate_galerkin_iff hApos f s _).mpr rfl).2 _ (e ⟨wz, hwz⟩).2

/-- Unique variational optimality of `extendedCgIterate` on
$K_s(\underline{T}, \underline{B}\underline{f})$ for any solution $\underline{u}$ of
$\underline{A}\underline{u} = \underline{f}$. -/
theorem existsUnique_extendedCgIterate_minimizer
    (hAsym : IsPrimalSelfAdjoint A) (hApos : IsPrimalCoercive A)
    (hwBpos : IsDualCoercive wB) (f : Module.Dual ℝ V) (s : ℕ)
    {wu : ExtendedSpace V_i} (hwu : extendedOp V_i A wu = extendedRhs V_i f)
    (wv₀ : ExtendedSpace V_i) :
    (wv₀ ∈ (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s ∧
      ∀ wv ∈ (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s,
        primalEnergyNorm (extendedOp V_i A) (wu - wv₀) ≤
          primalEnergyNorm (extendedOp V_i A) (wu - wv)) ↔
      wv₀ = extendedCgIterate V_i A wB f s := by
  let e := krylovSubspaceEquiv V_i A hwBpos f s
  have hS := sumOp_extendedCgIterate_aux hApos hwBpos f s
  have hmem := extendedCgIterate_mem_krylovSubspace V_i A wB f s
  have hminV := cgIterate_minimizer_of_eq_on hAsym hApos f s (u := sumOp V_i wu) fun z hz ↦ by
    have h := LinearMap.congr_fun hwu (e.symm ⟨z, hz⟩ : ExtendedSpace V_i)
    rwa [extendedOp_apply_apply, extendedRhs_apply, sumOp_krylovSubspaceEquiv_symm_apply] at h
  refine (and_congr_right fun hwv₀ ↦ pullback_krylov_le_iff hwBpos
    (fun v ↦ primalEnergyNorm A (sumOp V_i wu - v))
    (fun wv ↦ primalEnergyNorm (extendedOp V_i A) (wu - wv))
    (fun wv ↦ by rw [primalEnergyNorm_extendedOp, map_sub]) hminV hwv₀).trans ?_
  exact ⟨fun ⟨hwv₀, h⟩ ↦ injOn_sumOp_krylovSubspace V_i A hwBpos f s hwv₀ hmem (h.trans hS.symm),
    fun h ↦ ⟨h ▸ hmem, by rw [h, hS]⟩⟩

/-- Identity of the algorithmic and variational preconditioned CG iterates on $V$. -/
theorem pcgRecIterate_eq_cgIterate (hV : (⨆ i : ι, V_i i) = ⊤)
    (hAsym : IsPrimalSelfAdjoint A) (hApos : IsPrimalCoercive A)
    (hwBsym : IsDualSelfAdjoint wB) (hwBpos : IsDualCoercive wB) (f : Module.Dual ℝ V) (s : ℕ) :
    pcgRecIterate V_i A wB f s = cgIterate V_i A wB f s := by
  let B := inducedPrecond V_i wB
  obtain ⟨hr_eq, hu_mem, -⟩ := pcgState_residual_and_krylov A B f s
  rw [← precondOp_def] at hu_mem
  refine (cgIterate_galerkin_iff hApos f s _).mp ⟨hu_mem, fun z hz ↦ ?_⟩
  change A (pcgState A B f s).1 z = f z
  by_cases hnz : ∀ j < s, (pcgState A B f j).2.1 ≠ 0
  · obtain ⟨_, hO3, _, hK_le⟩ := pcgState_invariants hAsym hApos
      (isDualSelfAdjoint_inducedPrecond V_i hwBsym) (isDualCoercive_inducedPrecond hV hwBpos)
      f s hnz
    rw [← precondOp_def] at hK_le
    have hker : Submodule.span ℝ ((fun i : ℕ ↦ (pcgState A B f i).2.2) '' Set.Iio s) ≤
        LinearMap.ker (pcgState A B f s).2.1 := by
      rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; exact hO3 i s hi le_rfl
    have hrz : (pcgState A B f s).2.1 z = 0 := hker (hK_le hz)
    rw [hr_eq, LinearMap.sub_apply] at hrz; linarith
  · push Not at hnz; rcases hnz with ⟨j, hj, hrj⟩
    have hrs : (pcgState A B f s).2.1 = 0 := Nat.le_induction hrj
      (fun m _ ihm ↦ by change (pcgState A B f m).2.1 - _ = 0; rw [ihm]; simp) s hj.le
    rw [hr_eq, sub_eq_zero] at hrs; exact LinearMap.congr_fun hrs.symm z

/-- Identity of the algorithmic and variational preconditioned CG iterates on $\underline{V}$. -/
theorem extendedPcgRecIterate_eq_extendedCgIterate (hV : (⨆ i : ι, V_i i) = ⊤)
    (hAsym : IsPrimalSelfAdjoint A) (hApos : IsPrimalCoercive A)
    (hwBsym : IsDualSelfAdjoint wB) (hwBpos : IsDualCoercive wB) (f : Module.Dual ℝ V) (s : ℕ) :
    extendedPcgRecIterate V_i A wB f s = extendedCgIterate V_i A wB f s := by
  have hmem_rec : extendedPcgRecIterate V_i A wB f s ∈ eKrylov V_i A wB f s := by
    have h := (pcgState_residual_and_krylov (extendedOp V_i A) wB (extendedRhs V_i f) s).2.1
    rwa [← extendedPrecondOp_def] at h
  refine injOn_sumOp_krylovSubspace V_i A hwBpos f s hmem_rec
    (extendedCgIterate_mem_krylovSubspace V_i A wB f s) ?_
  rw [sumOp_extendedPcgRecIterate, pcgRecIterate_eq_cgIterate hV hAsym hApos hwBsym hwBpos,
    sumOp_extendedCgIterate_aux hApos hwBpos f s]

/-- Equivalence of preconditioned Conjugate Gradient on $V$ and on $\underline{V}$:
$S \underline{u}_s = u_s$ and
$\|\underline{u} - \underline{u}_s\|_{\underline{A}} = \|u - u_s\|_A$. -/
theorem thm_krylov_iteration_cg (hV : (⨆ i : ι, V_i i) = ⊤)
    (hAsym : IsPrimalSelfAdjoint A) (hApos : IsPrimalCoercive A)
    (hwBsym : IsDualSelfAdjoint wB) (hwBpos : IsDualCoercive wB) (f : Module.Dual ℝ V) (s : ℕ) :
    sumOp V_i (extendedCgIterate V_i A wB f s) = cgIterate V_i A wB f s ∧
      ∀ {u : V}, A u = f → ∀ {wu : ExtendedSpace V_i},
        extendedOp V_i A wu = extendedRhs V_i f →
        primalEnergyNorm (extendedOp V_i A) (wu - extendedCgIterate V_i A wB f s) =
          primalEnergyNorm A (u - cgIterate V_i A wB f s) := by
  have hS : sumOp V_i (extendedCgIterate V_i A wB f s) = cgIterate V_i A wB f s := by
    rw [← extendedPcgRecIterate_eq_extendedCgIterate hV hAsym hApos hwBsym hwBpos,
      ← pcgRecIterate_eq_cgIterate hV hAsym hApos hwBsym hwBpos, sumOp_extendedPcgRecIterate]
  refine ⟨hS, fun {u} hu {wu} hwu ↦ ?_⟩
  have hSu := hApos.injective (((extendedOp_eq_extendedRhs_iff hV A f wu).mp hwu).trans hu.symm)
  rw [primalEnergyNorm_extendedOp, map_sub, hSu, hS]

/-- Unique variational optimality of `minresIterate` on $K_s(T, B f)$ without coercivity of $A$. -/
theorem existsUnique_minresIterate_minimizer (hV : (⨆ i : ι, V_i i) = ⊤)
    (hAbij : Function.Bijective A) (hAsym : IsPrimalSelfAdjoint A)
    (hwBsym : IsDualSelfAdjoint wB) (hwBpos : IsDualCoercive wB)
    (f : Module.Dual ℝ V) (s : ℕ) (v₀ : V) :
    (v₀ ∈ (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) s ∧
      ∀ v ∈ (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) s,
        dualEnergyNorm (inducedPrecond V_i wB) (A v₀ - f) ≤
          dualEnergyNorm (inducedPrecond V_i wB) (A v - f)) ↔
      v₀ = minresIterate V_i A wB f s := by
  obtain ⟨hMsym, hMpos, hnorm⟩ := normalOp_props hV hAbij hAsym hwBsym hwBpos
  obtain ⟨u, hu⟩ := hAbij.2 f; dsimp only [minresIterate]
  refine epsilon_subtype_of_existsUnique (U := pKrylov V_i A wB f s)
    (Q := fun w ↦ ∀ v ∈ pKrylov V_i A wB f s, dualEnergyNorm (inducedPrecond V_i wB) (A w - f) ≤
      dualEnergyNorm (inducedPrecond V_i wB) (A v - f)) ?_ v₀
  simpa only [hnorm hu] using existsUnique_primalEnergyNorm_minimizer hMsym hMpos _ u

private lemma extendedMinresIterate_spec (hV : (⨆ i : ι, V_i i) = ⊤)
    (hAbij : Function.Bijective A) (hAsym : IsPrimalSelfAdjoint A)
    (hwBsym : IsDualSelfAdjoint wB) (hwBpos : IsDualCoercive wB) (f : Module.Dual ℝ V) (s : ℕ) :
    sumOp V_i (extendedMinresIterate V_i A wB f s) = minresIterate V_i A wB f s ∧
      ∀ wv₀ : ExtendedSpace V_i,
        (wv₀ ∈ eKrylov V_i A wB f s ∧ ∀ wv ∈ eKrylov V_i A wB f s,
          dualEnergyNorm wB (extendedOp V_i A wv₀ - extendedRhs V_i f) ≤
            dualEnergyNorm wB (extendedOp V_i A wv - extendedRhs V_i f)) ↔
          wv₀ = extendedMinresIterate V_i A wB f s := by
  dsimp only [extendedMinresIterate, eKrylov]
  exact pullback_krylov_epsilon hwBpos (minresIterate_mem_krylovSubspace V_i A wB f s)
    (wQ := fun wv₀ ↦ ∀ wv ∈ eKrylov V_i A wB f s,
      dualEnergyNorm wB (extendedOp V_i A wv₀ - extendedRhs V_i f) ≤
        dualEnergyNorm wB (extendedOp V_i A wv - extendedRhs V_i f)) fun w hw ↦
    pullback_krylov_le_iff hwBpos (fun v ↦ dualEnergyNorm (inducedPrecond V_i wB) (A v - f))
      (fun wv ↦ dualEnergyNorm wB (extendedOp V_i A wv - extendedRhs V_i f))
      (fun wv ↦ by rw [extendedOp_sub_extendedRhs, dualEnergyNorm_dualMap_sumOp])
      (existsUnique_minresIterate_minimizer hV hAbij hAsym hwBsym hwBpos f s) hw

/-- Unique variational optimality of `extendedMinresIterate` on
$K_s(\underline{T}, \underline{B}\underline{f})$ without coercivity of $A$. -/
theorem existsUnique_extendedMinresIterate_minimizer (hV : (⨆ i : ι, V_i i) = ⊤)
    (hAbij : Function.Bijective A) (hAsym : IsPrimalSelfAdjoint A)
    (hwBsym : IsDualSelfAdjoint wB) (hwBpos : IsDualCoercive wB)
    (f : Module.Dual ℝ V) (s : ℕ) (wv₀ : ExtendedSpace V_i) :
    (wv₀ ∈ (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s ∧
      ∀ wv ∈ (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s,
        dualEnergyNorm wB (extendedOp V_i A wv₀ - extendedRhs V_i f) ≤
          dualEnergyNorm wB (extendedOp V_i A wv - extendedRhs V_i f)) ↔
      wv₀ = extendedMinresIterate V_i A wB f s :=
  (extendedMinresIterate_spec hV hAbij hAsym hwBsym hwBpos f s).2 wv₀

/-- Equivalence of preconditioned MINRES on $V$ and on $\underline{V}$ without coercivity of $A$:
$S \underline{u}_s = u_s$, $\underline{r}_s = S^* r_s$, and
$\|\underline{r}_s\|_{\underline{B}} = \|r_s\|_B$. -/
theorem thm_krylov_iteration_minres (hV : (⨆ i : ι, V_i i) = ⊤)
    (hAbij : Function.Bijective A) (hAsym : IsPrimalSelfAdjoint A)
    (hwBsym : IsDualSelfAdjoint wB) (hwBpos : IsDualCoercive wB)
    (f : Module.Dual ℝ V) (s : ℕ) :
    sumOp V_i (extendedMinresIterate V_i A wB f s) = minresIterate V_i A wB f s ∧
      extendedOp V_i A (extendedMinresIterate V_i A wB f s) - extendedRhs V_i f =
        (sumOp V_i).dualMap (A (minresIterate V_i A wB f s) - f) ∧
      dualEnergyNorm wB
          (extendedOp V_i A (extendedMinresIterate V_i A wB f s) - extendedRhs V_i f) =
        dualEnergyNorm (inducedPrecond V_i wB) (A (minresIterate V_i A wB f s) - f) := by
  have hS := (extendedMinresIterate_spec hV hAbij hAsym hwBsym hwBpos f s).1
  have hres : extendedOp V_i A (extendedMinresIterate V_i A wB f s) - extendedRhs V_i f =
      (sumOp V_i).dualMap (A (minresIterate V_i A wB f s) - f) := by
    rw [extendedOp_sub_extendedRhs, hS]
  exact ⟨hS, hres, by rw [hres, dualEnergyNorm_dualMap_sumOp]⟩
end OverlappingKrylov
end Papers.arxiv_2408_17273
