module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. O. Heymans, N. F. Svaiter, B. F.
   Svaiter, A. M. S. Macêdo, "Bounds in partition functions of the continuous random field Ising
   model", arXiv:2408.14184 (v1), https://arxiv.org/abs/2408.14184v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14184.Defs
public import Papers.arxiv_2408_14184.FreeDiagonalization
public import Mathlib.LinearAlgebra.UnitaryGroup

import Papers.arxiv_2408_14184.DistributionalZeta
import Papers.arxiv_2408_14184.PartitionBounds

/-!
# Partition Function Sandwich, Symmetry Breaking, and Guerra Interpolation

End-to-end synthesis of the partition function moment bounds, $\mathbb{Z}_2 \times
\mathcal{O}(k-1)$ symmetry-breaking stabilizer analysis, Guerra-type interpolation between the
diagonal ansatz and the full $k$-field multiplet, intended-domain joint-satisfiability checks,
and compiled-source discrepancy counterexamples for G. O. Heymans, N. F. Svaiter,
B. F. Svaiter, and A. M. S. Macêdo, *"Bounds in partition functions of the continuous random
field Ising model"* (`arXiv:2408.14184v1`).

## Main declarations

- `latticePartitionFunction_moment_bounds`, `latticeLowerPartition_eq_diagonalized`,
  `latticeUpperPartition_eq_diagonalized`: complete two-sided partition function bounds
  $Z_{\mathrm{L}}^{(k)} \le \mathbb{E}[Z^k] \le Z_{\mathrm{U}}^{(k)}$ and exact equivalence
  of the bounding partition functions with the diagonalized $\mathbb{Z}_2 \times \mathcal{O}(k-1)$
  functional integrals.
- `z2OrthogonalAct`, `stabilizer_z2_breaking_iff`, `stabilizer_orthogonal_breaking_iff`:
  group action of $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ on $(\phi, \phi_\perp)$ and
  characterization of the two symmetry-breaking channels
  $\mathbb{Z}_2 \times \mathcal{O}(k-1) \to \mathcal{O}(k-1)$ and
  $\mathbb{Z}_2 \times \mathcal{O}(k-1) \to \mathcal{O}(k-2)$.
- `guerraInterpMatrix_zero`, `guerraInterpMatrix_one`, `guerraInterpMatrix_mul_self_of_nonneg`,
  `continuumGuerraBoundAction`, `continuumGuerraBoundAction_zero_eq_diagonalAnsatz`,
  `continuumGuerraBoundAction_one_eq_boundAction`: Guerra-type interpolation matrix $A(t)$
  connecting the diagonal ansatz ($t = 0$) with the full $\mathbb{Z}_2 \times \mathcal{O}(k-1)$
  bounding action ($t = 1$).
- `exampleLatticeK`, `example_joint_satisfiability`: non-degenerate two-site, three-replica
  instantiation verifying joint satisfiability of all hypotheses.
- `erratum_eq9_sign_counterexample`, `erratum_eq10_gamma_sign_counterexample`: compiling
  counterexamples witnessing the two sign discrepancies in `arXiv:2408.14184v1`.

## Source correspondence

- `main.tex` (`arXiv:2408.14184v1`): Eqs. (29)–(32) (`main.tex:530–544`) and Section
  *"Conclusions"* (`main.tex:547–558`).

## Formalization Notes

- `erratum_eq9_sign_counterexample` and `erratum_eq10_gamma_sign_counterexample` witness the
  missing minus sign in Eq. (10) (`main.tex:349`) and the $+\gamma$ sign typo in Eq. (11)
  (`main.tex:357`), documented alongside the finite-lattice Lebesgue regularization of the formal
  functional integrals in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2408_14184

open MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Laplacian Matrix

public section

private lemma posSemidef_quad_nonneg {Λ : Type*} [Fintype Λ]
    {K : Matrix Λ Λ ℝ} (hK : K.PosSemidef) (φ : Λ → ℝ) :
    0 ≤ ∑ x : Λ, ∑ y : Λ, φ x * K x y * φ y := by
  classical
  have h := hK.2 (Finsupp.equivFunOnFinite.symm φ)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h
  have hterm : ∀ x : Λ,
      ((Finsupp.equivFunOnFinite.symm φ).sum fun j xj ↦
        star (Finsupp.equivFunOnFinite.symm φ x) * K x j * xj) =
      ∑ y : Λ, φ x * K x y * φ y := by
    intro x
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [Finsupp.equivFunOnFinite_symm_apply_apply]
  simp_rw [hterm] at h
  exact h

private noncomputable def orthogonalFieldMeasurableEquiv {Λ : Type*} [Fintype Λ] {k : ℕ}
    {O : Matrix (Fin k) (Fin k) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    (Fin k → Λ → ℝ) ≃ᵐ (Fin k → Λ → ℝ) :=
  Homeomorph.toMeasurableEquiv
    { toFun := rotateMultiField k O
      invFun := rotateMultiField k Oᵀ
      left_inv := rotateMultiField_transpose_rotateMultiField hO
      right_inv := rotateMultiField_rotateMultiField_transpose hO
      continuous_toFun := continuous_pi fun i ↦ continuous_pi fun x ↦ by
        simp only [rotateMultiField_apply]
        continuity
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun x ↦ by
        simp only [rotateMultiField_apply]
        continuity }

/-! ### End-to-End Partition Function Moment Bounds & Diagonalized Integral Form -/

/-- **Main partition function sandwich theorem** (Eq. (30), `main.tex:537–539`):
for $k \ge 1$, positive semidefinite kinetic operator $K$, quartic coupling $\lambda_0 > 0$,
disorder amplitude $\sigma \in \mathbb{R}$, and external source $j : \Lambda \to \mathbb{R}$,
$$Z_{\mathrm{L},\Lambda}^{(k)}(j) \le \mathbb{E}_h\!\left[Z_\Lambda(j, h)^k\right]
  \le Z_{\mathrm{U},\Lambda}^{(k)}(j).$$ -/
theorem latticePartitionFunction_moment_bounds {Λ : Type*} [Fintype Λ]
    {k : ℕ} (hk : 1 ≤ k) {K : Matrix Λ Λ ℝ} (hK : K.PosSemidef)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (σ : ℝ) (j : Λ → ℝ) :
    latticeLowerPartition k K lam₀ σ j ≤
        ∫ h, latticePartitionFunction K lam₀ j h ^ k ∂gaussianDisorderMeasure Λ σ ∧
      (∫ h, latticePartitionFunction K lam₀ j h ^ k ∂gaussianDisorderMeasure Λ σ) ≤
        latticeUpperPartition k K lam₀ σ j := by
  rw [expectation_latticePartitionFunction_pow_eq k K (posSemidef_quad_nonneg hK) hlam σ j]
  exact ⟨latticeLowerPartition_le_effective hk hK hlam σ j,
    effective_le_latticeUpperPartition hk hK hlam σ j⟩

/-- Diagonalized $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ representation of the lower bounding
partition function $Z_{\mathrm{L},\Lambda}^{(k)}(0)$ via orthogonal change of variables
$\Phi = O\psi$ (Eqs. (29) and (31), `main.tex:530–544`). -/
theorem latticeLowerPartition_eq_diagonalized {Λ : Type*} [Fintype Λ]
    {k : ℕ} (hk : 1 ≤ k) {O : Matrix (Fin k) (Fin k) ℝ} (hO : IsDiagonalizingOrthogonal k O)
    (K : Matrix Λ Λ ℝ) (lam₀ σ : ℝ) :
    latticeLowerPartition k K lam₀ σ 0 =
      ∫ ψ : Fin k → Λ → ℝ,
        Real.exp (-latticeDiagonalizedBoundAction k K lam₀ σ
          (longitudinalMode hk ψ) (transverseModes hk ψ)) := by
  rw [latticeLowerPartition_apply]
  let e := orthogonalFieldMeasurableEquiv (Λ := Λ) hO.1
  have hmp : MeasurePreserving e volume volume :=
    measurePreserving_orthogonalFieldTransform (Λ := Λ) hO.1
  rw [← hmp.integral_comp'
    (fun Φ : Fin k → Λ → ℝ ↦ Real.exp (-latticeUpperAction k K lam₀ σ Φ 0))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦ ?_)
  change Real.exp (-latticeUpperAction k K lam₀ σ (rotateMultiField k O ψ) 0) = _
  rw [(latticeBoundAction_diagonalize hk K lam₀ σ hO.1 (hO.2 hk)
    (rotateMultiField k O ψ) ψ (fun i x ↦ rotateMultiField_apply k O ψ i x)).1]
  rfl

/-- Diagonalized $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ representation of the upper bounding
partition function $Z_{\mathrm{U},\Lambda}^{(k)}(0)$ via orthogonal change of variables
$\Phi = O\psi$ (Eqs. (29) and (32), `main.tex:530–544`). -/
theorem latticeUpperPartition_eq_diagonalized {Λ : Type*} [Fintype Λ]
    {k : ℕ} (hk : 1 ≤ k) {O : Matrix (Fin k) (Fin k) ℝ} (hO : IsDiagonalizingOrthogonal k O)
    (K : Matrix Λ Λ ℝ) (lam₀ σ : ℝ) :
    latticeUpperPartition k K lam₀ σ 0 =
      ∫ ψ : Fin k → Λ → ℝ,
        Real.exp (-latticeDiagonalizedBoundAction k K (lam₀ / k) σ
          (longitudinalMode hk ψ) (transverseModes hk ψ)) := by
  rw [latticeUpperPartition_apply]
  let e := orthogonalFieldMeasurableEquiv (Λ := Λ) hO.1
  have hmp : MeasurePreserving e volume volume :=
    measurePreserving_orthogonalFieldTransform (Λ := Λ) hO.1
  rw [← hmp.integral_comp'
    (fun Φ : Fin k → Λ → ℝ ↦ Real.exp (-latticeLowerAction k K lam₀ σ Φ 0))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦ ?_)
  change Real.exp (-latticeLowerAction k K lam₀ σ (rotateMultiField k O ψ) 0) = _
  rw [(latticeBoundAction_diagonalize hk K lam₀ σ hO.1 (hO.2 hk)
    (rotateMultiField k O ψ) ψ (fun i x ↦ rotateMultiField_apply k O ψ i x)).2]
  rfl

/-! ### Symmetry Breaking Channels of $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ -/

/-- Group action of $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ on the constant order-parameter
space $\mathbb{R} \times \mathbb{R}^{k-1}$ given by
$(\varepsilon, R) \cdot (\phi, v) = (\varepsilon \phi, R v)$. -/
def z2OrthogonalAct {k : ℕ} (ε : Units ℤ) (R : Matrix.orthogonalGroup (Fin (k - 1)) ℝ)
    (p : ℝ × (Fin (k - 1) → ℝ)) : ℝ × (Fin (k - 1) → ℝ) :=
  ((ε : ℝ) * p.1, fun a : Fin (k - 1) ↦ ∑ b : Fin (k - 1), (R : Matrix _ _ ℝ) a b * p.2 b)

lemma z2OrthogonalAct_def {k : ℕ} (ε : Units ℤ) (R : Matrix.orthogonalGroup (Fin (k - 1)) ℝ)
    (p : ℝ × (Fin (k - 1) → ℝ)) :
    z2OrthogonalAct ε R p =
      ((ε : ℝ) * p.1, fun a : Fin (k - 1) ↦ ∑ b : Fin (k - 1), (R : Matrix _ _ ℝ) a b * p.2 b) := by
  rfl

@[simp, grind =]
lemma z2OrthogonalAct_fst {k : ℕ} (ε : Units ℤ) (R : Matrix.orthogonalGroup (Fin (k - 1)) ℝ)
    (p : ℝ × (Fin (k - 1) → ℝ)) :
    (z2OrthogonalAct ε R p).1 = (ε : ℝ) * p.1 := by rfl

@[simp, grind =]
lemma z2OrthogonalAct_snd {k : ℕ} (ε : Units ℤ) (R : Matrix.orthogonalGroup (Fin (k - 1)) ℝ)
    (p : ℝ × (Fin (k - 1) → ℝ)) (a : Fin (k - 1)) :
    (z2OrthogonalAct ε R p).2 a = ∑ b : Fin (k - 1), (R : Matrix _ _ ℝ) a b * p.2 b := by rfl

/-- Identity law for the $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ action. -/
theorem z2OrthogonalAct_one {k : ℕ} (p : ℝ × (Fin (k - 1) → ℝ)) :
    z2OrthogonalAct (1 : Units ℤ) (1 : Matrix.orthogonalGroup (Fin (k - 1)) ℝ) p = p := by
  ext <;> simp [Matrix.one_apply]

/-- Multiplicativity law for the $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ action. -/
theorem z2OrthogonalAct_mul {k : ℕ} (ε₁ ε₂ : Units ℤ)
    (R₁ R₂ : Matrix.orthogonalGroup (Fin (k - 1)) ℝ) (p : ℝ × (Fin (k - 1) → ℝ)) :
    z2OrthogonalAct (ε₁ * ε₂) (R₁ * R₂) p =
      z2OrthogonalAct ε₁ R₁ (z2OrthogonalAct ε₂ R₂ p) := by
  ext
  · simp [mul_assoc]
  · simp only [z2OrthogonalAct_snd, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring

/-- **Symmetry-breaking channel (i)**: $\mathbb{Z}_2 \times \mathcal{O}(k-1) \to
\mathcal{O}(k-1)$ (`main.tex` line 557). When the longitudinal field acquires a nonzero
expectation $\phi \ne 0$ while the transverse multiplet vanishes ($v = 0$), the stabilizer
subgroup is $\{1\} \times \mathcal{O}(k-1) \cong \mathcal{O}(k-1)$. -/
theorem stabilizer_z2_breaking_iff {k : ℕ} {ϕ : ℝ} (hϕ : ϕ ≠ 0)
    (ε : Units ℤ) (R : Matrix.orthogonalGroup (Fin (k - 1)) ℝ) :
    z2OrthogonalAct ε R (ϕ, 0) = (ϕ, 0) ↔ ε = 1 := by
  constructor
  · intro hstab
    have h1 : (ε : ℝ) * ϕ = ϕ := congrArg Prod.fst hstab
    have hε : (ε : ℝ) = 1 := mul_right_cancel₀ hϕ (by simpa using h1)
    exact Units.ext (Int.cast_injective (show ((ε : ℤ) : ℝ) = ((1 : ℤ) : ℝ) by simpa using hε))
  · rintro rfl
    ext <;> simp

/-- **Symmetry-breaking channel (ii)**: $\mathbb{Z}_2 \times \mathcal{O}(k-1) \to
\mathcal{O}(k-2)$ (`main.tex` line 557). For $k \ge 2$, when both $\phi \ne 0$ and a transverse
component $v = r e_0$ ($r \ne 0$) condense, $(\varepsilon, R)$ stabilizes $(\phi, v)$ if and
only if $\varepsilon = 1$, $R$ fixes $e_0$, and the $(k - 2) \times (k - 2)$ minor
`R.submatrix Fin.succ Fin.succ` belongs to $\mathcal{O}(k - 2)$. -/
theorem stabilizer_orthogonal_breaking_iff {k : ℕ} (hk : 2 ≤ k) {ϕ r : ℝ}
    (hϕ : ϕ ≠ 0) (hr : r ≠ 0)
    (ε : Units ℤ) (R : Matrix.orthogonalGroup (Fin (k - 1)) ℝ) :
    let z : Fin (k - 1) := ⟨0, by omega⟩
    let idx : Fin (k - 2) → Fin (k - 1) := fun i ↦ ⟨i.val + 1, by omega⟩
    let v : Fin (k - 1) → ℝ := fun a ↦ if a = z then r else 0
    z2OrthogonalAct ε R (ϕ, v) = (ϕ, v) ↔
      ε = 1 ∧ (R : Matrix _ _ ℝ) z z = 1 ∧
      (∀ a : Fin (k - 1), a ≠ z → (R : Matrix _ _ ℝ) a z = 0) ∧
      (∀ b : Fin (k - 1), b ≠ z → (R : Matrix _ _ ℝ) z b = 0) ∧
      ((R : Matrix _ _ ℝ).submatrix idx idx) ∈
        Matrix.orthogonalGroup (Fin (k - 2)) ℝ := by
  intro z idx v
  constructor
  · intro hstab
    have h1 : (ε : ℝ) * ϕ = ϕ := congrArg Prod.fst hstab
    have hε : (ε : ℝ) = 1 := mul_right_cancel₀ hϕ (by simpa using h1)
    have hε1 : ε = 1 := Units.ext (Int.cast_injective
      (show ((ε : ℤ) : ℝ) = ((1 : ℤ) : ℝ) by simpa using hε))
    have h2 : ∀ a : Fin (k - 1), (R : Matrix _ _ ℝ) a z * r = v a := by
      intro a
      have ha := congrFun (congrArg Prod.snd hstab) a
      simpa [z2OrthogonalAct_snd, v] using ha
    have hRzz : (R : Matrix _ _ ℝ) z z = 1 :=
      mul_right_cancel₀ hr (by simpa [v] using h2 z)
    have hRaz : ∀ a : Fin (k - 1), a ≠ z → (R : Matrix _ _ ℝ) a z = 0 := by
      intro a ha
      exact mul_right_cancel₀ hr (by simpa [v, ha] using h2 a)
    have hRzb : ∀ b : Fin (k - 1), b ≠ z → (R : Matrix _ _ ℝ) z b = 0 := by
      have horth : (R : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) *
          (R : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ)ᵀ = 1 :=
        orthogonalGroup_mul_transpose_self R.2
      have hnorm_row : ∑ b : Fin (k - 1), (R : Matrix _ _ ℝ) z b ^ 2 = 1 := by
        have hzz := congrFun (congrFun horth z) z
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at hzz
        exact hzz
      have hsplit : ∑ b : Fin (k - 1), (R : Matrix _ _ ℝ) z b ^ 2 =
          (R : Matrix _ _ ℝ) z z ^ 2 +
            ∑ b ∈ Finset.univ.erase z, (R : Matrix _ _ ℝ) z b ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
      have htail_zero : ∑ b ∈ Finset.univ.erase z, (R : Matrix _ _ ℝ) z b ^ 2 = 0 := by
        linarith [show (R : Matrix _ _ ℝ) z z ^ 2 = 1 by rw [hRzz]; ring]
      intro b hb
      have hsq : (R : Matrix _ _ ℝ) z b ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp htail_zero b
          (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
      exact sq_eq_zero_iff.mp hsq
    have hidx_inj : Function.Injective idx := by
      intro i₁ i₂ h
      ext
      have := congrArg Fin.val h
      simp only [idx] at this
      omega
    have hidx_ne_z : ∀ i : Fin (k - 2), idx i ≠ z := by
      intro i h
      have := congrArg Fin.val h
      simp only [idx, z] at this
      omega
    have hsub_orth : ((R : Matrix _ _ ℝ).submatrix idx idx) ∈
        Matrix.orthogonalGroup (Fin (k - 2)) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      have horth : (R : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ)ᵀ *
          (R : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) = 1 :=
        orthogonalGroup_transpose_mul_self R.2
      have hij := congrFun (congrFun horth (idx i)) (idx j)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Matrix.one_apply] at hij ⊢
      have hsplit : ∑ m : Fin (k - 1), (R : Matrix _ _ ℝ) m (idx i) *
          (R : Matrix _ _ ℝ) m (idx j) =
          (R : Matrix _ _ ℝ) z (idx i) * (R : Matrix _ _ ℝ) z (idx j) +
            ∑ m : Fin (k - 2), (R : Matrix _ _ ℝ) (idx m) (idx i) *
              (R : Matrix _ _ ℝ) (idx m) (idx j) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
        congr 1
        refine (Finset.sum_bij (fun (m : Fin (k - 2)) _ ↦ idx m)
          (fun m _ ↦ Finset.mem_erase.mpr ⟨hidx_ne_z m, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ hidx_inj h)
          (fun b hb ↦ ?_)
          (fun _ _ ↦ rfl)).symm
        obtain ⟨hbz, _⟩ := Finset.mem_erase.mp hb
        have hb0 : b.val ≠ 0 := fun h0 ↦ hbz (Fin.ext h0)
        refine ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        simp only [idx]
        omega
      rw [hsplit, hRzb (idx i) (hidx_ne_z i), zero_mul, zero_add] at hij
      simpa [hidx_inj.eq_iff] using hij
    exact ⟨hε1, hRzz, hRaz, hRzb, hsub_orth⟩
  · rintro ⟨rfl, hRzz, hRaz, _, _⟩
    ext a
    · simp
    · simp only [z2OrthogonalAct_snd, v, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      by_cases ha : a = z
      · subst ha; simp [hRzz]
      · simp [ha, hRaz a ha]

/-! ### Guerra-Type Interpolation Between Diagonal Ansatz and Full Multiplet -/

/-- At $t = 0$, the Guerra interpolation matrix $A(0)$ projects onto the longitudinal mode
$\phi$, annihilating the $k - 1$ transverse modes (`main.tex` line 558). -/
theorem guerraInterpMatrix_zero (k : ℕ) :
    guerraInterpMatrix k 0 = Matrix.diagonal (fun i : Fin k ↦ if i.val = 0 then 1 else 0) := by
  ext i j
  rw [guerraInterpMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val = 0 <;> simp [hi]
  · simp [hij]

/-- At $t = 1$, the Guerra interpolation matrix $A(1) = I_k$ recovers the full $k$-field
multiplet (`main.tex` line 558). -/
theorem guerraInterpMatrix_one (k : ℕ) :
    guerraInterpMatrix k 1 = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val = 0 <;> simp [guerraInterpMatrix_apply, hi]
  · simp [guerraInterpMatrix_apply, hij]

/-- For $t \ge 0$, $A(t)^2 = \mathrm{diag}(1, t, \dots, t)$ scales the transverse kinetic and
quartic weights linearly in $t \in [0, 1]$ (`main.tex` line 558). -/
theorem guerraInterpMatrix_mul_self_of_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    guerraInterpMatrix k t * guerraInterpMatrix k t =
      Matrix.diagonal (fun i : Fin k ↦ if i.val = 0 then 1 else t) := by
  ext i j
  rw [guerraInterpMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val = 0
    · simp [hi]
    · simp [hi, ← sq, Real.sq_sqrt ht]
  · simp [hij]

/-- Guerra-interpolated action obtained by evaluating the diagonalized bounding action
$S_{\#}^{(k)}$ on the interpolated multiplet $\tilde{\psi}(x) = A(t)\tilde{\Phi}(x)$
(`main.tex` line 558). -/
noncomputable def continuumGuerraBoundAction (d k : ℕ) (m₀ lamSharp σ t : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕPerp : Fin (k - 1) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  continuumDiagonalizedBoundAction d k m₀ lamSharp σ ϕ
    (fun a x ↦ Real.sqrt t * ϕPerp a x)

lemma continuumGuerraBoundAction_def (d k : ℕ) (m₀ lamSharp σ t : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕPerp : Fin (k - 1) → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumGuerraBoundAction d k m₀ lamSharp σ t ϕ ϕPerp =
      continuumDiagonalizedBoundAction d k m₀ lamSharp σ ϕ
        (fun a x ↦ Real.sqrt t * ϕPerp a x) := by rfl

@[simp, grind =]
lemma continuumGuerraBoundAction_apply (d k : ℕ) (m₀ lamSharp σ t : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕPerp : Fin (k - 1) → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumGuerraBoundAction d k m₀ lamSharp σ t ϕ ϕPerp =
      continuumDiagonalizedBoundAction d k m₀ lamSharp σ ϕ
        (fun a x ↦ Real.sqrt t * ϕPerp a x) := by rfl

/-- At $t = 0$, the Guerra-interpolated action reduces to the single-field diagonal-ansatz
action $\int dx\, [\frac{1}{2}\phi(-\Delta + m_0^2 - k\sigma^2)\phi + \frac{\lambda_{\#}}{24}
\phi^4]$ (`main.tex` line 558). -/
theorem continuumGuerraBoundAction_zero_eq_diagonalAnsatz (d k : ℕ) (m₀ lamSharp σ : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕPerp : Fin (k - 1) → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumGuerraBoundAction d k m₀ lamSharp σ 0 ϕ ϕPerp =
      ∫ x : EuclideanSpace ℝ (Fin d),
        ((1 / 2 : ℝ) * ϕ x * (-Laplacian.laplacian ϕ x + (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * ϕ x) +
          (lamSharp / 24) * ϕ x ^ 4) := by
  rw [continuumGuerraBoundAction_apply, continuumDiagonalizedBoundAction_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Real.sqrt_zero, zero_mul, sq, mul_zero, Finset.sum_const_zero, add_zero]
  ring

/-- At $t = 1$, the Guerra-interpolated action coincides with the full
$\mathbb{Z}_2 \times \mathcal{O}(k-1)$ bounding action $S_{\#}^{(k)}(\phi, \phi_a)$
(`main.tex` line 558). -/
theorem continuumGuerraBoundAction_one_eq_boundAction (d k : ℕ) (m₀ lamSharp σ : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕPerp : Fin (k - 1) → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumGuerraBoundAction d k m₀ lamSharp σ 1 ϕ ϕPerp =
      continuumDiagonalizedBoundAction d k m₀ lamSharp σ ϕ ϕPerp := by
  simp [continuumGuerraBoundAction_apply]

/-! ### Non-Degenerate Intended-Domain Instantiation & Compiled-Source Counterexamples -/

/-- Concrete strictly positive definite $2 \times 2$ lattice kinetic matrix
$K = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$ representing the discrete
one-dimensional Laplacian plus unit mass on two coupled sites. -/
def exampleLatticeK : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else -1

lemma exampleLatticeK_def :
    exampleLatticeK = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1 := by rfl

@[simp, grind =]
lemma exampleLatticeK_apply (i j : Fin 2) :
    exampleLatticeK i j = if i = j then 2 else -1 := by rfl

/-- `exampleLatticeK` is symmetric and positive semidefinite (in fact strictly positive
definite, since $\langle \varphi, K \varphi \rangle = \varphi_0^2 + (\varphi_0 - \varphi_1)^2
+ \varphi_1^2 \ge 0$). -/
theorem exampleLatticeK_posSemidef : exampleLatticeK.PosSemidef := by
  refine ⟨?_, fun φ ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleLatticeK_apply]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hinner : ∀ i : Fin 2,
        (φ.sum fun j xj ↦ star (φ i) * exampleLatticeK i j * xj) =
          ∑ j : Fin 2, star (φ i) * exampleLatticeK i j * φ j :=
      fun i ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
    simp_rw [hinner]
    simp only [Fin.sum_univ_two, exampleLatticeK_apply, star_trivial, ↓reduceIte,
      zero_ne_one, one_ne_zero]
    nlinarith [sq_nonneg (φ 0), sq_nonneg (φ 1), sq_nonneg (φ 0 - φ 1)]

/-- **Joint satisfiability check** on a non-degenerate interacting two-site, three-replica
system ($k = 3$, $\Lambda = \mathrm{Fin}\ 2$, $K = \begin{pmatrix} 2 & -1 \\ -1 & 2
\end{pmatrix}$, $\lambda_0 = 24$, $\sigma = 1$): the partition function is strictly positive
and the two-sided moment sandwich $Z_{\mathrm{L}}^{(3)} \le \mathbb{E}[Z^3] \le
Z_{\mathrm{U}}^{(3)}$ holds simultaneously. -/
theorem example_joint_satisfiability :
    0 < latticePartitionFunction exampleLatticeK 24 0 0 ∧
      latticeLowerPartition 3 exampleLatticeK 24 1 0 ≤
        (∫ h, latticePartitionFunction exampleLatticeK 24 0 h ^ 3
          ∂gaussianDisorderMeasure (Fin 2) 1) ∧
      (∫ h, latticePartitionFunction exampleLatticeK 24 0 h ^ 3
        ∂gaussianDisorderMeasure (Fin 2) 1) ≤
        latticeUpperPartition 3 exampleLatticeK 24 1 0 := by
  refine ⟨latticePartitionFunction_pos exampleLatticeK
    (posSemidef_quad_nonneg exampleLatticeK_posSemidef) (by norm_num) 0 0, ?_⟩
  exact latticePartitionFunction_moment_bounds (by omega : 1 ≤ 3)
    exampleLatticeK_posSemidef (by norm_num) 1 0

/-- Non-collapse check on the concrete witness: the lower bounding partition function
$Z_{\mathrm{L},\Lambda}^{(3)}(0)$ is strictly positive. -/
theorem example_latticeLowerPartition_pos :
    0 < latticeLowerPartition 3 exampleLatticeK 24 1 0 :=
  latticeLowerPartition_pos 3 exampleLatticeK_posSemidef (by norm_num) 1 0

/-- **Counterexample witnessing sign discrepancy 1 (`arXiv:2408.14184v1`, Eq. (10),
`main.tex:349`)**: for the Dirac probability measure on `Unit` and constant positive partition
function $Z(\omega) = e > 0$, $\Psi'(0) = -1 \ne +1 = \mathbb{E}[\ln Z]$, confirming the
missing minus sign in $\mathbb{E}[W(j,h)] = -(d/ds)\Psi(s)|_{s=0^+}$. -/
theorem erratum_eq9_sign_counterexample :
    deriv (distributionalZeta (Measure.dirac ()) (fun _ : Unit ↦ Real.exp 1)) 0 = -1 ∧
      quenchedFreeEnergy (Measure.dirac ()) (fun _ : Unit ↦ Real.exp 1) = 1 ∧
      deriv (distributionalZeta (Measure.dirac ()) (fun _ : Unit ↦ Real.exp 1)) 0 ≠
        quenchedFreeEnergy (Measure.dirac ()) (fun _ : Unit ↦ Real.exp 1) := by
  have hzeta : distributionalZeta (Measure.dirac ()) (fun _ : Unit ↦ Real.exp 1) =
      fun s : ℝ ↦ Real.exp (-s) := by
    ext s
    simp [distributionalZeta_apply, Real.log_exp]
  have hderiv :
      deriv (distributionalZeta (Measure.dirac ()) (fun _ : Unit ↦ Real.exp 1)) 0 = -1 := by
    rw [hzeta]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).exp
    exact hd.deriv
  have hfree : quenchedFreeEnergy (Measure.dirac ()) (fun _ : Unit ↦ Real.exp 1) = 1 := by
    simp [quenchedFreeEnergy_apply, Real.log_exp]
  refine ⟨hderiv, hfree, ?_⟩
  linarith

/-- **Counterexample witnessing sign discrepancy 2 (`arXiv:2408.14184v1`, Eq. (11),
`main.tex:357`)**: for the Dirac probability measure on `Unit`, constant positive partition
function $Z(\omega) = 1$, and $c = 1$, the true quenched free energy is $\mathbb{E}[\ln Z] = 0$,
whereas replacing $-\gamma$ with $+\gamma$ in Eq. (11) yields
$\sum_{k=1}^\infty \frac{(-1)^{k+1}}{k \cdot k!} - \ln 1 + \gamma - E_1(1) = 2\gamma > 1 \ne 0$. -/
theorem erratum_eq10_gamma_sign_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let Z : Unit → ℝ := fun _ ↦ 1
    quenchedFreeEnergy P Z = 0 ∧
      ((∑' n : ℕ, (-1 : ℝ) ^ n * (1 : ℝ) ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) * ∫ ω, Z ω ^ (n + 1) ∂P) -
        Real.log 1 + Real.eulerMascheroniConstant + zetaRemainder P Z 1) =
        2 * Real.eulerMascheroniConstant ∧
      ((∑' n : ℕ, (-1 : ℝ) ^ n * (1 : ℝ) ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) * ∫ ω, Z ω ^ (n + 1) ∂P) -
        Real.log 1 + Real.eulerMascheroniConstant + zetaRemainder P Z 1) ≠
        quenchedFreeEnergy P Z := by
  intro P Z
  have hfree : quenchedFreeEnergy P Z = 0 := by
    simp [P, Z, quenchedFreeEnergy_apply]
  have hrem : zetaRemainder P Z 1 = -Real.expIntegralE1 1 := by
    simp [P, Z, zetaRemainder_apply]
  have hseries := Real.expIntegralE1_eq_tsum (x := 1) zero_lt_one
  have hsum_val :
      (∑' n : ℕ, (-1 : ℝ) ^ n * (1 : ℝ) ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) * ∫ ω, Z ω ^ (n + 1) ∂P) =
      Real.expIntegralE1 1 + Real.eulerMascheroniConstant := by
    have hint : ∀ n : ℕ, (∫ ω, Z ω ^ (n + 1) ∂P) = 1 := by
      intro n
      simp [P, Z]
    simp_rw [hint, mul_one]
    linarith [show Real.log 1 = 0 from Real.log_one]
  have hwrong :
      ((∑' n : ℕ, (-1 : ℝ) ^ n * (1 : ℝ) ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) * ∫ ω, Z ω ^ (n + 1) ∂P) -
        Real.log 1 + Real.eulerMascheroniConstant + zetaRemainder P Z 1) =
        2 * Real.eulerMascheroniConstant := by
    rw [hsum_val, hrem, Real.log_one]
    ring
  have hgamma := Real.one_half_lt_eulerMascheroniConstant
  refine ⟨hfree, hwrong, ?_⟩
  linarith

end

end Papers.arxiv_2408_14184
