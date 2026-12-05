module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Peter Schlosser,
   "Interpolation between domains of powers of operators in quaternionic Banach spaces",
   arXiv:2402.10383, https://arxiv.org/abs/2402.10383, DOI: https://doi.org/10.1090/proc/17020.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_2402_10383.UnboundedSSpectrum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Minimal-Growth Operators, Power-Domain Embeddings, and Ray Resolvent Calculus

This module formalizes minimal-growth operators, resolvent power estimates, closedness and
continuous embeddings of iterated operator domains, ray regularity and asymptotics of pseudo
$S$-resolvents, and the canonical $\ell^2(\mathbb{N}, \mathbb{H})$ witness from Section 3 of
Fabrizio Colombo and Peter Schlosser, *"Interpolation between domains of powers of operators in
quaternionic Banach spaces"* (`arXiv:2402.10383v1`), under standard Lean axioms:

It covers: (1) ray cones $S_\omega$, axial slice independence, and `IsMinimalGrowthOp` (Def. 3.2,
line 405); (2) resolvent power bounds, closedness of $T^n$, and continuous embeddings
$D(T^m) \hookrightarrow D(T^n)$ (Lemmas 3.3 & 3.4); (3) ray continuity, derivatives, and strong
asymptotics on $(0, \infty)$ (lines 526–541); and (4) the diagonal $\ell^2(\mathbb{N}, \mathbb{H})$
witness `diagMultOp`.

## Main declarations

- `Papers.arxiv_2402_10383.sRayPoint`, `Papers.arxiv_2402_10383.rayPointCanonical`,
  `Papers.arxiv_2402_10383.sRay`, `Papers.arxiv_2402_10383.IsMinimalGrowthOp`
- `Papers.arxiv_2402_10383.sResolventOp_sRayPoint_eq_rayPointCanonical`,
  `Papers.arxiv_2402_10383.sPencilOp_sRayPoint_apply`,
  `Papers.arxiv_2402_10383.norm_iteratedMulSResolventOp_le`
- `Papers.arxiv_2402_10383.isClosed_graph_iteratedOp`,
  `Papers.arxiv_2402_10383.completeSpace_domainPowSpace`,
  `Papers.arxiv_2402_10383.norm_domainPowSpaceEmbed_le`,
  `Papers.arxiv_2402_10383.domainPowSpaceEmbedCLM`
- `Papers.arxiv_2402_10383.mulSResolventOp_sub_mulSResolventOp`,
  `Papers.arxiv_2402_10383.continuousOn_iteratedMulSResolventOp_sRayPoint`,
  `Papers.arxiv_2402_10383.hasDerivAt_sResolventOp_sRayPoint`,
  `Papers.arxiv_2402_10383.hasDerivAt_pow_smul_sResolventOp_pow_apply`,
  `Papers.arxiv_2402_10383.tendsto_pow_smul_sResolventOp_pow_atTop`
- `Papers.arxiv_2402_10383.diagMultOp`, `Papers.arxiv_2402_10383.isMinimalGrowthOp_diagMultOp`

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2402.10383v1`), lines 316–386,
405, and 526–541. Note that Eq. (3.3) (line 308) defines $Q_s(T) := T^2 - 2 s_0 T + |s|^2$ (used in
lines 531, 540), whereas lines 373, 405, 449 write $+2 s_0 T$; since $|-2 s_0| = |2 s_0| \le 2|s|$,
all trinomial bounds hold unchanged with $-2 s_0$.
-/

@[expose] public noncomputable section

open Filter Topology MulOpposite Quaternion
open scoped Quaternion RightActions ENNReal NNReal Nat Papers.arxiv_2402_10383

namespace Papers.arxiv_2402_10383

/-! ### 1. Quaternionic ray cones, slice independence, and minimal-growth operators -/

section RayAndMinimalGrowth

/-- Point $t e^{I \omega} = t (\cos \omega + (\sin \omega) I) \in \mathbb{H}$ on $S_\omega$. -/
def sRayPoint (t ω : ℝ) (I : ℍ) : ℍ := t • ((Real.cos ω : ℍ) + Real.sin ω • I)

/-- Representation of `sRayPoint` via `Quaternion.sliceEmbed`. -/
theorem sRayPoint_eq_sliceEmbed (t ω : ℝ) (I : ℍ) :
    sRayPoint t ω I = t • Quaternion.sliceEmbed I (Complex.exp (ω * Complex.I)) := by
  rw [sRayPoint, Quaternion.sliceEmbed_def, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

@[simp, grind =] theorem re_sRayPoint (t ω : ℝ) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    (sRayPoint t ω I).re = t * Real.cos ω := by
  rw [sRayPoint_eq_sliceEmbed, Quaternion.re_smul, Quaternion.re_sliceEmbed hI,
    Complex.exp_ofReal_mul_I_re, smul_eq_mul]

@[simp, grind =] theorem norm_sRayPoint {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) : ‖sRayPoint t ω I‖ = t := by
  rw [sRayPoint_eq_sliceEmbed, norm_smul, Real.norm_of_nonneg ht, Quaternion.norm_sliceEmbed hI,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Two ray points with the same radius $t$ and angle $\omega$ lie on the same axial $2$-sphere. -/
theorem sRayPoint_mem_sAxialSphere (t ω : ℝ) {I J : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) (hJ : J ∈ Quaternion.imaginaryUnitSphere) :
    sRayPoint t ω J ∈ Quaternion.sAxialSphere (sRayPoint t ω I) := by
  rw [Quaternion.mem_sAxialSphere_iff, re_sRayPoint t ω hJ, re_sRayPoint t ω hI,
    sRayPoint_eq_sliceEmbed, sRayPoint_eq_sliceEmbed, norm_smul, norm_smul,
    Quaternion.norm_sliceEmbed hJ, Quaternion.norm_sliceEmbed hI]; exact ⟨rfl, rfl⟩

/-- Canonical ray point $t e^{\mathbf{i}\omega}$ along $\mathbf{i} = \langle 0, 1, 0, 0 \rangle$. -/
def rayPointCanonical (t ω : ℝ) : ℍ := sRayPoint t ω ⟨0, 1, 0, 0⟩

@[simp, grind =] theorem re_rayPointCanonical (t ω : ℝ) :
    (rayPointCanonical t ω).re = t * Real.cos ω :=
  re_sRayPoint t ω Quaternion.imI_mem_imaginaryUnitSphere

@[simp, grind =] theorem norm_rayPointCanonical {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) :
    ‖rayPointCanonical t ω‖ = t := norm_sRayPoint ht ω Quaternion.imI_mem_imaginaryUnitSphere

/-- Every `sRayPoint t ω I` ($I \in \mathbb{S}$) lies in `sAxialSphere (rayPointCanonical t ω)`. -/
theorem sRayPoint_mem_sAxialSphere_rayPointCanonical (t ω : ℝ) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    sRayPoint t ω I ∈ Quaternion.sAxialSphere (rayPointCanonical t ω) :=
  sRayPoint_mem_sAxialSphere t ω Quaternion.imI_mem_imaginaryUnitSphere hI

/-- The quaternionic ray cone $S_\omega = \{t e^{i\omega} \mid t > 0,\, i \in \mathbb{S}\}$. -/
def sRay (ω : ℝ) : Set ℍ := {s | ∃ t > 0, ∃ I ∈ Quaternion.imaginaryUnitSphere, s = sRayPoint t ω I}

@[simp, grind =] theorem mem_sRay_iff {ω : ℝ} {s : ℍ} :
    s ∈ sRay ω ↔ ∃ t > 0, ∃ I ∈ Quaternion.imaginaryUnitSphere, s = sRayPoint t ω I := Iff.rfl

/-- Membership of `sRayPoint t ω I` in `sRay ω` for $t > 0$ and $I \in \mathbb{S}$. -/
theorem sRayPoint_mem_sRay {t : ℝ} (ht : 0 < t) (ω : ℝ) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) : sRayPoint t ω I ∈ sRay ω := ⟨t, ht, I, hI, rfl⟩

/-- Membership of `rayPointCanonical t ω` in `sRay ω` for $t > 0$. -/
theorem rayPointCanonical_mem_sRay {t : ℝ} (ht : 0 < t) (ω : ℝ) : rayPointCanonical t ω ∈ sRay ω :=
  sRayPoint_mem_sRay ht ω Quaternion.imI_mem_imaginaryUnitSphere

/-- Every ray cone $S_\omega$ is nonempty. -/
theorem sRay_nonempty (ω : ℝ) : (sRay ω).Nonempty :=
  ⟨rayPointCanonical 1 ω, rayPointCanonical_mem_sRay zero_lt_one ω⟩

/-- Every element of $S_\omega$ has strictly positive norm. -/
theorem norm_pos_of_mem_sRay {ω : ℝ} {s : ℍ} (hs : s ∈ sRay ω) : 0 < ‖s‖ := by
  obtain ⟨t, ht, I, hI, rfl⟩ := hs; rwa [norm_sRayPoint ht.le ω hI]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X]

/-- Independence of the quadratic pencil $Q_{t e^{I\omega}}(T)$ from $I \in \mathbb{S}$. -/
theorem sPencilOp_sRayPoint_eq_rayPointCanonical (T : X →ₗ.[ℍᵐᵒᵖ] X) (t ω : ℝ) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    sPencilOp T (sRayPoint t ω I) = sPencilOp T (rayPointCanonical t ω) :=
  sPencilOp_eq_of_mem_sAxialSphere T (sRayPoint_mem_sAxialSphere_rayPointCanonical t ω hI)

/-- Pairwise independence of $Q_{t e^{I\omega}}(T)$ across $I, J \in \mathbb{S}$. -/
theorem sPencilOp_sRayPoint_eq (T : X →ₗ.[ℍᵐᵒᵖ] X) (t ω : ℝ) {I J : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) (hJ : J ∈ Quaternion.imaginaryUnitSphere) :
    sPencilOp T (sRayPoint t ω I) = sPencilOp T (sRayPoint t ω J) :=
  sPencilOp_eq_of_mem_sAxialSphere T (sRayPoint_mem_sAxialSphere t ω hJ hI)

/-- Explicit quadratic pencil formula on the ray ($t \ge 0$, $I \in \mathbb{S}$):
$Q_{t e^{I\omega}}(T) x = T^2 x - (2 t \cos\omega) T x + t^2 x$. -/
theorem sPencilOp_sRayPoint_apply (T : X →ₗ.[ℍᵐᵒᵖ] X) {t : ℝ} (ht : 0 ≤ t) (ω : ℝ) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) (x : (sPencilOp T (sRayPoint t ω I)).domain) :
    sPencilOp T (sRayPoint t ω I) x =
      iteratedOp T 2 ⟨x.1, mem_iteratedOp_domain (of_mem_sPencilOp_domain x.2)⟩ -
        (2 * t * Real.cos ω) • iteratedOp T 1
          ⟨x.1, mem_iteratedOp_domain (T.domainPow_succ_le 1 (of_mem_sPencilOp_domain x.2))⟩ +
        (t ^ 2) • (x : X) := by
  rw [sPencilOp_apply, re_sRayPoint t ω hI, norm_sRayPoint ht ω hI, mul_assoc]

/-- Independence of $Q_{t e^{I\omega}}^{-1}(T)$ from $I \in \mathbb{S}$. -/
theorem sResolventOp_sRayPoint_eq_rayPointCanonical (T : X →ₗ.[ℍᵐᵒᵖ] X) (t ω : ℝ) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    sResolventOp T (sRayPoint t ω I) = sResolventOp T (rayPointCanonical t ω) :=
  sResolventOp_eq_of_mem_sAxialSphere T (sRayPoint_mem_sAxialSphere_rayPointCanonical t ω hI)

/-- Pairwise independence of $Q_{t e^{I\omega}}^{-1}(T)$ across $I, J \in \mathbb{S}$. -/
theorem sResolventOp_sRayPoint_eq (T : X →ₗ.[ℍᵐᵒᵖ] X) (t ω : ℝ) {I J : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) (hJ : J ∈ Quaternion.imaginaryUnitSphere) :
    sResolventOp T (sRayPoint t ω I) = sResolventOp T (sRayPoint t ω J) :=
  sResolventOp_eq_of_mem_sAxialSphere T (sRayPoint_mem_sAxialSphere t ω hJ hI)

/-- Independence of $T Q_{t e^{I\omega}}^{-1}(T)$ from $I \in \mathbb{S}$. -/
theorem mulSResolventOp_sRayPoint_eq_rayPointCanonical (T : X →ₗ.[ℍᵐᵒᵖ] X) (t ω : ℝ) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    mulSResolventOp T (sRayPoint t ω I) = mulSResolventOp T (rayPointCanonical t ω) :=
  mulSResolventOp_eq_of_mem_sAxialSphere T (sRayPoint_mem_sAxialSphere_rayPointCanonical t ω hI)

/-- Pairwise independence of $T Q_{t e^{I\omega}}^{-1}(T)$ across $I, J \in \mathbb{S}$. -/
theorem mulSResolventOp_sRayPoint_eq (T : X →ₗ.[ℍᵐᵒᵖ] X) (t ω : ℝ) {I J : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) (hJ : J ∈ Quaternion.imaginaryUnitSphere) :
    mulSResolventOp T (sRayPoint t ω I) = mulSResolventOp T (sRayPoint t ω J) :=
  mulSResolventOp_eq_of_mem_sAxialSphere T (sRayPoint_mem_sAxialSphere t ω hJ hI)

/-- Independence of $T^n Q_{t e^{I\omega}}^{-m}(T)$ from $I \in \mathbb{S}$. -/
theorem iteratedMulSResolventOp_sRayPoint_eq_rayPointCanonical (T : X →ₗ.[ℍᵐᵒᵖ] X) (t ω : ℝ)
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) (n m : ℕ) :
    iteratedMulSResolventOp T (sRayPoint t ω I) n m =
      iteratedMulSResolventOp T (rayPointCanonical t ω) n m :=
  iteratedMulSResolventOp_eq_of_mem_sAxialSphere T
    (sRayPoint_mem_sAxialSphere_rayPointCanonical t ω hI) n m

/-- Pairwise independence of $T^n Q_{t e^{I\omega}}^{-m}(T)$ across $I, J \in \mathbb{S}$. -/
theorem iteratedMulSResolventOp_sRayPoint_eq (T : X →ₗ.[ℍᵐᵒᵖ] X) (t ω : ℝ) {I J : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) (hJ : J ∈ Quaternion.imaginaryUnitSphere) (n m : ℕ) :
    iteratedMulSResolventOp T (sRayPoint t ω I) n m =
      iteratedMulSResolventOp T (sRayPoint t ω J) n m :=
  iteratedMulSResolventOp_eq_of_mem_sAxialSphere T (sRayPoint_mem_sAxialSphere t ω hJ hI) n m

/-- Closed right $\mathbb{H}$-linear operator $T$ with minimal resolvent growth of constant
$M \ge 0$ along $S_\omega$ ($\omega \in [0, \pi]$). -/
structure IsMinimalGrowthOp (T : X →ₗ.[ℍᵐᵒᵖ] X) (ω M : ℝ) : Prop where
  /-- $T$ is closed ($D(T)$ is complete under $\|x\| + \|T x\|$). -/
  closed : CompleteSpace (DomainPowSpace T 1)
  /-- Ray angle lies in $[0, \pi]$. -/
  angle_mem : ω ∈ Set.Icc 0 Real.pi
  /-- Growth constant is nonnegative. -/
  const_nonneg : 0 ≤ M
  /-- The ray cone $S_\omega$ lies in $\rho_S(T)$. -/
  ray_subset : sRay ω ⊆ sResolventSetOp T
  /-- Pseudo $S$-resolvent decay $\|Q_s^{-1}(T)\| \le M / \|s\|^2$ on $S_\omega$. -/
  norm_sResolventOp_le : ∀ s ∈ sRay ω, ‖sResolventOp T s‖ ≤ M / ‖s‖ ^ 2
  /-- Product decay $\|T Q_s^{-1}(T)\| \le M / \|s\|$ on $S_\omega$. -/
  norm_mulSResolventOp_le : ∀ s ∈ sRay ω, ‖mulSResolventOp T s‖ ≤ M / ‖s‖

/-! ### 2. Resolvent power estimates, closedness of $T^n$, and domain embeddings -/

private lemma abs_re_le_norm_quat (s : ℍ) : |s.re| ≤ ‖s‖ := by
  have h : s.re ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [sq ‖s‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    nlinarith [sq_nonneg s.imI, sq_nonneg s.imJ, sq_nonneg s.imK]
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg s)] using Real.sqrt_le_sqrt h

private lemma norm_clm_pow_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) : ∀ k : ℕ, ‖A ^ k‖ ≤ ‖A‖ ^ k
  | 0 => ContinuousLinearMap.norm_id_le
  | k + 1 => norm_pow_le' A (Nat.succ_pos k)

private lemma toRealCLM_mul_clm (A B : X →L[ℍᵐᵒᵖ] X) :
    toRealCLM (A * B) = toRealCLM A * toRealCLM B := rfl

private lemma toRealCLM_pow_clm (A : X →L[ℍᵐᵒᵖ] X) : ∀ k : ℕ, toRealCLM (A ^ k) = (toRealCLM A) ^ k
  | 0 => rfl
  | k + 1 => by rw [pow_succ, pow_succ, toRealCLM_mul_clm, toRealCLM_pow_clm A k]

/-- Pointwise agreement of `(toRealCLM A ^ k) x` and `(A ^ k) x`. -/
theorem toRealCLM_pow_apply (A : X →L[ℍᵐᵒᵖ] X) (k : ℕ) (x : X) :
    ((toRealCLM A) ^ k) x = (A ^ k) x := by rw [← toRealCLM_pow_clm, toRealCLM_apply]

/-- Uniform resolvent power estimate $\|T^n Q_s^{-m}(T)\| \le (1 + 3M)^m / \|s\|^{2m - n}$ for
$n \le 2m$ and $s \in S_\omega$. -/
theorem norm_iteratedMulSResolventOp_le (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n m : ℕ} (hnm : n ≤ 2 * m) {s : ℍ} (hs : s ∈ sRay ω) :
    ‖iteratedMulSResolventOp T s n m‖ ≤ (1 + 3 * M) ^ m / ‖s‖ ^ (2 * m - n) := by
  have hs_res := hT.ray_subset hs; have hM0 := hT.const_nonneg
  have hs_pos := norm_pos_of_mem_sRay hs
  have hR_le : ‖toRealCLM (sResolventOp T s)‖ ≤ M / ‖s‖ ^ 2 := hT.norm_sResolventOp_le s hs
  have hB_le : ‖toRealCLM (mulSResolventOp T s)‖ ≤ M / ‖s‖ := hT.norm_mulSResolventOp_le s hs
  rw [norm_quatCLM_def]; by_cases hle : n ≤ m
  · rw [iteratedMulSResolventOp_eq_of_le hs_res hle, toRealCLM_mul_clm, toRealCLM_pow_clm,
      toRealCLM_pow_clm]
    calc ‖toRealCLM (mulSResolventOp T s) ^ n * toRealCLM (sResolventOp T s) ^ (m - n)‖
        ≤ ‖toRealCLM (mulSResolventOp T s) ^ n‖ * ‖toRealCLM (sResolventOp T s) ^ (m - n)‖ :=
          norm_mul_le _ _
      _ ≤ (M / ‖s‖) ^ n * (M / ‖s‖ ^ 2) ^ (m - n) := by
          gcongr <;> exact (norm_clm_pow_le _ _).trans (by gcongr)
      _ = M ^ m / ‖s‖ ^ (2 * m - n) := by
          rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hle, ← pow_mul,
            ← pow_add, show n + 2 * (m - n) = 2 * m - n by omega]
      _ ≤ (1 + 3 * M) ^ m / ‖s‖ ^ (2 * m - n) := by gcongr; linarith
  · rw [iteratedMulSResolventOp_eq_of_lt hs_res (Nat.lt_of_not_ge hle) hnm, toRealCLM_mul_clm,
      toRealCLM_pow_clm, toRealCLM_pow_clm]
    have hQ2_le : ‖toRealCLM (quadSResolventOp T s)‖ ≤ 1 + 3 * M := by
      change ‖(1 : X →L[ℝ] X) + (2 * s.re) • toRealCLM (mulSResolventOp T s) -
        (‖s‖ ^ 2) • toRealCLM (sResolventOp T s)‖ ≤ _
      have h1 : ‖(1 : X →L[ℝ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have h2 : ‖(2 * s.re) • toRealCLM (mulSResolventOp T s)‖ ≤ (2 * ‖s‖) * (M / ‖s‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_re_le_norm_quat s) zero_le_two) hB_le
          (norm_nonneg _) (by positivity)
      have h3 : ‖(‖s‖ ^ 2) • toRealCLM (sResolventOp T s)‖ ≤ ‖s‖ ^ 2 * (M / ‖s‖ ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ‖s‖)]; gcongr
      have h12 := (norm_add_le (1 : X →L[ℝ] X) _).trans (add_le_add h1 h2)
      have hsum := (norm_sub_le _ ((‖s‖ ^ 2) • toRealCLM (sResolventOp T s))).trans
        (add_le_add h12 h3)
      have hsimp : 1 + (2 * ‖s‖) * (M / ‖s‖) + ‖s‖ ^ 2 * (M / ‖s‖ ^ 2) = 1 + 3 * M := by
        field_simp [hs_pos.ne']; ring
      linarith
    calc ‖toRealCLM (quadSResolventOp T s) ^ (n - m) *
            toRealCLM (mulSResolventOp T s) ^ (2 * m - n)‖
        ≤ ‖toRealCLM (quadSResolventOp T s) ^ (n - m)‖ *
            ‖toRealCLM (mulSResolventOp T s) ^ (2 * m - n)‖ := norm_mul_le _ _
      _ ≤ (1 + 3 * M) ^ (n - m) * ((1 + 3 * M) / ‖s‖) ^ (2 * m - n) := by
          gcongr
          · exact (norm_clm_pow_le _ _).trans (by gcongr)
          · exact (norm_clm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _)
              (hB_le.trans (div_le_div_of_nonneg_right (by linarith) hs_pos.le)) _)
      _ = (1 + 3 * M) ^ m / ‖s‖ ^ (2 * m - n) := by
          rw [div_pow, mul_div_assoc', ← pow_add, show (n - m) + (2 * m - n) = m by omega]

/-- For a minimal-growth operator $T$ on a Banach space $X$, every power $T^n$ has closed graph. -/
theorem isClosed_graph_iteratedOp [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (n : ℕ) :
    IsClosed ((iteratedOp T n).graph : Set (X × X)) := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  obtain ⟨s, hs⟩ := sRay_nonempty ω; have hs_res := hT.ray_subset hs
  have hRn_inj : Function.Injective ((sResolventOp T s) ^ n) := by
    induction n with
    | zero => exact Function.injective_id
    | succ _ ih => exact ih.comp (sResolventOp_injective hs_res)
  have heq : ((iteratedOp T n).graph : Set (X × X)) =
      {p : X × X | ((mulSResolventOp T s) ^ n) p.1 = ((sResolventOp T s) ^ n) p.2} := by
    ext ⟨x, y⟩; simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_ofPred_eq,
      mulSResolventOp_pow_apply hs_res n x]
    refine ⟨fun ⟨w, hwx, hwy⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [← hwy]
      exact (iteratedOp_congr rfl (congrArg (⇑((sResolventOp T s) ^ n)) hwx.symm)).trans
        (iteratedOp_sResolventOp_pow hs_res n n w.2)
    · have hTnRnx : iteratedOp T n ⟨((sResolventOp T s) ^ n) x, mem_iteratedOp_domain
          (T.domainPow_antitone (by omega) (sResolventOp_pow_mem_domainPow hs_res n x))⟩ ∈
          T.domainPow (2 * n) := h.symm ▸ sResolventOp_pow_mem_domainPow hs_res n y
      have hRnx_3n : ((sResolventOp T s) ^ n) x ∈ T.domainPow (n + 2 * n) := by
        simpa [Nat.add_comm] using (mem_domainPow_add (m := 2 * n) (n := n)).mpr
          ⟨T.domainPow_antitone (by omega) (sResolventOp_pow_mem_domainPow hs_res n x), hTnRnx⟩
      have hx := mem_domainPow_of_sResolventOp_pow_mem hs_res n hRnx_3n
      exact ⟨⟨x, mem_iteratedOp_domain hx⟩, rfl,
        hRn_inj ((iteratedOp_sResolventOp_pow hs_res n n hx).symm.trans h)⟩
  rw [heq]
  exact isClosed_eq (((mulSResolventOp T s) ^ n).continuous.comp continuous_fst)
    (((sResolventOp T s) ^ n).continuous.comp continuous_snd)

/-- For a minimal-growth operator $T$ on a Banach space $X$, `DomainPowSpace T n` is complete. -/
theorem completeSpace_domainPowSpace [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) (n : ℕ) : CompleteSpace (DomainPowSpace T n) :=
  (completeSpace_domainPowSpace_iff_isClosed_graph T n).mpr (isClosed_graph_iteratedOp T hT n)

/-- Finite index set $\{(\alpha, \beta, \gamma) \in \mathbb{N}^3 \mid \alpha+\beta+\gamma = m\}$. -/
def trinomialIndices (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.antidiagonal m).biUnion fun ij ↦ (Finset.antidiagonal ij.1).map
    ⟨fun ab : ℕ × ℕ ↦ (ab.1, ab.2, ij.2), fun _ _ h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1⟩

@[simp, grind =] theorem mem_trinomialIndices {m : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ trinomialIndices m ↔ p.1 + p.2.1 + p.2.2 = m := by
  rcases p with ⟨α, β, γ⟩
  simp only [trinomialIndices, Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_map,
    Prod.exists]
  exact ⟨fun ⟨_, _, _, _, _, _, h⟩ ↦ by cases h; omega, fun h ↦ ⟨α + β, γ, h, α, β, rfl, rfl⟩⟩

/-- Trinomial coefficient $\frac{(\alpha + \beta + \gamma)!}{\alpha! \beta! \gamma!}$. -/
def trinomialCoeff (p : ℕ × ℕ × ℕ) : ℕ := (p.1 + p.2.1 + p.2.2)! / (p.1 ! * p.2.1 ! * p.2.2 !)

/-- Factorization of `trinomialCoeff` into a product of binomial coefficients. -/
theorem trinomialCoeff_eq_choose_mul_choose (α β γ : ℕ) :
    trinomialCoeff (α, β, γ) = (α + β + γ).choose (α + β) * (α + β).choose α := by
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos α) (Nat.factorial_pos β)) (Nat.factorial_pos γ))
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (α + β) γ)
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right α β)
  simp only [Nat.add_sub_cancel_left] at h1 h2
  have hprod : (α + β + γ)! =
      (α + β + γ).choose (α + β) * (α + β).choose α * (α ! * β ! * γ !) := by
    rw [← h1, ← h2]; ring
  rw [trinomialCoeff,
    Nat.div_mul_cancel ⟨(α + β + γ).choose (α + β) * (α + β).choose α, by rw [hprod]; ring⟩, hprod]

/-- Trinomial expansion of $(a + b + c)^m$ for pairwise commuting elements of a semiring. -/
theorem commute_trinomial_pow {R : Type*} [Semiring R] {a b c : R}
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c) (m : ℕ) :
    (a + b + c) ^ m =
      ∑ p ∈ trinomialIndices m, trinomialCoeff p • (a ^ p.1 * b ^ p.2.1 * c ^ p.2.2) := by
  rw [(hac.add_left hbc).add_pow', trinomialIndices, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.sum_map, hab.add_pow', Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ab hab_mem ↦ ?_
    change _ = trinomialCoeff (ab.1, ab.2, ij.2) • (a ^ ab.1 * b ^ ab.2 * c ^ ij.2)
    rw [trinomialCoeff_eq_choose_mul_choose, Finset.mem_antidiagonal.mp hab_mem,
      Finset.mem_antidiagonal.mp hij, smul_mul_assoc, smul_smul, mul_comm (m.choose ij.1),
      mul_assoc]
  · intro ij₁ _ ij₂ _ hne s hs₁ hs₂ x hx
    obtain ⟨ab₁, hab₁, h₁⟩ := Finset.mem_map.mp (hs₁ hx)
    obtain ⟨ab₂, hab₂, h₂⟩ := Finset.mem_map.mp (hs₂ hx)
    have heq : (ab₁.1, ab₁.2, ij₁.2) = (ab₂.1, ab₂.2, ij₂.2) := h₁.trans h₂.symm
    rw [Prod.mk.injEq, Prod.mk.injEq] at heq
    exact False.elim (hne (Prod.ext (by
      rw [← Finset.mem_antidiagonal.mp hab₁, ← Finset.mem_antidiagonal.mp hab₂, heq.1, heq.2.1])
      heq.2.2))

/-- Weighted trinomial sum $\sum_{\alpha+\beta+\gamma=m} \frac{m!}{\alpha!\beta!\gamma!} 2^\beta
= 4^m$. -/
theorem sum_trinomialCoeff_two_pow (m : ℕ) :
    (∑ p ∈ trinomialIndices m, (trinomialCoeff p : ℝ) * (2 : ℝ) ^ p.2.1) = (4 : ℝ) ^ m := by
  have h := commute_trinomial_pow (Commute.all (1 : ℝ) 2) (Commute.all (1 : ℝ) 1)
    (Commute.all (2 : ℝ) 1) m
  norm_num at h; simpa [nsmul_eq_mul] using h.symm

/-- Operator-level trinomial expansion of the identity via $Q_s^{-m}(T)$ ($s \in \rho_S(T)$). -/
theorem eq_sum_trinomial_iteratedMulSResolventOp [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T) (m : ℕ) :
    (1 : X →L[ℍᵐᵒᵖ] X) = ∑ p ∈ trinomialIndices m,
      ((trinomialCoeff p : ℝ) * (-2 * s.re) ^ p.2.1 * (‖s‖ ^ 2) ^ p.2.2) •
        iteratedMulSResolventOp T s (2 * p.1 + p.2.1) m := by
  set R := sResolventOp T s; set B := mulSResolventOp T s; set A₀ := quadSResolventOp T s
  have hBR := commute_mulSResolventOp_sResolventOp hs
  have hQ2B : Commute A₀ B := ((Commute.one_left B).add_left
    ((Commute.refl B).smul_left _)).sub_left (hBR.symm.smul_left _)
  have hQ2R : Commute A₀ R := ((Commute.one_left R).add_left
    (hBR.smul_left _)).sub_left ((Commute.refl R).smul_left _)
  have hsum_one : A₀ + (-2 * s.re) • B + (‖s‖ ^ 2) • R = 1 := by
    dsimp only [A₀, B, R]
    rw [quadSResolventOp_def, sub_add_eq_add_sub, sub_add_cancel, add_assoc, ← add_smul,
      show 2 * s.re + -2 * s.re = 0 by ring, zero_smul, add_zero]
  have htri := commute_trinomial_pow (hQ2B.smul_right (-2 * s.re))
    (hQ2R.smul_right (‖s‖ ^ 2)) ((hBR.smul_left (-2 * s.re)).smul_right (‖s‖ ^ 2)) m
  rw [hsum_one, one_pow] at htri; rw [htri]
  refine Finset.sum_congr rfl fun ⟨α, β, γ⟩ hp ↦ ?_; dsimp only
  have hm : α + β + γ = m := mem_trinomialIndices.mp hp
  have ha : ∀ k : ℕ, A₀ ^ k = iteratedMulSResolventOp T s (2 * k) k := fun k ↦ by
    induction k with
    | zero => simp [iteratedMulSResolventOp_zero_left hs]
    | succ k ih => rw [pow_succ, ih, show 2 * (k + 1) = 2 * k + 2 by omega,
        iteratedMulSResolventOp_add hs (by omega) (le_refl 2), iteratedMulSResolventOp_two_one hs]
  have hB : B ^ β = iteratedMulSResolventOp T s β β := by
    simpa using (iteratedMulSResolventOp_eq_of_le hs (le_refl β)).symm
  have hprod : A₀ ^ α * B ^ β * R ^ γ = iteratedMulSResolventOp T s (2 * α + β) m := by
    rw [ha α, hB, ← iteratedMulSResolventOp_zero_left hs γ,
      ← iteratedMulSResolventOp_add hs (by omega) (by omega),
      ← iteratedMulSResolventOp_add hs (by omega) (by omega), Nat.add_zero, hm]
  rw [smul_pow (-2 * s.re) B β, smul_pow (‖s‖ ^ 2) R γ, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, hprod, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]; congr 1; ring

/-- Vector-level trinomial decomposition of $x \in X$ via $Q_s^{-m}(T)$. -/
theorem apply_eq_sum_trinomial_iteratedMulSResolventOp [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T) (m : ℕ) (x : X) :
    x = ∑ p ∈ trinomialIndices m,
      ((trinomialCoeff p : ℝ) * (-2 * s.re) ^ p.2.1 * (‖s‖ ^ 2) ^ p.2.2) •
        iteratedMulSResolventOp T s (2 * p.1 + p.2.1) m x := by
  simpa only [one_apply_eq_self, sum_apply, smul_apply] using
    DFunLike.congr_fun (eq_sum_trinomial_iteratedMulSResolventOp hs m) x

/-- Explicit graph-norm embedding inequality for $D(T^m) \hookrightarrow D(T^n)$ ($n \le m$) along
any $s \in S_\omega$. -/
theorem norm_domainPowSpaceEmbed_le [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n m : ℕ} (hnm : n ≤ m) {s : ℍ} (hs : s ∈ sRay ω)
    (x : DomainPowSpace T m) :
    ‖DomainPowSpace.ofMem x.val (T.domainPow_antitone hnm x.mem_domainPow)‖ ≤
      max (1 + (4 + 12 * M) ^ m * ‖s‖ ^ n) ((4 + 12 * M) ^ m / ‖s‖ ^ (m - n)) * ‖x‖ := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  have hs_res := hT.ray_subset hs; have hM0 := hT.const_nonneg
  have hs_pos := norm_pos_of_mem_sRay hs
  have hu_mem : ∀ {α β γ : ℕ}, (α, β, γ) ∈ trinomialIndices m →
      iteratedMulSResolventOp T s (2 * α + β) m x.val ∈ T.domainPow n := fun {α β γ} hp ↦ by
    have hm : α + β + γ = m := mem_trinomialIndices.mp hp
    rw [iteratedMulSResolventOp_apply hs_res (by omega)]
    exact (mem_domainPow_add (m := n) (n := 2 * α + β)).mp
      (T.domainPow_antitone (by omega : n + (2 * α + β) ≤ m + 2 * m)
        (sResolventOp_pow_mem_domainPow_add hs_res m x.mem_domainPow)) |>.2
  let f : ℕ × ℕ × ℕ → X := fun p ↦
    ((trinomialCoeff p : ℝ) * (-2 * s.re) ^ p.2.1 * (‖s‖ ^ 2) ^ p.2.2) •
      iteratedMulSResolventOp T s (2 * p.1 + p.2.1) m x.val
  have hf_mem : ∀ p ∈ trinomialIndices m, f p ∈ T.domainPow n := fun ⟨_, _, _⟩ hp ↦ by
    dsimp only [f]; rw [← op_smul_coe_real]; exact Submodule.smul_mem _ _ (hu_mem hp)
  have heval_eq : iteratedOp T n
        ⟨x.val, mem_iteratedOp_domain (T.domainPow_antitone hnm x.mem_domainPow)⟩ =
      ∑ p ∈ (trinomialIndices m).attach,
        iteratedOp T n ⟨f p.1, mem_iteratedOp_domain (hf_mem p.1 p.2)⟩ :=
    (iteratedOp_congr rfl (apply_eq_sum_trinomial_iteratedMulSResolventOp hs_res m x.val)
      (h₂ := mem_iteratedOp_domain (Submodule.sum_mem _ hf_mem))).trans
      (iteratedOp_sum T n (trinomialIndices m) f hf_mem)
  have hterm : ∀ p : {p // p ∈ trinomialIndices m},
      ‖iteratedOp T n ⟨f p.1, mem_iteratedOp_domain (hf_mem p.1 p.2)⟩‖ ≤
        (trinomialCoeff p.1 : ℝ) * (2 : ℝ) ^ p.1.2.1 *
          ((1 + 3 * M) ^ m * ‖s‖ ^ n * ‖x.val‖ + (1 + 3 * M) ^ m / ‖s‖ ^ (m - n) * ‖x.evalOp‖) := by
    rintro ⟨⟨α, β, γ⟩, hp⟩; dsimp only; have hm : α + β + γ = m := mem_trinomialIndices.mp hp
    set c : ℝ := (trinomialCoeff (α, β, γ) : ℝ) * (-2 * s.re) ^ β * (‖s‖ ^ 2) ^ γ
    have hc_le : |c| ≤ (trinomialCoeff (α, β, γ) : ℝ) * (2 : ℝ) ^ β * ‖s‖ ^ (β + 2 * γ) := by
      have hre : |-2 * s.re| ≤ 2 * ‖s‖ := by
        rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]; gcongr; exact abs_re_le_norm_quat s
      rw [show |c| = (trinomialCoeff (α, β, γ) : ℝ) * |-2 * s.re| ^ β * (‖s‖ ^ 2) ^ γ by
        simp only [c, abs_mul, abs_pow, Nat.abs_cast, abs_of_nonneg (sq_nonneg ‖s‖)]]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (abs_nonneg _) hre β) (Nat.cast_nonneg _)) (by positivity)).trans_eq
        (by rw [mul_pow, ← pow_mul, pow_add]; ring)
    have hRmx := T.domainPow_antitone (by omega : n + (2 * α + β) ≤ m + 2 * m)
      (sResolventOp_pow_mem_domainPow_add hs_res m x.mem_domainPow)
    have hsmul : iteratedOp T n ⟨f (α, β, γ), mem_iteratedOp_domain (hf_mem _ hp)⟩ =
        c • iteratedOp T n ⟨_, mem_iteratedOp_domain (hu_mem hp)⟩ :=
      DomainPowSpace.evalOp_smul_real c (DomainPowSpace.ofMem _ (hu_mem hp))
    have hiter : iteratedOp T n ⟨_, mem_iteratedOp_domain (hu_mem hp)⟩ =
        iteratedOp T (n + (2 * α + β)) ⟨((sResolventOp T s) ^ m) x.val,
          mem_iteratedOp_domain hRmx⟩ :=
      (iteratedOp_congr rfl (iteratedMulSResolventOp_apply hs_res (by omega) x.val)).trans
        (iteratedOp_add_apply T n (2 * α + β) hRmx).symm
    rw [hsmul, norm_smul, Real.norm_eq_abs, hiter]
    by_cases hlt : 2 * α + β < m - n
    · have hle2m : n + (2 * α + β) ≤ 2 * m := by omega
      rw [(iteratedMulSResolventOp_apply hs_res hle2m x.val).symm]
      have hnv := (le_opNorm (iteratedMulSResolventOp T s (n + (2 * α + β)) m) x.val).trans
        (mul_le_mul_of_nonneg_right (norm_iteratedMulSResolventOp_le T hT hle2m hs) (norm_nonneg _))
      have hexp : ‖s‖ ^ (β + 2 * γ) * ((1 + 3 * M) ^ m / ‖s‖ ^ (2 * m - (n + (2 * α + β)))) =
          (1 + 3 * M) ^ m * ‖s‖ ^ n := by
        rw [show β + 2 * γ = (2 * m - (n + (2 * α + β))) + n by omega, pow_add _ _ n,
          mul_comm (‖s‖ ^ _), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hs_pos.ne'), mul_comm]
      exact (mul_le_mul hc_le hnv (norm_nonneg _) (by positivity)).trans <| by
        rw [show ((trinomialCoeff (α, β, γ) : ℝ) * 2 ^ β * ‖s‖ ^ (β + 2 * γ)) *
            (((1 + 3 * M) ^ m / ‖s‖ ^ (2 * m - (n + (2 * α + β)))) * ‖x.val‖) =
            (trinomialCoeff (α, β, γ) : ℝ) * 2 ^ β *
              ((‖s‖ ^ (β + 2 * γ) * ((1 + 3 * M) ^ m / ‖s‖ ^ (2 * m - (n + (2 * α + β))))) *
                ‖x.val‖) by ring, hexp]
        gcongr; exact le_add_of_nonneg_right (by positivity)
    · have hge : m ≤ n + (2 * α + β) := by omega
      have hsub2m : n + (2 * α + β) - m ≤ 2 * m := by omega
      rw [iteratedOp_sResolventOp_pow_eq_iteratedMul hs_res hge hsub2m x.mem_domainPow]
      have hnv := (le_opNorm (iteratedMulSResolventOp T s (n + (2 * α + β) - m) m)
        x.evalOp).trans (mul_le_mul_of_nonneg_right
          (norm_iteratedMulSResolventOp_le T hT hsub2m hs) (norm_nonneg _))
      have hexp : ‖s‖ ^ (β + 2 * γ) * ((1 + 3 * M) ^ m / ‖s‖ ^ (2 * m - (n + (2 * α + β) - m))) =
          (1 + 3 * M) ^ m / ‖s‖ ^ (m - n) := by
        rw [show 2 * m - (n + (2 * α + β) - m) = (β + 2 * γ) + (m - n) by omega,
          pow_add _ (β + 2 * γ) (m - n), ← div_div, ← mul_div_assoc,
          mul_div_cancel₀ _ (pow_ne_zero _ hs_pos.ne')]
      exact (mul_le_mul hc_le hnv (norm_nonneg _) (by positivity)).trans <| by
        rw [show ((trinomialCoeff (α, β, γ) : ℝ) * 2 ^ β * ‖s‖ ^ (β + 2 * γ)) *
            (((1 + 3 * M) ^ m / ‖s‖ ^ (2 * m - (n + (2 * α + β) - m))) * ‖x.evalOp‖) =
            (trinomialCoeff (α, β, γ) : ℝ) * 2 ^ β *
              ((‖s‖ ^ (β + 2 * γ) * ((1 + 3 * M) ^ m / ‖s‖ ^ (2 * m - (n + (2 * α + β) - m)))) *
                ‖x.evalOp‖) by ring, hexp]
        gcongr; exact le_add_of_nonneg_left (by positivity)
  have hTnx_bound : ‖iteratedOp T n
        ⟨x.val, mem_iteratedOp_domain (T.domainPow_antitone hnm x.mem_domainPow)⟩‖ ≤
      (4 + 12 * M) ^ m * ‖s‖ ^ n * ‖x.val‖ + (4 + 12 * M) ^ m / ‖s‖ ^ (m - n) * ‖x.evalOp‖ := by
    rw [heval_eq]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq ?_)
    rw [← Finset.sum_mul, Finset.sum_attach (trinomialIndices m)
      (fun p ↦ (trinomialCoeff p : ℝ) * (2 : ℝ) ^ p.2.1), sum_trinomialCoeff_two_pow, mul_add,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_div_assoc', ← mul_pow]
    congr 3 <;> ring
  set K := max (1 + (4 + 12 * M) ^ m * ‖s‖ ^ n) ((4 + 12 * M) ^ m / ‖s‖ ^ (m - n))
  calc ‖DomainPowSpace.ofMem x.val (T.domainPow_antitone hnm x.mem_domainPow)‖
      = ‖x.val‖ + ‖iteratedOp T n
          ⟨x.val, mem_iteratedOp_domain (T.domainPow_antitone hnm x.mem_domainPow)⟩‖ := rfl
    _ ≤ (1 + (4 + 12 * M) ^ m * ‖s‖ ^ n) * ‖x.val‖ +
          ((4 + 12 * M) ^ m / ‖s‖ ^ (m - n)) * ‖x.evalOp‖ := by linarith
    _ ≤ K * ‖x.val‖ + K * ‖x.evalOp‖ := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = K * ‖x‖ := by rw [← mul_add, DomainSpace.norm_def]; rfl

/-- Continuous injective right $\mathbb{H}$-linear embedding $D(T^m) \hookrightarrow D(T^n)$
($n \le m$) for a minimal-growth operator $T$. -/
def domainPowSpaceEmbedCLM [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n m : ℕ} (hnm : n ≤ m) :
    DomainPowSpace T m →L[ℍᵐᵒᵖ] DomainPowSpace T n :=
  let s : ℍ := rayPointCanonical 1 ω
  mkQuatCLMOfBound
    { toFun := fun x ↦ DomainPowSpace.ofMem x.val (T.domainPow_antitone hnm x.mem_domainPow)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (max (1 + (4 + 12 * M) ^ m * ‖s‖ ^ n) ((4 + 12 * M) ^ m / ‖s‖ ^ (m - n)))
    (norm_domainPowSpaceEmbed_le T hT hnm (rayPointCanonical_mem_sRay zero_lt_one ω))

@[simp, grind =] theorem domainPowSpaceEmbedCLM_val [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n m : ℕ} (hnm : n ≤ m) (x : DomainPowSpace T m) :
    (domainPowSpaceEmbedCLM T hT hnm x).val = x.val := rfl

/-- Injectivity of the domain power embedding $D(T^m) \hookrightarrow D(T^n)$. -/
theorem domainPowSpaceEmbedCLM_injective [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {n m : ℕ} (hnm : n ≤ m) :
    Function.Injective (domainPowSpaceEmbedCLM T hT hnm) :=
  fun _ _ h ↦ DomainSpace.ext_val (by simpa using congrArg DomainSpace.val h)

/-! ### 3. Ray continuity, differentiability, and strong limit at infinity on $(0, \infty)$ -/

/-- Second-order difference identity for `mulSResolventOp` over $p, q \in \rho_S(T)$. -/
theorem mulSResolventOp_sub_mulSResolventOp [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {p q : ℍ}
    (hp : p ∈ sResolventSetOp T) (hq : q ∈ sResolventSetOp T) :
    mulSResolventOp T p - mulSResolventOp T q = mulSResolventOp T p *
      ((2 * (p.re - q.re)) • mulSResolventOp T q - (‖p‖ ^ 2 - ‖q‖ ^ 2) • sResolventOp T q) := by
  ext y; set z := ((2 * (p.re - q.re)) • mulSResolventOp T q - (‖p‖ ^ 2 - ‖q‖ ^ 2) •
    sResolventOp T q) y
  have hsub : sResolventOp T p y - sResolventOp T q y = sResolventOp T p z :=
    DFunLike.congr_fun (sResolventOp_sub_sResolventOp hp hq) y
  let up := DomainPowSpace.ofMem _ (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hp y))
  let uq := DomainPowSpace.ofMem _ (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hq y))
  let uz := DomainPowSpace.ofMem _ (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hp z))
  have heval : up.evalOp - uq.evalOp = uz.evalOp := (DomainPowSpace.evalOp_sub up uq).symm.trans
    (congrArg DomainPowSpace.evalOp (DomainSpace.ext_val hsub))
  change mulSResolventOp T p y - mulSResolventOp T q y = mulSResolventOp T p z
  rwa [mulSResolventOp_apply hp y, mulSResolventOp_apply hq y, mulSResolventOp_apply hp z]

omit [Module ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] in
private lemma continuousAt_of_ray_diff_bound {F : ℝ → (X →L[ℝ] X)} {t K : ℝ} (ht : 0 < t)
    (B₀ R₀ : X →L[ℝ] X) (ω : ℝ) (hbound : ∀ τ, t / 2 < τ →
      ‖F τ - F t‖ ≤ K * ‖(2 * (τ * Real.cos ω - t * Real.cos ω)) • B₀ - (τ ^ 2 - t ^ 2) • R₀‖) :
    ContinuousAt F t := by
  set Φ : ℝ → (X →L[ℝ] X) := fun τ ↦
    (2 * (τ * Real.cos ω - t * Real.cos ω)) • B₀ - (τ ^ 2 - t ^ 2) • R₀
  have hΦ_cont : Continuous Φ :=
    (((continuous_id.mul continuous_const).sub continuous_const).const_mul 2 |>.smul
      continuous_const).sub (((continuous_id.pow 2).sub continuous_const).smul continuous_const)
  have hΦ_zero : Tendsto (fun τ ↦ K * ‖Φ τ‖) (𝓝 t) (𝓝 0) :=
    (by simp [Φ] : K * ‖Φ t‖ = 0) ▸ (hΦ_cont.norm.const_mul K).tendsto t
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hΦ_zero
  filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with τ hτ using hbound τ hτ

/-- Operator-norm continuity at $t > 0$ of $Q_{\tau e^{I\omega}}^{-1}(T)$ along the ray. -/
theorem continuousAt_sResolventOp_sRayPoint [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) {t : ℝ}
    (ht : 0 < t) : ContinuousAt (fun τ : ℝ ↦ toRealCLM (sResolventOp T (sRayPoint τ ω I))) t := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  refine continuousAt_of_ray_diff_bound (K := M / (t / 2) ^ 2) ht
    (toRealCLM (mulSResolventOp T (sRayPoint t ω I)))
    (toRealCLM (sResolventOp T (sRayPoint t ω I))) ω fun τ hτ ↦ ?_
  have hτ_pos : 0 < τ := (half_pos ht).trans hτ
  have hsτ := sRayPoint_mem_sRay hτ_pos ω hI; have hst := sRayPoint_mem_sRay ht ω hI
  have hdiff := congrArg toRealCLM
    (sResolventOp_sub_sResolventOp (hT.ray_subset hsτ) (hT.ray_subset hst))
  simp only [map_sub, toRealCLM_mul_clm, map_smul, re_sRayPoint _ ω hI,
    norm_sRayPoint hτ_pos.le ω hI, norm_sRayPoint ht.le ω hI] at hdiff; rw [hdiff]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((hT.norm_sResolventOp_le _ hsτ).trans
    ?_) (norm_nonneg _))
  rw [norm_sRayPoint hτ_pos.le ω hI]
  exact div_le_div_of_nonneg_left hT.const_nonneg (pow_pos (half_pos ht) 2)
    (pow_le_pow_left₀ (half_pos ht).le hτ.le 2)

/-- Operator-norm continuity of $Q_{t e^{I\omega}}^{-1}(T)$ on $(0, \infty)$. -/
theorem continuousOn_sResolventOp_sRayPoint [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    ContinuousOn (fun t : ℝ ↦ toRealCLM (sResolventOp T (sRayPoint t ω I))) (Set.Ioi 0) :=
  fun _ ht ↦ (continuousAt_sResolventOp_sRayPoint T hT hI ht).continuousWithinAt

/-- Operator-norm continuity at $t > 0$ of $T Q_{\tau e^{I\omega}}^{-1}(T)$ along the ray. -/
theorem continuousAt_mulSResolventOp_sRayPoint [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) {t : ℝ}
    (ht : 0 < t) : ContinuousAt (fun τ ↦ toRealCLM (mulSResolventOp T (sRayPoint τ ω I))) t := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  refine continuousAt_of_ray_diff_bound (K := M / (t / 2)) ht
    (toRealCLM (mulSResolventOp T (sRayPoint t ω I)))
    (toRealCLM (sResolventOp T (sRayPoint t ω I))) ω fun τ hτ ↦ ?_
  have hτ_pos : 0 < τ := (half_pos ht).trans hτ
  have hsτ := sRayPoint_mem_sRay hτ_pos ω hI; have hst := sRayPoint_mem_sRay ht ω hI
  have hdiff := congrArg toRealCLM
    (mulSResolventOp_sub_mulSResolventOp (hT.ray_subset hsτ) (hT.ray_subset hst))
  simp only [map_sub, toRealCLM_mul_clm, map_smul, re_sRayPoint _ ω hI,
    norm_sRayPoint hτ_pos.le ω hI, norm_sRayPoint ht.le ω hI] at hdiff; rw [hdiff]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((hT.norm_mulSResolventOp_le _ hsτ).trans ?_) (norm_nonneg _))
  rw [norm_sRayPoint hτ_pos.le ω hI]
  exact div_le_div_of_nonneg_left hT.const_nonneg (half_pos ht) hτ.le

/-- Operator-norm continuity of $T Q_{t e^{I\omega}}^{-1}(T)$ on $(0, \infty)$. -/
theorem continuousOn_mulSResolventOp_sRayPoint [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    ContinuousOn (fun t : ℝ ↦ toRealCLM (mulSResolventOp T (sRayPoint t ω I))) (Set.Ioi 0) :=
  fun _ ht ↦ (continuousAt_mulSResolventOp_sRayPoint T hT hI ht).continuousWithinAt

/-- Operator-norm continuity of $T^n Q_{t e^{I\omega}}^{-m}(T)$ on $(0, \infty)$ for $n \le 2m$. -/
theorem continuousOn_iteratedMulSResolventOp_sRayPoint [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X)
    {ω M : ℝ} (hT : IsMinimalGrowthOp T ω M) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    {n m : ℕ} (hnm : n ≤ 2 * m) :
    ContinuousOn (fun t : ℝ ↦ toRealCLM (iteratedMulSResolventOp T (sRayPoint t ω I) n m))
      (Set.Ioi 0) := by
  have hR := continuousOn_sResolventOp_sRayPoint T hT hI
  have hB := continuousOn_mulSResolventOp_sRayPoint T hT hI
  by_cases hle : n ≤ m
  · refine ((hB.pow n).mul (hR.pow (m - n))).congr fun t ht ↦ ?_
    simp only [Pi.mul_apply, Pi.pow_apply,
      iteratedMulSResolventOp_eq_of_le (hT.ray_subset (sRayPoint_mem_sRay ht ω hI)) hle,
      toRealCLM_mul_clm, toRealCLM_pow_clm]
  · have hQ2 : ContinuousOn (fun t : ℝ ↦ (1 : X →L[ℝ] X) + (2 * (t * Real.cos ω)) •
        toRealCLM (mulSResolventOp T (sRayPoint t ω I)) -
        (t ^ 2) • toRealCLM (sResolventOp T (sRayPoint t ω I))) (Set.Ioi 0) :=
      (continuousOn_const.add (((continuousOn_id.mul continuousOn_const).const_mul 2).smul hB)).sub
        ((continuousOn_id.pow 2).smul hR)
    refine ((hQ2.pow (n - m)).mul (hB.pow (2 * m - n))).congr fun t ht ↦ ?_
    simp only [Pi.mul_apply, Pi.pow_apply, iteratedMulSResolventOp_eq_of_lt
      (hT.ray_subset (sRayPoint_mem_sRay ht ω hI)) (Nat.lt_of_not_ge hle) hnm,
      toRealCLM_mul_clm, toRealCLM_pow_clm]
    congr 2; rw [quadSResolventOp_def]
    simp only [map_sub, map_add, map_smul, re_sRayPoint t ω hI, norm_sRayPoint (le_of_lt ht) ω hI]
    rfl

/-- Pointwise continuity of $t \mapsto T^n Q_{t e^{I\omega}}^{-m}(T) x$ on $(0, \infty)$ for
$n \le 2m$. -/
theorem continuousOn_iteratedMulSResolventOp_sRayPoint_apply [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X)
    {ω M : ℝ} (hT : IsMinimalGrowthOp T ω M) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    {n m : ℕ} (hnm : n ≤ 2 * m) (x : X) :
    ContinuousOn (fun t : ℝ ↦ iteratedMulSResolventOp T (sRayPoint t ω I) n m x) (Set.Ioi 0) :=
  (ContinuousLinearMap.apply ℝ X x).continuous.comp_continuousOn
    (continuousOn_iteratedMulSResolventOp_sRayPoint T hT hI hnm)

/-- Operator-norm derivative of $\tau \mapsto Q_{\tau e^{I\omega}}^{-1}(T)$ at $t > 0$. -/
theorem hasDerivAt_sResolventOp_sRayPoint [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ toRealCLM (sResolventOp T (sRayPoint τ ω I)))
      (toRealCLM (sResolventOp T (sRayPoint t ω I)) *
        ((2 * Real.cos ω) • toRealCLM (mulSResolventOp T (sRayPoint t ω I)) -
          (2 * t) • toRealCLM (sResolventOp T (sRayPoint t ω I)))) t := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  set Rr : ℝ → (X →L[ℝ] X) := fun τ ↦ toRealCLM (sResolventOp T (sRayPoint τ ω I))
  set Bt : X →L[ℝ] X := toRealCLM (mulSResolventOp T (sRayPoint t ω I))
  set G : ℝ → (X →L[ℝ] X) := fun τ ↦ Rr τ * ((2 * Real.cos ω) • Bt - (τ + t) • Rr t)
  have hG_cont : ContinuousAt G t := (continuousAt_sResolventOp_sRayPoint T hT hI ht).mul
    (continuousAt_const.sub ((continuousAt_id.add continuousAt_const).smul continuousAt_const))
  rw [← (by simp only [G, two_mul] : G t = Rr t * ((2 * Real.cos ω) • Bt - (2 * t) • Rr t)),
    hasDerivAt_iff_tendsto]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hG_cont))
  filter_upwards [Ioi_mem_nhds ht] with τ (hτ_pos : 0 < τ)
  have hsτ := sRayPoint_mem_sRay hτ_pos ω hI; have hst := sRayPoint_mem_sRay ht ω hI
  have hdiff : Rr τ - Rr t = (τ - t) • G τ := by
    have hd := congrArg toRealCLM
      (sResolventOp_sub_sResolventOp (hT.ray_subset hsτ) (hT.ray_subset hst))
    simp only [map_sub, toRealCLM_mul_clm, map_smul, re_sRayPoint _ ω hI,
      norm_sRayPoint hτ_pos.le ω hI, norm_sRayPoint ht.le ω hI] at hd
    change Rr τ - Rr t = _ at hd; dsimp only [G]
    rw [hd, ← mul_smul_comm, smul_sub, smul_smul, smul_smul,
      show 2 * (τ * Real.cos ω - t * Real.cos ω) = (τ - t) * (2 * Real.cos ω) by ring,
      show τ ^ 2 - t ^ 2 = (τ - t) * (τ + t) by ring]
  rw [hdiff, ← smul_sub, norm_smul]
  by_cases hne : τ - t = 0
  · simp [hne]
  · rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hne)]

private lemma hasDerivAt_pow_of_commute {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {g : ℝ → A} {g' : A} {t : ℝ} (hg : HasDerivAt g g' t) (hcomm : Commute (g t) g') :
    ∀ d : ℕ, HasDerivAt (fun τ ↦ g τ ^ d) ((d : ℝ) • (g t ^ (d - 1) * g')) t
  | 0 => by simpa using hasDerivAt_const t (1 : A)
  | 1 => by simpa using hg
  | m + 2 => by
      have ih := hasDerivAt_pow_of_commute hg hcomm (m + 1)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hmul := ih.mul hg
      have heq : (((m + 1 : ℕ) : ℝ) • (g t ^ m * g')) * g t + g t ^ (m + 1) * g' =
          ((m + 2 : ℕ) : ℝ) • (g t ^ (m + 1) * g') := by
        rw [smul_mul_assoc, mul_assoc, hcomm.symm.eq, ← mul_assoc, ← pow_succ]
        nth_rw 2 [← one_smul ℝ (g t ^ (m + 1) * g')]
        rw [← add_smul]; congr 1; push_cast; ring
      rw [heq] at hmul
      exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ pow_succ (g τ) (m + 1))

/-- Ray derivative of $\tau \mapsto \tau^{2d} Q_{\tau e^{I\omega}}^{-d}(T) x$ for $d \ge 1$ and
$t > 0$, matching $f_x'(t) = 2 d t^{2d-1} (T^2 - t \cos\omega\, T) Q_{t e^{I\omega}}^{-(d+1)}(T) x$.
-/
theorem hasDerivAt_pow_smul_sResolventOp_pow_apply [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) {d : ℕ}
    (hd : 1 ≤ d) (x : X) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ : ℝ ↦ (τ ^ (2 * d)) • ((toRealCLM (sResolventOp T (sRayPoint τ ω I)) ^ d) x))
      ((2 * (d : ℝ) * t ^ (2 * d - 1)) •
        (iteratedMulSResolventOp T (sRayPoint t ω I) 2 (d + 1) x -
          (t * Real.cos ω) • iteratedMulSResolventOp T (sRayPoint t ω I) 1 (d + 1) x)) t := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  set s := sRayPoint t ω I; have hs_res := hT.ray_subset (sRayPoint_mem_sRay ht ω hI)
  set Rr : ℝ → (X →L[ℝ] X) := fun τ ↦ toRealCLM (sResolventOp T (sRayPoint τ ω I))
  set Bt : X →L[ℝ] X := toRealCLM (mulSResolventOp T s)
  set Wt : X →L[ℝ] X := (2 * Real.cos ω) • Bt - (2 * t) • Rr t
  have hBR : Commute Bt (Rr t) := congrArg toRealCLM (commute_mulSResolventOp_sResolventOp hs_res)
  have hRW : Commute (Rr t) Wt :=
    (hBR.symm.smul_right (2 * Real.cos ω)).sub_right ((Commute.refl (Rr t)).smul_right (2 * t))
  have hprod_deriv : HasDerivAt (fun τ : ℝ ↦ (τ ^ (2 * d)) • Rr τ ^ d) _ t :=
    (hasDerivAt_pow (2 * d) t).smul
      (hasDerivAt_pow_of_commute (hasDerivAt_sResolventOp_sRayPoint T hT hI ht)
        ((Commute.refl (Rr t)).mul_right hRW) d)
  have hop_eq : (t ^ (2 * d)) • ((d : ℝ) • (Rr t ^ (d - 1) * (Rr t * Wt))) +
        (((2 * d : ℕ) : ℝ) * t ^ (2 * d - 1)) • Rr t ^ d =
      (2 * (d : ℝ) * t ^ (2 * d - 1)) • toRealCLM (iteratedMulSResolventOp T s 2 (d + 1) -
        (t * Real.cos ω) • iteratedMulSResolventOp T s 1 (d + 1)) := by
    have hpow_d : Rr t ^ (d - 1) * (Rr t * Wt) = Rr t ^ d * Wt := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
    have ht_pow : t ^ (2 * d) = t ^ (2 * d - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * d)]
    have hterm2 : (t ^ (2 * d)) • ((d : ℝ) • (Rr t ^ d * Wt)) =
        (2 * (d : ℝ) * t ^ (2 * d - 1)) •
          (Rr t ^ d * ((t * Real.cos ω) • Bt - (t ^ 2) • Rr t)) := by
      rw [ht_pow, smul_smul, ← mul_smul_comm]; dsimp only [Wt]
      rw [smul_sub, smul_smul, smul_smul,
        show t ^ (2 * d - 1) * t * (d : ℝ) * (2 * Real.cos ω) =
          (2 * (d : ℝ) * t ^ (2 * d - 1)) * (t * Real.cos ω) by ring,
        show t ^ (2 * d - 1) * t * (d : ℝ) * (2 * t) =
          (2 * (d : ℝ) * t ^ (2 * d - 1)) * (t ^ 2) by ring,
        mul_smul (2 * (d : ℝ) * t ^ (2 * d - 1)), mul_smul (2 * (d : ℝ) * t ^ (2 * d - 1)),
        ← smul_sub, mul_smul_comm]
    have hiter2 : iteratedMulSResolventOp T s 2 (d + 1) =
        sResolventOp T s ^ d * quadSResolventOp T s := by
      rw [← iteratedMulSResolventOp_zero_left hs_res d, ← iteratedMulSResolventOp_two_one hs_res,
        ← iteratedMulSResolventOp_add hs_res (by omega) (by omega), Nat.zero_add]
    have hiter1 : iteratedMulSResolventOp T s 1 (d + 1) =
        sResolventOp T s ^ d * mulSResolventOp T s := by
      rw [← iteratedMulSResolventOp_zero_left hs_res d, ← iteratedMulSResolventOp_one_one hs_res,
        ← iteratedMulSResolventOp_add hs_res (by omega) (by omega), Nat.zero_add]
    have hquad_sub : toRealCLM (iteratedMulSResolventOp T s 2 (d + 1) -
          (t * Real.cos ω) • iteratedMulSResolventOp T s 1 (d + 1)) =
        Rr t ^ d * ((t * Real.cos ω) • Bt - (t ^ 2) • Rr t) + Rr t ^ d := by
      rw [hiter2, hiter1, map_sub, map_smul, toRealCLM_mul_clm, toRealCLM_mul_clm,
        toRealCLM_pow_clm, ← mul_smul_comm, ← mul_sub]
      have hq_simp : toRealCLM (quadSResolventOp T s) -
            (t * Real.cos ω) • toRealCLM (mulSResolventOp T s) =
          ((t * Real.cos ω) • Bt - (t ^ 2) • Rr t) + 1 := by
        rw [quadSResolventOp_def]
        simp only [map_sub, map_add, map_smul, s, re_sRayPoint t ω hI, norm_sRayPoint ht.le ω hI]
        change (1 : X →L[ℝ] X) + (2 * (t * Real.cos ω)) • Bt - (t ^ 2) • Rr t -
          (t * Real.cos ω) • Bt = ((t * Real.cos ω) • Bt - (t ^ 2) • Rr t) + 1
        rw [show (2 * (t * Real.cos ω) : ℝ) = t * Real.cos ω + t * Real.cos ω by ring, add_smul]
        abel
      rw [hq_simp, mul_add, mul_one]
    rw [hpow_d, show ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) by push_cast; ring, hterm2, hquad_sub,
      smul_add]
  rw [hop_eq] at hprod_deriv
  simpa only [Function.comp_def, Pi.smul_apply, ContinuousLinearMap.apply_apply, smul_apply,
    map_sub, map_smul, toRealCLM_apply] using
      (ContinuousLinearMap.apply ℝ X x).hasFDerivAt.comp_hasDerivAt t hprod_deriv

/-- Strong limit at infinity $\lim_{t \to \infty} t^{2d} Q_{t e^{I\omega}}^{-d}(T) y = y$ for
$y \in D(T)$ and $d \in \mathbb{N}$. -/
theorem tendsto_pow_smul_sResolventOp_pow_atTop [CompleteSpace X] (T : X →ₗ.[ℍᵐᵒᵖ] X) {ω M : ℝ}
    (hT : IsMinimalGrowthOp T ω M) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) (d : ℕ)
    {y : X} (hy : y ∈ T.domainPow 1) :
    Tendsto (fun t : ℝ ↦ (t ^ (2 * d)) • ((sResolventOp T (sRayPoint t ω I) ^ d) y))
      atTop (𝓝 y) := by
  let _ : CompleteSpace (DomainPowSpace T 1) := hT.closed
  set A : ℝ → (X →L[ℍᵐᵒᵖ] X) := fun t ↦ (t ^ 2) • sResolventOp T (sRayPoint t ω I)
  have hA_pow : ∀ (m : ℕ) (t : ℝ) (z : X),
      (A t ^ m) z = (t ^ (2 * m)) • ((sResolventOp T (sRayPoint t ω I) ^ m) z) := fun _ _ _ ↦ by
    rw [smul_pow, pow_mul, smul_apply]
  simp only [← hA_pow]
  have hA_norm : ∀ {t : ℝ}, 0 < t → ‖A t‖ ≤ M := fun {t} ht ↦ by
    rw [opNorm_smul, abs_of_nonneg (sq_nonneg t)]
    exact (mul_le_mul_of_nonneg_left (hT.norm_sResolventOp_le _ (sRayPoint_mem_sRay ht ω hI))
      (sq_nonneg t)).trans <| by
        rw [norm_sRayPoint ht.le ω hI, mul_div_cancel₀ _ (pow_ne_zero 2 ht.ne')]
  have hbase : Tendsto (fun t : ℝ ↦ ‖A t y - y‖) atTop (𝓝 0) := by
    set y₁ : X := iteratedOp T 1 ⟨y, mem_iteratedOp_domain hy⟩
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun t : ℝ ↦ (3 * M * ‖y₁‖) / t) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop 0] with t ht
    set s := sRayPoint t ω I; have hs_ray := sRayPoint_mem_sRay ht ω hI
    have hs_res := hT.ray_subset hs_ray; set w := sResolventOp T s y
    have hw2 : w ∈ T.domainPow 2 := sResolventOp_mem_domainPow_two hs_res y
    have hw1 : w ∈ T.domainPow 1 := T.domainPow_succ_le 1 hw2
    have hTw : iteratedOp T 1 ⟨w, mem_iteratedOp_domain hw1⟩ = sResolventOp T s y₁ :=
      iteratedOp_one_sResolventOp hs_res hy
    have hT2w : iteratedOp T 2 ⟨w, mem_iteratedOp_domain hw2⟩ = mulSResolventOp T s y₁ :=
      (iteratedOp_add_apply T 1 1 hw2).trans
        ((iteratedOp_congr rfl hTw).trans (mulSResolventOp_apply hs_res y₁).symm)
    have hQ := sPencilOp_sResolventOp hs_res y; simp only [sPencilOp_apply] at hQ
    change iteratedOp T 2 ⟨w, mem_iteratedOp_domain hw2⟩ -
      (2 * s.re) • iteratedOp T 1 ⟨w, mem_iteratedOp_domain hw1⟩ + (‖s‖ ^ 2) • w = y at hQ
    rw [hT2w, hTw, re_sRayPoint t ω hI, norm_sRayPoint ht.le ω hI] at hQ
    rw [show A t y - y = (2 * (t * Real.cos ω)) • sResolventOp T s y₁ - mulSResolventOp T s y₁ by
      change (t ^ 2) • w - y = _; rw [← hQ]; abel]
    have hRs_norm : ‖sResolventOp T s‖ ≤ M / t ^ 2 := by
      simpa only [s, norm_sRayPoint ht.le ω hI] using hT.norm_sResolventOp_le s hs_ray
    have hBs_norm : ‖mulSResolventOp T s‖ ≤ M / t := by
      simpa only [s, norm_sRayPoint ht.le ω hI] using hT.norm_mulSResolventOp_le s hs_ray
    have h1 : ‖(2 * (t * Real.cos ω)) • sResolventOp T s y₁‖ ≤ (2 * M * ‖y₁‖) / t := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos ht]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ω) ht.le) zero_le_two)
        ((le_opNorm (sResolventOp T s) y₁).trans (mul_le_mul_of_nonneg_right hRs_norm
          (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq (by field_simp [ht.ne'])
    have h2 : ‖mulSResolventOp T s y₁‖ ≤ (M * ‖y₁‖) / t :=
      ((le_opNorm (mulSResolventOp T s) y₁).trans
        (mul_le_mul_of_nonneg_right hBs_norm (norm_nonneg _))).trans_eq
        (div_mul_eq_mul_div M t ‖y₁‖)
    exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  induction d with
  | zero => simp
  | succ d ih =>
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [mul_zero, add_zero] using (ih.const_mul M).add hbase)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [show (A t ^ (d + 1)) y - y = A t ((A t ^ d) y - y) + (A t y - y) by
      rw [pow_succ', mul_apply_eq_comp, map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add
      ((le_opNorm (A t) _).trans (mul_le_mul_of_nonneg_right (hA_norm ht) (norm_nonneg _)))
      le_rfl)

end RayAndMinimalGrowth

/-! ### 4. Intended-domain witness: diagonal multiplication on $\ell^2(\mathbb{N}, \mathbb{H})$ -/

section IntendedDomainWitness

/-- The infinite-dimensional right quaternionic Banach space $\ell^2(\mathbb{N}, \mathbb{H})$. -/
abbrev QuatSeqL2 : Type := lp (fun _ : ℕ ↦ ℍ) 2

/-- Unbounded diagonal multiplication operator $(T x)_j = (j + 1) x_j$ on
$\ell^2(\mathbb{N}, \mathbb{H})$. -/
def diagMultOp : QuatSeqL2 →ₗ.[ℍᵐᵒᵖ] QuatSeqL2 where
  domain :=
    { carrier := {x : QuatSeqL2 | Memℓp (fun j : ℕ ↦ ((j : ℝ) + 1) • x j) 2}
      zero_mem' := by
        change Memℓp (fun j : ℕ ↦ ((j : ℝ) + 1) • (0 : QuatSeqL2) j) 2
        exact (funext fun _ ↦ by simp : (fun j : ℕ ↦ ((j : ℝ) + 1) • (0 : QuatSeqL2) j) = 0) ▸
          zero_memℓp (α := ℕ) (E := fun _ : ℕ ↦ ℍ) (p := 2)
      add_mem' := fun {x y} hx hy ↦ by
        change Memℓp (fun j : ℕ ↦ ((j : ℝ) + 1) • (x + y) j) 2
        exact (funext fun j ↦ by simp only [lp.coeFn_add, Pi.add_apply, smul_add] :
          (fun j : ℕ ↦ ((j : ℝ) + 1) • (x + y) j) =
            (fun j : ℕ ↦ ((j : ℝ) + 1) • x j) + (fun j : ℕ ↦ ((j : ℝ) + 1) • y j)) ▸ hx.add hy
      smul_mem' := fun q {x} hx ↦ by
        change Memℓp (fun j : ℕ ↦ ((j : ℝ) + 1) • (q • x) j) 2
        exact (funext fun j ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_comm ((j : ℝ) + 1) q (x j)] :
          (fun j : ℕ ↦ ((j : ℝ) + 1) • (q • x) j) =
            q • (fun j : ℕ ↦ ((j : ℝ) + 1) • x j)) ▸ hx.const_smul q }
  toFun :=
    { toFun := fun x ↦ ⟨fun j : ℕ ↦ ((j : ℝ) + 1) • (x.1 j), x.2⟩
      map_add' := fun x y ↦ lp.ext <| funext fun j ↦ by
        change ((j : ℝ) + 1) • (x.1 + y.1) j = ((j : ℝ) + 1) • x.1 j + ((j : ℝ) + 1) • y.1 j
        rw [lp.coeFn_add, Pi.add_apply, smul_add]
      map_smul' := fun q x ↦ lp.ext <| funext fun j ↦ by
        change ((j : ℝ) + 1) • (q • x.1) j = q • (((j : ℝ) + 1) • x.1 j)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_comm ((j : ℝ) + 1) q (x.1 j)] }

@[simp] theorem mem_diagMultOp_domain {x : QuatSeqL2} :
    x ∈ diagMultOp.domain ↔ Memℓp (fun j : ℕ ↦ ((j : ℝ) + 1) • x j) 2 := Iff.rfl

@[simp] theorem diagMultOp_apply (x : diagMultOp.domain) (j : ℕ) :
    (diagMultOp x : QuatSeqL2) j = ((j : ℝ) + 1) • x.1 j := rfl

private lemma not_summable_const_one : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) := fun h ↦
  one_ne_zero (tendsto_const_nhds_iff.mp h.tendsto_atTop_zero)

private lemma summable_nat_add_one_pow_inv {k : ℕ} (hk : 1 < k) :
    Summable (fun j : ℕ ↦ (((j : ℝ) + 1) ^ k)⁻¹) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr hk)).congr fun _ ↦ by push_cast; rfl

/-- Strict domain chain $D(T^2) \subsetneq D(T) \subsetneq \ell^2(\mathbb{N}, \mathbb{H})$ for
`diagMultOp`. -/
theorem diagMultOp_domainPow_strict_chain :
    diagMultOp.domainPow 2 < diagMultOp.domainPow 1 ∧ diagMultOp.domainPow 1 < ⊤ := by
  have hsum2 := summable_nat_add_one_pow_inv one_lt_two
  have hsum4 := summable_nat_add_one_pow_inv (k := 4) (by omega)
  refine ⟨lt_of_le_of_ne (diagMultOp.domainPow_succ_le 1) fun heq ↦ ?_,
    lt_of_le_of_ne le_top fun heq ↦ ?_⟩
  · have hv_lp : Memℓp (fun j : ℕ ↦ (((((j : ℝ) + 1) ^ 2)⁻¹ : ℝ) : ℍ)) 2 :=
      memℓp_gen <| hsum4.congr fun j ↦ by
        rw [Quaternion.norm_coe, Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat,
          Real.rpow_two, inv_pow, ← pow_mul]
    have hv1 : (⟨_, hv_lp⟩ : QuatSeqL2) ∈ diagMultOp.domainPow 1 := by
      rw [LinearPMap.domainPow_one, mem_diagMultOp_domain]
      refine memℓp_gen (hsum2.congr fun j ↦ ?_)
      change (((j : ℝ) + 1) ^ 2)⁻¹ =
        ‖((j : ℝ) + 1) • (((((j : ℝ) + 1) ^ 2)⁻¹ : ℝ) : ℍ)‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_smul, Quaternion.norm_coe, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat, Real.rpow_two]
      field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]
    obtain ⟨_, hTv1⟩ := LinearPMap.mem_domainPow_succ.mp (heq ▸ hv1)
    rw [LinearPMap.domainPow_one, mem_diagMultOp_domain] at hTv1
    refine not_summable_const_one ((hTv1.summable zero_lt_two).congr fun j ↦ ?_)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, diagMultOp_apply]
    change ‖((j : ℝ) + 1) • (((j : ℝ) + 1) • (((((j : ℝ) + 1) ^ 2)⁻¹ : ℝ) : ℍ))‖ ^ 2 = 1
    rw [smul_smul, norm_smul, Quaternion.norm_coe, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]
  · have hu_lp : Memℓp (fun j : ℕ ↦ ((((j : ℝ) + 1)⁻¹ : ℝ) : ℍ)) 2 :=
      memℓp_gen <| hsum2.congr fun j ↦ by
        rw [Quaternion.norm_coe, Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat,
          Real.rpow_two, inv_pow]
    have hu1 : (⟨_, hu_lp⟩ : QuatSeqL2) ∈ diagMultOp.domainPow 1 := heq.symm ▸ Submodule.mem_top
    rw [LinearPMap.domainPow_one, mem_diagMultOp_domain] at hu1
    refine not_summable_const_one ((hu1.summable zero_lt_two).congr fun j ↦ ?_)
    rw [ENNReal.toReal_ofNat, Real.rpow_two]
    change ‖((j : ℝ) + 1) • ((((j : ℝ) + 1)⁻¹ : ℝ) : ℍ)‖ ^ 2 = 1
    rw [norm_smul, Quaternion.norm_coe, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]

private lemma diag_smul_norm_le {μ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hμ : ∀ j, |μ j| ≤ C)
    (x : QuatSeqL2) (j : ℕ) : ‖μ j • x j‖ ≤ ‖(C • x : QuatSeqL2) j‖ := by
  rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hμ j) (norm_nonneg _)

private def diagBoundedMultCLM (μ : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hμ : ∀ j, |μ j| ≤ C) :
    QuatSeqL2 →L[ℍᵐᵒᵖ] QuatSeqL2 :=
  mkQuatCLMOfBound
    { toFun := fun x ↦ ⟨fun j ↦ μ j • x j, (lp.memℓp (C • x)).mono' (diag_smul_norm_le hC hμ x)⟩
      map_add' := fun x y ↦ lp.ext <| funext fun j ↦ by
        change μ j • (x + y) j = μ j • x j + μ j • y j; rw [lp.coeFn_add, Pi.add_apply, smul_add]
      map_smul' := fun q x ↦ lp.ext <| funext fun j ↦ by
        change μ j • (q • x) j = q • (μ j • x j)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_comm (μ j) q (x j)] }
    C (fun x ↦ (lp.norm_mono two_ne_zero (diag_smul_norm_le hC hμ x)).trans
      (by rw [norm_smul, Real.norm_of_nonneg hC]))

private lemma diagBoundedMultCLM_apply (μ : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hμ : ∀ j, |μ j| ≤ C)
    (x : QuatSeqL2) (j : ℕ) : (diagBoundedMultCLM μ C hC hμ x) j = μ j • x j := rfl

private lemma norm_diagBoundedMultCLM_le (μ : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hμ : ∀ j, |μ j| ≤ C) :
    ‖diagBoundedMultCLM μ C hC hμ‖ ≤ C := norm_mkQuatCLMOfBound_le _ hC _

/-- `diagMultOp` satisfies `IsMinimalGrowthOp` along $S_{\pi/2}$ with constant $M = 1$. -/
theorem isMinimalGrowthOp_diagMultOp : IsMinimalGrowthOp diagMultOp (Real.pi / 2) 1 := by
  have hclosed : CompleteSpace (DomainPowSpace diagMultOp 1) := by
    rw [completeSpace_domainPowSpace_iff_isClosed_graph]
    have heq : ((iteratedOp diagMultOp 1).graph : Set (QuatSeqL2 × QuatSeqL2)) =
        ⋂ j : ℕ, {p : QuatSeqL2 × QuatSeqL2 | p.2 j = ((j : ℝ) + 1) • p.1 j} := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun ⟨w, hwx, hwy⟩ j ↦ ?_, fun hj ↦ ?_⟩
      · rw [← hwy, iteratedOp_one_apply diagMultOp w.2, diagMultOp_apply, hwx]
      · have hx : x ∈ diagMultOp.domainPow 1 := by
          rw [LinearPMap.domainPow_one, mem_diagMultOp_domain]
          exact (funext fun j ↦ hj j) ▸ lp.memℓp y
        refine ⟨⟨x, mem_iteratedOp_domain hx⟩, rfl, lp.ext <| funext fun j ↦ ?_⟩
        change (iteratedOp diagMultOp 1 ⟨x, mem_iteratedOp_domain hx⟩ : QuatSeqL2) j = y j
        rw [iteratedOp_one_apply diagMultOp hx, diagMultOp_apply, hj j]
    rw [heq]; refine isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
    · exact ((lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ ℍ) 2 j).continuous).comp continuous_snd
    · exact ((continuous_const (y := ((j : ℝ) + 1))).smul
        (((lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ ℍ) 2 j).continuous).comp continuous_fst))
  let _ := hclosed
  have hbound : ∀ (t : ℝ) (ht : 0 < t) (j : ℕ),
      ((j : ℝ) + 1) * (((j : ℝ) + 1) ^ 2 + t ^ 2)⁻¹ ≤ 1 / t := fun t ht j ↦ by
    rw [mul_inv_le_iff₀ (by positivity), one_div, inv_mul_eq_div, le_div_iff₀ ht]
    nlinarith [sq_nonneg ((j : ℝ) + 1 - t)]
  have hinv_t : ∀ {s : ℍ} {t : ℝ} (ht : 0 < t) {I : ℍ}
      (hI : I ∈ Quaternion.imaginaryUnitSphere), s = sRayPoint t (Real.pi / 2) I →
      IsPencilInverseOp diagMultOp s
        (diagBoundedMultCLM (fun j ↦ (((j : ℝ) + 1) ^ 2 + t ^ 2)⁻¹) (1 / t ^ 2) (by positivity)
          (fun j ↦ by
            rw [abs_of_nonneg (by positivity), one_div]
            exact inv_anti₀ (by positivity) (by nlinarith))) := by
    intro s t ht I hI hs_eq
    have hs_re : s.re = 0 := by rw [hs_eq, re_sRayPoint t _ hI, Real.cos_pi_div_two, mul_zero]
    have hs_norm : ‖s‖ = t := by rw [hs_eq, norm_sRayPoint ht.le _ hI]
    set R := diagBoundedMultCLM (fun j ↦ (((j : ℝ) + 1) ^ 2 + t ^ 2)⁻¹) (1 / t ^ 2)
      (by positivity) _
    have hR1 : ∀ y : QuatSeqL2, R y ∈ diagMultOp.domain := fun y ↦ by
      let B1 := diagBoundedMultCLM (fun j ↦ ((j : ℝ) + 1) * (((j : ℝ) + 1) ^ 2 + t ^ 2)⁻¹) (1 / t)
        (by positivity) (fun j ↦ by rw [abs_of_nonneg (by positivity)]; exact hbound t ht j)
      rw [mem_diagMultOp_domain]
      exact (funext fun j ↦ by simp only [B1, R, diagBoundedMultCLM_apply, mul_smul] :
        (fun j : ℕ ↦ ((j : ℝ) + 1) • (R y) j) = fun j : ℕ ↦ (B1 y) j) ▸ lp.memℓp (B1 y)
    have hR2 : ∀ y : QuatSeqL2, R y ∈ diagMultOp.domainPow 2 := fun y ↦ by
      refine LinearPMap.mem_domainPow_succ.mpr ⟨hR1 y, ?_⟩
      rw [LinearPMap.domainPow_one, mem_diagMultOp_domain]
      let B2 := diagBoundedMultCLM (fun j ↦ ((j : ℝ) + 1) ^ 2 * (((j : ℝ) + 1) ^ 2 + t ^ 2)⁻¹) 1
        zero_le_one (fun j ↦ by
          rw [abs_of_nonneg (by positivity), mul_inv_le_iff₀ (by positivity), one_mul]; nlinarith)
      exact (funext fun j ↦ by
        simp only [B2, R, diagBoundedMultCLM_apply, diagMultOp_apply, sq, mul_assoc, mul_smul] :
        (fun j : ℕ ↦ ((j : ℝ) + 1) • (diagMultOp ⟨R y, hR1 y⟩ : QuatSeqL2) j) =
          fun j : ℕ ↦ (B2 y) j) ▸ lp.memℓp (B2 y)
    have hiter2_eval : ∀ (u : QuatSeqL2) (hu2 : u ∈ diagMultOp.domainPow 2) (j : ℕ),
        (iteratedOp diagMultOp 2 ⟨u, mem_iteratedOp_domain hu2⟩ : QuatSeqL2) j =
          ((j : ℝ) + 1) • (((j : ℝ) + 1) • u j) := fun u hu2 j ↦ by
      rw [iteratedOp_succ_apply diagMultOp 1 hu2,
        iteratedOp_one_apply diagMultOp (diagMultOp.apply_mem_domainPow hu2),
        diagMultOp_apply, diagMultOp_apply]
    refine ⟨fun y ↦ ⟨hR2 y, lp.ext <| funext fun j ↦ ?_⟩, fun x ↦ lp.ext <| funext fun j ↦ ?_⟩
    · change (sPencilOp diagMultOp s ⟨R y, mem_sPencilOp_domain (hR2 y)⟩ : QuatSeqL2) j = y j
      have hden : ((j : ℝ) + 1) * ((j : ℝ) + 1) * (((j : ℝ) + 1) ^ 2 + t ^ 2)⁻¹ +
          t ^ 2 * (((j : ℝ) + 1) ^ 2 + t ^ 2)⁻¹ = 1 := by
        field_simp [(by positivity : ((j : ℝ) + 1) ^ 2 + t ^ 2 ≠ 0)]
      rw [sPencilOp_apply, hs_re, hs_norm, mul_zero, zero_smul, sub_zero, lp.coeFn_add,
        Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, hiter2_eval (R y) (hR2 y) j,
        diagBoundedMultCLM_apply, smul_smul, smul_smul, smul_smul, ← add_smul, hden, one_smul]
    · change (R (sPencilOp diagMultOp s ⟨x.1, mem_sPencilOp_domain x.2⟩) : QuatSeqL2) j = x.1 j
      rw [diagBoundedMultCLM_apply, sPencilOp_apply, hs_re, hs_norm, mul_zero, zero_smul, sub_zero,
        lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, hiter2_eval x.1 x.2 j, smul_smul,
        ← add_smul, smul_smul, ← sq, inv_mul_cancel₀ (by positivity : ((j : ℝ) + 1)^2 + t^2 ≠ 0),
        one_smul]
  refine
    { closed := hclosed
      angle_mem := ⟨by positivity, by linarith [Real.pi_pos]⟩
      const_nonneg := zero_le_one
      ray_subset := fun s ⟨t, ht, I, hI, hs_eq⟩ ↦ ⟨_, hinv_t ht hI hs_eq⟩
      norm_sResolventOp_le := fun s ⟨t, ht, I, hI, hs_eq⟩ ↦ by
        rw [(eq_sResolventOp_of_isPencilInverseOp (hinv_t ht hI hs_eq)).symm, hs_eq,
          norm_sRayPoint ht.le _ hI]
        exact norm_diagBoundedMultCLM_le _ _ _ _
      norm_mulSResolventOp_le := fun s ⟨t, ht, I, hI, hs_eq⟩ ↦ by
        have hs_res : s ∈ sResolventSetOp diagMultOp := ⟨_, hinv_t ht hI hs_eq⟩
        have hR_eq := (eq_sResolventOp_of_isPencilInverseOp (hinv_t ht hI hs_eq)).symm
        let B := diagBoundedMultCLM (fun j ↦ ((j : ℝ) + 1) * (((j : ℝ) + 1) ^ 2 + t ^ 2)⁻¹) (1 / t)
          (by positivity) (fun j ↦ by rw [abs_of_nonneg (by positivity)]; exact hbound t ht j)
        have hB_eq : mulSResolventOp diagMultOp s = B :=
          ContinuousLinearMap.ext fun y ↦ lp.ext <| funext fun j ↦ by
            change (mulSResolventOp diagMultOp s y : QuatSeqL2) j = (B y : QuatSeqL2) j
            rw [mulSResolventOp_apply hs_res y, iteratedOp_one_apply diagMultOp
              (diagMultOp.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs_res y)),
              diagMultOp_apply]
            change ((j : ℝ) + 1) • (sResolventOp diagMultOp s y : QuatSeqL2) j = (B y : QuatSeqL2) j
            rw [hR_eq, diagBoundedMultCLM_apply, diagBoundedMultCLM_apply, mul_smul]
        rw [hB_eq, hs_eq, norm_sRayPoint ht.le _ hI]; exact norm_diagBoundedMultCLM_le _ _ _ _ }

end IntendedDomainWitness

end Papers.arxiv_2402_10383
