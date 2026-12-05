module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Horning, Adam R. Gerlach, "A family
   of high-order accurate contour integral methods for strongly continuous semigroups",
   arXiv:2408.07691, https://arxiv.org/abs/2408.07691. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SectorialCalculus.Basic
public import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# Complex Hille--Yosida Generation and Rational Regularizer Operators

This module formalizes the complex Banach-space Hille--Yosida--Feller--Miyadera--Phillips
characterization of generators of strongly continuous semigroups
(`generation_iff_resolvent_bounds`), defines the multi-pole rational regularizer
$r(z) = \prod_{k=1}^m (s_k - z)^{-1}$ together with the inverse differential polynomial operator
$r(A)^{-1} = \prod_{k=1}^m (s_k - A)$ on $D(A^m)$, and proves the algebraic
resolvent-intertwining identity used in the regularized Bromwich functional calculus.

## Main declarations

* `Papers.arxiv_2408_07691.generation_iff_resolvent_bounds`: equivalence between generating a
  complex-linear $C_0$-semigroup with growth bound $\|K(t)\| \le M e^{\omega t}$ and closedness,
  dense domain, right half-plane resolvent existence, and Hille--Yosida resolvent power bounds.
* `Papers.arxiv_2408_07691.poleRegularizer`: rational regularizer
  $r(z) = \prod_{k=0}^{m-1} (s_k - z)^{-1}$.
* `Papers.arxiv_2408_07691.polePolyInvOp`: operator inverse
  $r(A)^{-1} = \prod_{k=0}^{m-1} (s_k - A)$ acting on `A.domainPow m`.
* `Papers.arxiv_2408_07691.poleRegularizer_mul_resolvent_polePolyInvOp`: algebraic expansion of
  $r(z) R_A(z) r(A)^{-1} x$ for $x \in D(A^m)$.

## Source correspondence

`sn-article.tex` (`arXiv:2408.07691`):
* Section 2.1, Theorem 1: `generation_iff_resolvent_bounds`.
* Section 3.2, Equation (11): `poleRegularizer`,
  `polePolyInvOp`.
* Section 2.2 & Section 3.2:
  `poleRegularizer_mul_resolvent_polePolyInvOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open TauCeti.Semigroups

namespace Papers.arxiv_2408_07691

section Generation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Complex Hille--Yosida--Feller--Miyadera--Phillips generation theorem**: a complex-linear
operator $A : D(A) \to X$ on a complex Banach space generates a complex-linear strongly continuous
semigroup $(K(t))_{t \ge 0}$ satisfying $\|K(t)\| \le M e^{\omega t}$ ($M \ge 1$) if and only if
$A$ is closed and densely defined, every $z \in \mathbb{C}$ with $\mathrm{Re}\,z > \omega$ lies in
$\rho(A)$, and $\|R_A(z)^n\| \le M / (\mathrm{Re}\,z - \omega)^n$ for all $n \in \mathbb{N}$. -/
theorem generation_iff_resolvent_bounds (A : X →ₗ.[ℂ] X) {M ω : ℝ} (hM : 1 ≤ M) :
    (∃ (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear),
      S.complexGenerator hS = A ∧ S.HasGrowthBound ω M) ↔
      A.IsClosed ∧ Dense (A.domain : Set X) ∧
        (∀ z : ℂ, ω < z.re → z ∈ A.resolventSet) ∧
        (∀ (z : ℂ) (_hz : ω < z.re) (n : ℕ), ‖A.resolvent z ^ n‖ ≤ M / (z.re - ω) ^ n) := by
  constructor
  · rintro ⟨S, hS, rfl, hb⟩
    refine ⟨S.isClosed_complexGenerator hS,
      by rw [S.complexGenerator_domain hS]; exact S.dense_complexDomain hS,
      fun z hz ↦ S.mem_resolventSet_complexGenerator hS hb hz,
      fun z hz n ↦ S.norm_resolvent_complexGenerator_pow_le hS hb hz n⟩
  · rintro ⟨_, hdense, hres, hpow⟩
    have hdenseR : Dense ((A.restrictScalars ℝ).domain : Set X) := by
      have heq : (((A.restrictScalars ℝ).domain : Submodule ℝ X) : Set X) =
          (A.domain : Set X) := by
        ext x
        exact LinearPMap.mem_restrictScalars_domain ℝ A
      rwa [heq]
    have hresR : ∀ lam : ℝ, ω < lam → lam ∈ (A.restrictScalars ℝ).resolventSet := fun lam hlam ↦ by
      have hz : (lam : ℂ) ∈ A.resolventSet := hres (lam : ℂ) (by simpa using hlam)
      have hlamC : algebraMap ℝ ℂ lam = (lam : ℂ) := rfl
      rw [← hlamC] at hz
      exact LinearPMap.mem_resolventSet_restrictScalars_iff.mpr hz
    have hpowR : ∀ n : ℕ, 1 ≤ n → ∀ lam : ℝ, ω < lam →
        ‖(A.restrictScalars ℝ).resolvent lam ^ n‖ ≤ M / (lam - ω) ^ n := by
      intro n hn lam hlam
      clear hn
      have hres_eq : (A.restrictScalars ℝ).resolvent lam =
          (A.resolvent (lam : ℂ)).restrictScalars ℝ := by
        have hlamC : algebraMap ℝ ℂ lam = (lam : ℂ) := rfl
        have hlamR : lam ∈ (A.restrictScalars ℝ).resolventSet := hresR lam hlam
        exact (LinearPMap.restrictScalars_resolvent hlamR).symm.trans (by rw [hlamC])
      have hpow_eq : ((A.restrictScalars ℝ).resolvent lam) ^ n =
          ((A.resolvent (lam : ℂ)) ^ n).restrictScalars ℝ := by
        rw [hres_eq]
        induction n with
        | zero => ext x; simp
        | succ k ih => rw [pow_succ, pow_succ, ih]; ext x; simp
      rw [hpow_eq, ContinuousLinearMap.norm_restrictScalars]
      simpa using hpow (lam : ℂ) (by simpa using hlam) n
    obtain ⟨S, hgenR, hb⟩ := hilleYosida_generation hM hresR hpowR hdenseR
    have hS : S.IsComplexLinear := S.isComplexLinear_of_generator_eq_restrictScalars hgenR
    exact ⟨S, hS, S.complexGenerator_eq_of_generator_eq_restrictScalars hS hgenR, hb⟩

end Generation

section RationalRegularizer

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Rational regularizer $r(z) = \prod_{k=0}^{m-1} (s_k - z)^{-1}$ associated with poles
$s_0, \dots, s_{m-1} \in \mathbb{C}$. -/
@[expose] def poleRegularizer {m : ℕ} (s : Fin m → ℂ) (z : ℂ) : ℂ :=
  ∏ k : Fin m, (s k - z)⁻¹

theorem poleRegularizer_def {m : ℕ} (s : Fin m → ℂ) :
    poleRegularizer s = fun z : ℂ ↦ ∏ k : Fin m, (s k - z)⁻¹ := rfl

@[simp]
theorem poleRegularizer_apply {m : ℕ} (s : Fin m → ℂ) (z : ℂ) :
    poleRegularizer s z = ∏ k : Fin m, (s k - z)⁻¹ := rfl

theorem poleRegularizer_zero (s : Fin 0 → ℂ) (z : ℂ) :
    poleRegularizer s z = 1 := by
  simp [poleRegularizer]

theorem poleRegularizer_succ {m : ℕ} (s : Fin (m + 1) → ℂ) (z : ℂ) :
    poleRegularizer s z = (s 0 - z)⁻¹ * poleRegularizer (Fin.tail s) z := by
  simp [poleRegularizer, Fin.prod_univ_succ, mul_comm, Fin.tail]

theorem poleRegularizer_const (m : ℕ) (s₀ z : ℂ) :
    poleRegularizer (fun _ : Fin m ↦ s₀) z = (s₀ - z)⁻¹ ^ m := by
  simp [poleRegularizer]

/-- Inverse operator $r(A)^{-1} = \prod_{k=0}^{m-1} (s_k - A)$ acting on $D(A^m)$. -/
@[expose] def polePolyInvOp (A : X →ₗ.[ℂ] X) : ∀ {m : ℕ}, (Fin m → ℂ) → A.domainPow m → X
  | 0, _, x => (x : X)
  | m + 1, s, x =>
      polePolyInvOp A (Fin.tail s)
        ⟨s 0 • (x : X) - A ⟨(x : X), LinearPMap.domainPow_succ_le_domain A m x.2⟩,
          (A.domainPow m).sub_mem
            ((A.domainPow m).smul_mem (s 0) (LinearPMap.domainPow_succ_le A m x.2))
            (LinearPMap.apply_mem_domainPow x.2)⟩

@[simp]
theorem polePolyInvOp_zero (A : X →ₗ.[ℂ] X) (s : Fin 0 → ℂ) (x : A.domainPow 0) :
    polePolyInvOp A s x = (x : X) := rfl

theorem polePolyInvOp_succ (A : X →ₗ.[ℂ] X) {m : ℕ} (s : Fin (m + 1) → ℂ)
    (x : A.domainPow (m + 1)) :
    polePolyInvOp A s x =
      polePolyInvOp A (Fin.tail s)
        ⟨s 0 • (x : X) - A ⟨(x : X), LinearPMap.domainPow_succ_le_domain A m x.2⟩,
          (A.domainPow m).sub_mem
            ((A.domainPow m).smul_mem (s 0) (LinearPMap.domainPow_succ_le A m x.2))
            (LinearPMap.apply_mem_domainPow x.2)⟩ := rfl

/-- Single-factor resolvent identity: for $z \in \rho(A)$ with $z \neq s_0$ and $w \in D(A)$,
$(s_0 - z)^{-1} R_A(z) (s_0 w - A w) = R_A(z) w + (s_0 - z)^{-1} w$. -/
theorem inv_sub_smul_resolvent_sub_apply {A : X →ₗ.[ℂ] X} {z s₀ : ℂ}
    (hz : z ∈ A.resolventSet) (hne : s₀ ≠ z) (w : A.domain) :
    (s₀ - z)⁻¹ • A.resolvent z (s₀ • (w : X) - A w) =
      A.resolvent z (w : X) + (s₀ - z)⁻¹ • (w : X) := by
  have hres : A.resolvent z (z • (w : X) - A w) = (w : X) :=
    (LinearPMap.isResolventAt_resolvent hz).apply_smul_sub w
  have hsplit : s₀ • (w : X) - A w = (s₀ - z) • (w : X) + (z • (w : X) - A w) := by
    rw [sub_smul]; abel
  have hne' : s₀ - z ≠ 0 := sub_ne_zero.mpr hne
  rw [hsplit, map_add, map_smul, hres, smul_add, smul_smul, inv_mul_cancel₀ hne', one_smul]

/-- Multi-pole algebraic resolvent expansion: for $z \in \rho(A)$ distinct from
$s_0, \dots, s_{m-1}$ and $x \in D(A^m)$,
$r(z) R_A(z) r(A)^{-1} x = R_A(z) x + \sum_{k=0}^{m-1} \left(\prod_{l=0}^k (s_l - z)^{-1}\right)
\left(\prod_{l=0}^{k-1} (s_l - A)\right) x$. -/
theorem poleRegularizer_mul_resolvent_polePolyInvOp {A : X →ₗ.[ℂ] X} {z : ℂ}
    (hz : z ∈ A.resolventSet) {m : ℕ} (s : Fin m → ℂ) (hne : ∀ k : Fin m, s k ≠ z)
    (x : A.domainPow m) :
    poleRegularizer s z • A.resolvent z (polePolyInvOp A s x) =
      A.resolvent z (x : X) +
        ∑ k : Fin m,
          (∏ l : Fin (k.val + 1),
            (s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_le_of_lt k.2)⟩ - z)⁻¹) •
            polePolyInvOp A
              (fun l : Fin k.val ↦ s ⟨l.val, Nat.lt_trans l.2 k.2⟩)
              ⟨(x : X), LinearPMap.domainPow_antitone A (Nat.le_of_lt k.2) x.2⟩ := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let x' : A.domainPow m :=
      ⟨s 0 • (x : X) - A ⟨(x : X), LinearPMap.domainPow_succ_le_domain A m x.2⟩,
        (A.domainPow m).sub_mem
          ((A.domainPow m).smul_mem (s 0) (LinearPMap.domainPow_succ_le A m x.2))
          (LinearPMap.apply_mem_domainPow x.2)⟩
    have h_ih := ih (Fin.tail s) (fun k ↦ hne k.succ) x'
    rw [poleRegularizer_succ, polePolyInvOp_succ, mul_smul, h_ih, smul_add]
    have h_step0 := inv_sub_smul_resolvent_sub_apply hz (hne 0)
      ⟨(x : X), LinearPMap.domainPow_succ_le_domain A m x.2⟩
    change (s 0 - z)⁻¹ •
        A.resolvent z (s 0 • (x : X) - A ⟨(x : X), LinearPMap.domainPow_succ_le_domain A m x.2⟩) +
      _ = _
    rw [h_step0, Fin.sum_univ_succ, add_assoc]
    congr 1
    congr 1
    · exact (by simp :
        (∏ l : Fin 1, (s ⟨l.val, Nat.lt_of_lt_of_le l.2 (Nat.succ_pos m)⟩ - z)⁻¹) •
          polePolyInvOp A (fun l : Fin 0 ↦ s ⟨l.val, Nat.lt_trans l.2 (Nat.succ_pos m)⟩)
            ⟨(x : X), LinearPMap.domainPow_antitone A (Nat.zero_le (m + 1)) x.2⟩ =
        (s 0 - z)⁻¹ • (x : X)).symm
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]
      simp only [Fin.prod_univ_succ, Fin.tail, polePolyInvOp_succ, Fin.val_succ, Fin.val_zero,
        Fin.succ_mk, Fin.zero_eta]
      exact congrArg (· • _) (by ring)

end RationalRegularizer

end Papers.arxiv_2408_07691

end
