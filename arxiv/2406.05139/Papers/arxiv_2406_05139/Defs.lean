module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "A Geometric
   Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an
   Extended Darboux Frame Field in $E^{4}$", arXiv:2406.05139 (v1),
   https://arxiv.org/abs/2406.05139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05139.DarbouxFrame

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Betchov–Da Rios Soliton Surfaces and Extended Darboux Frame Equations in $\mathbb{R}^4$

This module formalizes under standard Lean axioms the Betchov–Da Rios soliton surface structure
with the extended Darboux frame field of the second kind (`ED²`-frame), its Gram–Schmidt and
hypersurface constructors, the $u$- and $v$-derivative systems, and all compatibility PDEs of
Section 2 of Ahmet Kazan and Mustafa Altın, arXiv:2406.05139v1:

1. **Soliton surface (`BetchovDaRiosED2Surface`)**: smooth $\Omega : U \subset \mathbb{R}^2 \to
   \mathbb{R}^4$ on open $U$ with unit-speed $u$-curves, unit normal $N \perp \Omega_u$, linearly
   dependent $\{N, \Omega_u, \Omega_{uu}\}$, linearly independent $\{N, \Omega_u, \Omega_{uuu}\}$,
   Gram–Schmidt normal $E$, and $\Omega_v = \Omega_u \times \Omega_{uu} \times \Omega_{uuu}$.
2. **Frame smoothness, orthonormality, and curvatures**: $C^\infty$ regularity of $T, E, D,
   \kappa_n, \kappa_g^2, \tau_g^1$, orthonormality, $u$-derivatives, $\kappa_n \tau_g^1 = -\|J\|
   < 0$ ($\kappa_n \ne 0$, $\tau_g^1 \ne 0$), and $\Omega_v = \kappa_n^2 \tau_g^1 D$.
3. **Constructors and compatibility PDEs**: `ofGramSchmidt`, `ofImmersedHypersurface`, skew
   $v$-coefficients $a_{12}, a_{13}, a_{14}, a_{23}, a_{24}, a_{34}$, $4 \times 4$ matrix systems,
   and evolution PDEs for $(\kappa_n)_v$, $(\tau_g^1)_v$, and $(\kappa_g^2)_v$.

## Main declarations

* `Papers.arxiv_2406_05139.BetchovDaRiosED2Surface`, `ofGramSchmidt`, `ofImmersedHypersurface`.
* `Papers.arxiv_2406_05139.BetchovDaRiosED2Surface.ed2_deriv_u`, `kn_mul_tg1_eq_neg_norm`,
  `kn_mul_tg1_neg`, `kn_ne_zero`, `tg1_ne_zero`, `partialV_omega`.
* `Papers.arxiv_2406_05139.BetchovDaRiosED2Surface.ed2_deriv_v`, `ed2_matrix_u`, `ed2_matrix_v`,
  `compat_kn_v`, `a34_eq_of_kg2_ne_zero`, `compat_tg1_v`, `compat_kg2_v`.

## Source correspondence

* Section 2 (lines 195–600 of `arXiv:2406.05139v1`): Eq. `(2.1)` (`ed2_deriv_u`); Eq. `(2.2)`
  (`coeffA_skew`, `coeffA_self`, `ed2_deriv_v`); Eqs. `(2.3)`–`(2.6)` (`partialU_omega`,
  `partialUU_omega`, `partialUUU_omega`, `partialV_omega`); Eqs. `(2.8)`–`(2.16)` (`a12`..`a34`,
  `coeffA_row0`, `compat_T_uv`, `coeffA_13_23_and_compat_kn_v`, `compat_E_uv`, `compat_D_uv`,
  `coeffA_12_eq_a23`, `compat_N_uv`); Theorem 1 (`ed2_matrix_u`, `ed2_matrix_v`); Corollary 1
  and Eq. `(2.20)` (`compat_kn_v`, `a34_eq_of_kg2_ne_zero`, `compat_tg1_v`, `compat_kg2_v`).

## Formalization Notes

None for Section 2.
-/

public section

open Matrix WithLp
open scoped ContDiff Matrix Real RealInnerProductSpace Topology

noncomputable section
namespace Papers.arxiv_2406_05139

/-! ### 1. Betchov–Da Rios Soliton Surface with Extended Darboux Frame -/

/-- A smooth soliton surface $\Omega : U \subset \mathbb{R}^2 \to \mathbb{R}^4$ satisfying the
Betchov–Da Rios equation on an open parameter domain, equipped along its unit-speed $u$-parameter
curves with a hypersurface unit normal field $N$ and the canonical Gram–Schmidt extended Darboux
normal vector field $E$ of the second kind. -/
@[ext] structure BetchovDaRiosED2Surface where
  /-- Open parameter domain $U \subset \mathbb{R}^2$. -/
  domain : Set (EuclideanSpace ℝ (Fin 2))
  /-- Openness of the parameter domain $U$. -/
  isOpen_domain : IsOpen domain
  /-- Smooth surface parametrization $\Omega : \mathbb{R}^2 \to \mathbb{R}^4$. -/
  Ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)
  /-- First extended Darboux normal vector field $E : \mathbb{R}^2 \to \mathbb{R}^4$. -/
  E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)
  /-- Hypersurface unit normal vector field $N : \mathbb{R}^2 \to \mathbb{R}^4$. -/
  N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)
  /-- Smoothness ($C^\infty$) of $\Omega$ on `domain`. -/
  contDiffOn_omega : ContDiffOn ℝ ∞ Ω domain
  /-- Smoothness ($C^\infty$) of $N$ on `domain`. -/
  contDiffOn_N : ContDiffOn ℝ ∞ N domain
  /-- Unit-speed condition $\|\Omega_u\| = 1$ along $u$-parameter curves on `domain`. -/
  unit_T : ∀ p ∈ domain, ‖partialU Ω p‖ = 1
  /-- Unit-norm condition $\|N\| = 1$ on `domain`. -/
  unit_N : ∀ p ∈ domain, ‖N p‖ = 1
  /-- Tangential-normal orthogonality $\langle \Omega_u, N \rangle = 0$ on `domain`. -/
  orth_TN : ∀ p ∈ domain, ⟪partialU Ω p, N p⟫ = 0
  /-- Linear dependence of $\{N, \Omega_u, \Omega_{uu}\}$ at every point of `domain`. -/
  linDep_accel : ∀ p ∈ domain, ¬ LinearIndependent ℝ ![N p, partialU Ω p, partialUU Ω p]
  /-- Linear independence of $\{N, \Omega_u, \Omega_{uuu}\}$ at every point of `domain`. -/
  linIndep_jerk : ∀ p ∈ domain, LinearIndependent ℝ ![N p, partialU Ω p, partialUUU Ω p]
  /-- Gram–Schmidt representation of $E$ from $(N, \Omega_u, \Omega_{uuu})$ on `domain`. -/
  e_eq_gramSchmidt : ∀ p ∈ domain, E p = gramSchmidtED2E (N p) (partialU Ω p) (partialUUU Ω p)
  /-- Satisfaction of the Betchov–Da Rios equation on `domain`. -/
  bdr_eq : IsBetchovDaRiosSolutionOn Ω domain

namespace BetchovDaRiosED2Surface

/-! ### 2. Derived Frame Fields, Smoothness, Orthonormality, and Curvature Non-Vanishing -/

section BasicFrame
variable (S : BetchovDaRiosED2Surface)

/-- Unit tangent vector field $T = \Omega_u$ along $u$-parameter curves. -/
def T (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) := partialU S.Ω p
/-- Ternary cross-product binormal vector field $D = N \times T \times E$ in $\mathbb{R}^4$. -/
def D (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  tripleCross4 (S.N p) (S.T p) (S.E p)
/-- Normal curvature $\kappa_n = \langle T_u, N \rangle$ along $u$-parameter curves. -/
def kn (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialU S.T p, S.N p⟫
/-- Second-order geodesic curvature $\kappa_g^2 = \langle E_u, D \rangle$. -/
def kg2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialU S.E p, S.D p⟫
/-- First-order geodesic torsion $\tau_g^1 = \langle E_u, N \rangle$. -/
def tg1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialU S.E p, S.N p⟫
/-- Indexed extended Darboux frame vector `0 ↦ T`, `1 ↦ E`, `2 ↦ D`, `3 ↦ N`. -/
def frameVec (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  match i with | 0 => S.T p | 1 => S.E p | 2 => S.D p | 3 => S.N p

section DefLemmas
variable (p : EuclideanSpace ℝ (Fin 2))
theorem T_def : S.T p = partialU S.Ω p := by rfl
theorem D_def : S.D p = tripleCross4 (S.N p) (S.T p) (S.E p) := by rfl
theorem kn_def : S.kn p = ⟪partialU S.T p, S.N p⟫ := by rfl
theorem kg2_def : S.kg2 p = ⟪partialU S.E p, S.D p⟫ := by rfl
theorem tg1_def : S.tg1 p = ⟪partialU S.E p, S.N p⟫ := by rfl
@[simp, grind =] theorem frameVec_zero : S.frameVec 0 p = S.T p := by rfl
@[simp, grind =] theorem frameVec_one : S.frameVec 1 p = S.E p := by rfl
@[simp, grind =] theorem frameVec_two : S.frameVec 2 p = S.D p := by rfl
@[simp, grind =] theorem frameVec_three : S.frameVec 3 p = S.N p := by rfl
end DefLemmas

theorem T_eq : S.T = partialU S.Ω := by rfl
theorem frameVec_zero_eq : S.frameVec 0 = S.T := by rfl
theorem frameVec_one_eq : S.frameVec 1 = S.E := by rfl
theorem frameVec_two_eq : S.frameVec 2 = S.D := by rfl
theorem frameVec_three_eq : S.frameVec 3 = S.N := by rfl

/-- Smoothness ($C^\infty$) of `T`, `E`, `D`, `kn`, `kg2`, and `tg1` on `domain`. -/
theorem contDiffOn_T : ContDiffOn ℝ ∞ S.T S.domain :=
  contDiffOn_partialU S.isOpen_domain S.contDiffOn_omega
theorem contDiffOn_E : ContDiffOn ℝ ∞ S.E S.domain := by
  have cUUU := contDiffOn_partialU S.isOpen_domain
    (contDiffOn_partialU S.isOpen_domain S.contDiffOn_T)
  exact (contDiffOn_gramSchmidtED2E S.contDiffOn_N S.contDiffOn_T cUUU fun p hp ↦
    gramSchmidtED2Raw_ne_zero_of_linearIndependent (S.linIndep_jerk p hp)).congr
    S.e_eq_gramSchmidt
theorem contDiffOn_D : ContDiffOn ℝ ∞ S.D S.domain :=
  contDiffOn_tripleCross4 S.contDiffOn_N S.contDiffOn_T S.contDiffOn_E
theorem contDiffOn_kn : ContDiffOn ℝ ∞ S.kn S.domain :=
  (contDiffOn_partialU S.isOpen_domain S.contDiffOn_T).inner ℝ S.contDiffOn_N
theorem contDiffOn_kg2 : ContDiffOn ℝ ∞ S.kg2 S.domain :=
  (contDiffOn_partialU S.isOpen_domain S.contDiffOn_E).inner ℝ S.contDiffOn_D
theorem contDiffOn_tg1 : ContDiffOn ℝ ∞ S.tg1 S.domain :=
  (contDiffOn_partialU S.isOpen_domain S.contDiffOn_E).inner ℝ S.contDiffOn_N

variable {p : EuclideanSpace ℝ (Fin 2)}
/-- Pointwise unit-norm and pairwise orthogonality relations of `(T, E, D, N)` on `domain`. -/
@[simp] theorem unit_T' (hp : p ∈ S.domain) : ‖S.T p‖ = 1 := S.unit_T p hp
@[simp] theorem unit_E (hp : p ∈ S.domain) : ‖S.E p‖ = 1 := by
  rw [S.e_eq_gramSchmidt p hp]
  exact norm_gramSchmidtED2E_of_linearIndependent (S.linIndep_jerk p hp)
@[simp] theorem unit_N' (hp : p ∈ S.domain) : ‖S.N p‖ = 1 := S.unit_N p hp
@[simp] theorem orth_TE (hp : p ∈ S.domain) : ⟪S.T p, S.E p⟫ = 0 := by
  rw [S.e_eq_gramSchmidt p hp, T_def]
  exact orth_T_gramSchmidtED2E (S.unit_T p hp) (S.orth_TN p hp)
@[simp] theorem orth_EN (hp : p ∈ S.domain) : ⟪S.E p, S.N p⟫ = 0 := by
  rw [S.e_eq_gramSchmidt p hp]; exact orth_gramSchmidtED2E_N (S.unit_N p hp) (S.orth_TN p hp)
@[simp] theorem orth_TN' (hp : p ∈ S.domain) : ⟪S.T p, S.N p⟫ = 0 := S.orth_TN p hp
@[simp] theorem unit_D' (hp : p ∈ S.domain) : ‖S.D p‖ = 1 :=
  norm_tripleCross4_of_orthonormal (S.unit_N p hp) (S.unit_T' hp) (S.unit_E hp)
    (by rw [real_inner_comm]; exact S.orth_TN' hp)
    (by rw [real_inner_comm]; exact S.orth_EN hp) (S.orth_TE hp)
@[simp] theorem orth_TD' : ⟪S.T p, S.D p⟫ = 0 := by rw [D_def]; exact inner_tripleCross4_mid ..
@[simp] theorem orth_ED' : ⟪S.E p, S.D p⟫ = 0 := by rw [D_def]; exact inner_tripleCross4_right ..
@[simp] theorem orth_ND' : ⟪S.N p, S.D p⟫ = 0 := by rw [D_def]; exact inner_tripleCross4_left ..
end BasicFrame

section OrthonormalFrame
variable (S : BetchovDaRiosED2Surface) {p : EuclideanSpace ℝ (Fin 2)}
/-- Pointwise orthonormality of the extended Darboux frame `(T, E, D, N)` on `domain`. -/
theorem orthonormal_frameVec (hp : p ∈ S.domain) : Orthonormal ℝ (fun i ↦ S.frameVec i p) := by
  rw [orthonormal_iff_ite]; intro i j
  have hDT : ⟪S.D p, S.T p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_TD'
  have hDE : ⟪S.D p, S.E p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_ED'
  have hDN : ⟪S.D p, S.N p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_ND'
  fin_cases i <;> fin_cases j <;> simp [S.unit_T' hp, S.unit_E hp, S.unit_D' hp, S.unit_N' hp,
    S.orth_TE hp, S.orth_TN' hp, S.orth_EN hp, S.orth_TD', S.orth_ED', S.orth_ND', hDT, hDE, hDN,
    real_inner_comm]

private lemma eq_of_frame_comb (hp : p ∈ S.domain) {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (h : a₀ • S.T p + a₁ • S.E p + a₂ • S.D p + a₃ • S.N p =
      b₀ • S.T p + b₁ • S.E p + b₂ • S.D p + b₃ • S.N p) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  have hon := orthonormal_iff_ite.mp (S.orthonormal_frameVec hp)
  have pair (k : Fin 4) : (![a₀, a₁, a₂, a₃] : Fin 4 → ℝ) k = ![b₀, b₁, b₂, b₃] k := by
    have hk := congrArg (fun v ↦ ⟪v, S.frameVec k p⟫) h
    have h0 := hon 0 k; have h1 := hon 1 k; have h2 := hon 2 k; have h3 := hon 3 k
    simp only [frameVec_zero, frameVec_one, frameVec_two, frameVec_three] at h0 h1 h2 h3 hk
    simp only [inner_add_left, real_inner_smul_left, h0, h1, h2, h3] at hk
    fin_cases k <;> simp at hk ⊢ <;> linarith
  exact ⟨pair 0, pair 1, pair 2, pair 3⟩
end OrthonormalFrame

private lemma diffAt_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : E} (hp : p ∈ U) :
    DifferentiableAt ℝ f p := (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
private lemma contDiffAt2_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 2) → F} {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ U) :
    ContDiffAt ℝ 2 f p := (hf.contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
private lemma hasDerivAt_u (S : BetchovDaRiosED2Surface) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiffOn ℝ ∞ f S.domain) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S.domain) :
    HasDerivAt (fun u ↦ f (pt2 u (p 1))) (partialU f p) (p 0) :=
  hasDerivAt_partialU (diffAt_of_contDiffOn S.isOpen_domain hf hp)
private lemma u2_eq (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    partialUU g = partialU (partialU g) := rfl
private lemma u3_eq (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    partialUUU g = partialU (partialU (partialU g)) := rfl
private lemma u4_eq (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    partialUUUU g = partialU (partialU (partialU (partialU g))) := rfl

private lemma inner_self_eq_one_derivU {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hunit : ∀ p ∈ U, ‖f p‖ = 1) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ U) :
    ⟪partialU f p, f p⟫ = 0 := by
  have df := diffAt_of_contDiffOn hU hf hp
  have h1 : partialU (fun q ↦ ⟪f q, f q⟫) p = 0 := by
    rw [partialU_congr_on hU hp fun q hq ↦ by
      rw [real_inner_self_eq_norm_sq, hunit q hq, one_pow], partialU_const]
  rw [partialU_inner df df] at h1; linarith [real_inner_comm (partialU f p) (f p)]

private lemma inner_self_eq_one_derivV {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hunit : ∀ p ∈ U, ‖f p‖ = 1) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ U) :
    ⟪partialV f p, f p⟫ = 0 := by
  have df := diffAt_of_contDiffOn hU hf hp
  have h1 : partialV (fun q ↦ ⟪f q, f q⟫) p = 0 := by
    rw [partialV_congr_on hU hp fun q hq ↦ by
      rw [real_inner_self_eq_norm_sq, hunit q hq, one_pow], partialV_const]
  rw [partialV_inner df df] at h1; linarith [real_inner_comm (partialV f p) (f p)]

private lemma inner_eq_zero_derivU {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (horth : ∀ p ∈ U, ⟪f p, g p⟫ = 0)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ U) :
    ⟪partialU f p, g p⟫ + ⟪f p, partialU g p⟫ = 0 := by
  have h1 : partialU (fun q ↦ ⟪f q, g q⟫) p = 0 := by
    rw [partialU_congr_on hU hp horth, partialU_const]
  rwa [partialU_inner (diffAt_of_contDiffOn hU hf hp) (diffAt_of_contDiffOn hU hg hp)] at h1

private lemma inner_eq_zero_derivV {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (horth : ∀ p ∈ U, ⟪f p, g p⟫ = 0)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ U) :
    ⟪partialV f p, g p⟫ + ⟪f p, partialV g p⟫ = 0 := by
  have h1 : partialV (fun q ↦ ⟪f q, g q⟫) p = 0 := by
    rw [partialV_congr_on hU hp horth, partialV_const]
  rwa [partialV_inner (diffAt_of_contDiffOn hU hf hp) (diffAt_of_contDiffOn hU hg hp)] at h1

/-! #### `u`-Derivative System, Surface Derivatives, and Curvature Non-Vanishing -/

section UDerivatives
variable (S : BetchovDaRiosED2Surface) {p : EuclideanSpace ℝ (Fin 2)}

/-- Collinearity $\Omega_{uu} = \kappa_n N$ from linear dependence of
$\{N, \Omega_u, \Omega_{uu}\}$ and unit speed of $\Omega_u$. -/
theorem omega_uu_collinear_N (hp : p ∈ S.domain) : partialUU S.Ω p = S.kn p • S.N p := by
  have hwT := inner_self_eq_one_derivU S.isOpen_domain S.contDiffOn_T S.unit_T hp
  obtain ⟨c, hc⟩ := (not_linearIndependent_three_iff_collinear_N
    (S.unit_N p hp) (S.unit_T p hp) (S.orth_TN p hp) hwT).mp (S.linDep_accel p hp)
  have hkc : S.kn p = c := by
    rw [kn_def, hc, real_inner_smul_left, real_inner_self_eq_norm_sq, S.unit_N p hp, one_pow,
      mul_one]
  rw [partialUU_def, ← S.T_eq, hkc]; exact hc

/-- Orthogonality $\langle \Omega_{uuu}, D \rangle = 0$ from the Gram–Schmidt formula for $E$. -/
theorem omega_uuu_orth_D (hp : p ∈ S.domain) : ⟪partialUUU S.Ω p, S.D p⟫ = 0 := by
  rw [D_def, S.e_eq_gramSchmidt p hp, T_def]
  exact inner_tripleCross4_gramSchmidtED2E (S.N p) (partialU S.Ω p) (partialUUU S.Ω p)

/-- Nowhere-vanishing normal curvature $\kappa_n(p) \ne 0$ on `domain`, forced by linear
independence of $\{N, \Omega_u, \Omega_{uuu}\}$. -/
theorem kn_ne_zero (hp : p ∈ S.domain) : S.kn p ≠ 0 := by
  intro hkn0
  have huuu : partialUUU S.Ω p = partialU S.kn p • S.N p + S.kn p • partialU S.N p := by
    rw [partialUUU_def, partialU_congr_on S.isOpen_domain hp fun _ hq ↦ S.omega_uu_collinear_N hq]
    exact partialU_smul (diffAt_of_contDiffOn S.isOpen_domain S.contDiffOn_kn hp)
      (diffAt_of_contDiffOn S.isOpen_domain S.contDiffOn_N hp)
  rw [hkn0, zero_smul, add_zero] at huuu
  have htc : tripleCross4 (S.N p) (partialU S.Ω p) (partialUUU S.Ω p) = 0 := by
    rw [huuu, tripleCross4_smul_right, tripleCross4_self_outer, smul_zero]
  exact tripleCross4_ne_zero_iff_linearIndependent.mpr (S.linIndep_jerk p hp) htc

/-- Extended Darboux $u$-derivative equations on `domain`: $T_u = \kappa_n N$,
$E_u = \kappa_g^2 D + \tau_g^1 N$, $D_u = -\kappa_g^2 E$, and $N_u = -\kappa_n T - \tau_g^1 E$. -/
theorem ed2_deriv_u (hp : p ∈ S.domain) :
    partialU S.T p = S.kn p • S.N p ∧
    partialU S.E p = S.kg2 p • S.D p + S.tg1 p • S.N p ∧
    partialU S.D p = (-S.kg2 p) • S.E p ∧
    partialU S.N p = (-S.kn p) • S.T p - S.tg1 p • S.E p := by
  have hT_eq : partialU S.T p = S.kn p • S.N p := by
    rw [S.T_eq, ← partialUU_def]; exact S.omega_uu_collinear_N hp
  have hN_N := inner_self_eq_one_derivU S.isOpen_domain S.contDiffOn_N S.unit_N hp
  have hE_E := inner_self_eq_one_derivU S.isOpen_domain S.contDiffOn_E (fun _ ↦ S.unit_E) hp
  have hD_D := inner_self_eq_one_derivU S.isOpen_domain S.contDiffOn_D (fun _ ↦ S.unit_D') hp
  have hTN_d := inner_eq_zero_derivU S.isOpen_domain S.contDiffOn_T S.contDiffOn_N S.orth_TN hp
  have hTE_d := inner_eq_zero_derivU S.isOpen_domain S.contDiffOn_T S.contDiffOn_E
    (fun _ ↦ S.orth_TE) hp
  have hEN_d := inner_eq_zero_derivU S.isOpen_domain S.contDiffOn_E S.contDiffOn_N
    (fun _ ↦ S.orth_EN) hp
  have hTD_d := inner_eq_zero_derivU S.isOpen_domain S.contDiffOn_T S.contDiffOn_D
    (fun _ _ ↦ S.orth_TD') hp
  have hED_d := inner_eq_zero_derivU S.isOpen_domain S.contDiffOn_E S.contDiffOn_D
    (fun _ _ ↦ S.orth_ED') hp
  have hND_d := inner_eq_zero_derivU S.isOpen_domain S.contDiffOn_N S.contDiffOn_D
    (fun _ _ ↦ S.orth_ND') hp
  have hN_D : ⟪partialU S.N p, S.D p⟫ = 0 := by
    have h_uuu : partialUUU S.Ω p = partialU S.kn p • S.N p + S.kn p • partialU S.N p := by
      rw [partialUUU_def, partialU_congr_on S.isOpen_domain hp fun _ hq ↦
        S.omega_uu_collinear_N hq]
      exact partialU_smul (diffAt_of_contDiffOn S.isOpen_domain S.contDiffOn_kn hp)
        (diffAt_of_contDiffOn S.isOpen_domain S.contDiffOn_N hp)
    have hjerk := S.omega_uuu_orth_D hp
    rw [h_uuu, inner_add_left, real_inner_smul_left, real_inner_smul_left, S.orth_ND', mul_zero,
      zero_add] at hjerk
    exact (mul_eq_zero.mp hjerk).resolve_left (S.kn_ne_zero hp)
  have hE_T : ⟪partialU S.E p, S.T p⟫ = 0 := by
    have : ⟪partialU S.T p, S.E p⟫ = 0 := by
      rw [hT_eq, real_inner_smul_left, real_inner_comm, S.orth_EN hp, mul_zero]
    rw [real_inner_comm]; linarith
  have hD_T : ⟪partialU S.D p, S.T p⟫ = 0 := by
    have : ⟪partialU S.T p, S.D p⟫ = 0 := by
      rw [hT_eq, real_inner_smul_left, S.orth_ND', mul_zero]
    rw [real_inner_comm]; linarith
  have hD_N : ⟪partialU S.D p, S.N p⟫ = 0 := by rw [real_inner_comm]; linarith
  have hD_E : ⟪partialU S.D p, S.E p⟫ = -S.kg2 p := by rw [real_inner_comm, kg2_def]; linarith
  have hN_T : ⟪partialU S.N p, S.T p⟫ = -S.kn p := by rw [real_inner_comm, kn_def]; linarith
  have hN_E : ⟪partialU S.N p, S.E p⟫ = -S.tg1 p := by rw [real_inner_comm, tg1_def]; linarith
  have hexp := fun v ↦ eq_sum_orthonormal_four (S.unit_T' hp) (S.unit_E hp) (S.unit_D' hp)
    (S.unit_N' hp) (S.orth_TE hp) S.orth_TD' (S.orth_TN' hp) S.orth_ED' (S.orth_EN hp)
    (by rw [real_inner_comm]; exact S.orth_ND') v
  refine ⟨hT_eq, ?_, ?_, ?_⟩
  · have h := hexp (partialU S.E p)
    rw [hE_T, hE_E, ← kg2_def, ← tg1_def] at h; simpa [add_assoc] using h
  · have h := hexp (partialU S.D p); rw [hD_T, hD_E, hD_D, hD_N] at h; simpa using h
  · have h := hexp (partialU S.N p)
    rw [hN_T, hN_E, hN_D, hN_N] at h; simpa [sub_eq_add_neg] using h

theorem partialU_T (hp : p ∈ S.domain) : partialU S.T p = S.kn p • S.N p := (S.ed2_deriv_u hp).1
theorem partialU_E (hp : p ∈ S.domain) :
    partialU S.E p = S.kg2 p • S.D p + S.tg1 p • S.N p := (S.ed2_deriv_u hp).2.1
theorem partialU_D (hp : p ∈ S.domain) : partialU S.D p = (-S.kg2 p) • S.E p :=
  (S.ed2_deriv_u hp).2.2.1
theorem partialU_N (hp : p ∈ S.domain) :
    partialU S.N p = (-S.kn p) • S.T p - S.tg1 p • S.E p := (S.ed2_deriv_u hp).2.2.2

/-- Iterated $u$-derivatives $\Omega_u = T$, $\Omega_{uu} = \kappa_n N$, and
$\Omega_{uuu} = -\kappa_n^2 T - \kappa_n \tau_g^1 E + (\kappa_n)_u N$ on `domain`. -/
theorem partialU_omega (q : EuclideanSpace ℝ (Fin 2)) : partialU S.Ω q = S.T q := by rfl
theorem partialUU_omega (hp : p ∈ S.domain) : partialUU S.Ω p = S.kn p • S.N p :=
  S.omega_uu_collinear_N hp
theorem partialUUU_omega (hp : p ∈ S.domain) :
    partialUUU S.Ω p =
      (-S.kn p ^ 2) • S.T p - (S.kn p * S.tg1 p) • S.E p + partialU S.kn p • S.N p := by
  rw [partialUUU_def, partialU_congr_on S.isOpen_domain hp (fun _ hq ↦ S.partialUU_omega hq),
    partialU_smul (diffAt_of_contDiffOn S.isOpen_domain S.contDiffOn_kn hp)
      (diffAt_of_contDiffOn S.isOpen_domain S.contDiffOn_N hp),
    S.partialU_N hp, smul_sub, smul_smul, smul_smul]
  simp only [mul_neg, neg_smul, ← sq]; abel

/-- Exact identity $\kappa_n \tau_g^1 = -\|\mathrm{gramSchmidtED2Raw}(N, T, \Omega_{uuu})\|$ for
the canonical Gram–Schmidt frame on `domain`. -/
theorem kn_mul_tg1_eq_neg_norm (hp : p ∈ S.domain) :
    S.kn p * S.tg1 p = -‖gramSchmidtED2Raw (S.N p) (S.T p) (partialUUU S.Ω p)‖ := by
  set J := gramSchmidtED2Raw (S.N p) (S.T p) (partialUUU S.Ω p) with hJ_def
  have hTT : ⟪S.T p, S.T p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_T' hp, one_pow]
  have hEE : ⟪S.E p, S.E p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_E hp, one_pow]
  have hNN : ⟪S.N p, S.N p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_N' hp, one_pow]
  have huuu := S.partialUUU_omega hp
  have hJN : ⟪partialUUU S.Ω p, S.N p⟫ = partialU S.kn p := by
    rw [huuu, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, S.orth_TN' hp, S.orth_EN hp, hNN]; ring
  have hJT : ⟪partialUUU S.Ω p, S.T p⟫ = -S.kn p ^ 2 := by
    have hET : ⟪S.E p, S.T p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_TE hp
    have hNT : ⟪S.N p, S.T p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_TN' hp
    rw [huuu, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hTT, hET, hNT]; ring
  have hJ_smul : J = (-(S.kn p * S.tg1 p)) • S.E p := by
    rw [hJ_def, gramSchmidtED2Raw_def, hJN, hJT, huuu]; simp only [neg_smul, sub_eq_add_neg]; abel
  have hJ_ne : J ≠ 0 := by
    rw [hJ_def, S.T_def]
    exact gramSchmidtED2Raw_ne_zero_of_linearIndependent (S.linIndep_jerk p hp)
  have hJ_norm : J = ‖J‖ • S.E p := by
    rw [S.e_eq_gramSchmidt p hp, gramSchmidtED2E_def, ← S.T_def, ← hJ_def, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hJ_ne), one_smul]
  have hinner := congrArg (fun v ↦ ⟪v, S.E p⟫) (hJ_smul.symm.trans hJ_norm)
  simp only [real_inner_smul_left, hEE, mul_one] at hinner; linarith

/-- Strict negativity $\kappa_n(p) \tau_g^1(p) < 0$ and non-vanishing $\tau_g^1(p) \ne 0$. -/
theorem kn_mul_tg1_neg (hp : p ∈ S.domain) : S.kn p * S.tg1 p < 0 := by
  rw [S.kn_mul_tg1_eq_neg_norm hp, neg_lt_zero, norm_pos_iff, T_def]
  exact gramSchmidtED2Raw_ne_zero_of_linearIndependent (S.linIndep_jerk p hp)
theorem tg1_ne_zero (hp : p ∈ S.domain) : S.tg1 p ≠ 0 :=
  fun h0 ↦ lt_irrefl 0 (by simpa [h0] using S.kn_mul_tg1_neg hp)

/-- Surface $v$-derivative $\Omega_v = \kappa_n^2 \tau_g^1 D$ on `domain` from the Betchov–Da Rios
equation. -/
theorem partialV_omega (hp : p ∈ S.domain) : partialV S.Ω p = (S.kn p ^ 2 * S.tg1 p) • S.D p := by
  rw [S.bdr_eq p hp, S.partialU_omega, S.partialUU_omega hp, S.partialUUU_omega hp,
    tripleCross4_smul_mid, tripleCross4_add_right, tripleCross4_sub_right,
    tripleCross4_smul_right, tripleCross4_smul_right, tripleCross4_smul_right,
    tripleCross4_self_outer, smul_zero, tripleCross4_self_right, smul_zero, add_zero, zero_sub,
    ← neg_smul, smul_smul, tripleCross4_swap_first_two_eq_neg, smul_neg, ← neg_smul, ← S.D_def]
  congr 1; ring
end UDerivatives

/-! ### 3. Canonical Gram–Schmidt and Hypersurface Constructors -/

section OfGramSchmidt
variable (domain : Set (EuclideanSpace ℝ (Fin 2))) (hO : IsOpen domain)
  (Ω N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
  (cΩ : ContDiffOn ℝ ∞ Ω domain) (cN : ContDiffOn ℝ ∞ N domain)
  (uT : ∀ p ∈ domain, ‖partialU Ω p‖ = 1) (uN : ∀ p ∈ domain, ‖N p‖ = 1)
  (oTN : ∀ p ∈ domain, ⟪partialU Ω p, N p⟫ = 0)
  (hdep : ∀ p ∈ domain, ¬ LinearIndependent ℝ ![N p, partialU Ω p, partialUU Ω p])
  (hind : ∀ p ∈ domain, LinearIndependent ℝ ![N p, partialU Ω p, partialUUU Ω p])
  (hbdr : IsBetchovDaRiosSolutionOn Ω domain)

/-- Canonical constructor of `BetchovDaRiosED2Surface` setting $E$ directly via
`gramSchmidtED2E`. -/
def ofGramSchmidt : BetchovDaRiosED2Surface :=
  { domain := domain, isOpen_domain := hO, Ω := Ω
    E := fun p ↦ gramSchmidtED2E (N p) (partialU Ω p) (partialUUU Ω p), N := N
    contDiffOn_omega := cΩ, contDiffOn_N := cN, unit_T := uT, unit_N := uN, orth_TN := oTN
    linDep_accel := hdep, linIndep_jerk := hind, e_eq_gramSchmidt := fun _ _ ↦ rfl
    bdr_eq := hbdr }

@[simp, grind =] theorem ofGramSchmidt_domain :
    (ofGramSchmidt domain hO Ω N cΩ cN uT uN oTN hdep hind hbdr).domain = domain := by rfl
@[simp, grind =] theorem ofGramSchmidt_omega :
    (ofGramSchmidt domain hO Ω N cΩ cN uT uN oTN hdep hind hbdr).Ω = Ω := by rfl
@[simp, grind =] theorem ofGramSchmidt_N :
    (ofGramSchmidt domain hO Ω N cΩ cN uT uN oTN hdep hind hbdr).N = N := by rfl
@[simp, grind =] theorem ofGramSchmidt_E (p : EuclideanSpace ℝ (Fin 2)) :
    (ofGramSchmidt domain hO Ω N cΩ cN uT uN oTN hdep hind hbdr).E p =
      gramSchmidtED2E (N p) (partialU Ω p) (partialUUU Ω p) := by rfl
end OfGramSchmidt

section OfImmersedHypersurface
variable {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)}
  {V : Set (EuclideanSpace ℝ (Fin 3))} {𝒩 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  (hM : IsOrientedHypersurfaceNormalOn Φ V 𝒩)
  (domain : Set (EuclideanSpace ℝ (Fin 2))) (hO : IsOpen domain)
  (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
  (Ω N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
  (hσ : ContDiffOn ℝ ∞ σ domain) (hmem : ∀ p ∈ domain, σ p ∈ V)
  (hΩ : ∀ p ∈ domain, Ω p = Φ (σ p)) (hN : ∀ p ∈ domain, N p = 𝒩 (Ω p))
  (uT : ∀ p ∈ domain, ‖partialU Ω p‖ = 1)
  (hdep : ∀ p ∈ domain, ¬ LinearIndependent ℝ ![N p, partialU Ω p, partialUU Ω p])
  (hind : ∀ p ∈ domain, LinearIndependent ℝ ![N p, partialU Ω p, partialUUU Ω p])
  (hbdr : IsBetchovDaRiosSolutionOn Ω domain)

/-- Construct a `BetchovDaRiosED2Surface` from an oriented immersed hypersurface $(\Phi, V,
\mathcal{N})$ in $\mathbb{R}^4$ and a smooth parameter lift $\sigma : \mathbb{R}^2 \to
\mathbb{R}^3$ with $\Omega(p) = \Phi(\sigma(p))$ and $N(p) = \mathcal{N}(\Omega(p))$ on `domain`,
deriving smoothness, $\|N\| = 1$, and $\langle \Omega_u, N \rangle = 0$ via the chain rule along
$u$-curves. -/
def ofImmersedHypersurface : BetchovDaRiosED2Surface :=
  have cΩ : ContDiffOn ℝ ∞ Ω domain := (hM.2.1.comp hσ hmem).congr hΩ
  have cN : ContDiffOn ℝ ∞ N domain :=
    (show ContDiffOn ℝ ∞ (fun q ↦ 𝒩 (Ω q)) domain from fun p hp ↦
      ((hΩ p hp ▸ hM.2.2.2.1 (σ p) (hmem p hp)).comp p
        (cΩ.contDiffAt (hO.mem_nhds hp))).contDiffWithinAt).congr hN
  have uN : ∀ p ∈ domain, ‖N p‖ = 1 := fun p hp ↦ by
    rw [hN p hp, hΩ p hp]; exact hM.2.2.2.2.1 (σ p) (hmem p hp)
  have oTN : ∀ p ∈ domain, ⟪partialU Ω p, N p⟫ = 0 := fun p hp ↦ by
    have dσ := hasDerivAt_partialU (diffAt_of_contDiffOn hO hσ hp)
    have dΦ' : HasFDerivAt Φ (fderiv ℝ Φ (σ p)) (σ (pt2 (p 0) (p 1))) := by
      simpa only [pt2_self] using (diffAt_of_contDiffOn hM.1 hM.2.1 (hmem p hp)).hasFDerivAt
    have hchain : partialU (fun q ↦ Φ (σ q)) p = fderiv ℝ Φ (σ p) (partialU σ p) := by
      rw [partialU_def]; exact (dΦ'.comp_hasDerivAt (p 0) dσ).deriv
    rw [partialU_congr_on hO hp hΩ, hchain, hN p hp, hΩ p hp]
    exact hM.2.2.2.2.2 (σ p) (hmem p hp) (partialU σ p)
  ofGramSchmidt domain hO Ω N cΩ cN uT uN oTN hdep hind hbdr

@[simp, grind =] theorem ofImmersedHypersurface_domain :
    (ofImmersedHypersurface hM domain hO σ Ω N hσ hmem hΩ hN uT hdep hind hbdr).domain = domain :=
  by rfl
@[simp, grind =] theorem ofImmersedHypersurface_omega :
    (ofImmersedHypersurface hM domain hO σ Ω N hσ hmem hΩ hN uT hdep hind hbdr).Ω = Ω := by rfl
@[simp, grind =] theorem ofImmersedHypersurface_N :
    (ofImmersedHypersurface hM domain hO σ Ω N hσ hmem hΩ hN uT hdep hind hbdr).N = N := by rfl
@[simp, grind =] theorem ofImmersedHypersurface_E (p : EuclideanSpace ℝ (Fin 2)) :
    (ofImmersedHypersurface hM domain hO σ Ω N hσ hmem hΩ hN uT hdep hind hbdr).E p =
      gramSchmidtED2E (N p) (partialU Ω p) (partialUUU Ω p) := by rfl
end OfImmersedHypersurface

/-! ### 4. `v`-Derivative Connection Coefficients, Matrix Systems, and Compatibility PDEs -/

/-- Connection coefficient $a_{14} = 0$. -/
def a14 (_S : BetchovDaRiosED2Surface) (_p : EuclideanSpace ℝ (Fin 2)) : ℝ := 0

section VDerivatives
variable (S : BetchovDaRiosED2Surface)

/-- General $v$-derivative coefficient $a_{ij} = \langle (\mathrm{frameVec}_i)_v,
\mathrm{frameVec}_j \rangle$. -/
def coeffA (i j : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪partialV (S.frameVec i) p, S.frameVec j p⟫
theorem coeffA_def (i j : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    S.coeffA i j p = ⟪partialV (S.frameVec i) p, S.frameVec j p⟫ := by rfl

/-- Skew-symmetry $a_{ji} = -a_{ij}$ and vanishing diagonal of `coeffA` on `domain`. -/
theorem coeffA_skew {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S.domain) (i j : Fin 4) :
    S.coeffA j i p = -S.coeffA i j p := by
  have cV (k : Fin 4) : ContDiffOn ℝ ∞ (S.frameVec k) S.domain := by
    fin_cases k; exacts [S.contDiffOn_T, S.contDiffOn_E, S.contDiffOn_D, S.contDiffOn_N]
  by_cases hij : i = j
  · subst hij
    have hunit : ∀ q ∈ S.domain, ‖S.frameVec i q‖ = 1 := fun q hq ↦ by
      fin_cases i <;> simp [S.unit_T' hq, S.unit_E hq, S.unit_D' hq, S.unit_N' hq]
    rw [coeffA_def, inner_self_eq_one_derivV S.isOpen_domain (cV i) hunit hp, neg_zero]
  · have horth : ∀ q ∈ S.domain, ⟪S.frameVec i q, S.frameVec j q⟫ = 0 := fun q hq ↦ by
      simpa [hij] using orthonormal_iff_ite.mp (S.orthonormal_frameVec hq) i j
    have h0 := inner_eq_zero_derivV S.isOpen_domain (cV i) (cV j) horth hp
    rw [real_inner_comm (partialV (S.frameVec j) p) (S.frameVec i p)] at h0
    rw [coeffA_def, coeffA_def]; linarith

@[simp] theorem coeffA_self {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S.domain) (i : Fin 4) :
    S.coeffA i i p = 0 := by linarith [S.coeffA_skew hp i i]

/-- Connection coefficient $a_{12} = -\kappa_n^2 \tau_g^1 \kappa_g^2$. -/
def a12 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := -S.kn p ^ 2 * S.tg1 p * S.kg2 p
/-- Connection coefficient $a_{13} = \kappa_n (2 \tau_g^1 (\kappa_n)_u + \kappa_n (\tau_g^1)_u)$.
-/
def a13 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  S.kn p * (2 * S.tg1 p * partialU S.kn p + S.kn p * partialU S.tg1 p)
/-- Connection coefficient $a_{24}$ in terms of first $u$-derivatives of the curvatures. -/
def a24 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * S.kn p * S.kg2 p * partialU S.tg1 p +
    S.tg1 p * (S.kn p * partialU S.kg2 p + 4 * S.kg2 p * partialU S.kn p)
/-- Connection coefficient $a_{34}$ in terms of up to second $u$-derivatives of the curvatures. -/
def a34 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((S.kn p * S.tg1 p * S.kg2 p ^ 2 - 4 * partialU S.kn p * partialU S.tg1 p -
      S.kn p * partialUU S.tg1 p) * S.kn p -
    2 * (partialU S.kn p ^ 2 + S.kn p * partialUU S.kn p) * S.tg1 p) / S.kn p
/-- Differential polynomial numerator of $-a_{23}$ over $\tau_g^1 \kappa_n^2$. -/
def a23Num (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -3 * S.kn p ^ 3 * S.tg1 p * S.kg2 p * partialU S.kg2 p + S.kn p ^ 5 * partialU S.tg1 p +
    2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p - 2 * S.tg1 p * partialU S.kn p ^ 3 -
    (S.kn p * S.kg2 p) ^ 2 * (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
    2 * S.kn p * partialU S.kn p *
      (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
    S.kn p ^ 3 * partialUUU S.tg1 p +
    S.kn p ^ 2 * (5 * partialU S.kn p * partialUU S.tg1 p +
      6 * partialU S.tg1 p * partialUU S.kn p + 2 * S.tg1 p * partialUUU S.kn p)
/-- Connection coefficient $a_{23} = -\mathrm{a23Num} / (\tau_g^1 \kappa_n^2)$. -/
def a23 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := -S.a23Num p / (S.tg1 p * S.kn p ^ 2)
/-- Skew-symmetric $4 \times 4$ matrix of $u$-derivatives of the frame `(T, E, D, N)`. -/
def uDerivMatrix (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 0, 0, S.kn p], ![0, 0, S.kg2 p, S.tg1 p],
    ![0, -S.kg2 p, 0, 0], ![-S.kn p, -S.tg1 p, 0, 0]]
/-- Skew-symmetric $4 \times 4$ matrix of $v$-derivatives of the frame `(T, E, D, N)`. -/
def vDerivMatrix (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, S.a12 p, S.a13 p, S.a14 p], ![-S.a12 p, 0, S.a23 p, S.a24 p],
    ![-S.a13 p, -S.a23 p, 0, S.a34 p], ![-S.a14 p, -S.a24 p, -S.a34 p, 0]]

section CoeffDefs
variable (p : EuclideanSpace ℝ (Fin 2)) (j : Fin 4)
theorem a12_def : S.a12 p = -S.kn p ^ 2 * S.tg1 p * S.kg2 p := by rfl
theorem a13_def :
    S.a13 p = S.kn p * (2 * S.tg1 p * partialU S.kn p + S.kn p * partialU S.tg1 p) := by rfl
theorem a14_def : S.a14 p = 0 := by rfl
@[simp, grind =] theorem a14_apply : S.a14 p = 0 := by rfl
theorem a24_def : S.a24 p = 2 * S.kn p * S.kg2 p * partialU S.tg1 p +
    S.tg1 p * (S.kn p * partialU S.kg2 p + 4 * S.kg2 p * partialU S.kn p) := by rfl
theorem a34_def : S.a34 p = ((S.kn p * S.tg1 p * S.kg2 p ^ 2 -
    4 * partialU S.kn p * partialU S.tg1 p - S.kn p * partialUU S.tg1 p) * S.kn p -
    2 * (partialU S.kn p ^ 2 + S.kn p * partialUU S.kn p) * S.tg1 p) / S.kn p := by rfl
theorem a23Num_def : S.a23Num p = -3 * S.kn p ^ 3 * S.tg1 p * S.kg2 p * partialU S.kg2 p +
    S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
    2 * S.tg1 p * partialU S.kn p ^ 3 -
    (S.kn p * S.kg2 p) ^ 2 * (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
    2 * S.kn p * partialU S.kn p *
      (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
    S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 * (5 * partialU S.kn p * partialUU S.tg1 p +
      6 * partialU S.tg1 p * partialUU S.kn p + 2 * S.tg1 p * partialUUU S.kn p) := by rfl
theorem a23_def : S.a23 p = -S.a23Num p / (S.tg1 p * S.kn p ^ 2) := by rfl
theorem uDerivMatrix_def : S.uDerivMatrix p = ![![0, 0, 0, S.kn p], ![0, 0, S.kg2 p, S.tg1 p],
    ![0, -S.kg2 p, 0, 0], ![-S.kn p, -S.tg1 p, 0, 0]] := by rfl
theorem vDerivMatrix_def : S.vDerivMatrix p = ![![0, S.a12 p, S.a13 p, S.a14 p],
    ![-S.a12 p, 0, S.a23 p, S.a24 p], ![-S.a13 p, -S.a23 p, 0, S.a34 p],
    ![-S.a14 p, -S.a24 p, -S.a34 p, 0]] := by rfl
@[simp] theorem uDerivMatrix_zero :
    S.uDerivMatrix p 0 j = (![0, 0, 0, S.kn p] : _ → ℝ) j := by rfl
@[simp] theorem uDerivMatrix_one :
    S.uDerivMatrix p 1 j = (![0, 0, S.kg2 p, S.tg1 p] : _ → ℝ) j := by rfl
@[simp] theorem uDerivMatrix_two :
    S.uDerivMatrix p 2 j = (![0, -S.kg2 p, 0, 0] : _ → ℝ) j := by rfl
@[simp] theorem uDerivMatrix_three :
    S.uDerivMatrix p 3 j = (![-S.kn p, -S.tg1 p, 0, 0] : _ → ℝ) j := by rfl
@[simp] theorem vDerivMatrix_zero :
    S.vDerivMatrix p 0 j = (![0, S.a12 p, S.a13 p, S.a14 p] : _ → ℝ) j := by rfl
@[simp] theorem vDerivMatrix_one :
    S.vDerivMatrix p 1 j = (![-S.a12 p, 0, S.a23 p, S.a24 p] : _ → ℝ) j := by rfl
@[simp] theorem vDerivMatrix_two :
    S.vDerivMatrix p 2 j = (![-S.a13 p, -S.a23 p, 0, S.a34 p] : _ → ℝ) j := by rfl
@[simp] theorem vDerivMatrix_three :
    S.vDerivMatrix p 3 j = (![-S.a14 p, -S.a24 p, -S.a34 p, 0] : _ → ℝ) j := by rfl
end CoeffDefs

/-- Cleared-denominator identities for `a34 * kn` and `a23 * (tg1 * kn ^ 2)` on `domain`. -/
theorem a34_mul_kn {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S.domain) :
    S.a34 p * S.kn p = (S.kn p * S.tg1 p * S.kg2 p ^ 2 - 4 * partialU S.kn p * partialU S.tg1 p -
      S.kn p * partialUU S.tg1 p) * S.kn p -
      2 * (partialU S.kn p ^ 2 + S.kn p * partialUU S.kn p) * S.tg1 p := by
  rw [a34_def]; exact div_mul_cancel₀ _ (S.kn_ne_zero hp)
theorem a23_mul_tg1_kn_sq {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S.domain) :
    S.a23 p * (S.tg1 p * S.kn p ^ 2) = -S.a23Num p := by
  rw [a23_def]
  exact div_mul_cancel₀ _ (mul_ne_zero (S.tg1_ne_zero hp) (pow_ne_zero 2 (S.kn_ne_zero hp)))

/-- Smoothness ($C^\infty$) of `a12`, `a13`, `a14`, `a24`, `a34`, `a23Num`, and `a23`. -/
theorem contDiffOn_a12 : ContDiffOn ℝ ∞ S.a12 S.domain :=
  ((S.contDiffOn_kn.pow 2).neg.mul S.contDiffOn_tg1).mul S.contDiffOn_kg2
theorem contDiffOn_a13 : ContDiffOn ℝ ∞ S.a13 S.domain :=
  S.contDiffOn_kn.mul (((contDiffOn_const.mul S.contDiffOn_tg1).mul
    (contDiffOn_partialU S.isOpen_domain S.contDiffOn_kn)).add
    (S.contDiffOn_kn.mul (contDiffOn_partialU S.isOpen_domain S.contDiffOn_tg1)))
theorem contDiffOn_a14 : ContDiffOn ℝ ∞ S.a14 S.domain := contDiffOn_const
theorem contDiffOn_a24 : ContDiffOn ℝ ∞ S.a24 S.domain :=
  (((contDiffOn_const.mul S.contDiffOn_kn).mul S.contDiffOn_kg2).mul
    (contDiffOn_partialU S.isOpen_domain S.contDiffOn_tg1)).add
    (S.contDiffOn_tg1.mul ((S.contDiffOn_kn.mul
      (contDiffOn_partialU S.isOpen_domain S.contDiffOn_kg2)).add
      ((contDiffOn_const.mul S.contDiffOn_kg2).mul
        (contDiffOn_partialU S.isOpen_domain S.contDiffOn_kn))))
theorem contDiffOn_a34 : ContDiffOn ℝ ∞ S.a34 S.domain := by
  have ckn := S.contDiffOn_kn; have cknu := contDiffOn_partialU S.isOpen_domain ckn
  have ctg := S.contDiffOn_tg1; have ctgu := contDiffOn_partialU S.isOpen_domain ctg
  have cnum : ContDiffOn ℝ ∞ (fun p ↦ ((S.kn p * S.tg1 p * S.kg2 p ^ 2 -
      4 * partialU S.kn p * partialU S.tg1 p - S.kn p * partialUU S.tg1 p) * S.kn p -
      2 * (partialU S.kn p ^ 2 + S.kn p * partialUU S.kn p) * S.tg1 p)) S.domain :=
    (((((ckn.mul ctg).mul (S.contDiffOn_kg2.pow 2)).sub
      ((contDiffOn_const.mul cknu).mul ctgu)).sub
      (ckn.mul (contDiffOn_partialU S.isOpen_domain ctgu))).mul ckn).sub
      ((contDiffOn_const.mul ((cknu.pow 2).add
        (ckn.mul (contDiffOn_partialU S.isOpen_domain cknu)))).mul ctg)
  exact fun _ hp ↦ ((cnum.contDiffAt (S.isOpen_domain.mem_nhds hp)).div
    (ckn.contDiffAt (S.isOpen_domain.mem_nhds hp)) (S.kn_ne_zero hp)).contDiffWithinAt
theorem contDiffOn_a23Num : ContDiffOn ℝ ∞ S.a23Num S.domain := by
  have ckn := S.contDiffOn_kn; have cknu := contDiffOn_partialU S.isOpen_domain ckn
  have cknuu := contDiffOn_partialU S.isOpen_domain cknu
  have ctg := S.contDiffOn_tg1; have ctgu := contDiffOn_partialU S.isOpen_domain ctg
  have ctguu := contDiffOn_partialU S.isOpen_domain ctgu; have ckg := S.contDiffOn_kg2
  rw [funext S.a23Num_def]
  exact (((((((((contDiffOn_const.mul (ckn.pow 3)).mul ctg).mul ckg).mul
    (contDiffOn_partialU S.isOpen_domain ckg)).add ((ckn.pow 5).mul ctgu)).add
    (((contDiffOn_const.mul (ckn.pow 4)).mul ctg).mul cknu)).sub
    ((contDiffOn_const.mul ctg).mul (cknu.pow 3))).sub
    (((ckn.mul ckg).pow 2).mul (((contDiffOn_const.mul ckn).mul ctgu).add
      ((contDiffOn_const.mul ctg).mul cknu)))).add
    (((contDiffOn_const.mul ckn).mul cknu).mul ((cknu.mul ctgu).add
      ((contDiffOn_const.mul ctg).mul cknuu)))).add
    ((ckn.pow 3).mul (contDiffOn_partialU S.isOpen_domain ctguu)) |>.add
    ((ckn.pow 2).mul ((((contDiffOn_const.mul cknu).mul ctguu).add
      ((contDiffOn_const.mul ctgu).mul cknuu)).add
      ((contDiffOn_const.mul ctg).mul (contDiffOn_partialU S.isOpen_domain cknuu))))
theorem contDiffOn_a23 : ContDiffOn ℝ ∞ S.a23 S.domain :=
  fun _ hp ↦ (((S.contDiffOn_a23Num.contDiffAt (S.isOpen_domain.mem_nhds hp)).neg).div
    ((S.contDiffOn_tg1.mul (S.contDiffOn_kn.pow 2)).contDiffAt (S.isOpen_domain.mem_nhds hp))
    (mul_ne_zero (S.tg1_ne_zero hp) (pow_ne_zero 2 (S.kn_ne_zero hp)))).contDiffWithinAt

private lemma derivV_frameVec_eq_coeffA {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S.domain)
    (i : Fin 4) : partialV (S.frameVec i) p = S.coeffA i 0 p • S.T p + S.coeffA i 1 p • S.E p +
      S.coeffA i 2 p • S.D p + S.coeffA i 3 p • S.N p :=
  eq_sum_orthonormal_four (S.unit_T' hp) (S.unit_E hp) (S.unit_D' hp) (S.unit_N' hp)
    (S.orth_TE hp) S.orth_TD' (S.orth_TN' hp) S.orth_ED' (S.orth_EN hp)
    (by rw [real_inner_comm]; exact S.orth_ND') (partialV (S.frameVec i) p)
end VDerivatives

private lemma hd_add {f g : ℝ → ℝ} {df dg x : ℝ} (hf : HasDerivAt f df x)
    (hg : HasDerivAt g dg x) : HasDerivAt (fun u ↦ f u + g u) (df + dg) x := hf.add hg
private lemma hd_sub {f g : ℝ → ℝ} {df dg x : ℝ} (hf : HasDerivAt f df x)
    (hg : HasDerivAt g dg x) : HasDerivAt (fun u ↦ f u - g u) (df - dg) x := hf.sub hg
private lemma hd_neg {f : ℝ → ℝ} {df x : ℝ} (hf : HasDerivAt f df x) :
    HasDerivAt (fun u ↦ -f u) (-df) x := hf.neg
private lemma hd_mul {f g : ℝ → ℝ} {df dg x : ℝ} (hf : HasDerivAt f df x)
    (hg : HasDerivAt g dg x) : HasDerivAt (fun u ↦ f u * g u) (df * g x + f x * dg) x := hf.mul hg
private lemma hd_cmul (c : ℝ) {f : ℝ → ℝ} {df x : ℝ} (hf : HasDerivAt f df x) :
    HasDerivAt (fun u ↦ c * f u) (c * df) x := hf.const_mul c
private lemma hd_pow {f : ℝ → ℝ} {df x : ℝ} (hf : HasDerivAt f df x) (n : ℕ) :
    HasDerivAt (fun u ↦ f u ^ n) (↑n * f x ^ (n - 1) * df) x := hf.pow n
private lemma hd_div {f g : ℝ → ℝ} {df dg x : ℝ} (hf : HasDerivAt f df x)
    (hg : HasDerivAt g dg x) (h0 : g x ≠ 0) :
    HasDerivAt (fun u ↦ f u / g u) ((df * g x - f x * dg) / g x ^ 2) x := hf.div hg h0

section CompatibilityPDEs
variable (S : BetchovDaRiosED2Surface) {p : EuclideanSpace ℝ (Fin 2)}

private lemma d_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 2) → F} (hf : ContDiffOn ℝ ∞ f S.domain) (hp : p ∈ S.domain) :
    DifferentiableAt ℝ f p := diffAt_of_contDiffOn S.isOpen_domain hf hp

private lemma partialU_frame_comb (hp : p ∈ S.domain)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
    {c₀ c₁ c₂ c₃ : EuclideanSpace ℝ (Fin 2) → ℝ} (dc₀ : DifferentiableAt ℝ c₀ p)
    (dc₁ : DifferentiableAt ℝ c₁ p) (dc₂ : DifferentiableAt ℝ c₂ p)
    (dc₃ : DifferentiableAt ℝ c₃ p)
    (hf : ∀ q ∈ S.domain, f q = c₀ q • S.T q + c₁ q • S.E q + c₂ q • S.D q + c₃ q • S.N q) :
    partialU f p = (partialU c₀ p - c₃ p * S.kn p) • S.T p +
      (partialU c₁ p - c₂ p * S.kg2 p - c₃ p * S.tg1 p) • S.E p +
      (partialU c₂ p + c₁ p * S.kg2 p) • S.D p +
      (partialU c₃ p + c₀ p * S.kn p + c₁ p * S.tg1 p) • S.N p := by
  have dT := S.d_at S.contDiffOn_T hp; have dE := S.d_at S.contDiffOn_E hp
  have dD := S.d_at S.contDiffOn_D hp; have dN := S.d_at S.contDiffOn_N hp
  rw [partialU_congr_on S.isOpen_domain hp hf,
    partialU_add (((dc₀.fun_smul dT).fun_add (dc₁.fun_smul dE)).fun_add (dc₂.fun_smul dD))
      (dc₃.fun_smul dN),
    partialU_add ((dc₀.fun_smul dT).fun_add (dc₁.fun_smul dE)) (dc₂.fun_smul dD),
    partialU_add (dc₀.fun_smul dT) (dc₁.fun_smul dE),
    partialU_smul dc₀ dT, partialU_smul dc₁ dE, partialU_smul dc₂ dD, partialU_smul dc₃ dN,
    S.partialU_T hp, S.partialU_E hp, S.partialU_D hp, S.partialU_N hp]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, neg_smul, sub_smul, add_smul]; abel

private lemma partialV_frame_comb (hp : p ∈ S.domain)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4))
    {c₀ c₁ c₂ c₃ : EuclideanSpace ℝ (Fin 2) → ℝ} (dc₀ : DifferentiableAt ℝ c₀ p)
    (dc₁ : DifferentiableAt ℝ c₁ p) (dc₂ : DifferentiableAt ℝ c₂ p)
    (dc₃ : DifferentiableAt ℝ c₃ p)
    (hf : ∀ q ∈ S.domain, f q = c₀ q • S.T q + c₁ q • S.E q + c₂ q • S.D q + c₃ q • S.N q) :
    partialV f p = (partialV c₀ p - c₁ p * S.coeffA 0 1 p - c₂ p * S.coeffA 0 2 p -
        c₃ p * S.coeffA 0 3 p) • S.T p +
      (partialV c₁ p + c₀ p * S.coeffA 0 1 p - c₂ p * S.coeffA 1 2 p -
        c₃ p * S.coeffA 1 3 p) • S.E p +
      (partialV c₂ p + c₀ p * S.coeffA 0 2 p + c₁ p * S.coeffA 1 2 p -
        c₃ p * S.coeffA 2 3 p) • S.D p +
      (partialV c₃ p + c₀ p * S.coeffA 0 3 p + c₁ p * S.coeffA 1 3 p +
        c₂ p * S.coeffA 2 3 p) • S.N p := by
  have dT := S.d_at S.contDiffOn_T hp; have dE := S.d_at S.contDiffOn_E hp
  have dD := S.d_at S.contDiffOn_D hp; have dN := S.d_at S.contDiffOn_N hp
  have h0 := S.derivV_frameVec_eq_coeffA hp 0; have h1 := S.derivV_frameVec_eq_coeffA hp 1
  have h2 := S.derivV_frameVec_eq_coeffA hp 2; have h3 := S.derivV_frameVec_eq_coeffA hp 3
  simp only [frameVec_zero_eq, frameVec_one_eq, frameVec_two_eq, frameVec_three_eq,
    S.coeffA_self hp 0, S.coeffA_self hp 1, S.coeffA_self hp 2, S.coeffA_self hp 3,
    S.coeffA_skew hp 0 1, S.coeffA_skew hp 0 2, S.coeffA_skew hp 0 3,
    S.coeffA_skew hp 1 2, S.coeffA_skew hp 1 3, S.coeffA_skew hp 2 3] at h0 h1 h2 h3
  rw [partialV_congr_on S.isOpen_domain hp hf,
    partialV_add (((dc₀.fun_smul dT).fun_add (dc₁.fun_smul dE)).fun_add (dc₂.fun_smul dD))
      (dc₃.fun_smul dN),
    partialV_add ((dc₀.fun_smul dT).fun_add (dc₁.fun_smul dE)) (dc₂.fun_smul dD),
    partialV_add (dc₀.fun_smul dT) (dc₁.fun_smul dE),
    partialV_smul dc₀ dT, partialV_smul dc₁ dE, partialV_smul dc₂ dD, partialV_smul dc₃ dN,
    h0, h1, h2, h3]
  simp only [smul_add, smul_neg, smul_zero, smul_smul, zero_smul, neg_smul, sub_smul, add_smul]
  abel

/-- Determination of `coeffA 0 1 = a12`, `coeffA 0 2 = a13`, and `coeffA 0 3 = a14` from
Schwarz symmetry $\Omega_{uv} = \Omega_{vu}$. -/
theorem coeffA_row0 (hp : p ∈ S.domain) :
    S.coeffA 0 1 p = S.a12 p ∧ S.coeffA 0 2 p = S.a13 p ∧ S.coeffA 0 3 p = S.a14 p := by
  have dkn := S.d_at S.contDiffOn_kn hp; have dtg := S.d_at S.contDiffOn_tg1 hp
  have h_vu := S.partialU_frame_comb hp (partialV S.Ω) (differentiableAt_const 0)
    (differentiableAt_const 0) ((dkn.fun_pow 2).fun_mul dtg) (differentiableAt_const 0)
    (fun q hq ↦ by simp [S.partialV_omega hq])
  have hd_prod : partialU (fun q ↦ S.kn q ^ 2 * S.tg1 q) p = S.a13 p := by
    rw [partialU_mul (dkn.fun_pow 2) dtg, partialU_pow dkn 2, a13_def]; norm_num; ring
  have h_uv := S.derivV_frameVec_eq_coeffA hp 0
  rw [frameVec_zero_eq, T_eq, partialV_partialU_eq_partialU_partialV
    (contDiffAt2_of_contDiffOn S.isOpen_domain S.contDiffOn_omega hp), h_vu] at h_uv
  obtain ⟨_, h1, h2, h3⟩ := S.eq_of_frame_comb hp h_uv
  simp only [hd_prod, partialU_const, a12_def, a14_def] at h1 h2 h3 ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Compatibility relations from $T_{uv} = T_{vu}$: $-a_{24} \kappa_n = (a_{12})_u - a_{13}
\kappa_g^2$, $-a_{34} \kappa_n = a_{12} \kappa_g^2 + (a_{13})_u$, and
$(\kappa_n)_v = a_{12} \tau_g^1$. -/
theorem compat_T_uv (hp : p ∈ S.domain) :
    -S.coeffA 1 3 p * S.kn p = partialU S.a12 p - S.a13 p * S.kg2 p ∧
    -S.coeffA 2 3 p * S.kn p = S.a12 p * S.kg2 p + partialU S.a13 p ∧
    partialV S.kn p = S.a12 p * S.tg1 p := by
  have h_uv := S.partialV_frame_comb hp (partialU S.T) (differentiableAt_const 0)
    (differentiableAt_const 0) (differentiableAt_const 0) (S.d_at S.contDiffOn_kn hp)
    (fun q hq ↦ by simp [S.partialU_T hq])
  have h_vu := S.partialU_frame_comb hp (partialV S.T) (differentiableAt_const 0)
    (S.d_at S.contDiffOn_a12 hp) (S.d_at S.contDiffOn_a13 hp) (differentiableAt_const 0)
    fun q hq ↦ by
      have ⟨h01, h02, h03⟩ := S.coeffA_row0 hq
      simpa [frameVec_zero_eq, S.coeffA_self hq 0, h01, h02, h03] using
        S.derivV_frameVec_eq_coeffA hq 0
  rw [partialV_partialU_eq_partialU_partialV
    (contDiffAt2_of_contDiffOn S.isOpen_domain S.contDiffOn_T hp), h_vu] at h_uv
  obtain ⟨_, h1, h2, h3⟩ := S.eq_of_frame_comb hp h_uv
  simp only [partialU_const, partialV_const] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Determination of `coeffA 1 3 = a24`, `coeffA 2 3 = a34`, and the normal-curvature evolution
$(\kappa_n \tau_g^1)^2 \kappa_g^2 + (\kappa_n)_v = 0$. -/
theorem coeffA_13_23_and_compat_kn_v (hp : p ∈ S.domain) :
    S.coeffA 1 3 p = S.a24 p ∧ S.coeffA 2 3 p = S.a34 p ∧
      (S.kn p * S.tg1 p) ^ 2 * S.kg2 p + partialV S.kn p = 0 := by
  have ⟨h1, h2, h3⟩ := S.compat_T_uv hp
  have hkn := S.hasDerivAt_u S.contDiffOn_kn hp; have htg := S.hasDerivAt_u S.contDiffOn_tg1 hp
  have hkg := S.hasDerivAt_u S.contDiffOn_kg2 hp
  have hknu := S.hasDerivAt_u (contDiffOn_partialU S.isOpen_domain S.contDiffOn_kn) hp
  have htgu := S.hasDerivAt_u (contDiffOn_partialU S.isOpen_domain S.contDiffOn_tg1) hp
  have hda12 : partialU S.a12 p = _ := (hd_mul (hd_mul (hd_neg (hd_pow hkn 2)) htg) hkg).deriv
  have hda13 : partialU S.a13 p = _ :=
    (hd_mul hkn (hd_add (hd_mul (hd_cmul 2 htg) hknu) (hd_mul hkn htgu))).deriv
  simp only [pt2_self, ← u2_eq] at hda12 hda13; norm_num at hda12
  have hkn0 := S.kn_ne_zero hp
  refine ⟨?_, ?_, by rw [h3, a12_def]; ring⟩
  · rw [hda12, a13_def] at h1; exact mul_right_cancel₀ hkn0 (by rw [a24_def]; linarith)
  · rw [hda13, a12_def] at h2
    exact mul_right_cancel₀ hkn0 (by linear_combination -h2 - S.a34_mul_kn hp)

/-- Determination of `coeffA 1 2 = a23` from the $N$-component of $D_{uv} = D_{vu}$. -/
theorem coeffA_12_eq_a23 (hp : p ∈ S.domain) : S.coeffA 1 2 p = S.a23 p := by
  have dCA12 : DifferentiableAt ℝ (S.coeffA 1 2) p := S.d_at
    (((contDiffOn_partialV S.isOpen_domain S.contDiffOn_E).inner ℝ S.contDiffOn_D).congr
      fun q _ ↦ by simp [coeffA_def, frameVec_one_eq]) hp
  have h_uv := S.partialV_frame_comb hp (partialU S.D) (differentiableAt_const 0)
    (S.d_at S.contDiffOn_kg2 hp).fun_neg (differentiableAt_const 0) (differentiableAt_const 0)
    (fun q hq ↦ by simp [S.partialU_D hq])
  have h_vu := S.partialU_frame_comb hp (partialV S.D) (S.d_at S.contDiffOn_a13 hp).fun_neg
    dCA12.fun_neg (differentiableAt_const 0) (S.d_at S.contDiffOn_a34 hp) fun q hq ↦ by
      have ⟨_, h02, _⟩ := S.coeffA_row0 hq; have ⟨_, h23, _⟩ := S.coeffA_13_23_and_compat_kn_v hq
      simpa [frameVec_two_eq, S.coeffA_self hq 2, S.coeffA_skew hq 0 2, S.coeffA_skew hq 1 2,
        h02, h23] using S.derivV_frameVec_eq_coeffA hq 2
  rw [partialV_partialU_eq_partialU_partialV
    (contDiffAt2_of_contDiffOn S.isOpen_domain S.contDiffOn_D hp), h_vu] at h_uv
  obtain ⟨_, _, _, hN_eq⟩ := S.eq_of_frame_comb hp h_uv
  have ⟨h13, _, _⟩ := S.coeffA_13_23_and_compat_kn_v hp; rw [h13, partialV_const] at hN_eq
  have hkn0 := S.kn_ne_zero hp; have htg0 := S.tg1_ne_zero hp
  have cknu := contDiffOn_partialU S.isOpen_domain S.contDiffOn_kn
  have ctgu := contDiffOn_partialU S.isOpen_domain S.contDiffOn_tg1
  have hkn := S.hasDerivAt_u S.contDiffOn_kn hp; have htg := S.hasDerivAt_u S.contDiffOn_tg1 hp
  have hkg := S.hasDerivAt_u S.contDiffOn_kg2 hp; have hknu := S.hasDerivAt_u cknu hp
  have hknuu := S.hasDerivAt_u (contDiffOn_partialU S.isOpen_domain cknu) hp
  have htgu := S.hasDerivAt_u ctgu hp
  have htguu := S.hasDerivAt_u (contDiffOn_partialU S.isOpen_domain ctgu) hp
  have hd_num34 := hd_sub
    (hd_mul (hd_sub (hd_sub (hd_mul (hd_mul hkn htg) (hd_pow hkg 2))
      (hd_mul (hd_cmul 4 hknu) htgu)) (hd_mul hkn htguu)) hkn)
    (hd_mul (hd_cmul 2 (hd_add (hd_pow hknu 2) (hd_mul hkn hknuu))) htg)
  have hdu34 : partialU S.a34 p = _ :=
    (hd_div hd_num34 hkn (by simpa [pt2_self] using hkn0)).deriv
  simp only [pt2_self] at hdu34
  have hmul : (S.coeffA 1 2 p * S.tg1 p) * S.kn p ^ 2 =
      (S.a24 p * S.kg2 p - S.a13 p * S.kn p + partialU S.a34 p) * S.kn p ^ 2 := by
    congr 1; linarith
  rw [hdu34, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hkn0)] at hmul
  rw [a23_def, eq_div_iff (mul_ne_zero htg0 (pow_ne_zero 2 hkn0))]
  calc S.coeffA 1 2 p * (S.tg1 p * S.kn p ^ 2)
    _ = (S.coeffA 1 2 p * S.tg1 p) * S.kn p ^ 2 := by ring
    _ = _ := hmul
    _ = -S.a23Num p := by simp only [a24_def, a13_def, a23Num_def, u3_eq, u2_eq]; norm_num; ring

/-- Complete $v$-derivative equations of the extended Darboux frame `(T, E, D, N)` on `domain`
with explicit connection coefficients $a_{12}, a_{13}, a_{14}, a_{23}, a_{24}, a_{34}$. -/
theorem ed2_deriv_v (hp : p ∈ S.domain) :
    partialV S.T p = S.a12 p • S.E p + S.a13 p • S.D p + S.a14 p • S.N p ∧
    partialV S.E p = (-S.a12 p) • S.T p + S.a23 p • S.D p + S.a24 p • S.N p ∧
    partialV S.D p = (-S.a13 p) • S.T p - S.a23 p • S.E p + S.a34 p • S.N p ∧
    partialV S.N p = (-S.a14 p) • S.T p - S.a24 p • S.E p - S.a34 p • S.D p := by
  have ⟨h01, h02, h03⟩ := S.coeffA_row0 hp
  have ⟨h13, h23, _⟩ := S.coeffA_13_23_and_compat_kn_v hp; have h12 := S.coeffA_12_eq_a23 hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [frameVec_zero_eq, S.coeffA_self hp 0, zero_smul, zero_add, h01, h02, h03] using
      S.derivV_frameVec_eq_coeffA hp 0
  · simpa only [frameVec_one_eq, S.coeffA_self hp 1, S.coeffA_skew hp 0 1, zero_smul, add_zero,
      h01, h12, h13] using S.derivV_frameVec_eq_coeffA hp 1
  · have h := S.derivV_frameVec_eq_coeffA hp 2
    simp only [frameVec_two_eq, S.coeffA_self hp 2, S.coeffA_skew hp 0 2, S.coeffA_skew hp 1 2,
      zero_smul, add_zero, h02, h12, h23] at h; simpa [sub_eq_add_neg] using h
  · have h := S.derivV_frameVec_eq_coeffA hp 3
    simp only [frameVec_three_eq, S.coeffA_self hp 3, S.coeffA_skew hp 0 3, S.coeffA_skew hp 1 3,
      S.coeffA_skew hp 2 3, zero_smul, add_zero, h03, h13, h23] at h
    simpa [sub_eq_add_neg, add_assoc] using h

theorem partialV_T (hp : p ∈ S.domain) :
    partialV S.T p = S.a12 p • S.E p + S.a13 p • S.D p + S.a14 p • S.N p := (S.ed2_deriv_v hp).1
theorem partialV_E (hp : p ∈ S.domain) :
    partialV S.E p = (-S.a12 p) • S.T p + S.a23 p • S.D p + S.a24 p • S.N p :=
  (S.ed2_deriv_v hp).2.1
theorem partialV_D (hp : p ∈ S.domain) :
    partialV S.D p = (-S.a13 p) • S.T p - S.a23 p • S.E p + S.a34 p • S.N p :=
  (S.ed2_deriv_v hp).2.2.1
theorem partialV_N (hp : p ∈ S.domain) :
    partialV S.N p = (-S.a14 p) • S.T p - S.a24 p • S.E p - S.a34 p • S.D p :=
  (S.ed2_deriv_v hp).2.2.2

/-- Compatibility relations from $E_{uv} = E_{vu}$:
$(\kappa_g^2)_v - a_{34} \tau_g^1 = (a_{23})_u$ and
$a_{34} \kappa_g^2 + (\tau_g^1)_v = -a_{12} \kappa_n + (a_{24})_u$. -/
theorem compat_E_uv (hp : p ∈ S.domain) :
    partialV S.kg2 p - S.a34 p * S.tg1 p = partialU S.a23 p ∧
    S.a34 p * S.kg2 p + partialV S.tg1 p = -S.a12 p * S.kn p + partialU S.a24 p := by
  have h_uv := S.partialV_frame_comb hp (partialU S.E) (differentiableAt_const 0)
    (differentiableAt_const 0) (S.d_at S.contDiffOn_kg2 hp) (S.d_at S.contDiffOn_tg1 hp)
    (fun q hq ↦ by simp [S.partialU_E hq])
  have h_vu := S.partialU_frame_comb hp (partialV S.E) (S.d_at S.contDiffOn_a12 hp).fun_neg
    (differentiableAt_const 0) (S.d_at S.contDiffOn_a23 hp) (S.d_at S.contDiffOn_a24 hp)
    (fun q hq ↦ by simp [S.partialV_E hq, add_assoc])
  rw [partialV_partialU_eq_partialU_partialV
    (contDiffAt2_of_contDiffOn S.isOpen_domain S.contDiffOn_E hp), h_vu] at h_uv
  obtain ⟨_, _, hD, hN⟩ := S.eq_of_frame_comb hp h_uv
  have ⟨_, h23, _⟩ := S.coeffA_13_23_and_compat_kn_v hp; rw [h23] at hD hN
  exact ⟨by linarith, by linarith⟩

/-- Compatibility relations from $D_{uv} = D_{vu}$: $a_{12} \kappa_g^2 = -(a_{13})_u - a_{34}
\kappa_n$, $(\kappa_g^2)_v = (a_{23})_u + a_{34} \tau_g^1$, and $a_{24} \kappa_g^2 = a_{13}
\kappa_n + a_{23} \tau_g^1 - (a_{34})_u$. -/
theorem compat_D_uv (hp : p ∈ S.domain) :
    S.a12 p * S.kg2 p = -partialU S.a13 p - S.a34 p * S.kn p ∧
    partialV S.kg2 p = partialU S.a23 p + S.a34 p * S.tg1 p ∧
    S.a24 p * S.kg2 p = S.a13 p * S.kn p + S.a23 p * S.tg1 p - partialU S.a34 p := by
  have h_uv := S.partialV_frame_comb hp (partialU S.D) (differentiableAt_const 0)
    (S.d_at S.contDiffOn_kg2 hp).fun_neg (differentiableAt_const 0) (differentiableAt_const 0)
    (fun q hq ↦ by simp [S.partialU_D hq])
  have h_vu := S.partialU_frame_comb hp (partialV S.D) (S.d_at S.contDiffOn_a13 hp).fun_neg
    (S.d_at S.contDiffOn_a23 hp).fun_neg (differentiableAt_const 0) (S.d_at S.contDiffOn_a34 hp)
    (fun q hq ↦ by simp [S.partialV_D hq, sub_eq_add_neg])
  rw [partialV_partialU_eq_partialU_partialV
    (contDiffAt2_of_contDiffOn S.isOpen_domain S.contDiffOn_D hp), h_vu] at h_uv
  obtain ⟨hT, hE, _, hN⟩ := S.eq_of_frame_comb hp h_uv
  have ⟨h01, _, _⟩ := S.coeffA_row0 hp; have ⟨h13, _, _⟩ := S.coeffA_13_23_and_compat_kn_v hp
  have h12 := S.coeffA_12_eq_a23 hp
  simp only [partialV_neg, partialU_neg, partialV_const, h01, h13, h12] at hT hE hN
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Compatibility relations from $N_{uv} = N_{vu}$, recovering the evolution equations for
$(\kappa_n)_v$, $(\tau_g^1)_v$, and $(a_{34})_u$. -/
theorem compat_N_uv (hp : p ∈ S.domain) :
    partialV S.kn p = S.a12 p * S.tg1 p + partialU S.a14 p ∧
    S.a34 p * S.kg2 p + partialV S.tg1 p = -S.a12 p * S.kn p + partialU S.a24 p ∧
    S.a24 p * S.kg2 p = S.a13 p * S.kn p + S.a23 p * S.tg1 p - partialU S.a34 p := by
  have h_uv := S.partialV_frame_comb hp (partialU S.N) (S.d_at S.contDiffOn_kn hp).fun_neg
    (S.d_at S.contDiffOn_tg1 hp).fun_neg (differentiableAt_const 0) (differentiableAt_const 0)
    (fun q hq ↦ by simp [S.partialU_N hq, sub_eq_add_neg])
  have h_vu := S.partialU_frame_comb hp (partialV S.N) (S.d_at S.contDiffOn_a14 hp).fun_neg
    (S.d_at S.contDiffOn_a24 hp).fun_neg (S.d_at S.contDiffOn_a34 hp).fun_neg
    (differentiableAt_const 0) (fun q hq ↦ by simp [S.partialV_N hq, sub_eq_add_neg])
  rw [partialV_partialU_eq_partialU_partialV
    (contDiffAt2_of_contDiffOn S.isOpen_domain S.contDiffOn_N hp), h_vu] at h_uv
  obtain ⟨hT, hE, hD, _⟩ := S.eq_of_frame_comb hp h_uv
  have ⟨h01, h02, _⟩ := S.coeffA_row0 hp; have h12 := S.coeffA_12_eq_a23 hp
  simp only [partialV_neg, partialU_neg, partialV_const, h01, h02, h12] at hT hE hD
  exact ⟨by linarith, by linarith, by linarith⟩

/-! #### Matrix Frame Derivative Systems and Curvature Evolution PDEs -/

/-- Matrix $u$-derivative equation $(T_u, E_u, D_u, N_u)^T = U (T, E, D, N)^T$ on `domain`. -/
theorem ed2_matrix_u (hp : p ∈ S.domain) (i : Fin 4) :
    partialU (S.frameVec i) p = ∑ j : Fin 4, S.uDerivMatrix p i j • S.frameVec j p := by
  have ⟨hT, hE, hD, hN⟩ := S.ed2_deriv_u hp
  rw [Fin.sum_univ_four]; fin_cases i <;>
    simp [frameVec_zero_eq, frameVec_one_eq, frameVec_two_eq, frameVec_three_eq, hT, hE, hD, hN,
      sub_eq_add_neg]

/-- Matrix $v$-derivative equation $(T_v, E_v, D_v, N_v)^T = A (T, E, D, N)^T$ on `domain`. -/
theorem ed2_matrix_v (hp : p ∈ S.domain) (i : Fin 4) :
    partialV (S.frameVec i) p = ∑ j : Fin 4, S.vDerivMatrix p i j • S.frameVec j p := by
  have ⟨hT, hE, hD, hN⟩ := S.ed2_deriv_v hp
  rw [Fin.sum_univ_four]; fin_cases i <;>
    simp [frameVec_zero_eq, frameVec_one_eq, frameVec_two_eq, frameVec_three_eq, hT, hE, hD, hN,
      sub_eq_add_neg, add_assoc]

/-- First curvature compatibility PDE: $(\kappa_n \tau_g^1)^2 \kappa_g^2 + (\kappa_n)_v = 0$ on
`domain`. -/
theorem compat_kn_v (hp : p ∈ S.domain) :
    (S.kn p * S.tg1 p) ^ 2 * S.kg2 p + partialV S.kn p = 0 :=
  (S.coeffA_13_23_and_compat_kn_v hp).2.2

private lemma partialU_a24_eq (hp : p ∈ S.domain) :
    partialU S.a24 p =
      (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) * partialU S.kg2 p +
        S.kn p * S.tg1 p * partialUU S.kg2 p + (6 * partialU S.kn p * partialU S.tg1 p +
          2 * S.kn p * partialUU S.tg1 p + 4 * partialUU S.kn p * S.tg1 p) * S.kg2 p := by
  have hkn := S.hasDerivAt_u S.contDiffOn_kn hp; have htg := S.hasDerivAt_u S.contDiffOn_tg1 hp
  have hkg := S.hasDerivAt_u S.contDiffOn_kg2 hp
  have hknu := S.hasDerivAt_u (contDiffOn_partialU S.isOpen_domain S.contDiffOn_kn) hp
  have htgu := S.hasDerivAt_u (contDiffOn_partialU S.isOpen_domain S.contDiffOn_tg1) hp
  have hkgu := S.hasDerivAt_u (contDiffOn_partialU S.isOpen_domain S.contDiffOn_kg2) hp
  have hd : partialU S.a24 p = _ :=
    (hd_add (hd_mul (hd_mul (hd_cmul 2 hkn) hkg) htgu)
      (hd_mul htg (hd_add (hd_mul hkn hkgu) (hd_mul (hd_cmul 4 hkg) hknu)))).deriv
  rw [hd]; simp only [pt2_self, u2_eq]; ring

/-- Alternative representation of $a_{34}$ in terms of $(\tau_g^1)_v$ and $u$-derivatives of
$(\kappa_n, \kappa_g^2, \tau_g^1)$ whenever $\kappa_g^2(p) \ne 0$. -/
theorem a34_eq_of_kg2_ne_zero (hp : p ∈ S.domain) (hkg : S.kg2 p ≠ 0) :
    S.a34 p = (-partialV S.tg1 p +
      (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) * partialU S.kg2 p +
      S.kn p * S.tg1 p * partialUU S.kg2 p + (6 * partialU S.kn p * partialU S.tg1 p +
        2 * S.kn p * partialUU S.tg1 p + (S.kn p ^ 3 + 4 * partialUU S.kn p) * S.tg1 p) *
        S.kg2 p) / S.kg2 p := by
  have ⟨_, h_tg⟩ := S.compat_E_uv hp
  rw [S.partialU_a24_eq hp, a12_def] at h_tg; exact (eq_div_iff hkg).mpr (by linarith)

/-- Second curvature compatibility PDE governing $(\tau_g^1)_v$ on `domain`. -/
theorem compat_tg1_v (hp : p ∈ S.domain) :
    (S.kn p * S.tg1 p * S.kg2 p ^ 2 - 10 * partialU S.kn p * partialU S.tg1 p -
        3 * S.kn p * partialUU S.tg1 p) * S.kn p * S.kg2 p -
      (2 * partialU S.kn p ^ 2 + S.kn p * (S.kn p ^ 3 + 6 * partialUU S.kn p)) *
        S.tg1 p * S.kg2 p + (partialV S.tg1 p - (3 * S.kn p * partialU S.tg1 p +
        5 * S.tg1 p * partialU S.kn p) * partialU S.kg2 p -
        S.kn p * S.tg1 p * partialUU S.kg2 p) * S.kn p = 0 := by
  have ⟨_, h_tg⟩ := S.compat_E_uv hp
  have hmul : (S.a34 p * S.kn p) * S.kg2 p + partialV S.tg1 p * S.kn p =
      (-S.a12 p * S.kn p + partialU S.a24 p) * S.kn p := by linear_combination S.kn p * h_tg
  rw [S.a34_mul_kn hp, S.partialU_a24_eq hp, a12_def] at hmul; linarith [hmul]

/-- Third curvature compatibility PDE governing $(\kappa_g^2)_v$ on `domain`. -/
theorem compat_kg2_v (hp : p ∈ S.domain) :
    S.kn p ^ 3 * S.tg1 p * S.kg2 p *
        (partialU S.kg2 p * (6 * S.kn p * partialU S.tg1 p + 13 * S.tg1 p * partialU S.kn p) +
          3 * S.kn p * S.tg1 p * partialUU S.kg2 p) -
      (S.kn p * S.tg1 p) ^ 3 *
        (4 * partialU S.kn p * partialU S.tg1 p + S.kn p * partialUU S.tg1 p) -
      2 * S.kn p ^ 2 * S.tg1 p ^ 4 * (partialU S.kn p ^ 2 + S.kn p * partialUU S.kn p) +
      S.kn p ^ 3 * S.kg2 p ^ 2 * (S.kn p * S.tg1 p ^ 4 - 3 * S.kn p * partialU S.tg1 p ^ 2 +
        3 * (partialU S.kn p * partialU S.tg1 p + S.kn p * partialUU S.tg1 p) * S.tg1 p +
        5 * S.tg1 p ^ 2 * partialUU S.kn p) +
      S.kn p ^ 2 * partialU S.tg1 p * (S.kn p ^ 4 * partialU S.tg1 p +
        2 * partialU S.kn p ^ 2 * partialU S.tg1 p +
        S.kn p * (5 * partialU S.kn p * partialUU S.tg1 p +
          6 * partialU S.tg1 p * partialUU S.kn p) + S.kn p ^ 2 * partialUUU S.tg1 p) -
      S.kn p * S.tg1 p * (3 * S.kn p ^ 4 * partialU S.kn p * partialU S.tg1 p -
        2 * partialU S.kn p ^ 3 * partialU S.tg1 p + 2 * S.kn p * partialU S.kn p *
          (partialU S.kn p * partialUU S.tg1 p + 2 * partialU S.tg1 p * partialUU S.kn p) +
        S.kn p ^ 2 * (11 * partialUU S.kn p * partialUU S.tg1 p +
          6 * partialU S.kn p * partialUUU S.tg1 p + 6 * partialU S.tg1 p * partialUUU S.kn p) +
        S.kn p ^ 5 * partialUU S.tg1 p + S.kn p ^ 3 * partialUUUU S.tg1 p) -
      S.tg1 p ^ 2 * (4 * partialU S.kn p ^ 4 +
        S.kn p ^ 4 * (4 * partialU S.kn p ^ 2 - 3 * partialU S.kg2 p ^ 2) +
        2 * S.kn p ^ 5 * partialUU S.kn p - 10 * S.kn p * partialU S.kn p ^ 2 * partialUU S.kn p +
        4 * S.kn p ^ 2 * (partialUU S.kn p ^ 2 + partialU S.kn p * partialUUU S.kn p) +
        S.kn p ^ 3 * (partialV S.kg2 p + 2 * partialUUUU S.kn p)) = 0 := by
  have ⟨h_kg, _⟩ := S.compat_E_uv hp; have hkn0 := S.kn_ne_zero hp; have htg0 := S.tg1_ne_zero hp
  have cknu := contDiffOn_partialU S.isOpen_domain S.contDiffOn_kn
  have cknuu := contDiffOn_partialU S.isOpen_domain cknu
  have ctgu := contDiffOn_partialU S.isOpen_domain S.contDiffOn_tg1
  have ctguu := contDiffOn_partialU S.isOpen_domain ctgu
  have hkn := S.hasDerivAt_u S.contDiffOn_kn hp; have hknu := S.hasDerivAt_u cknu hp
  have hknuu := S.hasDerivAt_u cknuu hp
  have hknuuu := S.hasDerivAt_u (contDiffOn_partialU S.isOpen_domain cknuu) hp
  have htg := S.hasDerivAt_u S.contDiffOn_tg1 hp; have htgu := S.hasDerivAt_u ctgu hp
  have htguu := S.hasDerivAt_u ctguu hp
  have htguuu := S.hasDerivAt_u (contDiffOn_partialU S.isOpen_domain ctguu) hp
  have hkg := S.hasDerivAt_u S.contDiffOn_kg2 hp
  have hkgu := S.hasDerivAt_u (contDiffOn_partialU S.isOpen_domain S.contDiffOn_kg2) hp
  have t1 := hd_mul (hd_mul (hd_mul (hd_cmul (-3) (hd_pow hkn 3)) htg) hkg) hkgu
  have t2 := hd_mul (hd_pow hkn 5) htgu
  have t3 := hd_mul (hd_mul (hd_cmul 2 (hd_pow hkn 4)) htg) hknu
  have t4 := hd_mul (hd_cmul 2 htg) (hd_pow hknu 3)
  have t5 := hd_mul (hd_pow (hd_mul hkn hkg) 2)
    (hd_add (hd_mul (hd_cmul 3 hkn) htgu) (hd_mul (hd_cmul 5 htg) hknu))
  have t6 := hd_mul (hd_mul (hd_cmul 2 hkn) hknu)
    (hd_add (hd_mul hknu htgu) (hd_mul (hd_cmul 2 htg) hknuu))
  have t7 := hd_mul (hd_pow hkn 3) htguuu
  have t8 := hd_mul (hd_pow hkn 2)
    (hd_add (hd_add (hd_mul (hd_cmul 5 hknu) htguu) (hd_mul (hd_cmul 6 htgu) hknuu))
      (hd_mul (hd_cmul 2 htg) hknuuu))
  have hd_num :=
    hd_add (hd_add (hd_add (hd_sub (hd_sub (hd_add (hd_add t1 t2) t3) t4) t5) t6) t7) t8
  have hden0 : S.tg1 p * S.kn p ^ 2 ≠ 0 := mul_ne_zero htg0 (pow_ne_zero 2 hkn0)
  have hda23 : partialU S.a23 p = _ :=
    (hd_div (hd_neg hd_num) (hd_mul htg (hd_pow hkn 2)) (by simpa [pt2_self] using hden0)).deriv
  simp only [pt2_self] at hda23
  have hmul : -(S.tg1 p ^ 2 * S.kn p ^ 3 * partialV S.kg2 p) +
      S.tg1 p ^ 3 * S.kn p ^ 2 * (S.a34 p * S.kn p) =
      partialU S.a23 p * (-(S.tg1 p ^ 2 * S.kn p ^ 3)) := by
    linear_combination -(S.tg1 p ^ 2 * S.kn p ^ 3) * h_kg
  have hfrac (f df : ℝ) : ((-df * (S.tg1 p * S.kn p ^ 2) - -f * (partialU S.tg1 p * S.kn p ^ 2 +
        S.tg1 p * (((2 : ℕ) : ℝ) * S.kn p ^ (2 - 1) * partialU S.kn p))) /
        (S.tg1 p * S.kn p ^ 2) ^ 2) * (-(S.tg1 p ^ 2 * S.kn p ^ 3)) =
      df * (S.tg1 p * S.kn p) -
        f * (partialU S.tg1 p * S.kn p + 2 * S.tg1 p * partialU S.kn p) := by
    field_simp [hkn0, htg0]; norm_num; ring
  rw [S.a34_mul_kn hp, hda23, hfrac] at hmul
  simp only [u4_eq, u3_eq, u2_eq] at hmul ⊢; norm_num at hmul; linear_combination hmul
end CompatibilityPDEs

end BetchovDaRiosED2Surface

end Papers.arxiv_2406_05139

end
