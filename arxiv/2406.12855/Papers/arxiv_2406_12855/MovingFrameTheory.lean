module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shou-Jyun Zou, "Moving frame and spin field
   representations of submanifolds in flat space", arXiv:2406.12855 (v1),
   https://arxiv.org/abs/2406.12855v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2406_12855.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2406_12855.SphereExample

/-!
# Cartan Moving Frame Theory and Gauss–Codazzi–Ricci Integrability

This module formalizes the classical Cartan moving frame equations of Section 2.1 of
Shou-Jyun Zou (2024) directly from `IsMovingFrame`:
- the induced metric formula $g_{\alpha\beta} = \sum_\mu \eta_{\mu\mu}
  \vartheta_\alpha{}^\mu \vartheta_\beta{}^\mu$;
- antisymmetry $\omega_{\alpha IJ} = -\omega_{\alpha JI}$ of the lowered connection 1-form
  (and hence antisymmetry of $\omega_\alpha{}^{\mu\nu}$ and $A_\alpha{}^{ij}$);
- Cartan's first structure equations (tangent and normal components) from
  $\partial_\alpha \partial_\beta \mathbf{q} = \partial_\beta \partial_\alpha \mathbf{q}$;
- vanishing of the ambient connection curvature 2-form and the Gauss, Codazzi, and Ricci
  equations from $\partial_\alpha \partial_\beta \mathbf{e}_I = \partial_\beta \partial_\alpha
  \mathbf{e}_I$;
- an unconditional curved witness from the $S^3 \times \mathbb{R}$ immersion verifying joint
  satisfiability of all hypotheses with non-vanishing connection and intrinsic curvature.

## Main declarations

- `isMovingFrame_inducedMetric`: induced metric from the coframe $\vartheta_\alpha{}^\mu$.
- `isMovingFrame_connection_antisymm`, `isMovingFrame_omega_antisymm`,
  `isMovingFrame_A_antisymm`: metric compatibility antisymmetry of the connection coefficients.
- `isMovingFrame_first_structure`: Cartan's first structure equations.
- `isMovingFrame_curvature_eq_zero`, `isMovingFrame_gauss_codazzi_ricci`,
  `isMovingFrame_gauss`, `isMovingFrame_codazzi`, `isMovingFrame_ricci`: Gauss–Codazzi–Ricci
  integrability equations.
- `movingFrameTheory_sphere_witness`: unconditional curved witness via `sphereImmersion`.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`,
  Section 2.1 ("Moving frame approach"), lines 199–282, `arXiv:2406.12855v1`.

## Formalization notes

None in the general moving-frame derivations of Section 2.1.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators

public section

/-! ### Auxiliary Algebra and Calculus Helpers -/

private lemma sum_fin10_split {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ J : Fin 10, f J =
      (∑ mu : Fin 4, f (tangentIdx mu)) + (∑ i : Fin 6, f (normalIdx i)) := by
  have ht : tangentIdx = Fin.castAdd 6 := funext fun _ ↦ Fin.ext (by simp)
  have hn : normalIdx = Fin.natAdd 4 := funext fun _ ↦ Fin.ext (by simp [Nat.add_comm])
  rw [ht, hn]
  exact Fin.sum_univ_add (a := 4) (b := 6) f

private lemma minkowskiInner_sum_smul_left {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (u : ι → Fin 10 → ℝ) (w : Fin 10 → ℝ) :
    minkowskiInner (∑ i ∈ s, c i • u i) w = ∑ i ∈ s, c i * minkowskiInner (u i) w := by
  simp only [minkowskiInner_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
  ring

private lemma minkowskiInner_sum_smul_right {ι : Type*} (s : Finset ι)
    (u : Fin 10 → ℝ) (c : ι → ℝ) (w : ι → Fin 10 → ℝ) :
    minkowskiInner u (∑ i ∈ s, c i • w i) = ∑ i ∈ s, c i * minkowskiInner u (w i) := by
  rw [minkowskiInner_symm, minkowskiInner_sum_smul_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [minkowskiInner_symm]

private lemma eq_zero_of_sum_smul_orthonormal {f : Fin 10 → (Fin 10 → ℝ)}
    (hf : ∀ I J : Fin 10, minkowskiInner (f I) (f J) = if I = J then eta I else 0)
    {c : Fin 10 → ℝ} (hsum : ∑ J : Fin 10, c J • f J = 0) (L : Fin 10) : c L = 0 := by
  have hzero : minkowskiInner (∑ J : Fin 10, c J • f J) (f L) = 0 := by
    rw [hsum, minkowskiInner_def]
    simp
  rw [minkowskiInner_sum_smul_left] at hzero
  simp only [hf, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (eta_ne_zero L)

private lemma fderiv_fderiv_apply_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : (Fin 4 → ℝ) → F} {x : Fin 4 → ℝ} (hg : ContDiffAt ℝ 2 g x) (v w : Fin 4 → ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w = fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v := by
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : ∀ u : Fin 4 → ℝ,
      fderiv ℝ (fun y ↦ fderiv ℝ g y u) x =
        (ContinuousLinearMap.apply ℝ F u).comp (fderiv ℝ (fderiv ℝ g) x) := fun u ↦ by
    have hfun : (fun y ↦ fderiv ℝ g y u) =
        (ContinuousLinearMap.apply ℝ F u) ∘ fderiv ℝ g := rfl
    rw [hfun, fderiv_comp x (ContinuousLinearMap.apply ℝ F u).differentiableAt hg1,
      ContinuousLinearMap.fderiv]
  rw [hcomp v, hcomp w]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hg.isSymmSndFDerivAt (by simp)).eq w v

private lemma differentiableAt_fullConnection
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    {x : Fin 4 → ℝ}
    (hdiff_omega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x)
    (hdiff_H : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x)
    (hdiff_A : ∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x)
    (gamma : Fin 4) (I J : Fin 10) :
    DifferentiableAt ℝ (fun y ↦ fullConnection omega H A y gamma I J) x := by
  rcases eq_tangentIdx_or_normalIdx I with ⟨mu, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases eq_tangentIdx_or_normalIdx J with ⟨nu, rfl⟩ | ⟨j, rfl⟩
  · simp_rw [fullConnection_tangent_tangent]
    exact (hdiff_omega gamma mu nu).const_mul _
  · simp_rw [fullConnection_tangent_normal]
    exact (hdiff_H gamma mu j).const_mul _
  · simp_rw [fullConnection_normal_tangent]
    exact (hdiff_H gamma nu i).neg
  · simp_rw [fullConnection_normal_normal]
    exact hdiff_A gamma i j

/-! ### Induced Metric and Antisymmetry of the Connection 1-Form -/

/-- Induced metric $g_{\alpha\beta}(x) = \partial_\alpha \mathbf{q}(x) \cdot
\partial_\beta \mathbf{q}(x)$ expressed in terms of the coframe $\vartheta_\alpha{}^\mu$:
$g_{\alpha\beta} = \sum_{\mu=0}^3 \eta_{\mu\mu} \vartheta_\alpha{}^\mu \vartheta_\beta{}^\mu$. -/
theorem isMovingFrame_inducedMetric
    {U : Set (Fin 4 → ℝ)} {q : (Fin 4 → ℝ) → (Fin 10 → ℝ)}
    {e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ)}
    {theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hmf : IsMovingFrame U q e theta omega H A)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (alpha beta : Fin 4) :
    minkowskiInner
      (fun K ↦ fderiv ℝ (fun y ↦ q y K) x (Pi.single alpha 1))
      (fun K ↦ fderiv ℝ (fun y ↦ q y K) x (Pi.single beta 1)) =
      ∑ mu : Fin 4, eta (tangentIdx mu) * theta x alpha mu * theta x beta mu := by
  have hortho := (isMovingFrame_iff U q e theta omega H A).mp hmf |>.1 x hx
  have hq := (isMovingFrame_iff U q e theta omega H A).mp hmf |>.2.2.1 x hx
  have ha : (fun K ↦ fderiv ℝ (fun y ↦ q y K) x (Pi.single alpha 1)) =
      ∑ mu : Fin 4, theta x alpha mu • e x (tangentIdx mu) := by
    ext K; simp [hq alpha K]
  have hb : (fun K ↦ fderiv ℝ (fun y ↦ q y K) x (Pi.single beta 1)) =
      ∑ nu : Fin 4, theta x beta nu • e x (tangentIdx nu) := by
    ext K; simp [hq beta K]
  rw [ha, hb, minkowskiInner_sum_smul_left]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [minkowskiInner_sum_smul_right, Finset.sum_eq_single mu]
  · simp only [hortho, ↓reduceIte]; ring
  · intro nu _ hnu; simp [hortho, hnu.symm]
  · intro hmu; exact absurd (Finset.mem_univ mu) hmu

/-- Antisymmetry of the lowered connection 1-form $\omega_{\alpha IJ} = -\omega_{\alpha JI}$
derived by differentiating $\mathbf{e}_I \cdot \mathbf{e}_J = \eta_{IJ}$ on an open domain $U$. -/
theorem isMovingFrame_connection_antisymm
    {U : Set (Fin 4 → ℝ)} {q : (Fin 4 → ℝ) → (Fin 10 → ℝ)}
    {e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ)}
    {theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) (hmf : IsMovingFrame U q e theta omega H A)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (alpha : Fin 4) (I J : Fin 10) :
    fullConnection omega H A x alpha I J * eta J =
      -(fullConnection omega H A x alpha J I * eta I) := by
  have hmf' := (isMovingFrame_iff U q e theta omega H A).mp hmf
  have hconst : (fun y ↦ minkowskiInner (e y I) (e y J)) =ᶠ[nhds x]
      (fun _ ↦ if I = J then eta I else 0) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hmf'.1 y hy I J
  have hderiv0 : fderiv ℝ (fun y ↦ minkowskiInner (e y I) (e y J)) x (Pi.single alpha 1) = 0 := by
    rw [hconst.fderiv_eq, fderiv_const_apply]
    simp
  have hdI : ∀ K : Fin 10, DifferentiableAt ℝ (fun y ↦ e y I K) x :=
    differentiableAt_pi.mp (hmf'.2.2.2.1 x hx I)
  have hdJ : ∀ K : Fin 10, DifferentiableAt ℝ (fun y ↦ e y J K) x :=
    differentiableAt_pi.mp (hmf'.2.2.2.1 x hx J)
  have hcompI : ∀ K : Fin 10,
      fderiv ℝ (fun y ↦ e y I K) x (Pi.single alpha 1) =
        fderiv ℝ (fun y ↦ e y I) x (Pi.single alpha 1) K := fun K ↦ by
    rw [fderiv_pi hdI]; rfl
  have hcompJ : ∀ K : Fin 10,
      fderiv ℝ (fun y ↦ e y J K) x (Pi.single alpha 1) =
        fderiv ℝ (fun y ↦ e y J) x (Pi.single alpha 1) K := fun K ↦ by
    rw [fderiv_pi hdJ]; rfl
  have hexpand : fderiv ℝ (fun y ↦ minkowskiInner (e y I) (e y J)) x (Pi.single alpha 1) =
      minkowskiInner (fderiv ℝ (fun y ↦ e y I) x (Pi.single alpha 1)) (e x J) +
      minkowskiInner (e x I) (fderiv ℝ (fun y ↦ e y J) x (Pi.single alpha 1)) := by
    simp only [minkowskiInner_def]
    have hsum_deriv :
        fderiv ℝ (fun y ↦ ∑ K : Fin 10, eta K * (e y I K * e y J K)) x =
          ∑ K : Fin 10, fderiv ℝ (fun y ↦ eta K * (e y I K * e y J K)) x :=
      fderiv_fun_sum fun K _ ↦ ((hdI K).mul (hdJ K)).const_mul (eta K)
    rw [hsum_deriv]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hcd : fderiv ℝ (fun y ↦ eta K * (e y I K * e y J K)) x =
        eta K • fderiv ℝ (fun y ↦ e y I K * e y J K) x :=
      fderiv_const_mul ((hdI K).mul (hdJ K)) (eta K)
    have hmd : fderiv ℝ (fun y ↦ e y I K * e y J K) x =
        e x I K • fderiv ℝ (fun y ↦ e y J K) x + e x J K • fderiv ℝ (fun y ↦ e y I K) x :=
      fderiv_fun_mul (hdI K) (hdJ K)
    rw [hcd, smul_apply, smul_eq_mul, hmd]
    simp only [add_apply, smul_apply, smul_eq_mul, hcompI K, hcompJ K]
    ring
  rw [hexpand, hmf'.2.2.2.2 x hx alpha I, hmf'.2.2.2.2 x hx alpha J,
    minkowskiInner_sum_smul_left, minkowskiInner_sum_smul_right] at hderiv0
  simp only [hmf'.1 x hx, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hderiv0
  linarith

/-- Antisymmetry of the intrinsic tangent connection coefficients
$\omega_\alpha{}^{\mu\nu} = -\omega_\alpha{}^{\nu\mu}$ for any moving frame on an open set. -/
theorem isMovingFrame_omega_antisymm
    {U : Set (Fin 4 → ℝ)} {q : (Fin 4 → ℝ) → (Fin 10 → ℝ)}
    {e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ)}
    {theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) (hmf : IsMovingFrame U q e theta omega H A)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (alpha mu nu : Fin 4) :
    omega x alpha mu nu = -omega x alpha nu mu := by
  have h := isMovingFrame_connection_antisymm hU hmf hx alpha (tangentIdx mu) (tangentIdx nu)
  simp only [fullConnection_tangent_tangent] at h
  have hmul : (eta (tangentIdx mu) * eta (tangentIdx nu)) * omega x alpha mu nu =
      (eta (tangentIdx mu) * eta (tangentIdx nu)) * (-omega x alpha nu mu) := by
    linear_combination h
  exact mul_left_cancel₀ (mul_ne_zero (eta_ne_zero _) (eta_ne_zero _)) hmul

/-- Antisymmetry of the normal bundle gauge field
$A_\alpha{}^{ij} = -A_\alpha{}^{ji}$ for any moving frame on an open set. -/
theorem isMovingFrame_A_antisymm
    {U : Set (Fin 4 → ℝ)} {q : (Fin 4 → ℝ) → (Fin 10 → ℝ)}
    {e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ)}
    {theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) (hmf : IsMovingFrame U q e theta omega H A)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (alpha : Fin 4) (i j : Fin 6) :
    A x alpha i j = -A x alpha j i := by
  have h := isMovingFrame_connection_antisymm hU hmf hx alpha (normalIdx i) (normalIdx j)
  simpa only [fullConnection_normal_normal, eta_normalIdx, mul_one] using h

/-! ### Cartan's First Structure Equations -/

/-- Cartan's first structure equations from $\partial_\alpha \partial_\beta \mathbf{q} =
\partial_\beta \partial_\alpha \mathbf{q}$: vanishing of the tangent torsion components
and the normal symmetry identity $\sum_\mu \eta_{\mu\mu}(\vartheta_\beta{}^\mu H_\alpha{}^{\mu i}
- \vartheta_\alpha{}^\mu H_\beta{}^{\mu i}) = 0$. -/
theorem isMovingFrame_first_structure
    {U : Set (Fin 4 → ℝ)} {q : (Fin 4 → ℝ) → (Fin 10 → ℝ)}
    {e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ)}
    {theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) (hmf : IsMovingFrame U q e theta omega H A)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (alpha beta : Fin 4)
    (htheta : ∀ gamma mu, DifferentiableAt ℝ (fun y ↦ theta y gamma mu) x)
    (hq : ContDiffAt ℝ 2 q x) :
    (∀ nu : Fin 4,
      (fderiv ℝ (fun y ↦ theta y beta nu) x (Pi.single alpha 1) -
        fderiv ℝ (fun y ↦ theta y alpha nu) x (Pi.single beta 1)) +
      ∑ mu : Fin 4,
        (theta x beta mu *
          fullConnection omega H A x alpha (tangentIdx mu) (tangentIdx nu) -
         theta x alpha mu *
          fullConnection omega H A x beta (tangentIdx mu) (tangentIdx nu)) = 0) ∧
    (∀ i : Fin 6,
      ∑ mu : Fin 4, eta (tangentIdx mu) *
        (theta x beta mu * H x alpha mu i - theta x alpha mu * H x beta mu i) = 0) := by
  have hmf' := (isMovingFrame_iff U q e theta omega H A).mp hmf
  have hmix : ∀ a b : Fin 4, ∀ K : Fin 10,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ q z K) y (Pi.single b 1)) x (Pi.single a 1) =
        ∑ nu : Fin 4,
          (fderiv ℝ (fun y ↦ theta y b nu) x (Pi.single a 1) +
            ∑ mu : Fin 4, theta x b mu *
              fullConnection omega H A x a (tangentIdx mu) (tangentIdx nu)) *
          e x (tangentIdx nu) K +
        ∑ i : Fin 6,
          (∑ mu : Fin 4, theta x b mu *
            fullConnection omega H A x a (tangentIdx mu) (normalIdx i)) *
          e x (normalIdx i) K := by
    intro a b K
    have hev : (fun y ↦ fderiv ℝ (fun z ↦ q z K) y (Pi.single b 1)) =ᶠ[nhds x]
        (fun y ↦ ∑ mu : Fin 4, theta y b mu * e y (tangentIdx mu) K) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hmf'.2.2.1 y hy b K
    have hd_e : ∀ mu : Fin 4, DifferentiableAt ℝ (fun y ↦ e y (tangentIdx mu) K) x :=
      fun mu ↦ differentiableAt_pi.mp (hmf'.2.2.2.1 x hx (tangentIdx mu)) K
    have hsum_deriv :
        fderiv ℝ (fun y ↦ ∑ mu : Fin 4, theta y b mu * e y (tangentIdx mu) K) x =
          ∑ mu : Fin 4, fderiv ℝ (fun y ↦ theta y b mu * e y (tangentIdx mu) K) x :=
      fderiv_fun_sum fun mu _ ↦ (htheta b mu).mul (hd_e mu)
    rw [hev.fderiv_eq, hsum_deriv]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ mu : Fin 4,
        fderiv ℝ (fun y ↦ theta y b mu * e y (tangentIdx mu) K) x (Pi.single a 1) =
          fderiv ℝ (fun y ↦ theta y b mu) x (Pi.single a 1) * e x (tangentIdx mu) K +
          theta x b mu * ∑ J : Fin 10,
            fullConnection omega H A x a (tangentIdx mu) J * e x J K := by
      intro mu
      rw [fderiv_fun_mul (htheta b mu) (hd_e mu)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hcomp : fderiv ℝ (fun y ↦ e y (tangentIdx mu) K) x (Pi.single a 1) =
          (fderiv ℝ (fun y ↦ e y (tangentIdx mu)) x (Pi.single a 1)) K := by
        rw [fderiv_pi (differentiableAt_pi.mp (hmf'.2.2.2.1 x hx (tangentIdx mu)))]; rfl
      rw [hcomp, hmf'.2.2.2.2 x hx a (tangentIdx mu), Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, sum_fin10_split, mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib (s := Finset.univ)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun mu nu ↦ theta x b mu *
          (fullConnection omega H A x a (tangentIdx mu) (tangentIdx nu) *
            e x (tangentIdx nu) K)),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun mu i ↦ theta x b mu *
          (fullConnection omega H A x a (tangentIdx mu) (normalIdx i) *
            e x (normalIdx i) K)),
      ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun nu _ ↦ ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul, ← add_mul]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul]
  let cTang : Fin 4 → ℝ := fun nu ↦
    (fderiv ℝ (fun y ↦ theta y beta nu) x (Pi.single alpha 1) -
      fderiv ℝ (fun y ↦ theta y alpha nu) x (Pi.single beta 1)) +
    ∑ mu : Fin 4,
      (theta x beta mu * fullConnection omega H A x alpha (tangentIdx mu) (tangentIdx nu) -
       theta x alpha mu * fullConnection omega H A x beta (tangentIdx mu) (tangentIdx nu))
  let cNorm : Fin 6 → ℝ := fun i ↦
    ∑ mu : Fin 4, eta (tangentIdx mu) *
      (theta x beta mu * H x alpha mu i - theta x alpha mu * H x beta mu i)
  let c : Fin 10 → ℝ := fun J ↦
    if hJ : (J : ℕ) < 4 then cTang ⟨J, hJ⟩ else cNorm ⟨J - 4, by omega⟩
  have hc_tan : ∀ nu : Fin 4, c (tangentIdx nu) = cTang nu := fun nu ↦ by
    have ht : (tangentIdx nu : ℕ) < 4 := by simp [tangentIdx_val, nu.isLt]
    simp only [c, ht, ↓reduceDIte]
    congr 1; exact Fin.ext (tangentIdx_val nu)
  have hc_norm : ∀ i : Fin 6, c (normalIdx i) = cNorm i := fun i ↦ by
    have hn : ¬((normalIdx i : ℕ) < 4) := by simp [normalIdx_val]
    have hi : (normalIdx i : ℕ) - 4 = i := by simp [normalIdx_val]
    simp only [c, hn, ↓reduceDIte]
    congr 1; exact Fin.ext hi
  have hsum_zero : ∑ J : Fin 10, c J • e x J = 0 := by
    ext K
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [sum_fin10_split]
    simp_rw [hc_tan, hc_norm]
    have hqK : ContDiffAt ℝ 2 (fun y ↦ q y K) x := contDiffAt_pi.mp hq K
    have hsymm := fderiv_fderiv_apply_symm hqK (Pi.single alpha 1) (Pi.single beta 1)
    have hsub := sub_eq_zero.mpr hsymm.symm
    rw [hmix alpha beta K, hmix beta alpha K] at hsub
    have hdiff_split :
        (∑ nu : Fin 4,
          ((fderiv ℝ (fun y ↦ theta y beta nu) x (Pi.single alpha 1) +
            ∑ mu : Fin 4, theta x beta mu *
              fullConnection omega H A x alpha (tangentIdx mu) (tangentIdx nu)) *
            e x (tangentIdx nu) K) +
         ∑ i : Fin 6,
          (∑ mu : Fin 4, theta x beta mu *
            fullConnection omega H A x alpha (tangentIdx mu) (normalIdx i)) *
            e x (normalIdx i) K) -
        (∑ nu : Fin 4,
          ((fderiv ℝ (fun y ↦ theta y alpha nu) x (Pi.single beta 1) +
            ∑ mu : Fin 4, theta x alpha mu *
              fullConnection omega H A x beta (tangentIdx mu) (tangentIdx nu)) *
            e x (tangentIdx nu) K) +
         ∑ i : Fin 6,
          (∑ mu : Fin 4, theta x alpha mu *
            fullConnection omega H A x beta (tangentIdx mu) (normalIdx i)) *
            e x (normalIdx i) K) =
        ∑ nu : Fin 4, cTang nu * e x (tangentIdx nu) K +
        ∑ i : Fin 6, cNorm i * e x (normalIdx i) K := by
      have hswap4 : ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) :=
        fun _ _ _ _ ↦ by ring
      rw [hswap4, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun nu _ ↦ ?_
        rw [← sub_mul]
        congr 1
        simp only [cTang, Finset.sum_sub_distrib]
        ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sub_mul]
        congr 1
        simp only [cNorm, fullConnection_tangent_normal, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun mu _ ↦ by ring
    exact hdiff_split.symm.trans hsub
  have hc0 := eq_zero_of_sum_smul_orthonormal (hmf'.1 x hx) hsum_zero
  exact ⟨fun nu ↦ (hc_tan nu).symm.trans (hc0 (tangentIdx nu)),
    fun i ↦ (hc_norm i).symm.trans (hc0 (normalIdx i))⟩

/-! ### Ambient Curvature Vanishing and Gauss–Codazzi–Ricci Equations -/

/-- Vanishing of the ambient connection curvature 2-form
$\Omega_I{}^J = \partial_\alpha \omega_{\beta I}{}^J - \partial_\beta \omega_{\alpha I}{}^J -
\sum_{K=0}^9 (\omega_{\alpha I}{}^K \omega_{\beta K}{}^J - \omega_{\beta I}{}^K
\omega_{\alpha K}{}^J) = 0$ from $\partial_\alpha \partial_\beta \mathbf{e}_I =
\partial_\beta \partial_\alpha \mathbf{e}_I$. -/
theorem isMovingFrame_curvature_eq_zero
    {U : Set (Fin 4 → ℝ)} {q : (Fin 4 → ℝ) → (Fin 10 → ℝ)}
    {e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ)}
    {theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) (hmf : IsMovingFrame U q e theta omega H A)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (alpha beta : Fin 4)
    (hdiff_omega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x)
    (hdiff_H : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x)
    (hdiff_A : ∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x)
    (he : ∀ I : Fin 10, ContDiffAt ℝ 2 (fun y ↦ e y I) x)
    (I J : Fin 10) :
    fderiv ℝ (fun y ↦ fullConnection omega H A y beta I J) x (Pi.single alpha 1) -
      fderiv ℝ (fun y ↦ fullConnection omega H A y alpha I J) x (Pi.single beta 1) -
      ∑ K : Fin 10,
        (fullConnection omega H A x alpha I K * fullConnection omega H A x beta K J -
         fullConnection omega H A x beta I K * fullConnection omega H A x alpha K J) = 0 := by
  have hmf' := (isMovingFrame_iff U q e theta omega H A).mp hmf
  have hmix : ∀ a b : Fin 4,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ e z I) y (Pi.single b 1)) x (Pi.single a 1) =
        ∑ L : Fin 10,
          (fderiv ℝ (fun y ↦ fullConnection omega H A y b I L) x (Pi.single a 1) +
            ∑ K : Fin 10,
              fullConnection omega H A x b I K * fullConnection omega H A x a K L) • e x L := by
    intro a b
    have hev : (fun y ↦ fderiv ℝ (fun z ↦ e z I) y (Pi.single b 1)) =ᶠ[nhds x]
        (fun y ↦ ∑ K : Fin 10, fullConnection omega H A y b I K • e y K) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hmf'.2.2.2.2 y hy b I
    have hd_C : ∀ K : Fin 10,
        DifferentiableAt ℝ (fun y ↦ fullConnection omega H A y b I K) x :=
      fun K ↦ differentiableAt_fullConnection hdiff_omega hdiff_H hdiff_A b I K
    have hsum_deriv :
        fderiv ℝ (fun y ↦ ∑ K : Fin 10, fullConnection omega H A y b I K • e y K) x =
          ∑ K : Fin 10, fderiv ℝ (fun y ↦ fullConnection omega H A y b I K • e y K) x :=
      fderiv_fun_sum fun K _ ↦ (hd_C K).smul (hmf'.2.2.2.1 x hx K)
    rw [hev.fderiv_eq, hsum_deriv]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hterm : ∀ K : Fin 10,
        fderiv ℝ (fun y ↦ fullConnection omega H A y b I K • e y K) x (Pi.single a 1) =
          (fderiv ℝ (fun y ↦ fullConnection omega H A y b I K) x (Pi.single a 1)) • e x K +
          ∑ L : Fin 10,
            (fullConnection omega H A x b I K * fullConnection omega H A x a K L) • e x L := by
      intro K
      rw [fderiv_fun_smul (hd_C K) (hmf'.2.2.2.1 x hx K)]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      rw [hmf'.2.2.2.2 x hx a K, Finset.smul_sum]
      simp_rw [smul_smul]
      rw [add_comm]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun L _ ↦ by rw [← Finset.sum_smul, ← add_smul]
  have hsymm := fderiv_fderiv_apply_symm (he I) (Pi.single alpha 1) (Pi.single beta 1)
  have hsub := sub_eq_zero.mpr hsymm.symm
  rw [hmix alpha beta, hmix beta alpha, ← Finset.sum_sub_distrib] at hsub
  have hclean : ∑ L : Fin 10,
      (fderiv ℝ (fun y ↦ fullConnection omega H A y beta I L) x (Pi.single alpha 1) -
        fderiv ℝ (fun y ↦ fullConnection omega H A y alpha I L) x (Pi.single beta 1) -
        ∑ K : Fin 10,
          (fullConnection omega H A x alpha I K * fullConnection omega H A x beta K L -
           fullConnection omega H A x beta I K * fullConnection omega H A x alpha K L)) •
        e x L = 0 := by
    rw [← hsub]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [← sub_smul]
    congr 1
    simp only [Finset.sum_sub_distrib]
    ring
  exact eq_zero_of_sum_smul_orthonormal (hmf'.1 x hx) hclean J

/-- Gauss, Codazzi, and Ricci equations simultaneously derived from Cartan's moving frame
equations and second-order mixed-partial symmetry of $\mathbf{e}_I$. -/
theorem isMovingFrame_gauss_codazzi_ricci
    {U : Set (Fin 4 → ℝ)} {q : (Fin 4 → ℝ) → (Fin 10 → ℝ)}
    {e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ)}
    {theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) (hmf : IsMovingFrame U q e theta omega H A)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (alpha beta : Fin 4)
    (hdiff_omega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x)
    (hdiff_H : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x)
    (hdiff_A : ∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x)
    (he : ∀ I : Fin 10, ContDiffAt ℝ 2 (fun y ↦ e y I) x) :
    (∀ mu nu : Fin 4, gaussResidual omega H x alpha beta mu nu = 0) ∧
    (∀ (mu : Fin 4) (j : Fin 6), codazziResidual omega H A x alpha beta mu j = 0) ∧
    (∀ i j : Fin 6, ricciResidual H A x alpha beta i j = 0) := by
  have hcurv := isMovingFrame_curvature_eq_zero hU hmf hx alpha beta
    hdiff_omega hdiff_H hdiff_A he
  refine ⟨fun mu nu ↦ ?_, fun mu j ↦ ?_, fun i j ↦ ?_⟩
  · have h := hcurv (tangentIdx mu) (tangentIdx nu)
    simp only [fullConnection_tangent_tangent,
      fderiv_const_mul (hdiff_omega alpha mu nu) (eta (tangentIdx mu)),
      fderiv_const_mul (hdiff_omega beta mu nu) (eta (tangentIdx mu)),
      smul_apply, smul_eq_mul, sum_fin10_split,
      fullConnection_tangent_normal, fullConnection_normal_tangent] at h
    have hs1 : (∑ sigma : Fin 4,
        (eta (tangentIdx mu) * omega x alpha mu sigma *
          (eta (tangentIdx sigma) * omega x beta sigma nu) -
         eta (tangentIdx mu) * omega x beta mu sigma *
          (eta (tangentIdx sigma) * omega x alpha sigma nu))) =
        eta (tangentIdx mu) * ∑ sigma : Fin 4, eta (tangentIdx sigma) *
          (omega x alpha mu sigma * omega x beta sigma nu -
           omega x beta mu sigma * omega x alpha sigma nu) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : (∑ i : Fin 6,
        (eta (tangentIdx mu) * H x alpha mu i * (-H x beta nu i) -
         eta (tangentIdx mu) * H x beta mu i * (-H x alpha nu i))) =
        -(eta (tangentIdx mu) * ∑ i : Fin 6,
          (H x alpha mu i * H x beta nu i - H x beta mu i * H x alpha nu i)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs1, hs2] at h
    have hmul : eta (tangentIdx mu) * gaussResidual omega H x alpha beta mu nu = 0 := by
      rw [gaussResidual_def, intrinsicCurvature_def]
      linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (eta_ne_zero _)
  · have h := hcurv (tangentIdx mu) (normalIdx j)
    simp only [fullConnection_tangent_normal,
      fderiv_const_mul (hdiff_H alpha mu j) (eta (tangentIdx mu)),
      fderiv_const_mul (hdiff_H beta mu j) (eta (tangentIdx mu)),
      smul_apply, smul_eq_mul, sum_fin10_split,
      fullConnection_tangent_tangent, fullConnection_normal_normal] at h
    have hs1 : (∑ sigma : Fin 4,
        (eta (tangentIdx mu) * omega x alpha mu sigma *
          (eta (tangentIdx sigma) * H x beta sigma j) -
         eta (tangentIdx mu) * omega x beta mu sigma *
          (eta (tangentIdx sigma) * H x alpha sigma j))) =
        eta (tangentIdx mu) * ∑ sigma : Fin 4, eta (tangentIdx sigma) *
          (omega x alpha mu sigma * H x beta sigma j -
           omega x beta mu sigma * H x alpha sigma j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : (∑ k : Fin 6,
        (eta (tangentIdx mu) * H x alpha mu k * A x beta k j -
         eta (tangentIdx mu) * H x beta mu k * A x alpha k j)) =
        eta (tangentIdx mu) * ∑ k : Fin 6,
          (H x alpha mu k * A x beta k j - H x beta mu k * A x alpha k j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs1, hs2] at h
    have hmul : eta (tangentIdx mu) * codazziResidual omega H A x alpha beta mu j = 0 := by
      rw [codazziResidual_def]
      linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (eta_ne_zero _)
  · have h := hcurv (normalIdx i) (normalIdx j)
    simp only [fullConnection_normal_normal, sum_fin10_split,
      fullConnection_normal_tangent, fullConnection_tangent_normal] at h
    have hs1 : (∑ mu : Fin 4,
        ((-H x alpha mu i) * (eta (tangentIdx mu) * H x beta mu j) -
         (-H x beta mu i) * (eta (tangentIdx mu) * H x alpha mu j))) =
        -(∑ mu : Fin 4, eta (tangentIdx mu) *
          (H x alpha mu i * H x beta mu j - H x beta mu i * H x alpha mu j)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs1] at h
    rw [ricciResidual_def, normalCurvature_def]
    linear_combination h

/-- Gauss equation derived directly from Cartan's moving frame equations. -/
theorem isMovingFrame_gauss
    {U : Set (Fin 4 → ℝ)} {q : (Fin 4 → ℝ) → (Fin 10 → ℝ)}
    {e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ)}
    {theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) (hmf : IsMovingFrame U q e theta omega H A)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (alpha beta : Fin 4)
    (hdiff_omega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x)
    (hdiff_H : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x)
    (hdiff_A : ∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x)
    (he : ∀ I : Fin 10, ContDiffAt ℝ 2 (fun y ↦ e y I) x)
    (mu nu : Fin 4) : gaussResidual omega H x alpha beta mu nu = 0 :=
  (isMovingFrame_gauss_codazzi_ricci hU hmf hx alpha beta
    hdiff_omega hdiff_H hdiff_A he).1 mu nu

/-- Codazzi equation derived directly from Cartan's moving frame equations. -/
theorem isMovingFrame_codazzi
    {U : Set (Fin 4 → ℝ)} {q : (Fin 4 → ℝ) → (Fin 10 → ℝ)}
    {e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ)}
    {theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) (hmf : IsMovingFrame U q e theta omega H A)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (alpha beta : Fin 4)
    (hdiff_omega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x)
    (hdiff_H : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x)
    (hdiff_A : ∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x)
    (he : ∀ I : Fin 10, ContDiffAt ℝ 2 (fun y ↦ e y I) x)
    (mu : Fin 4) (j : Fin 6) : codazziResidual omega H A x alpha beta mu j = 0 :=
  (isMovingFrame_gauss_codazzi_ricci hU hmf hx alpha beta
    hdiff_omega hdiff_H hdiff_A he).2.1 mu j

/-- Ricci equation derived directly from Cartan's moving frame equations. -/
theorem isMovingFrame_ricci
    {U : Set (Fin 4 → ℝ)} {q : (Fin 4 → ℝ) → (Fin 10 → ℝ)}
    {e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ)}
    {theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) (hmf : IsMovingFrame U q e theta omega H A)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (alpha beta : Fin 4)
    (hdiff_omega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x)
    (hdiff_H : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x)
    (hdiff_A : ∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x)
    (he : ∀ I : Fin 10, ContDiffAt ℝ 2 (fun y ↦ e y I) x)
    (i j : Fin 6) : ricciResidual H A x alpha beta i j = 0 :=
  (isMovingFrame_gauss_codazzi_ricci hU hmf hx alpha beta
    hdiff_omega hdiff_H hdiff_A he).2.2 i j

/-! ### Unconditional Curved Non-Vacuity Witness -/

private lemma contDiffAt_coord (k : Fin 4) (x : Fin 4 → ℝ) :
    ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ y k) x :=
  (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) k).contDiffAt

private lemma contDiffAt_one_add_spatialRadiusSq (x : Fin 4 → ℝ) :
    ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ 1 + spatialRadiusSq y) x := by
  simp_rw [spatialRadiusSq_def]
  exact contDiffAt_const.add
    ((((contDiffAt_coord 1 x).pow 2).add ((contDiffAt_coord 2 x).pow 2)).add
      ((contDiffAt_coord 3 x).pow 2))

private lemma contDiffAt_inv_denom (x : Fin 4 → ℝ) :
    ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ 1 / (1 + spatialRadiusSq y)) x :=
  contDiffAt_const.div (contDiffAt_one_add_spatialRadiusSq x)
    (one_add_spatialRadiusSq_ne_zero x)

private lemma contDiffAt_coord_div_denom (k : Fin 4) (x : Fin 4 → ℝ) :
    ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ y k / (1 + spatialRadiusSq y)) x :=
  (contDiffAt_coord k x).div (contDiffAt_one_add_spatialRadiusSq x)
    (one_add_spatialRadiusSq_ne_zero x)

private lemma contDiffAt_coord_mul_div_denom (j k : Fin 4) (x : Fin 4 → ℝ) :
    ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ -(2 * y j * y k) / (1 + spatialRadiusSq y)) x :=
  (((contDiffAt_const.mul (contDiffAt_coord j x)).mul
    (contDiffAt_coord k x)).neg).div
    (contDiffAt_one_add_spatialRadiusSq x) (one_add_spatialRadiusSq_ne_zero x)

private lemma contDiffAt_sphereFrameVec_diag (a b c : Fin 4) (x : Fin 4 → ℝ) :
    ContDiffAt ℝ 2
      (fun y : Fin 4 → ℝ ↦ (1 - y a ^ 2 + y b ^ 2 + y c ^ 2) / (1 + spatialRadiusSq y)) x :=
  (((contDiffAt_const.sub ((contDiffAt_coord a x).pow 2)).add
    ((contDiffAt_coord b x).pow 2)).add
    ((contDiffAt_coord c x).pow 2)).div
    (contDiffAt_one_add_spatialRadiusSq x) (one_add_spatialRadiusSq_ne_zero x)

private lemma contDiffAt_sphereFrameVec (x : Fin 4 → ℝ) (I : Fin 10) :
    ContDiffAt ℝ 2 (fun y ↦ sphereFrameVec y I) x := by
  have hconst_row : ∀ {J : Fin 10}, J ≠ 1 → J ≠ 2 → J ≠ 3 → J ≠ 5 →
      ContDiffAt ℝ 2 (fun y ↦ sphereFrameVec y J) x := by
    intro J h1 h2 h3 h5
    have hfn : (fun y ↦ sphereFrameVec y J) = fun _ ↦ Pi.single J (1 : ℝ) := by
      ext y; fin_cases J <;> simp_all [sphereFrameVec_def]
    rw [hfn]; exact contDiffAt_const
  have hrow123 : ∀ {J : Fin 10} {a b c : Fin 4},
      (J = 1 ∧ a = 1 ∧ b = 2 ∧ c = 3) ∨ (J = 2 ∧ a = 2 ∧ b = 1 ∧ c = 3) ∨
        (J = 3 ∧ a = 3 ∧ b = 1 ∧ c = 2) →
      ContDiffAt ℝ 2 (fun y ↦ sphereFrameVec y J) x := by
    intro J a b c hJ
    have h5col : ContDiffAt ℝ 2
        (fun y : Fin 4 → ℝ ↦ -(2 * y a) / (1 + spatialRadiusSq y)) x :=
      ((contDiffAt_coord_div_denom a x).const_smul (-2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by ring)
    refine contDiffAt_pi.mpr fun K ↦ ?_
    have hswap1 : ∀ y : Fin 4 → ℝ, (1 + y 1 ^ 2 - y 2 ^ 2 + y 3 ^ 2) =
        (1 - y 2 ^ 2 + y 1 ^ 2 + y 3 ^ 2) := fun _ ↦ by ring
    have hswap2 : ∀ y : Fin 4 → ℝ, (1 + y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2) =
        (1 - y 3 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := fun _ ↦ by ring
    have hf5 : (⟨5, by decide⟩ : Fin 10) = 5 := rfl
    rcases hJ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      { fin_cases K <;> simp only [Fin.isValue, hf5, sphereFrameVec_def, hswap1, hswap2]
        all_goals
          first
          | exact contDiffAt_const
          | exact contDiffAt_sphereFrameVec_diag _ _ _ x
          | exact contDiffAt_coord_mul_div_denom _ _ x
          | exact h5col }
  have hrow5_pos : ∀ k : Fin 4,
      ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ (2 * y k) / (1 + spatialRadiusSq y)) x := fun k ↦
    ((contDiffAt_coord_div_denom k x).const_smul (2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hf5 : (⟨5, by decide⟩ : Fin 10) = 5 := rfl
  fin_cases I
  · exact hconst_row (by decide) (by decide) (by decide) (by decide)
  · exact hrow123 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  · exact hrow123 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  · exact hrow123 (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  · exact hconst_row (by decide) (by decide) (by decide) (by decide)
  · refine contDiffAt_pi.mpr fun K ↦ ?_
    fin_cases K <;> simp only [Fin.isValue, hf5, sphereFrameVec_def]
    · exact contDiffAt_const
    · exact hrow5_pos 1
    · exact hrow5_pos 2
    · exact hrow5_pos 3
    · exact contDiffAt_const
    · exact (((contDiffAt_inv_denom x).const_smul (2 : ℝ)).sub
        (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by ring)
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
  · exact hconst_row (by decide) (by decide) (by decide) (by decide)
  · exact hconst_row (by decide) (by decide) (by decide) (by decide)
  · exact hconst_row (by decide) (by decide) (by decide) (by decide)
  · exact hconst_row (by decide) (by decide) (by decide) (by decide)

/-- Non-degenerate unconditional witness from the $S^3 \times \mathbb{R}$ isometric immersion:
every hypothesis of `isMovingFrame_inducedMetric`, `isMovingFrame_connection_antisymm`,
`isMovingFrame_first_structure`, and `isMovingFrame_gauss_codazzi_ricci` is jointly satisfied on
the open domain `Set.univ` at $x = (0,1,0,0)$ with non-zero connection, extrinsic curvature, and
intrinsic curvature. -/
theorem movingFrameTheory_sphere_witness :
    ∃ (U : Set (Fin 4 → ℝ)) (q : (Fin 4 → ℝ) → (Fin 10 → ℝ))
      (e : (Fin 4 → ℝ) → Fin 10 → (Fin 10 → ℝ))
      (theta : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
      (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
      (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
      (x : Fin 4 → ℝ),
      IsOpen U ∧ x ∈ U ∧ IsMovingFrame U q e theta omega H A ∧
      (∀ gamma mu, DifferentiableAt ℝ (fun y ↦ theta y gamma mu) x) ∧
      ContDiffAt ℝ 2 q x ∧
      (∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x) ∧
      (∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x) ∧
      (∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x) ∧
      (∀ I : Fin 10, ContDiffAt ℝ 2 (fun y ↦ e y I) x) ∧
      omega x 2 2 1 ≠ 0 ∧ H x 1 1 1 ≠ 0 ∧ intrinsicCurvature omega x 1 2 1 2 ≠ 0 ∧
      (∀ alpha beta mu nu : Fin 4, gaussResidual omega H x alpha beta mu nu = 0) ∧
      (∀ alpha beta mu : Fin 4, ∀ j : Fin 6, codazziResidual omega H A x alpha beta mu j = 0) ∧
      (∀ alpha beta : Fin 4, ∀ i j : Fin 6, ricciResidual H A x alpha beta i j = 0) := by
  let x : Fin 4 → ℝ := Pi.single 1 1
  have htheta : ∀ gamma mu, DifferentiableAt ℝ (fun y ↦ sphereVielbein y gamma mu) x := by
    intro gamma mu
    by_cases hgm : gamma = mu
    · subst hgm
      by_cases hg0 : gamma = 0
      · have hfn : (fun y ↦ sphereVielbein y gamma gamma) = fun _ ↦ 1 :=
          funext fun y ↦ by simp [sphereVielbein_def, hg0]
        rw [hfn]; exact differentiableAt_const 1
      · have hfn : (fun y ↦ sphereVielbein y gamma gamma) =
            fun y ↦ 1 / (1 + spatialRadiusSq y) :=
          funext fun y ↦ by simp [sphereVielbein_def, hg0]
        rw [hfn]; exact hasPartialDerivs_inv_denom.differentiableAt x
    · have hfn : (fun y ↦ sphereVielbein y gamma mu) = fun _ ↦ 0 :=
        funext fun y ↦ by simp [sphereVielbein_def, hgm]
      rw [hfn]; exact differentiableAt_const 0
  have hq : ContDiffAt ℝ 2 sphereImmersion x := by
    refine contDiffAt_pi.mpr fun K ↦ ?_
    fin_cases K <;> simp only [sphereImmersion_def, Fin.isValue]
    · exact contDiffAt_coord 0 x
    · exact contDiffAt_coord_div_denom 1 x
    · exact contDiffAt_coord_div_denom 2 x
    · exact contDiffAt_coord_div_denom 3 x
    · exact contDiffAt_const
    · exact contDiffAt_inv_denom x
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
  have homega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ sphereConnection y gamma mu nu) x := by
    intro gamma mu nu
    by_cases h0 : gamma = 0 ∨ mu = 0 ∨ nu = 0
    · have hfn : (fun y ↦ sphereConnection y gamma mu nu) = fun _ ↦ 0 :=
        funext fun y ↦ by simp [sphereConnection_def, h0]
      rw [hfn]; exact differentiableAt_const 0
    · let c1 : ℝ := if gamma = mu then 2 else 0
      let c2 : ℝ := if gamma = nu then 2 else 0
      have hfn : (fun y ↦ sphereConnection y gamma mu nu) = fun y ↦
          c1 * (y nu / (1 + spatialRadiusSq y)) - c2 * (y mu / (1 + spatialRadiusSq y)) :=
        funext fun y ↦ by
          simp only [sphereConnection_def, h0, ↓reduceIte, c1, c2]
          split_ifs <;> ring
      rw [hfn]
      exact ((hasPartialDerivs_coord_div_denom nu).differentiableAt x |>.const_mul c1).sub
        ((hasPartialDerivs_coord_div_denom mu).differentiableAt x |>.const_mul c2)
  have hH : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ sphereExtrinsic y gamma mu i) x := by
    intro gamma mu i
    by_cases hcond : i = 1 ∧ gamma = mu ∧ gamma ≠ 0
    · rcases hcond with ⟨rfl, rfl, hg0⟩
      have hfn : (fun y ↦ sphereExtrinsic y gamma gamma 1) =
          fun y ↦ (-2 : ℝ) * (1 / (1 + spatialRadiusSq y)) :=
        funext fun y ↦ by simp [sphereExtrinsic_def, hg0]; ring
      rw [hfn]; exact (hasPartialDerivs_inv_denom.differentiableAt x).const_mul (-2)
    · have hfn : (fun y ↦ sphereExtrinsic y gamma mu i) = fun _ ↦ 0 :=
        funext fun y ↦ by simp [sphereExtrinsic_def, hcond]
      rw [hfn]; exact differentiableAt_const 0
  have hA : ∀ (gamma : Fin 4) (i j : Fin 6),
      DifferentiableAt ℝ (fun y ↦ (0 : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ) y gamma i j) x :=
    fun _ _ _ ↦ differentiableAt_const 0
  have he : ∀ I : Fin 10, ContDiffAt ℝ 2 (fun y ↦ deformedFrame sphereSpinField y I) x := by
    intro I
    have hfn : (fun y ↦ deformedFrame sphereSpinField y I) = fun y ↦ sphereFrameVec y I :=
      funext fun y ↦ deformedFrame_sphereSpinField y I
    rw [hfn]
    exact contDiffAt_sphereFrameVec x I
  have hgcr : ∀ alpha beta : Fin 4,
      (∀ mu nu : Fin 4, gaussResidual sphereConnection sphereExtrinsic x alpha beta mu nu = 0) ∧
      (∀ (mu : Fin 4) (j : Fin 6),
        codazziResidual sphereConnection sphereExtrinsic 0 x alpha beta mu j = 0) ∧
      (∀ i j : Fin 6, ricciResidual sphereExtrinsic 0 x alpha beta i j = 0) :=
    fun alpha beta ↦ isMovingFrame_gauss_codazzi_ricci isOpen_univ
      isMovingFrame_sphereImmersion (Set.mem_univ x) alpha beta homega hH hA he
  refine ⟨Set.univ, sphereImmersion, deformedFrame sphereSpinField, sphereVielbein,
    sphereConnection, sphereExtrinsic, 0, x, isOpen_univ, Set.mem_univ x,
    isMovingFrame_sphereImmersion, htheta, hq, homega, hH, hA, he, ?_, ?_, ?_,
    fun alpha beta ↦ (hgcr alpha beta).1, fun alpha beta ↦ (hgcr alpha beta).2.1,
    fun alpha beta ↦ (hgcr alpha beta).2.2⟩
  · have hr : spatialRadiusSq x = 1 := by simp [spatialRadiusSq_def, x]
    simp [sphereConnection_def, hr, x]
  · have hr : spatialRadiusSq x = 1 := by simp [spatialRadiusSq_def, x]
    simp [sphereExtrinsic_def, hr]
  · rw [sphere_intrinsicCurvature_12]
    have hr : spatialRadiusSq x = 1 := by simp [spatialRadiusSq_def, x]
    rw [hr]; norm_num

end

end Papers.arxiv_2406_12855
