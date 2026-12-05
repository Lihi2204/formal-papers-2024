module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Stasenko, Alexander N. Kirdin,
   "Preservation of dissipativity in dimensionality reduction", arXiv:2410.11889,
   https://arxiv.org/abs/2410.11889. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2410_11889.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Quadratic Lyapunov Systems and Extension of Dissipative Vector Fields

This module formalizes Sections 3.1 and 3.2 of Stasenko and Kirdin (`arXiv:2410.11889`):

## Main declarations

* `quadraticLyapunov`, `quadraticLyapunov_stronglyConvex`: quadratic Lyapunov functions
  $H(x) = \langle x, G x \rangle$ induced by a symmetric positive-definite linear operator $G$.
* `quadraticLyapunov_dissipative_iff_adjoint`: equivalence between linear dissipativity
  $\langle Q x, G x \rangle \le 0$ (`\eqref{DissLin}`) and negative semi-definiteness of
  $Q^* G + G Q$.
* `linear_projector_preserves_dissipativity_iff`: Theorem `\ref{Theor:Linear}`, proving that a
  linear projector $\mathcal{P} : E \to M$ preserves dissipativity for every dissipative linear
  vector field if and only if $\mathcal{P}$ is orthogonal in the Shahshahani inner product.
* `extend_dissipative_vectorField`: Theorem `\ref{TheorExtens}`, extending a locally dissipative
  $C^1$ vector field from a neighborhood of a compact set $K \Subset U$ to a globally
  dissipative $C^1$ vector field on $U$.
* `extend_submanifold_dissipative_strict`, `extend_submanifold_dissipative_quadratic`,
  `extend_submanifold_dissipative_critical`: Proposition `\ref{ProposExtend}`, extending
  dissipative tangent vector fields defined locally on an immersed ansatz submanifold $M$ to
  globally dissipative vector fields on $U$.

## Source correspondence

* Section 3.1 (`\label{Theor:Linear}`), equation `\eqref{DissLin}`.
* Section 3.2 (`\label{TheorExtens}`, `\label{ProposExtend}`).
-/

@[expose] public section

open scoped Manifold Topology

namespace Papers.arxiv_2410_11889

section LinearCase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic Lyapunov function $H(x) = \langle x, G x \rangle$ on $E$. -/
def quadraticLyapunov (G : E →ₗ[ℝ] E) (x : E) : ℝ :=
  inner ℝ x (G x)

theorem quadraticLyapunov_def (G : E →ₗ[ℝ] E) (x : E) :
    quadraticLyapunov G x = inner ℝ x (G x) :=
  rfl

variable [FiniteDimensional ℝ E]

/-- First Fréchet derivative of $H(x) = \langle x, G x \rangle$ for symmetric $G$:
$D_x H(v) = 2 \langle x, G v \rangle$. -/
theorem fderiv_quadraticLyapunov {G : E →ₗ[ℝ] E} (hG_symm : G.IsSymmetric) (x v : E) :
    fderiv ℝ (quadraticLyapunov G) x v = 2 * inner ℝ x (G v) := by
  let GCL : E →L[ℝ] E := G.toContinuousLinearMap
  have h1 : HasFDerivAt (fun z ↦ z) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
  have h2 : HasFDerivAt GCL GCL x := GCL.hasFDerivAt
  have hfd := (HasFDerivAt.inner ℝ h1 h2).fderiv
  change fderiv ℝ (fun z ↦ inner ℝ z (GCL z)) x v = 2 * inner ℝ x (GCL v)
  rw [hfd]
  change inner ℝ x (G v) + inner ℝ v (G x) = 2 * inner ℝ x (G v)
  rw [← hG_symm v x, real_inner_comm (G v) x]
  ring

/-- Second Fréchet derivative of $H(x) = \langle x, G x \rangle$ for symmetric $G$:
$D^2_x H(y, z) = 2 \langle y, G z \rangle$. -/
theorem shahshahaniInner_quadraticLyapunov {G : E →ₗ[ℝ] E} (hG_symm : G.IsSymmetric) (x y z : E) :
    shahshahaniInner (quadraticLyapunov G) x y z = 2 * inner ℝ y (G z) := by
  let GCL : E →L[ℝ] E := G.toContinuousLinearMap
  let Φ : E →L[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := fun u ↦ (2 : ℝ) • ((InnerProductSpace.toDual ℝ E) (GCL u))
      map_add' := fun u₁ u₂ ↦ by simp
      map_smul' := fun r u ↦ by
        simp only [RingHom.id_apply]
        rw [map_smul, map_smul, smul_comm]
      cont := by fun_prop }
  have heq : (fun w ↦ fderiv ℝ (quadraticLyapunov G) w) = Φ := by
    ext w v
    rw [fderiv_quadraticLyapunov hG_symm w v]
    change 2 * inner ℝ w (G v) = 2 * inner ℝ (G w) v
    rw [hG_symm w v]
  rw [shahshahaniInner_def, heq, Φ.hasFDerivAt.fderiv]
  change 2 * inner ℝ (G y) z = 2 * inner ℝ y (G z)
  rw [hG_symm y z]

/-- A symmetric positive-definite operator $G$ defines a strongly convex $C^2$ Lyapunov
function $H(x) = \langle x, G x \rangle$ on all of $E$. -/
theorem quadraticLyapunov_stronglyConvex {G : E →ₗ[ℝ] E}
    (hG_symm : G.IsSymmetric) (hG_pos : ∀ y : E, y ≠ 0 → 0 < inner ℝ y (G y)) :
    StronglyConvexLyapunov Set.univ (quadraticLyapunov G) where
  isOpen := isOpen_univ
  convex := convex_univ
  contDiffOn := by
    let GCL : E →L[ℝ] E := G.toContinuousLinearMap
    exact (contDiff_id.inner ℝ GCL.contDiff).contDiffOn
  exists_coercivity := by
    by_cases hsub : Subsingleton E
    · refine ⟨1, zero_lt_one, fun x _ y ↦ ?_⟩
      have hy : y = 0 := Subsingleton.elim y 0
      subst hy; simp
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨u₀, u₁, hne⟩ := ‹Nontrivial E›
      have hv₀ : u₀ - u₁ ≠ 0 := sub_ne_zero.mpr hne
      let s : Set E := Metric.sphere 0 1
      have hs_comp : IsCompact s := isCompact_sphere 0 1
      have hs_ne : s.Nonempty := by
        refine ⟨‖u₀ - u₁‖⁻¹ • (u₀ - u₁), ?_⟩
        simp [s, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
      let φ : E → ℝ := fun y ↦ 2 * inner ℝ y (G y)
      let GCL : E →L[ℝ] E := G.toContinuousLinearMap
      have hφ_cont : Continuous φ :=
        continuous_const.mul (continuous_id.inner GCL.continuous)
      obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hs_comp.exists_isMinOn hs_ne hφ_cont.continuousOn
      have hy₀_ne : y₀ ≠ 0 := by
        intro h0
        simp [s, h0] at hy₀_mem
      refine ⟨φ y₀, mul_pos two_pos (hG_pos y₀ hy₀_ne), fun x _ y ↦ ?_⟩
      rw [← shahshahaniInner_def, shahshahaniInner_quadraticLyapunov hG_symm]
      by_cases hy : y = 0
      · subst hy; simp
      · have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        set u : E := ‖y‖⁻¹ • y
        have hu_mem : u ∈ s := by
          simp [s, u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hle : φ y₀ ≤ φ u := hy₀_min hu_mem
        have hφu : φ u = φ y / ‖y‖ ^ 2 := by
          dsimp [φ, u]
          rw [map_smul, inner_smul_left, inner_smul_right]
          simp only [RCLike.conj_to_real]
          field_simp [hnorm_pos.ne']
        rw [hφu, le_div_iff₀ (sq_pos_of_pos hnorm_pos)] at hle
        exact hle

/-- Equivalence of linear dissipativity conditions (`\eqref{DissLin}` and Eq. (3)):
$D_x H(Q x) \le 0 \iff \langle x, (Q^* G + G Q) x \rangle \le 0 \iff
  \langle Q x, G x \rangle \le 0$. -/
theorem quadraticLyapunov_dissipative_iff_adjoint {G : E →ₗ[ℝ] E}
    (hG_symm : G.IsSymmetric) (Q : E →ₗ[ℝ] E) :
    (∀ x : E, fderiv ℝ (quadraticLyapunov G) x (Q x) ≤ 0) ↔
      (∀ x : E, inner ℝ x ((Q.adjoint ∘ₗ G + G ∘ₗ Q) x) ≤ 0) := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h x
    rw [fderiv_quadraticLyapunov hG_symm x (Q x)] at hx
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_right,
      LinearMap.adjoint_inner_right]
    rw [← hG_symm (Q x) x]
    have hcomm : inner ℝ (G (Q x)) x = inner ℝ x (G (Q x)) := real_inner_comm _ _
    linarith
  · have hx := h x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_right,
      LinearMap.adjoint_inner_right] at hx
    rw [← hG_symm (Q x) x] at hx
    have hcomm : inner ℝ (G (Q x)) x = inner ℝ x (G (Q x)) := real_inner_comm _ _
    rw [fderiv_quadraticLyapunov hG_symm x (Q x)]
    linarith

/-- **Theorem 1 (`\label{Theor:Linear}`)**: A linear projector $\mathcal{P} : E \to M$
projects every linear vector field $Q x$ with quadratic Lyapunov function
$H(x) = \langle x, G x \rangle$ into a dissipative linear vector field on $M$ if and only if
$\mathcal{P}$ is self-adjoint in the Shahshahani inner product $\langle y, G z \rangle$
(equivalently, $\mathcal{P}$ is the Shahshahani orthogonal projector onto $M$). -/
theorem linear_projector_preserves_dissipativity_iff {G : E →ₗ[ℝ] E}
    (hG_symm : G.IsSymmetric) (hG_pos : ∀ y : E, y ≠ 0 → 0 < inner ℝ y (G y))
    (M : Submodule ℝ E) {P : E →ₗ[ℝ] E} (hP : IsLinearProjectorOnto M P) :
    (∀ Q : E →ₗ[ℝ] E, (∀ x : E, inner ℝ (Q x) (G x) ≤ 0) →
      ∀ x ∈ M, inner ℝ (P (Q x)) (G x) ≤ 0) ↔
      (∀ y z : E, inner ℝ (P y) (G z) = inner ℝ y (G (P z))) := by
  constructor
  · intro hpres
    have hker_orth : ∀ y : E, (∀ z ∈ M, inner ℝ y (G z) = 0) → P y = 0 := by
      intro y hyM
      by_contra hPy_ne
      set w : E := P y - (2 : ℝ) • y
      let A : E →ₗ[ℝ] E :=
        { toFun := fun x ↦ -(inner ℝ w (G x)) • w
          map_add' := fun x₁ x₂ ↦ by
            simp only [map_add, inner_add_right, neg_add_rev, add_smul]
            abel
          map_smul' := fun r x ↦ by
            simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_smul]
            ring_nf }
      have hA_diss : ∀ x : E, inner ℝ (A x) (G x) ≤ 0 := by
        intro x
        dsimp [A]
        rw [inner_smul_left, RCLike.conj_to_real]
        nlinarith [sq_nonneg (inner ℝ w (G x))]
      have hPA_at_Py : inner ℝ (P (A (P y))) (G (P y)) = (inner ℝ (P y) (G (P y))) ^ 2 := by
        have hy_Py : inner ℝ y (G (P y)) = 0 := hyM (P y) (hP.apply_mem y)
        have hw_Py : inner ℝ w (G (P y)) = inner ℝ (P y) (G (P y)) := by
          dsimp [w]
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hy_Py, mul_zero, sub_zero]
        have hPw : P w = -P y := by
          dsimp [w]
          rw [map_sub, map_smul, hP.apply_idem y]
          module
        have hPA : P (A (P y)) = (inner ℝ (P y) (G (P y))) • P y := by
          dsimp [A]
          rw [map_smul, hw_Py, hPw, smul_neg, neg_smul, neg_neg]
        rw [hPA, inner_smul_left, RCLike.conj_to_real, sq]
      have hle := hpres A hA_diss (P y) (hP.apply_mem y)
      rw [hPA_at_Py] at hle
      have hpos : 0 < inner ℝ (P y) (G (P y)) := hG_pos (P y) hPy_ne
      nlinarith
    have hH := quadraticLyapunov_stronglyConvex hG_symm hG_pos
    have hproj_eq : P = shahshahaniOrthoProj hH (Set.mem_univ 0) M := by
      let Mperp : Submodule ℝ E := shahshahaniOrthoSubspace (quadraticLyapunov G) 0 M
      have hle : Mperp ≤ LinearMap.ker P := by
        intro y hy
        rw [LinearMap.mem_ker]
        apply hker_orth y
        intro z hz
        have h0 := hy z hz
        rw [shahshahaniInner_quadraticLyapunov hG_symm] at h0
        linarith
      have hcompl := isCompl_shahshahaniOrthoSubspace hH (Set.mem_univ 0) M
      have hfin1 : Module.finrank ℝ M + Module.finrank ℝ Mperp = Module.finrank ℝ E := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq M Mperp
        rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
        exact h.symm
      have hfin2 : Module.finrank ℝ M + Module.finrank ℝ (LinearMap.ker P) =
          Module.finrank ℝ E := by
        rw [← hP.1]
        exact LinearMap.finrank_range_add_finrank_ker P
      have heq_ker : Mperp = LinearMap.ker P :=
        Submodule.eq_of_le_of_finrank_eq hle (by omega)
      apply shahshahaniOrthoProj_unique hH (Set.mem_univ 0) M hP.apply_mem
      intro v z hz
      have hsub_ker : v - P v ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub, hP.apply_idem v, sub_self]
      rw [← heq_ker] at hsub_ker
      exact hsub_ker z hz
    intro y z
    have hsa := shahshahaniOrthoProj_isSelfAdjoint hH (Set.mem_univ 0) M y z
    rw [← hproj_eq, shahshahaniInner_quadraticLyapunov hG_symm,
      shahshahaniInner_quadraticLyapunov hG_symm] at hsa
    linarith
  · intro hself Q hQ_diss x hxM
    have hPx : P x = x := hP.apply_eq_self hxM
    calc
      inner ℝ (P (Q x)) (G x) = inner ℝ (Q x) (G (P x)) := hself (Q x) x
      _ = inner ℝ (Q x) (G x) := by rw [hPx]
      _ ≤ 0 := hQ_diss x

end LinearCase

section ExtensionTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth Urysohn cutoff lemma: for any compact set $K$ contained in an open set $V \subseteq E$,
there exists a smooth function $\varphi : E → \mathbb{R}$ with $0 \le \varphi \le 1$,
$\varphi = 1$ on $K$, and $\mathrm{tsupport}(\varphi) \subseteq V$. -/
theorem exists_smooth_cutoff_of_isCompact_subset_isOpen {K V : Set E}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧
      (∀ x ∈ K, φ x = 1) ∧ tsupport φ ⊆ V := by
  let U : Bool → Set E := fun b ↦ bif b then V else Kᶜ
  have hU_open : ∀ b, IsOpen (U b) := by
    intro b
    cases b
    · exact hK.isClosed.isOpen_compl
    · exact hV
  have hcover : (Set.univ : Set E) ⊆ ⋃ b, U b := by
    intro x _
    rw [Set.mem_iUnion]
    by_cases hx : x ∈ K
    · exact ⟨true, hKV hx⟩
    · exact ⟨false, hx⟩
  obtain ⟨ρ, hsub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, E)) isClosed_univ U hU_open hcover
  refine ⟨ρ true, ?_, fun x ↦ ρ.nonneg true x, fun x ↦ ρ.le_one true x, ?_, ?_⟩
  · exact contMDiff_iff_contDiff.mp (ρ true).contMDiff
  · intro x hx
    have hsum : ∑ᶠ b : Bool, ρ b x = 1 := ρ.sum_eq_one (Set.mem_univ x)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at hsum
    have hfalse : ρ false x = 0 := by
      by_contra hne
      have hmem : x ∈ tsupport (ρ false) := subset_tsupport _ (Function.mem_support.mpr hne)
      have hxKc : x ∈ Kᶜ := hsub false hmem
      exact hxKc hx
    linarith
  · exact hsub true

/-- **Theorem 2 (`\label{TheorExtens}`)**: If $K$ is a compact subset of an open neighborhood
$V \subseteq U$ and $Q_{\mathrm{loc}}$ is a $C^1$ dissipative vector field on $V$, then there
exists a globally dissipative $C^1$ vector field $Q^{\mathrm{ext}}$ on $U$ agreeing with
$Q_{\mathrm{loc}}$ on $K$. -/
theorem extend_dissipative_vectorField {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {K V : Set E}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) (hVU : V ⊆ U)
    {Q_loc : E → E} (hQ_diff : ContDiffOn ℝ 1 Q_loc V)
    (hQ_diss : IsDissipativeOn V H Q_loc) :
    ∃ Q_ext : E → E, ContDiffOn ℝ 1 Q_ext U ∧ IsDissipativeOn U H Q_ext ∧
      ∀ x ∈ K, Q_ext x = Q_loc x := by
  obtain ⟨φ, hφ_smooth, hφ₀, hφ₁, hφK, hφ_supp⟩ :=
    exists_smooth_cutoff_of_isCompact_subset_isOpen hK hV hKV
  have hφ_supp_U : tsupport φ ⊆ U := Set.Subset.trans hφ_supp hVU
  let W_grad : E → E := fun x ↦ -(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ H x)
  have hW_diff : ContDiffOn ℝ 1 W_grad U := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ H) U :=
      hH.contDiffOn.fderiv_of_isOpen hH.isOpen (by decide)
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      hfd).neg
  have hW_diss : IsDissipativeOn U H W_grad := neg_riesz_grad_isDissipativeOn U H
  let Q_ext : E → E := fun x ↦ φ x • Q_loc x + (1 - φ x) • W_grad x
  refine ⟨Q_ext, ?_, ?_, ?_⟩
  · intro x hxU
    by_cases hxs : x ∈ tsupport φ
    · have hxV : x ∈ V := hφ_supp hxs
      have hφ_c1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (by simp)
      have h1 : ContDiffWithinAt ℝ 1 (fun z ↦ φ z • Q_loc z) U x :=
        hφ_c1.contDiffAt.contDiffWithinAt.smul
          ((hQ_diff.contDiffAt (hV.mem_nhds hxV)).contDiffWithinAt)
      have h2 : ContDiffWithinAt ℝ 1 (fun z ↦ (1 - φ z) • W_grad z) U x :=
        (contDiffAt_const.sub hφ_c1.contDiffAt).contDiffWithinAt.smul (hW_diff x hxU)
      exact h1.add h2
    · have hnot : x ∉ tsupport φ := hxs
      rw [notMem_tsupport_iff_eventuallyEq] at hnot
      have hev : Q_ext =ᶠ[𝓝 x] W_grad := by
        filter_upwards [hnot] with z hz
        simp [Q_ext, hz]
      exact (hW_diff x hxU).congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
        (by simp [Q_ext, image_eq_zero_of_notMem_tsupport hxs])
  · intro x hxU
    by_cases hxs : x ∈ tsupport φ
    · have hxV : x ∈ V := hφ_supp hxs
      have hxU' : x ∈ U := hφ_supp_U hxs
      have h1 := hQ_diss x hxV
      have h2 := hW_diss x hxU'
      dsimp [Q_ext]
      simp only [map_add, map_smul, smul_eq_mul]
      exact add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (hφ₀ x) h1)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hφ₁ x)) h2)
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxs
      have hqx : Q_ext x = W_grad x := by simp [Q_ext, h0]
      rw [hqx]
      exact hW_diss x hxU
  · intro x hxK
    simp [Q_ext, hφK x hxK]

end ExtensionTheorems

section SubmanifoldExtension

variable {P E : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local tubular diffeomorphism around $p_0 \in B_m$ for a $C^2$ immersion chart
$F : B_m \to U$: $(p, v) \mapsto F(p) + v$ for $v \in (T_{F(p_0)} M)^\perp$. -/
theorem exists_tubular_chart {U : Set E} (F : ImmersedAnsatzChart (P := P) U)
    {p₀ : P} (hp₀ : p₀ ∈ F.domain) :
    ∃ eΦ : OpenPartialHomeomorph (P × (chartTangentSpace F p₀)ᗮ) E,
      (p₀, 0) ∈ eΦ.source ∧
      F.map p₀ ∈ eΦ.target ∧
      (∀ pv, eΦ pv = F.map pv.1 + (pv.2 : E)) ∧
      ContDiffAt ℝ 2 eΦ.symm (F.map p₀) := by
  let T₀ := chartTangentSpace F p₀
  let N₀ := T₀ᗮ
  let Φ : P × N₀ → E := fun pv ↦ F.map pv.1 + (pv.2 : E)
  let dΦ : (P × N₀) →L[ℝ] E :=
    (fderiv ℝ F.map p₀).comp (ContinuousLinearMap.fst ℝ P N₀) +
      N₀.subtypeL.comp (ContinuousLinearMap.snd ℝ P N₀)
  have hdΦ_at : HasFDerivAt Φ dΦ (p₀, 0) := by
    have hF_diff : DifferentiableAt ℝ F.map p₀ :=
      (F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp₀)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun pv : P × N₀ ↦ F.map pv.1)
        ((fderiv ℝ F.map p₀).comp (ContinuousLinearMap.fst ℝ P N₀)) (p₀, 0) :=
      hF_diff.hasFDerivAt.comp (p₀, 0) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun pv : P × N₀ ↦ (pv.2 : E))
        (N₀.subtypeL.comp (ContinuousLinearMap.snd ℝ P N₀)) (p₀, 0) :=
      N₀.subtypeL.hasFDerivAt.comp (p₀, 0) hasFDerivAt_snd
    exact h1.add h2
  have hdΦ_inj : Function.Injective dΦ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dp, dv⟩ h0
    have h0' : fderiv ℝ F.map p₀ dp + (dv : E) = 0 := by
      simpa [dΦ] using h0
    have hmemT : fderiv ℝ F.map p₀ dp ∈ T₀ := LinearMap.mem_range_self _ dp
    have hmemN : (dv : E) ∈ N₀ := dv.2
    have hdisj : Disjoint T₀ N₀ := by
      rw [Submodule.disjoint_def]
      intro z hzT hzN
      exact inner_self_eq_zero.mp (hzN z hzT)
    have hdv0 : (dv : E) = 0 := by
      have hneg : (dv : E) = -fderiv ℝ F.map p₀ dp := eq_neg_of_add_eq_zero_right h0'
      have hmem_both : (dv : E) ∈ T₀ ⊓ N₀ := ⟨hneg ▸ T₀.neg_mem hmemT, hmemN⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot] at hmem_both
    have hdp0 : dp = 0 := by
      apply F.immersion p₀ hp₀
      rw [map_zero]
      rw [hdv0, add_zero] at h0'
      exact h0'
    ext
    · exact hdp0
    · simpa using hdv0
  have hfin : Module.finrank ℝ (P × N₀) = Module.finrank ℝ E := by
    rw [Module.finrank_prod]
    have hT_fin : Module.finrank ℝ T₀ = Module.finrank ℝ P :=
      LinearMap.finrank_range_of_inj (F.immersion p₀ hp₀)
    rw [← hT_fin]
    exact Submodule.finrank_add_finrank_orthogonal T₀
  have hdΦ_bij : Function.Bijective dΦ.toLinearMap :=
    ⟨hdΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hdΦ_inj⟩
  let eL : (P × N₀) ≃L[ℝ] E :=
    { LinearEquiv.ofBijective dΦ.toLinearMap hdΦ_bij with
      continuous_toFun := dΦ.continuous
      continuous_invFun := (LinearEquiv.ofBijective dΦ.toLinearMap hdΦ_bij).symm.toLinearMap
        |>.continuous_of_finiteDimensional }
  have hΦ_c2 : ContDiffAt ℝ 2 Φ (p₀, 0) := by
    have hF_c2 : ContDiffAt ℝ 2 F.map p₀ :=
      F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp₀)
    exact (hF_c2.comp (p₀, 0) contDiffAt_fst).add
      (N₀.subtypeL.contDiff.contDiffAt.comp (p₀, 0) contDiffAt_snd)
  have hdΦ_eL : HasFDerivAt Φ (eL : (P × N₀) →L[ℝ] E) (p₀, 0) := hdΦ_at
  let eΦ := hΦ_c2.toOpenPartialHomeomorph Φ hdΦ_eL (by decide)
  have hsrc : (p₀, (0 : N₀)) ∈ eΦ.source :=
    hΦ_c2.mem_toOpenPartialHomeomorph_source hdΦ_eL (by decide)
  have htgt : F.map p₀ ∈ eΦ.target := by
    simpa [Φ] using hΦ_c2.image_mem_toOpenPartialHomeomorph_target hdΦ_eL (by decide)
  refine ⟨eΦ, hsrc, htgt, fun _ ↦ rfl, ?_⟩
  have hinv := hΦ_c2.to_localInverse hdΦ_eL (by decide)
  have hsymm_eq : eΦ.symm =ᶠ[𝓝 (F.map p₀)] hΦ_c2.localInverse hdΦ_eL (by decide) := by
    filter_upwards [eΦ.open_target.mem_nhds htgt] with y hy
    apply eΦ.injOn (eΦ.map_target hy)
    · exact (hΦ_c2.toOpenPartialHomeomorph Φ hdΦ_eL (by decide)).map_target hy
    · rw [eΦ.right_inv hy]
      exact ((hΦ_c2.toOpenPartialHomeomorph Φ hdΦ_eL (by decide)).right_inv hy).symm
  have hinv' : ContDiffAt ℝ 2 (hΦ_c2.localInverse hdΦ_eL (by decide)) (F.map p₀) := by
    simpa [Φ] using hinv
  exact hinv'.congr_of_eventuallyEq hsymm_eq

/-- **Proposition 1, Part 1 (`\label{ProposExtend}(1)`)**: If $Q_M(F(p)) = D_p F(\tilde{Q}(p))$ is a
$C^1$ tangent vector field on $M$ near $p_0 \in B_m$ satisfying strict dissipation
$D_{F(p_0)} H(Q_M(F(p_0))) < 0$, then there exist $\delta > 0$ and a globally $C^1$ dissipative
vector field $Q^{\mathrm{ext}}$ on $U$ agreeing with $Q_M$ on $F(B(p_0, \delta))$. -/
theorem extend_submanifold_dissipative_strict {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) (F : ImmersedAnsatzChart (P := P) U)
    {p₀ : P} (hp₀ : p₀ ∈ F.domain) {Q_param : P → P}
    (hQ_diff : ContDiffAt ℝ 1 Q_param p₀)
    (hQ_strict : fderiv ℝ H (F.map p₀) (fderiv ℝ F.map p₀ (Q_param p₀)) < 0) :
    ∃ δ > 0, ∃ Q_ext : E → E, ContDiffOn ℝ 1 Q_ext U ∧ IsDissipativeOn U H Q_ext ∧
      ∀ p ∈ Metric.ball p₀ δ, Q_ext (F.map p) = fderiv ℝ F.map p (Q_param p) := by
  obtain ⟨eΦ, hsrc, _, heΦ_apply, hsymm_c2⟩ := exists_tubular_chart F hp₀
  let x₀ := F.map p₀
  let Q_loc : E → E := fun y ↦
    let pv := eΦ.symm y
    fderiv ℝ F.map pv.1 (Q_param pv.1)
  have hsymm_x₀ : eΦ.symm x₀ = (p₀, 0) := by
    have h0 : eΦ (p₀, 0) = x₀ := by simp [x₀, heΦ_apply]
    rw [← h0]
    exact eΦ.left_inv hsrc
  have hQ_loc_c1 : ContDiffAt ℝ 1 Q_loc x₀ := by
    have hF_c2 : ContDiffAt ℝ 2 F.map p₀ :=
      F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp₀)
    have hDF_c1 : ContDiffAt ℝ 1 (fderiv ℝ F.map) p₀ :=
      hF_c2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl
    have h1 : ContDiffAt ℝ 1 (fun y : E ↦ (eΦ.symm y).1) x₀ :=
      contDiffAt_fst.comp x₀ (hsymm_c2.of_le (by decide))
    have h1_x₀ : (eΦ.symm x₀).1 = p₀ := congrArg Prod.fst hsymm_x₀
    have hDF_c1' : ContDiffAt ℝ 1 (fderiv ℝ F.map) ((eΦ.symm x₀).1) := h1_x₀.symm ▸ hDF_c1
    have hQ_diff' : ContDiffAt ℝ 1 Q_param ((eΦ.symm x₀).1) := h1_x₀.symm ▸ hQ_diff
    exact (hDF_c1'.comp x₀ h1).clm_apply (hQ_diff'.comp x₀ h1)
  have hQ_loc_x₀ : Q_loc x₀ = fderiv ℝ F.map p₀ (Q_param p₀) := by
    simp [Q_loc, hsymm_x₀]
  have hderiv_cont : ContinuousAt (fun y ↦ fderiv ℝ H y (Q_loc y)) x₀ := by
    have hH_c2 : ContDiffAt ℝ 2 H x₀ := hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds (F.mapsTo hp₀))
    have hFH_cont : ContinuousAt (fderiv ℝ H) x₀ :=
      (hH_c2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).continuousAt
    exact hFH_cont.clm_apply hQ_loc_c1.continuousAt
  have hev_neg : ∀ᶠ y in 𝓝 x₀, fderiv ℝ H y (Q_loc y) < 0 := by
    apply hderiv_cont.eventually_lt continuousAt_const
    simpa [hQ_loc_x₀] using hQ_strict
  have hev_c1 : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 1 Q_loc y :=
    hQ_loc_c1.eventually (by decide)
  have hev_all : ∀ᶠ y in 𝓝 x₀,
      fderiv ℝ H y (Q_loc y) < 0 ∧ ContDiffAt ℝ 1 Q_loc y ∧ y ∈ U :=
    hev_neg.and (hev_c1.and (hH.isOpen.mem_nhds (F.mapsTo hp₀)))
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨r, hr_pos, hr_prop⟩ := hev_all
  obtain ⟨Q_ext, hQ_ext_c1, hQ_ext_diss, hQ_ext_eq⟩ :=
    extend_dissipative_vectorField hH (isCompact_closedBall x₀ (r / 2)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (half_lt_self hr_pos))
      (fun y hy ↦ (hr_prop hy).2.2)
      (fun y hy ↦ (hr_prop hy).2.1.contDiffWithinAt)
      (fun y hy ↦ (hr_prop hy).1.le)
  have hF_cont : ContinuousAt F.map p₀ :=
    (F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp₀)).continuousAt
  have hev_p : ∀ᶠ p in 𝓝 p₀, (p, (0 : (chartTangentSpace F p₀)ᗮ)) ∈ eΦ.source ∧
      F.map p ∈ Metric.closedBall x₀ (r / 2) := by
    have h1 : ∀ᶠ p in 𝓝 p₀, (p, (0 : (chartTangentSpace F p₀)ᗮ)) ∈ eΦ.source :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually_mem
        (eΦ.open_source.mem_nhds hsrc)
    have h2 : ∀ᶠ p in 𝓝 p₀, F.map p ∈ Metric.closedBall x₀ (r / 2) :=
      hF_cont.eventually (Metric.closedBall_mem_nhds x₀ (half_pos hr_pos))
    exact h1.and h2
  rw [Metric.eventually_nhds_iff] at hev_p
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := hev_p
  refine ⟨δ, hδ_pos, Q_ext, hQ_ext_c1, hQ_ext_diss, fun p hp ↦ ?_⟩
  obtain ⟨hp_src, hp_ball⟩ := hδ_prop hp
  rw [hQ_ext_eq (F.map p) hp_ball]
  have hinv_p : eΦ.symm (F.map p) = (p, 0) := by
    have h0 : eΦ (p, 0) = F.map p := by simp [heΦ_apply]
    rw [← h0]
    exact eΦ.left_inv hp_src
  simp [Q_loc, hinv_p]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
/-- At a critical point of $H$ (`D_{F(p_0)} H = 0`), the Hessian of the restriction $H \circ F$
coincides with the pullback of the Shahshahani inner product, and is therefore positive
definite. -/
theorem hessian_comp_chart_pos_of_fderiv_eq_zero {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) (F : ImmersedAnsatzChart (P := P) U)
    {p₀ : P} (hp₀ : p₀ ∈ F.domain) (hcrit_U : fderiv ℝ H (F.map p₀) = 0)
    {u : P} (hu : u ≠ 0) :
    0 < fderiv ℝ (fun p ↦ fderiv ℝ (H ∘ F.map) p) p₀ u u := by
  have hF_c2 : ContDiffAt ℝ 2 F.map p₀ :=
    F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp₀)
  have hH_c2 : ContDiffAt ℝ 2 H (F.map p₀) :=
    hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds (F.mapsTo hp₀))
  have hev : (fun p ↦ fderiv ℝ (H ∘ F.map) p u) =ᶠ[𝓝 p₀]
      fun p ↦ fderiv ℝ H (F.map p) (fderiv ℝ F.map p u) := by
    filter_upwards [F.domain_isOpen.mem_nhds hp₀] with p hp
    exact fderiv_comp_chart hH F hp u
  have hfd_eq : fderiv ℝ (fun p ↦ fderiv ℝ (H ∘ F.map) p) p₀ u u =
      fderiv ℝ (fun p ↦ fderiv ℝ H (F.map p) (fderiv ℝ F.map p u)) p₀ u := by
    have hHF_c2 : ContDiffAt ℝ 2 (H ∘ F.map) p₀ := hH_c2.comp p₀ hF_c2
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (H ∘ F.map)) p₀ :=
      (hHF_c2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).differentiableAt (by simp)
    have h1 : fderiv ℝ (fun p ↦ fderiv ℝ (H ∘ F.map) p u) p₀ u =
        fderiv ℝ (fun p ↦ fderiv ℝ (H ∘ F.map) p) p₀ u u := by
      rw [fderiv_clm_apply hdiff (differentiableAt_const u)]
      simp
    rw [← h1, hev.fderiv_eq]
  have hFH_diff : DifferentiableAt ℝ (fderiv ℝ H) (F.map p₀) :=
    (hH_c2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).differentiableAt (by simp)
  have hF_diff : DifferentiableAt ℝ F.map p₀ := hF_c2.differentiableAt (by simp)
  have h1_diff : DifferentiableAt ℝ (fun p ↦ fderiv ℝ H (F.map p)) p₀ :=
    hFH_diff.comp p₀ hF_diff
  have h2_diff : DifferentiableAt ℝ (fun p ↦ fderiv ℝ F.map p u) p₀ :=
    ((hF_c2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).differentiableAt (by simp)).clm_apply
      (differentiableAt_const u)
  rw [hfd_eq, fderiv_clm_apply h1_diff h2_diff]
  simp only [add_apply, ContinuousLinearMap.flip_apply]
  have hcomp_fd : fderiv ℝ (fun p ↦ fderiv ℝ H (F.map p)) p₀ u =
      fderiv ℝ (fderiv ℝ H) (F.map p₀) (fderiv ℝ F.map p₀ u) := by
    change fderiv ℝ (fderiv ℝ H ∘ F.map) p₀ u = _
    rw [fderiv_comp p₀ hFH_diff hF_diff, ContinuousLinearMap.comp_apply]
  rw [hcomp_fd, hcrit_U]
  simp only [ContinuousLinearMap.zero_comp, zero_apply, zero_add]
  exact shahshahaniInner_self_pos hH (F.mapsTo hp₀)
    (fun h0 ↦ hu ((injective_iff_map_eq_zero _).mp (F.immersion p₀ hp₀) u h0))

/-- Implicit function theorem for slice critical points: if $x_0 = F(p_0)$ is a non-degenerate
critical point of $H \circ F$, then for normal displacements $v \in (T_{F(p_0)} M)^\perp$
near $0$, there exists a $C^1$ curve $p^*(v)$ with $p^*(0) = p_0$ such that $p^*(v)$ is a
critical point of $q \mapsto H(F(q) + v)$. -/
theorem exists_slice_critical_point {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) (F : ImmersedAnsatzChart (P := P) U)
    {p₀ : P} (hp₀ : p₀ ∈ F.domain)
    (hcrit : fderiv ℝ (H ∘ F.map) p₀ = 0)
    (hnondeg : ∀ u : P, u ≠ 0 → fderiv ℝ (fun p ↦ fderiv ℝ (H ∘ F.map) p) p₀ u u ≠ 0) :
    ∃ p_star : (chartTangentSpace F p₀)ᗮ → P,
      ContDiffAt ℝ 1 p_star 0 ∧ p_star 0 = p₀ ∧
      ∀ᶠ (v : (chartTangentSpace F p₀)ᗮ) in 𝓝 0,
        fderiv ℝ (fun q ↦ H (F.map q + (v : E))) (p_star v) = 0 := by
  let N₀ := (chartTangentSpace F p₀)ᗮ
  let x₀ := F.map p₀
  let Φ : P × N₀ → E := fun pv ↦ F.map pv.1 + (pv.2 : E)
  let H_tilde : P × N₀ → ℝ := fun pv ↦ H (Φ pv)
  have hF_c2 : ContDiffAt ℝ 2 F.map p₀ :=
    F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp₀)
  have hH_c2 : ContDiffAt ℝ 2 H x₀ :=
    hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds (F.mapsTo hp₀))
  have hΦ_c2 : ContDiffAt ℝ 2 Φ (p₀, 0) :=
    (hF_c2.comp (p₀, 0) contDiffAt_fst).add
      (N₀.subtypeL.contDiff.contDiffAt.comp (p₀, 0) contDiffAt_snd)
  have hHt_c2 : ContDiffAt ℝ 2 H_tilde (p₀, 0) := by
    have h0 : Φ (p₀, 0) = x₀ := by simp [Φ, x₀]
    rw [← h0] at hH_c2
    exact hH_c2.comp (p₀, 0) hΦ_c2
  let preInl : (P × N₀ →L[ℝ] ℝ) →L[ℝ] (P →L[ℝ] ℝ) :=
    { toFun := fun L ↦ L.comp (ContinuousLinearMap.inl ℝ P N₀)
      map_add' := fun L₁ L₂ ↦ by ext u; simp
      map_smul' := fun r L ↦ by ext u; simp
      cont := by fun_prop }
  let Lmap : (P × N₀ →L[ℝ] ℝ) →L[ℝ] P :=
    (InnerProductSpace.toDual ℝ P).symm.toContinuousLinearMap.comp preInl
  let G : P × N₀ → P := fun pv ↦ Lmap (fderiv ℝ H_tilde pv)
  have hG_c1 : ContDiffAt ℝ 1 G (p₀, 0) :=
    Lmap.contDiff.contDiffAt.comp (p₀, 0) (hHt_c2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl)
  have hslice_fd : ∀ᶠ pv in 𝓝 (p₀, (0 : N₀)),
      (fderiv ℝ H_tilde pv).comp (ContinuousLinearMap.inl ℝ P N₀) =
        fderiv ℝ (fun q ↦ H (F.map q + (pv.2 : E))) pv.1 := by
    filter_upwards [hHt_c2.eventually (by decide)] with pv hpv
    have hpv_diff : DifferentiableAt ℝ H_tilde pv := hpv.differentiableAt (by simp)
    have hinj_diff : DifferentiableAt ℝ (fun q : P ↦ (q, pv.2)) pv.1 :=
      differentiableAt_id.prodMk (differentiableAt_const pv.2)
    have hc := fderiv_comp pv.1 hpv_diff hinj_diff
    have hfd_inl : fderiv ℝ (fun q : P ↦ (q, pv.2)) pv.1 = ContinuousLinearMap.inl ℝ P N₀ :=
      (hasFDerivAt_id pv.1 |>.prodMk (hasFDerivAt_const pv.2 pv.1)).fderiv
    rw [hfd_inl] at hc
    exact hc.symm
  have hG_zero : G (p₀, 0) = 0 := by
    have h0 := hslice_fd.self_of_nhds
    have h0' : (fderiv ℝ H_tilde (p₀, 0)).comp (ContinuousLinearMap.inl ℝ P N₀) =
        fderiv ℝ (H ∘ F.map) p₀ := by
      convert h0 using 2
      ext q; simp
    simp [G, Lmap, preInl, h0', hcrit]
  let DpG : P →L[ℝ] P := (fderiv ℝ G (p₀, 0)).comp (ContinuousLinearMap.inl ℝ P N₀)
  have hDpG_inj : Function.Injective DpG := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu_ne
    have hfd_Ht_diff : DifferentiableAt ℝ (fderiv ℝ H_tilde) (p₀, 0) :=
      (hHt_c2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).differentiableAt (by simp)
    have hfd_G : fderiv ℝ G (p₀, 0) = Lmap.comp (fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0)) :=
      (Lmap.hasFDerivAt.comp (p₀, 0) hfd_Ht_diff.hasFDerivAt).fderiv
    have hinner_u : inner ℝ (DpG u) u =
        fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0) (u, 0) (u, 0) := by
      change inner ℝ (fderiv ℝ G (p₀, 0) (u, 0)) u = _
      rw [hfd_G]
      dsimp [Lmap, preInl]
      simp [InnerProductSpace.toDual_symm_apply]
    have hev_u : (fun p : P ↦ fderiv ℝ H_tilde (p, (0 : N₀)) (u, 0)) =ᶠ[𝓝 p₀]
        fun p : P ↦ fderiv ℝ (H ∘ F.map) p u := by
      have hp_nhds : ∀ᶠ p : P in 𝓝 p₀, (p, (0 : N₀)) ∈
          {pv : P × N₀ | (fderiv ℝ H_tilde pv).comp (ContinuousLinearMap.inl ℝ P N₀) =
            fderiv ℝ (fun q ↦ H (F.map q + (pv.2 : E))) pv.1} :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually hslice_fd
      filter_upwards [hp_nhds] with p hp
      have hp' : (fderiv ℝ H_tilde (p, (0 : N₀))) (u, 0) =
          fderiv ℝ (fun q ↦ H (F.map q + ((0 : N₀) : E))) p u :=
        congrArg (fun L : P →L[ℝ] ℝ ↦ L u) hp
      have h_eq_fn : (fun q ↦ H (F.map q + ((0 : N₀) : E))) = H ∘ F.map := by
        ext q; simp
      rwa [h_eq_fn] at hp'
    have h2_eq : fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0) (u, 0) (u, 0) =
        fderiv ℝ (fun p ↦ fderiv ℝ (H ∘ F.map) p) p₀ u u := by
      have h_lhs : fderiv ℝ (fun p : P ↦ fderiv ℝ H_tilde (p, (0 : N₀)) (u, 0)) p₀ u =
          fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0) (u, 0) (u, 0) := by
        have hcomp : DifferentiableAt ℝ (fun p : P ↦ fderiv ℝ H_tilde (p, (0 : N₀))) p₀ :=
          hfd_Ht_diff.comp p₀ (differentiableAt_id.prodMk (differentiableAt_const (0 : N₀)))
        rw [fderiv_clm_apply hcomp (differentiableAt_const (u, (0 : N₀)))]
        simp only [add_apply, fderiv_const_apply, ContinuousLinearMap.flip_apply]
        have hcomp_fd : fderiv ℝ (fun p : P ↦ fderiv ℝ H_tilde (p, (0 : N₀))) p₀ =
            (fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0)).comp (ContinuousLinearMap.inl ℝ P N₀) := by
          change fderiv ℝ (fderiv ℝ H_tilde ∘ fun p : P ↦ (p, (0 : N₀))) p₀ = _
          rw [fderiv_comp p₀ hfd_Ht_diff
            (differentiableAt_id.prodMk (differentiableAt_const (0 : N₀)))]
          have hfd_inl : fderiv ℝ (fun p : P ↦ (p, (0 : N₀))) p₀ =
              ContinuousLinearMap.inl ℝ P N₀ :=
            (hasFDerivAt_id p₀ |>.prodMk (hasFDerivAt_const (0 : N₀) p₀)).fderiv
          rw [hfd_inl]
        rw [hcomp_fd]
        simp
      have h_rhs : fderiv ℝ (fun p ↦ fderiv ℝ (H ∘ F.map) p u) p₀ u =
          fderiv ℝ (fun p ↦ fderiv ℝ (H ∘ F.map) p) p₀ u u := by
        have hHF_c2 : ContDiffAt ℝ 2 (H ∘ F.map) p₀ := hH_c2.comp p₀ hF_c2
        have hdiff : DifferentiableAt ℝ (fderiv ℝ (H ∘ F.map)) p₀ :=
          (hHF_c2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).differentiableAt (by simp)
        rw [fderiv_clm_apply hdiff (differentiableAt_const u)]
        simp
      rw [← h_lhs, ← h_rhs, hev_u.fderiv_eq]
    have h0_val : fderiv ℝ (fun p ↦ fderiv ℝ (H ∘ F.map) p) p₀ u u = 0 := by
      rw [← h2_eq, ← hinner_u, hu, inner_zero_left]
    exact hnondeg u hu_ne h0_val
  let Ψ : P × N₀ → P × N₀ := fun pv ↦ (G pv, pv.2)
  let dΨ : (P × N₀) →L[ℝ] (P × N₀) :=
    (fderiv ℝ G (p₀, 0)).prod (ContinuousLinearMap.snd ℝ P N₀)
  have hdΨ_inj : Function.Injective dΨ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dp, dv⟩ h0
    have hdv0 : dv = 0 := by simpa [dΨ] using congrArg Prod.snd h0
    have hdp0 : dp = 0 := by
      apply hDpG_inj
      rw [map_zero]
      have hfst0 : fderiv ℝ G (p₀, 0) (dp, dv) = 0 := by
        simpa [dΨ] using congrArg Prod.fst h0
      rw [hdv0] at hfst0
      simpa [DpG] using hfst0
    ext <;> simp [hdp0, hdv0]
  have hdΨ_bij : Function.Bijective dΨ.toLinearMap :=
    ⟨hdΨ_inj, LinearMap.injective_iff_surjective.mp hdΨ_inj⟩
  let eΨ_lin : (P × N₀) ≃L[ℝ] (P × N₀) :=
    { LinearEquiv.ofBijective dΨ.toLinearMap hdΨ_bij with
      continuous_toFun := dΨ.continuous
      continuous_invFun := (LinearEquiv.ofBijective dΨ.toLinearMap hdΨ_bij).symm.toLinearMap
        |>.continuous_of_finiteDimensional }
  have hΨ_c1 : ContDiffAt ℝ 1 Ψ (p₀, 0) := hG_c1.prodMk contDiffAt_snd
  have hdΨ_at : HasFDerivAt Ψ (eΨ_lin : (P × N₀) →L[ℝ] (P × N₀)) (p₀, 0) :=
    (hG_c1.differentiableAt (by simp)).hasFDerivAt.prodMk hasFDerivAt_snd
  let eΨ := hΨ_c1.toOpenPartialHomeomorph Ψ hdΨ_at (by decide)
  have hΨ0 : Ψ (p₀, 0) = (0, 0) := by simp [Ψ, hG_zero]
  have htgtΨ : ((0 : P), (0 : N₀)) ∈ eΨ.target := by
    rw [← hΨ0]
    exact hΨ_c1.image_mem_toOpenPartialHomeomorph_target hdΨ_at (by decide)
  let p_star : N₀ → P := fun v ↦ (eΨ.symm (0, v)).1
  have hp_star_0 : p_star 0 = p₀ := by
    dsimp [p_star]
    have h0' : eΨ (p₀, 0) = (0, 0) := hΨ0
    rw [← h0', eΨ.left_inv (hΨ_c1.mem_toOpenPartialHomeomorph_source hdΨ_at (by decide))]
  have hp_star_c1 : ContDiffAt ℝ 1 p_star 0 := by
    have hinv := hΨ_c1.to_localInverse hdΨ_at (by decide)
    have hsymm_eq : eΨ.symm =ᶠ[𝓝 ((0 : P), (0 : N₀))]
        hΨ_c1.localInverse hdΨ_at (by decide) := by
      filter_upwards [eΨ.open_target.mem_nhds htgtΨ] with y hy
      apply eΨ.injOn (eΨ.map_target hy)
      · exact (hΨ_c1.toOpenPartialHomeomorph Ψ hdΨ_at (by decide)).map_target hy
      · rw [eΨ.right_inv hy]
        exact ((hΨ_c1.toOpenPartialHomeomorph Ψ hdΨ_at (by decide)).right_inv hy).symm
    have hinv' : ContDiffAt ℝ 1 (hΨ_c1.localInverse hdΨ_at (by decide)) (0, 0) := by
      simpa [hΨ0] using hinv
    have hsymm_c1 : ContDiffAt ℝ 1 eΨ.symm (0, 0) := hinv'.congr_of_eventuallyEq hsymm_eq
    exact contDiffAt_fst.comp (0 : N₀)
      (hsymm_c1.comp (0 : N₀) ((contDiffAt_const (c := (0 : P))).prodMk contDiffAt_id))
  refine ⟨p_star, hp_star_c1, hp_star_0, ?_⟩
  have hev_v : ∀ᶠ v in 𝓝 (0 : N₀),
      ((0 : P), v) ∈ eΨ.target ∧
      (p_star v, v) ∈ {pv : P × N₀ |
        (fderiv ℝ H_tilde pv).comp (ContinuousLinearMap.inl ℝ P N₀) =
          fderiv ℝ (fun q ↦ H (F.map q + (pv.2 : E))) pv.1} := by
    have h1 : ∀ᶠ v in 𝓝 (0 : N₀), ((0 : P), v) ∈ eΨ.target :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually_mem
        (eΨ.open_target.mem_nhds htgtΨ)
    have h2 : ∀ᶠ v in 𝓝 (0 : N₀), (p_star v, v) ∈ {pv : P × N₀ |
        (fderiv ℝ H_tilde pv).comp (ContinuousLinearMap.inl ℝ P N₀) =
          fderiv ℝ (fun q ↦ H (F.map q + (pv.2 : E))) pv.1} := by
      have hcont_pair : ContinuousAt (fun v : N₀ ↦ (p_star v, v)) 0 :=
        hp_star_c1.continuousAt.prodMk continuousAt_id
      have hpair0 : (p_star 0, (0 : N₀)) = (p₀, 0) := by simp [hp_star_0]
      rw [← hpair0] at hslice_fd
      exact hcont_pair.eventually hslice_fd
    exact h1.and h2
  filter_upwards [hev_v] with v ⟨hv_tgt, hv_slice⟩
  have hΨ_eq : Ψ (eΨ.symm (0, v)) = (0, v) := eΨ.right_inv hv_tgt
  have hsnd_eq : (eΨ.symm (0, v)).2 = v := congrArg Prod.snd hΨ_eq
  have hpair_eq : eΨ.symm (0, v) = (p_star v, v) := Prod.ext rfl hsnd_eq
  have hG_eq0 : G (p_star v, v) = 0 := by
    rw [← hpair_eq]
    exact congrArg Prod.fst hΨ_eq
  have hpre_eq0 : (fderiv ℝ H_tilde (p_star v, v)).comp (ContinuousLinearMap.inl ℝ P N₀) = 0 := by
    apply (InnerProductSpace.toDual ℝ P).symm.injective
    simpa [G, Lmap, preInl] using hG_eq0
  rw [← hv_slice]
  exact hpre_eq0

/-- **Proposition 1, Part 2 (critical-point quadratic-rate extension, `\label{ProposExtend}(2)`)**:
If $x_0 = F(p_0)$ is a non-degenerate critical point of $H \circ F$, $Q_M(x_0) = 0$, and
$D_{F(p)} H(Q_M(F(p))) \le -c \|p - p_0\|^2$ with $c > 0$ near $p_0$, then there exist $\delta > 0$
and a globally $C^1$ dissipative vector field $Q^{\mathrm{ext}}$ on $U$ agreeing with $Q_M$ on
$F(B(p_0, \delta))$. -/
theorem extend_submanifold_dissipative_quadratic {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) (F : ImmersedAnsatzChart (P := P) U)
    {p₀ : P} (hp₀ : p₀ ∈ F.domain) {Q_param : P → P}
    (hQ_diff : ContDiffAt ℝ 1 Q_param p₀) (hQ_zero : Q_param p₀ = 0)
    (hcrit : fderiv ℝ (H ∘ F.map) p₀ = 0)
    (hnondeg : ∀ u : P, u ≠ 0 → fderiv ℝ (fun p ↦ fderiv ℝ (H ∘ F.map) p) p₀ u u ≠ 0)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hQ_quad : ∀ p ∈ Metric.ball p₀ ε,
      fderiv ℝ H (F.map p) (fderiv ℝ F.map p (Q_param p)) ≤ -c * ‖p - p₀‖ ^ 2) :
    ∃ δ > 0, ∃ Q_ext : E → E, ContDiffOn ℝ 1 Q_ext U ∧ IsDissipativeOn U H Q_ext ∧
      ∀ p ∈ Metric.ball p₀ δ, Q_ext (F.map p) = fderiv ℝ F.map p (Q_param p) := by
  obtain ⟨eΦ, hsrc, htgt, heΦ_apply, hsymm_c2⟩ := exists_tubular_chart F hp₀
  obtain ⟨p_star, hp_star_c1, hp_star_0, hp_star_crit⟩ :=
    exists_slice_critical_point hH F hp₀ hcrit hnondeg
  let N₀ := (chartTangentSpace F p₀)ᗮ
  let x₀ := F.map p₀
  let Φ : P × N₀ → E := fun pv ↦ F.map pv.1 + (pv.2 : E)
  let H_tilde : P × N₀ → ℝ := fun pv ↦ H (Φ pv)
  have hF_c2 : ContDiffAt ℝ 2 F.map p₀ :=
    F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp₀)
  have hH_c2 : ContDiffAt ℝ 2 H x₀ :=
    hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds (F.mapsTo hp₀))
  have hΦ_c2 : ContDiffAt ℝ 2 Φ (p₀, 0) :=
    (hF_c2.comp (p₀, 0) contDiffAt_fst).add
      (N₀.subtypeL.contDiff.contDiffAt.comp (p₀, 0) contDiffAt_snd)
  have hHt_c2 : ContDiffAt ℝ 2 H_tilde (p₀, 0) := by
    have h0 : Φ (p₀, 0) = x₀ := by simp [Φ, x₀]
    rw [← h0] at hH_c2
    exact hH_c2.comp (p₀, 0) hΦ_c2
  let shift : E → P := fun y ↦
    let pv := eΦ.symm y
    p₀ + (pv.1 - p_star pv.2)
  let Q_loc : E → E := fun y ↦
    let pv := eΦ.symm y
    fderiv ℝ F.map pv.1 (Q_param (shift y))
  have hsymm_x₀ : eΦ.symm x₀ = (p₀, 0) := by
    have h0 : eΦ (p₀, 0) = x₀ := by simp [x₀, heΦ_apply]
    rw [← h0]
    exact eΦ.left_inv hsrc
  have hshift_x₀ : shift x₀ = p₀ := by
    simp [shift, hsymm_x₀, hp_star_0]
  have hshift_c1 : ContDiffAt ℝ 1 shift x₀ := by
    have hsymm_c1 : ContDiffAt ℝ 1 eΦ.symm x₀ := hsymm_c2.of_le (by decide)
    have h1 : ContDiffAt ℝ 1 (fun y : E ↦ (eΦ.symm y).1) x₀ := contDiffAt_fst.comp x₀ hsymm_c1
    have h2 : ContDiffAt ℝ 1 (fun y : E ↦ (eΦ.symm y).2) x₀ := contDiffAt_snd.comp x₀ hsymm_c1
    have h2_x₀ : (eΦ.symm x₀).2 = 0 := congrArg Prod.snd hsymm_x₀
    have hp_star_c1' : ContDiffAt ℝ 1 p_star ((eΦ.symm x₀).2) := h2_x₀.symm ▸ hp_star_c1
    exact contDiffAt_const.add (h1.sub (hp_star_c1'.comp x₀ h2))
  have hQ_loc_c1 : ContDiffAt ℝ 1 Q_loc x₀ := by
    have hDF_c1 : ContDiffAt ℝ 1 (fderiv ℝ F.map) p₀ :=
      hF_c2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl
    have h1 : ContDiffAt ℝ 1 (fun y : E ↦ (eΦ.symm y).1) x₀ :=
      contDiffAt_fst.comp x₀ (hsymm_c2.of_le (by decide))
    have h1_x₀ : (eΦ.symm x₀).1 = p₀ := congrArg Prod.fst hsymm_x₀
    have hDF_c1' : ContDiffAt ℝ 1 (fderiv ℝ F.map) ((eΦ.symm x₀).1) := h1_x₀.symm ▸ hDF_c1
    have hQ_diff' : ContDiffAt ℝ 1 Q_param (shift x₀) := hshift_x₀.symm ▸ hQ_diff
    exact (hDF_c1'.comp x₀ h1).clm_apply (hQ_diff'.comp x₀ hshift_c1)
  have hQ_lip : ∃ C_Q > 0, ∃ δ₁ > 0, ∀ w : P, ‖w‖ < δ₁ → ‖Q_param (p₀ + w)‖ ≤ C_Q * ‖w‖ := by
    have hDQ_cont : ContinuousAt (fderiv ℝ Q_param) p₀ :=
      (hQ_diff.fderiv_right (m := (0 : WithTop ℕ∞)) le_rfl).continuousAt
    have hDQ_diff : ∀ᶠ q in 𝓝 p₀, DifferentiableAt ℝ Q_param q := by
      filter_upwards [hQ_diff.eventually (by decide)] with q hq
      exact hq.differentiableAt (by simp)
    have hDQ_bound : ∀ᶠ q in 𝓝 p₀, ‖fderiv ℝ Q_param q‖ ≤ ‖fderiv ℝ Q_param p₀‖ + 1 := by
      filter_upwards [hDQ_cont.norm.eventually_lt
        (continuousAt_const (y := ‖fderiv ℝ Q_param p₀‖ + 1)) (by linarith)] with q hq
      exact hq.le
    rw [Metric.eventually_nhds_iff] at hDQ_diff hDQ_bound
    obtain ⟨δa, hδa, hdiff_a⟩ := hDQ_diff
    obtain ⟨δb, hδb, hbound_b⟩ := hDQ_bound
    refine ⟨‖fderiv ℝ Q_param p₀‖ + 1, by positivity, min δa δb, lt_min hδa hδb, fun w hw ↦ ?_⟩
    have hw_ball : p₀ + w ∈ Metric.ball p₀ (min δa δb) := by
      simpa [dist_eq_norm] using hw
    have hconv : Convex ℝ (Metric.ball p₀ (min δa δb)) := convex_ball p₀ _
    have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq ↦ hdiff_a (Metric.ball_subset_ball (min_le_left _ _) hq))
      (fun q hq ↦ hbound_b (Metric.ball_subset_ball (min_le_right _ _) hq))
      (Metric.mem_ball_self (lt_min hδa hδb)) hw_ball
    simpa [hQ_zero, dist_eq_norm] using hmvt
  obtain ⟨C_Q, hCQ_pos, δ₁, hδ₁_pos, hQ_bound⟩ := hQ_lip
  have hev_diss : ∀ᶠ y in 𝓝 x₀, fderiv ℝ H y (Q_loc y) ≤ 0 := by
    have hD2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ H_tilde)) (p₀, 0) :=
      ((hHt_c2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).fderiv_right
        (m := (0 : WithTop ℕ∞)) le_rfl).continuousAt
    have hD2_small : ∀ᶠ pv in 𝓝 (p₀, (0 : N₀)),
        ‖fderiv ℝ (fderiv ℝ H_tilde) pv - fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0)‖ ≤
          c / (4 * C_Q) := by
      have hpos_eps : 0 < c / (4 * C_Q) := by positivity
      filter_upwards [Metric.tendsto_nhds.mp hD2_cont (c / (4 * C_Q)) hpos_eps] with pv hpv
      simpa [dist_eq_norm] using hpv.le
    rw [Metric.eventually_nhds_iff] at hD2_small
    obtain ⟨δ₂, hδ₂_pos, hD2_bound⟩ := hD2_small
    have hHt_c1_nhds : ∀ᶠ pv in 𝓝 (p₀, (0 : N₀)), ContDiffAt ℝ 1 (fderiv ℝ H_tilde) pv :=
      (hHt_c2.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl).eventually (by decide)
    rw [Metric.eventually_nhds_iff] at hHt_c1_nhds
    obtain ⟨δ₃, hδ₃_pos, hHt_c1_ball⟩ := hHt_c1_nhds
    have hDF_c1_nhds : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ 1 F.map p :=
      (hF_c2.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).eventually (by decide)
    rw [Metric.eventually_nhds_iff] at hDF_c1_nhds
    obtain ⟨δ₄, hδ₄_pos, hDF_c1_ball⟩ := hDF_c1_nhds
    let r_min := min (min δ₂ δ₃ / 2) (min δ₁ (min ε δ₄) / 2)
    have hr_min_pos : 0 < r_min := by positivity
    have hsymm_cont : ContinuousAt eΦ.symm x₀ :=
      (hsymm_c2.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).continuousAt
    have hy1 : ∀ᶠ y in 𝓝 x₀, y ∈ eΦ.target ∧ y ∈ U ∧
        F.map (shift y) ∈ U ∧ F.map (p_star (eΦ.symm y).2) + ((eΦ.symm y).2 : E) ∈ U := by
      have hF_shift_cont : ContinuousAt (fun y ↦ F.map (shift y)) x₀ :=
        ((F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp₀)).continuousAt).comp_of_eq
          hshift_c1.continuousAt hshift_x₀
      have hslice_cont :
          ContinuousAt (fun y : E ↦ F.map (p_star (eΦ.symm y).2) + ((eΦ.symm y).2 : E)) x₀ := by
        have h0 : (eΦ.symm x₀).2 = 0 := congrArg Prod.snd hsymm_x₀
        have hp' : ContinuousAt p_star ((eΦ.symm x₀).2) := h0.symm ▸ hp_star_c1.continuousAt
        have hsnd_y : ContinuousAt (fun y : E ↦ (eΦ.symm y).2) x₀ :=
          (continuous_snd (X := P) (Y := N₀)).continuousAt.comp hsymm_cont
        have hps_y : ContinuousAt (fun y : E ↦ p_star (eΦ.symm y).2) x₀ :=
          ContinuousAt.comp (g := p_star) (f := fun y : E ↦ (eΦ.symm y).2) hp' hsnd_y
        have hps_0 : p_star (eΦ.symm x₀).2 = p₀ := by rw [h0, hp_star_0]
        have hF_ps : ContinuousAt (fun y : E ↦ F.map (p_star (eΦ.symm y).2)) x₀ :=
          ((F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp₀)).continuousAt).comp_of_eq
            hps_y hps_0
        exact hF_ps.add (N₀.subtypeL.continuous.continuousAt.comp hsnd_y)
      have hslice_0 : F.map (p_star (eΦ.symm x₀).2) + ((eΦ.symm x₀).2 : E) ∈ U := by
        rw [congrArg Prod.snd hsymm_x₀, hp_star_0, ZeroMemClass.coe_zero, add_zero]
        exact F.mapsTo hp₀
      have htgt_ev : ∀ᶠ y in 𝓝 x₀, y ∈ eΦ.target := eΦ.open_target.mem_nhds htgt
      have hU_ev : ∀ᶠ y in 𝓝 x₀, y ∈ U := hH.isOpen.mem_nhds (F.mapsTo hp₀)
      exact htgt_ev.and
        (hU_ev.and
          ((hF_shift_cont.eventually_mem (hH.isOpen.mem_nhds (hshift_x₀.symm ▸ F.mapsTo hp₀))).and
            (hslice_cont.eventually_mem (hH.isOpen.mem_nhds hslice_0))))
    have hy2 : ∀ᶠ y in 𝓝 x₀,
        (eΦ.symm y).2 ∈ {v : N₀ | fderiv ℝ (fun q ↦ H (F.map q + (v : E))) (p_star v) = 0} := by
      have hcont2 : ContinuousAt (fun y : E ↦ (eΦ.symm y).2) x₀ :=
        (continuous_snd (X := P) (Y := N₀)).continuousAt.comp hsymm_cont
      have h0 : (eΦ.symm x₀).2 = 0 := congrArg Prod.snd hsymm_x₀
      rw [← h0] at hp_star_crit
      exact hcont2.eventually hp_star_crit
    have hy3 : ∀ᶠ y in 𝓝 x₀, dist (eΦ.symm y) (p₀, 0) < r_min := by
      have h := Metric.tendsto_nhds.mp hsymm_cont r_min hr_min_pos
      rwa [hsymm_x₀] at h
    have hy4 : ∀ᶠ y in 𝓝 x₀, dist (p_star (eΦ.symm y).2) p₀ < r_min := by
      have hcont4 : ContinuousAt (fun y : E ↦ p_star (eΦ.symm y).2) x₀ := by
        have h0 : (eΦ.symm x₀).2 = 0 := congrArg Prod.snd hsymm_x₀
        have hp' : ContinuousAt p_star ((eΦ.symm x₀).2) := h0.symm ▸ hp_star_c1.continuousAt
        exact ContinuousAt.comp (g := p_star) (f := fun y : E ↦ (eΦ.symm y).2) hp'
          ((continuous_snd (X := P) (Y := N₀)).continuousAt.comp hsymm_cont)
      have h := Metric.tendsto_nhds.mp hcont4 r_min hr_min_pos
      dsimp only at h
      rwa [congrArg Prod.snd hsymm_x₀, hp_star_0] at h
    filter_upwards [hy1, hy2, hy3, hy4] with y ⟨hy_tgt, hy_U, hy_qU, hy_psU⟩ hy_crit hy_d1 hy_d2
    set p := (eΦ.symm y).1
    set v := (eΦ.symm y).2
    set w := p - p_star v
    set q := p₀ + w
    have hΦ_pv : Φ (p, v) = y := by
      have : eΦ (eΦ.symm y) = y := eΦ.right_inv hy_tgt
      simpa [Φ, heΦ_apply, p, v] using this
    have hpv_max : max (dist p p₀) (dist v 0) < r_min := by
      simpa [Prod.dist_eq, p, v] using hy_d1
    have hp_dist : dist p p₀ < r_min := lt_of_le_of_lt (le_max_left _ _) hpv_max
    have hv_dist : dist v 0 < r_min := lt_of_le_of_lt (le_max_right _ _) hpv_max
    have hr_le_d23 : r_min ≤ min δ₂ δ₃ := by
      calc r_min ≤ min δ₂ δ₃ / 2 := min_le_left _ _
        _ ≤ min δ₂ δ₃ := by linarith [show 0 < min δ₂ δ₃ by positivity]
    have hw_norm : ‖w‖ < min (min δ₂ δ₃) (min δ₁ (min ε δ₄)) := by
      have htri : ‖w‖ ≤ dist p p₀ + dist (p_star v) p₀ := by
        dsimp [w]
        rw [← dist_eq_norm]
        exact dist_triangle_right p (p_star v) p₀
      have hsum : dist p p₀ + dist (p_star v) p₀ < 2 * r_min := by linarith
      have hr2 : 2 * r_min ≤ min (min δ₂ δ₃) (min δ₁ (min ε δ₄)) := by
        apply le_min
        · have : r_min ≤ min δ₂ δ₃ / 2 := min_le_left _ _
          linarith
        · have : r_min ≤ min δ₁ (min ε δ₄) / 2 := min_le_right _ _
          linarith
      linarith
    have hw_δ₁ : ‖w‖ < δ₁ :=
      lt_of_lt_of_le hw_norm (le_trans (min_le_right _ _) (min_le_left _ _))
    have hq_ε : q ∈ Metric.ball p₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le hw_norm
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hq_δ₄ : q ∈ Metric.ball p₀ δ₄ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le hw_norm
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hr_le_δ₄ : r_min ≤ δ₄ := by
      calc r_min ≤ min δ₁ (min ε δ₄) / 2 := min_le_right _ _
        _ ≤ min δ₁ (min ε δ₄) := by linarith [show 0 < min δ₁ (min ε δ₄) by positivity]
        _ ≤ min ε δ₄ := min_le_right _ _
        _ ≤ δ₄ := min_le_right _ _
    have hp_δ₄ : p ∈ Metric.ball p₀ δ₄ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le hp_dist hr_le_δ₄)
    have hps_δ₄ : p_star v ∈ Metric.ball p₀ δ₄ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le hy_d2 hr_le_δ₄)
    have hQq_norm : ‖Q_param q‖ ≤ C_Q * ‖w‖ := hQ_bound w hw_δ₁
    have h_lhs_eq : fderiv ℝ H y (Q_loc y) = fderiv ℝ H_tilde (p, v) (Q_param q, 0) := by
      have hH_diff_y : DifferentiableAt ℝ H y :=
        (hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds hy_U)).differentiableAt (by simp)
      have hFp_diff : DifferentiableAt ℝ F.map p :=
        (hDF_c1_ball hp_δ₄).differentiableAt (by simp)
      have hΦ_diff_pv : DifferentiableAt ℝ Φ (p, v) :=
        (hFp_diff.comp (p, v) differentiableAt_fst).add
          (N₀.subtypeL.differentiableAt.comp (p, v) differentiableAt_snd)
      have hfd_Φ : fderiv ℝ Φ (p, v) (Q_param q, 0) = fderiv ℝ F.map p (Q_param q) := by
        have h1 : fderiv ℝ Φ (p, v) =
            (fderiv ℝ F.map p).comp (ContinuousLinearMap.fst ℝ P N₀) +
              N₀.subtypeL.comp (ContinuousLinearMap.snd ℝ P N₀) :=
          ((hFp_diff.hasFDerivAt.comp (p, v) hasFDerivAt_fst).add
            (N₀.subtypeL.hasFDerivAt.comp (p, v) hasFDerivAt_snd)).fderiv
        rw [h1]
        simp
      have hc := fderiv_comp (p, v) (hΦ_pv.symm ▸ hH_diff_y) hΦ_diff_pv
      change fderiv ℝ H_tilde (p, v) = fderiv ℝ H (Φ (p, v)) ∘SL fderiv ℝ Φ (p, v) at hc
      rw [hc, ContinuousLinearMap.comp_apply, hΦ_pv, hfd_Φ]
    have h_rhs_eq : fderiv ℝ H_tilde (q, 0) (Q_param q, 0) =
        fderiv ℝ H (F.map q) (fderiv ℝ F.map q (Q_param q)) := by
      have hFq_diff : DifferentiableAt ℝ F.map q :=
        (hDF_c1_ball hq_δ₄).differentiableAt (by simp)
      have hΦ_q0 : Φ (q, (0 : N₀)) = F.map q := by simp [Φ]
      have hH_diff_Fq : DifferentiableAt ℝ H (Φ (q, (0 : N₀))) := by
        rw [hΦ_q0]
        exact (hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds hy_qU)).differentiableAt (by simp)
      have hΦ_diff_q0 : DifferentiableAt ℝ Φ (q, (0 : N₀)) :=
        (hFq_diff.comp (q, (0 : N₀)) differentiableAt_fst).add
          (N₀.subtypeL.differentiableAt.comp (q, (0 : N₀)) differentiableAt_snd)
      have hfd_Φ : fderiv ℝ Φ (q, (0 : N₀)) (Q_param q, 0) = fderiv ℝ F.map q (Q_param q) := by
        have h1 : fderiv ℝ Φ (q, (0 : N₀)) =
            (fderiv ℝ F.map q).comp (ContinuousLinearMap.fst ℝ P N₀) +
              N₀.subtypeL.comp (ContinuousLinearMap.snd ℝ P N₀) :=
          ((hFq_diff.hasFDerivAt.comp (q, (0 : N₀)) hasFDerivAt_fst).add
            (N₀.subtypeL.hasFDerivAt.comp (q, (0 : N₀)) hasFDerivAt_snd)).fderiv
        rw [h1]
        simp
      have hc := fderiv_comp (q, (0 : N₀)) hH_diff_Fq hΦ_diff_q0
      change fderiv ℝ H_tilde (q, (0 : N₀)) =
        fderiv ℝ H (Φ (q, (0 : N₀))) ∘SL fderiv ℝ Φ (q, (0 : N₀)) at hc
      rw [hc, ContinuousLinearMap.comp_apply, hΦ_q0, hfd_Φ]
    let γ₁ : ℝ → P × N₀ := fun t ↦ (p_star v + t • w, v)
    let γ₂ : ℝ → P × N₀ := fun t ↦ (p₀ + t • w, 0)
    let φ : ℝ → ℝ := fun t ↦
      fderiv ℝ H_tilde (γ₁ t) (Q_param q, 0) - fderiv ℝ H_tilde (γ₂ t) (Q_param q, 0)
    have hφ0 : φ 0 = 0 := by
      have h1_0 : fderiv ℝ H_tilde (γ₁ 0) (Q_param q, 0) = 0 := by
        have hFps_diff : DifferentiableAt ℝ F.map (p_star v) :=
          (hDF_c1_ball hps_δ₄).differentiableAt (by simp)
        have hΦ_diff_ps : DifferentiableAt ℝ Φ (p_star v, v) :=
          (hFps_diff.comp (p_star v, v) differentiableAt_fst).add
            (N₀.subtypeL.differentiableAt.comp (p_star v, v) differentiableAt_snd)
        have hH_diff_ps : DifferentiableAt ℝ H (Φ (p_star v, v)) :=
          (hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds hy_psU)).differentiableAt (by simp)
        have hdiff_ps : DifferentiableAt ℝ H_tilde (p_star v, v) :=
          hH_diff_ps.comp (p_star v, v) hΦ_diff_ps
        have hfd_inl : HasFDerivAt (fun u : P ↦ (u, v))
            (ContinuousLinearMap.inl ℝ P N₀) (p_star v) :=
          (hasFDerivAt_id (p_star v)).prodMk (hasFDerivAt_const v (p_star v))
        have hc := (hdiff_ps.hasFDerivAt.comp (p_star v) hfd_inl).fderiv
        have hcomp_eq : H_tilde ∘ (fun u : P ↦ (u, v)) = fun u ↦ H (F.map u + (v : E)) := by
          ext u; simp [H_tilde, Φ]
        rw [hcomp_eq] at hc
        dsimp [γ₁]
        simp only [zero_smul, add_zero]
        rw [show fderiv ℝ H_tilde (p_star v, v) (Q_param q, 0) =
          (fderiv ℝ H_tilde (p_star v, v) ∘SL ContinuousLinearMap.inl ℝ P N₀) (Q_param q) by simp,
          ← hc, hy_crit, zero_apply]
      have h2_0 : fderiv ℝ H_tilde (γ₂ 0) (Q_param q, 0) = 0 := by
        have hdiff_0 : DifferentiableAt ℝ H_tilde (p₀, (0 : N₀)) :=
          hHt_c2.differentiableAt (by simp)
        have hfd_inl : HasFDerivAt (fun u : P ↦ (u, (0 : N₀)))
            (ContinuousLinearMap.inl ℝ P N₀) p₀ :=
          (hasFDerivAt_id p₀).prodMk (hasFDerivAt_const (0 : N₀) p₀)
        have hc := (hdiff_0.hasFDerivAt.comp p₀ hfd_inl).fderiv
        have hcomp_eq : H_tilde ∘ (fun u : P ↦ (u, (0 : N₀))) = H ∘ F.map := by
          ext u; simp [H_tilde, Φ]
        rw [hcomp_eq] at hc
        dsimp [γ₂]
        simp only [zero_smul, add_zero]
        rw [show fderiv ℝ H_tilde (p₀, (0 : N₀)) (Q_param q, 0) =
          (fderiv ℝ H_tilde (p₀, (0 : N₀)) ∘SL ContinuousLinearMap.inl ℝ P N₀) (Q_param q) by simp,
          ← hc, hcrit, zero_apply]
      simp [φ, h1_0, h2_0]
    have hγ₁_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t ∈ Metric.ball (p₀, (0 : N₀)) (min δ₂ δ₃) := by
      intro t ht
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, lt_of_lt_of_le hv_dist hr_le_d23⟩
      have hseg : dist (p_star v + t • w) p₀ ≤ max (dist (p_star v) p₀) (dist p p₀) := by
        have hconv_seg : p_star v + t • w = (1 - t) • p_star v + t • p := by
          dsimp [w]; module
        rw [hconv_seg]
        have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        calc dist ((1 - t) • p_star v + t • p) p₀
            = ‖(1 - t) • (p_star v - p₀) + t • (p - p₀)‖ := by
              rw [dist_eq_norm]
              congr 1
              module
          _ ≤ ‖(1 - t) • (p_star v - p₀)‖ + ‖t • (p - p₀)‖ := norm_add_le _ _
          _ = (1 - t) * dist (p_star v) p₀ + t * dist p p₀ := by
              rw [norm_smul, Real.norm_of_nonneg ht0, norm_smul, Real.norm_of_nonneg ht.1,
                dist_eq_norm, dist_eq_norm]
          _ ≤ (1 - t) * max (dist (p_star v) p₀) (dist p p₀) +
                t * max (dist (p_star v) p₀) (dist p p₀) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
          _ = max (dist (p_star v) p₀) (dist p p₀) := by ring
      exact lt_of_le_of_lt hseg (max_lt_iff.mpr
        ⟨lt_of_lt_of_le hy_d2 hr_le_d23, lt_of_lt_of_le hp_dist hr_le_d23⟩)
    have hγ₂_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₂ t ∈ Metric.ball (p₀, (0 : N₀)) (min δ₂ δ₃) := by
      intro t ht
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_self]
      refine ⟨?_, by positivity⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      have htw : t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
      have hw_r : ‖w‖ < min δ₂ δ₃ := lt_of_lt_of_le hw_norm (min_le_left _ _)
      linarith
    let φ' : ℝ → ℝ := fun t ↦
      fderiv ℝ (fderiv ℝ H_tilde) (γ₁ t) (w, 0) (Q_param q, 0) -
        fderiv ℝ (fderiv ℝ H_tilde) (γ₂ t) (w, 0) (Q_param q, 0)
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have h1_ball : γ₁ t ∈ Metric.ball (p₀, (0 : N₀)) δ₃ :=
        Metric.ball_subset_ball (min_le_right _ _) (hγ₁_ball t ht)
      have h2_ball : γ₂ t ∈ Metric.ball (p₀, (0 : N₀)) δ₃ :=
        Metric.ball_subset_ball (min_le_right _ _) (hγ₂_ball t ht)
      have hd1 : DifferentiableAt ℝ (fderiv ℝ H_tilde) (γ₁ t) :=
        (hHt_c1_ball h1_ball).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (fderiv ℝ H_tilde) (γ₂ t) :=
        (hHt_c1_ball h2_ball).differentiableAt (by simp)
      have hγ1_d : HasDerivAt γ₁ (w, 0) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ p_star v + s • w) w t := by
          simpa using ((hasDerivAt_id t).smul_const w).const_add (p_star v)
        exact hlin.prodMk (hasDerivAt_const t v)
      have hγ2_d : HasDerivAt γ₂ (w, 0) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ p₀ + s • w) w t := by
          simpa using ((hasDerivAt_id t).smul_const w).const_add p₀
        exact hlin.prodMk (hasDerivAt_const t (0 : N₀))
      have hc1 : HasDerivAt (fun s ↦ fderiv ℝ H_tilde (γ₁ s) (Q_param q, 0))
          (fderiv ℝ (fderiv ℝ H_tilde) (γ₁ t) (w, 0) (Q_param q, 0)) t := by
        simpa using (hd1.hasFDerivAt.comp_hasDerivAt t hγ1_d).clm_apply
          (hasDerivAt_const t (Q_param q, (0 : N₀)))
      have hc2 : HasDerivAt (fun s ↦ fderiv ℝ H_tilde (γ₂ s) (Q_param q, 0))
          (fderiv ℝ (fderiv ℝ H_tilde) (γ₂ t) (w, 0) (Q_param q, 0)) t := by
        simpa using (hd2.hasFDerivAt.comp_hasDerivAt t hγ2_d).clm_apply
          (hasDerivAt_const t (Q_param q, (0 : N₀)))
      exact hc1.sub hc2
    have hφ'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ' t‖ ≤ (c / 2) * ‖w‖ ^ 2 := by
      intro t ht
      have h1_d2 : ‖fderiv ℝ (fderiv ℝ H_tilde) (γ₁ t) -
          fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0)‖ ≤ c / (4 * C_Q) :=
        hD2_bound (Metric.ball_subset_ball (min_le_left _ _) (hγ₁_ball t ht))
      have h2_d2 : ‖fderiv ℝ (fderiv ℝ H_tilde) (γ₂ t) -
          fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0)‖ ≤ c / (4 * C_Q) :=
        hD2_bound (Metric.ball_subset_ball (min_le_left _ _) (hγ₂_ball t ht))
      have hdiff_d2 : ‖fderiv ℝ (fderiv ℝ H_tilde) (γ₁ t) -
          fderiv ℝ (fderiv ℝ H_tilde) (γ₂ t)‖ ≤ c / (2 * C_Q) := by
        calc ‖fderiv ℝ (fderiv ℝ H_tilde) (γ₁ t) - fderiv ℝ (fderiv ℝ H_tilde) (γ₂ t)‖
            ≤ ‖fderiv ℝ (fderiv ℝ H_tilde) (γ₁ t) - fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0)‖ +
              ‖fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0) - fderiv ℝ (fderiv ℝ H_tilde) (γ₂ t)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖fderiv ℝ (fderiv ℝ H_tilde) (γ₁ t) - fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0)‖ +
              ‖fderiv ℝ (fderiv ℝ H_tilde) (γ₂ t) - fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0)‖ := by
              rw [norm_sub_rev (fderiv ℝ (fderiv ℝ H_tilde) (p₀, 0))]
          _ ≤ c / (4 * C_Q) + c / (4 * C_Q) := add_le_add h1_d2 h2_d2
          _ = c / (2 * C_Q) := by ring
      have hnorm_w0 : ‖(w, (0 : N₀))‖ = ‖w‖ := by
        simp [Prod.norm_def]
      have hnorm_Q0 : ‖(Q_param q, (0 : N₀))‖ ≤ C_Q * ‖w‖ := by
        simpa [Prod.norm_def] using hQq_norm
      have hφ'_eq : φ' t =
          (fderiv ℝ (fderiv ℝ H_tilde) (γ₁ t) - fderiv ℝ (fderiv ℝ H_tilde) (γ₂ t))
            (w, 0) (Q_param q, 0) := by
        simp [φ']
      rw [hφ'_eq]
      calc ‖(fderiv ℝ (fderiv ℝ H_tilde) (γ₁ t) - fderiv ℝ (fderiv ℝ H_tilde) (γ₂ t))
              (w, 0) (Q_param q, 0)‖
          ≤ ‖(fderiv ℝ (fderiv ℝ H_tilde) (γ₁ t) - fderiv ℝ (fderiv ℝ H_tilde) (γ₂ t))
              (w, 0)‖ * ‖(Q_param q, (0 : N₀))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ H_tilde) (γ₁ t) - fderiv ℝ (fderiv ℝ H_tilde) (γ₂ t)‖ *
              ‖(w, (0 : N₀))‖) * ‖(Q_param q, (0 : N₀))‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (c / (2 * C_Q) * ‖w‖) * (C_Q * ‖w‖) := by
            rw [hnorm_w0]
            gcongr
        _ = (c / 2) * ‖w‖ ^ 2 := by
            field_simp [hCQ_pos.ne']
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hφ_deriv t ht).hasDerivWithinAt) hφ'_bound
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    rw [hφ0, sub_zero, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hmvt
    have hφ1_le : φ 1 ≤ (c / 2) * ‖w‖ ^ 2 := le_trans (le_abs_self _) hmvt
    have hφ1_eq : φ 1 = fderiv ℝ H_tilde (p, v) (Q_param q, 0) -
        fderiv ℝ H_tilde (q, 0) (Q_param q, 0) := by
      have hp_eq : p_star v + (1 : ℝ) • w = p := by dsimp [w]; module
      dsimp [φ, γ₁, γ₂]
      rw [hp_eq, one_smul]
    have hquad_q := hQ_quad q hq_ε
    have hq_sub : q - p₀ = w := add_sub_cancel_left p₀ w
    rw [hq_sub] at hquad_q
    rw [h_lhs_eq]
    have hsum : fderiv ℝ H_tilde (p, v) (Q_param q, 0) =
        φ 1 + fderiv ℝ H_tilde (q, 0) (Q_param q, 0) := by linarith
    rw [hsum, h_rhs_eq]
    nlinarith [sq_nonneg ‖w‖]
  have hev_c1 : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 1 Q_loc y :=
    hQ_loc_c1.eventually (by decide)
  have hev_all : ∀ᶠ y in 𝓝 x₀,
      fderiv ℝ H y (Q_loc y) ≤ 0 ∧ ContDiffAt ℝ 1 Q_loc y ∧ y ∈ U :=
    hev_diss.and (hev_c1.and (hH.isOpen.mem_nhds (F.mapsTo hp₀)))
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨r, hr_pos, hr_prop⟩ := hev_all
  obtain ⟨Q_ext, hQ_ext_c1, hQ_ext_diss, hQ_ext_eq⟩ :=
    extend_dissipative_vectorField hH (isCompact_closedBall x₀ (r / 2)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (half_lt_self hr_pos))
      (fun y hy ↦ (hr_prop hy).2.2)
      (fun y hy ↦ (hr_prop hy).2.1.contDiffWithinAt)
      (fun y hy ↦ (hr_prop hy).1)
  have hF_cont : ContinuousAt F.map p₀ :=
    (F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp₀)).continuousAt
  have hev_p : ∀ᶠ p in 𝓝 p₀, (p, (0 : (chartTangentSpace F p₀)ᗮ)) ∈ eΦ.source ∧
      F.map p ∈ Metric.closedBall x₀ (r / 2) := by
    have h1 : ∀ᶠ p in 𝓝 p₀, (p, (0 : (chartTangentSpace F p₀)ᗮ)) ∈ eΦ.source :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually_mem
        (eΦ.open_source.mem_nhds hsrc)
    have h2 : ∀ᶠ p in 𝓝 p₀, F.map p ∈ Metric.closedBall x₀ (r / 2) :=
      hF_cont.eventually (Metric.closedBall_mem_nhds x₀ (half_pos hr_pos))
    exact h1.and h2
  rw [Metric.eventually_nhds_iff] at hev_p
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := hev_p
  refine ⟨δ, hδ_pos, Q_ext, hQ_ext_c1, hQ_ext_diss, fun p hp ↦ ?_⟩
  obtain ⟨hp_src, hp_ball⟩ := hδ_prop hp
  rw [hQ_ext_eq (F.map p) hp_ball]
  have hinv_p : eΦ.symm (F.map p) = (p, 0) := by
    have h0 : eΦ (p, 0) = F.map p := by simp [heΦ_apply]
    rw [← h0]
    exact eΦ.left_inv hp_src
  have hshift_p : shift (F.map p) = p := by
    simp [shift, hinv_p, hp_star_0]
  simp [Q_loc, hinv_p, hshift_p]

/-- **Proposition 1, Part 2 (`\label{ProposExtend}(2)`, literal linear-rate statement)**:
If $x_0 = F(p_0)$ is a non-degenerate critical point of $H \circ F$, $Q_M(x_0) = 0$, and
$D_{F(p)} H(Q_M(F(p))) \le -\lambda \|F(p) - F(p_0)\|$ with $\lambda > 0$ near $p_0$, then there
exist $\delta > 0$ and a globally $C^1$ dissipative vector field $Q^{\mathrm{ext}}$ on $U$ agreeing
with $Q_M$ on $F(B(p_0, \delta))$.

Note: Whenever `Nontrivial P` ($\dim P \ge 1$), the linear-rate hypothesis `hQ_lin` is vacuous
for any $C^1$ field `Q_param` vanishing at a critical point `p₀` of `H ∘ F.map`, since
`D_{F(p)} H(D_p F(Q_param p)) = O(‖p - p₀‖^2)`. See `extend_submanifold_dissipative_quadratic`
for the genuine quadratic-rate formulation. -/
theorem extend_submanifold_dissipative_critical {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) (F : ImmersedAnsatzChart (P := P) U)
    {p₀ : P} (hp₀ : p₀ ∈ F.domain) {Q_param : P → P}
    (hQ_diff : ContDiffAt ℝ 1 Q_param p₀) (hQ_zero : Q_param p₀ = 0)
    (hcrit : fderiv ℝ (H ∘ F.map) p₀ = 0)
    (hnondeg : ∀ u : P, u ≠ 0 → fderiv ℝ (fun p ↦ fderiv ℝ (H ∘ F.map) p) p₀ u u ≠ 0)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hQ_lin : ∀ p ∈ Metric.ball p₀ ε,
      fderiv ℝ H (F.map p) (fderiv ℝ F.map p (Q_param p)) ≤ -lam * ‖F.map p - F.map p₀‖) :
    ∃ δ > 0, ∃ Q_ext : E → E, ContDiffOn ℝ 1 Q_ext U ∧ IsDissipativeOn U H Q_ext ∧
      ∀ p ∈ Metric.ball p₀ δ, Q_ext (F.map p) = fderiv ℝ F.map p (Q_param p) := by
  -- Since `DF(p₀)` is injective on finite-dimensional `P`,
  -- `‖F p - F p₀‖ ≥ c₀ * ‖p - p₀‖` near `p₀`.
  obtain ⟨eΦ, hsrc, _, heΦ_apply, hsymm_c2⟩ := exists_tubular_chart F hp₀
  have hsymm_lip : ∃ L > 0, ∃ r₀ > 0, ∀ y ∈ Metric.ball (F.map p₀) r₀,
      dist (eΦ.symm y) (eΦ.symm (F.map p₀)) ≤ L * dist y (F.map p₀) := by
    have hsymm_c1 : ContDiffAt ℝ 1 eΦ.symm (F.map p₀) :=
      hsymm_c2.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
    have hDsymm_cont : ContinuousAt (fderiv ℝ eΦ.symm) (F.map p₀) :=
      (hsymm_c1.fderiv_right (m := (0 : WithTop ℕ∞)) le_rfl).continuousAt
    have hdiff_nhds : ∀ᶠ y in 𝓝 (F.map p₀), DifferentiableAt ℝ eΦ.symm y := by
      filter_upwards [hsymm_c1.eventually (by decide)] with y hy
      exact hy.differentiableAt (by simp)
    have hbound_nhds : ∀ᶠ y in 𝓝 (F.map p₀),
        ‖fderiv ℝ eΦ.symm y‖ ≤ ‖fderiv ℝ eΦ.symm (F.map p₀)‖ + 1 := by
      filter_upwards [hDsymm_cont.norm.eventually_lt
        (continuousAt_const (y := ‖fderiv ℝ eΦ.symm (F.map p₀)‖ + 1)) (by linarith)] with y hy
      exact hy.le
    rw [Metric.eventually_nhds_iff] at hdiff_nhds hbound_nhds
    obtain ⟨ra, hra, hdiff_a⟩ := hdiff_nhds
    obtain ⟨rb, hrb, hbound_b⟩ := hbound_nhds
    refine ⟨‖fderiv ℝ eΦ.symm (F.map p₀)‖ + 1, by positivity, min ra rb, lt_min hra hrb,
      fun y hy ↦ ?_⟩
    have hmvt := (convex_ball (F.map p₀) (min ra rb)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hdiff_a (Metric.ball_subset_ball (min_le_left _ _) hz))
      (fun z hz ↦ hbound_b (Metric.ball_subset_ball (min_le_right _ _) hz))
      (Metric.mem_ball_self (lt_min hra hrb)) hy
    simpa [dist_eq_norm] using hmvt
  obtain ⟨L, hL_pos, r₀, hr₀_pos, hsymm_bound⟩ := hsymm_lip
  have hF_cont : ContinuousAt F.map p₀ :=
    (F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp₀)).continuousAt
  have hev_p : ∀ᶠ p in 𝓝 p₀, (p, (0 : (chartTangentSpace F p₀)ᗮ)) ∈ eΦ.source ∧
      F.map p ∈ Metric.ball (F.map p₀) r₀ ∧ ‖p - p₀‖ < 1 := by
    have h1 : ∀ᶠ p in 𝓝 p₀, (p, (0 : (chartTangentSpace F p₀)ᗮ)) ∈ eΦ.source :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually_mem
        (eΦ.open_source.mem_nhds hsrc)
    have h2 : ∀ᶠ p in 𝓝 p₀, F.map p ∈ Metric.ball (F.map p₀) r₀ :=
      hF_cont.eventually (Metric.ball_mem_nhds (F.map p₀) hr₀_pos)
    have h3 : ∀ᶠ p in 𝓝 p₀, ‖p - p₀‖ < 1 := by
      filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
      simpa [Metric.mem_ball, dist_eq_norm] using hp
    exact h1.and (h2.and h3)
  rw [Metric.eventually_nhds_iff] at hev_p
  obtain ⟨ε₁, hε₁_pos, hε₁_prop⟩ := hev_p
  have hsymm_x₀ : eΦ.symm (F.map p₀) = (p₀, 0) := by
    have h0 : eΦ (p₀, 0) = F.map p₀ := by simp [heΦ_apply]
    rw [← h0]
    exact eΦ.left_inv hsrc
  refine extend_submanifold_dissipative_quadratic hH F hp₀ hQ_diff hQ_zero hcrit hnondeg
    (c := lam / L) (ε := min ε ε₁) (by positivity) (lt_min hε hε₁_pos) (fun p hp ↦ ?_)
  obtain ⟨hp_src, hp_ball, hp_lt1⟩ := hε₁_prop (Metric.ball_subset_ball (min_le_right _ _) hp)
  have hinv_p : eΦ.symm (F.map p) = (p, 0) := by
    have h0 : eΦ (p, 0) = F.map p := by simp [heΦ_apply]
    rw [← h0]
    exact eΦ.left_inv hp_src
  have hdist_le : ‖p - p₀‖ ≤ L * ‖F.map p - F.map p₀‖ := by
    have hb := hsymm_bound (F.map p) hp_ball
    rw [hinv_p, hsymm_x₀] at hb
    simpa [Prod.dist_eq, dist_eq_norm] using hb
  have hsq_le : ‖p - p₀‖ ^ 2 ≤ ‖p - p₀‖ := by
    nlinarith [norm_nonneg (p - p₀)]
  have hlin := hQ_lin p (Metric.ball_subset_ball (min_le_left _ _) hp)
  have hdiv : ‖p - p₀‖ / L ≤ ‖F.map p - F.map p₀‖ := (div_le_iff₀' hL_pos).mpr hdist_le
  calc fderiv ℝ H (F.map p) (fderiv ℝ F.map p (Q_param p))
      ≤ -lam * ‖F.map p - F.map p₀‖ := hlin
    _ ≤ -lam * (‖p - p₀‖ / L) := mul_le_mul_of_nonpos_left hdiv (by linarith)
    _ = -(lam / L) * ‖p - p₀‖ := by ring
    _ ≤ -(lam / L) * ‖p - p₀‖ ^ 2 := mul_le_mul_of_nonpos_left hsq_le
        (by linarith [show 0 < lam / L by positivity])

end SubmanifoldExtension

end Papers.arxiv_2410_11889
