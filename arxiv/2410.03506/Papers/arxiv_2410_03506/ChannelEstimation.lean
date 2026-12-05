module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03506.SystemDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Channel Estimation and Large-Scale Fading Identities

This module formalizes the deterministic Section II-A and Section IV properties of
`arXiv:2410.03506v1`:

1. **Channel vectors and norms**: squared Euclidean norm identities for the unicast and multicast
   channel vectors $\mathbf{c}_{n,u} = \beta_{n,u}^{1/2} \mathbf{h}_{n,u}$ and
   $\mathbf{t}_{n,m,k} = \lambda_{n,m,k}^{1/2} \mathbf{h}_{n,m,k}$, and Hermitian properties of
   `pilotInner`.
2. **Uplink pilot projection and orthonormal pilot books** (Equations (1)–(2)): exact recovery of
   the projected unicast pilot observation $\mathbf{\check{y}}_{n,p,u}$ and shared multicast pilot
   observation $\mathbf{\check{y}}_{n,p,m}$ under `IsOrthonormalPilotBook`, together with an
   explicit construction of an orthonormal pilot book whenever $|U| + |M| \le \tau$.
3. **MMSE channel estimation and proportionality identities** (Equation (3)): linearity of the
   aggregate multicast group estimate
   $\mathbf{\hat{t}}_{n,m} = \sum_{k \in \mathcal{K}_m} \mathbf{\hat{t}}_{n,m,k}$, equality of the
   mean-square forms for $\zeta_{n,m}$, scalar MMSE quadratic optimality and minimum error variance
   identities, variance bounds $0 \le \gamma_{n,u} \le \beta_{n,u}$ and
   $0 \le \xi_{n,m,k} \le \lambda_{n,m,k}$, and the collinearity and variance-ratio relations
   linking $\mathbf{\hat{t}}_{n,m,k}$, $\mathbf{\hat{t}}_{n,m}$, $\xi_{n,m,k}$, and $\zeta_{n,m}$.
4. **Large-scale fading and correlated shadowing model** (Section IV, Equation (51)): positivity
   and strict monotonicity of `pathLossDB` and `largeScaleFadingCoeff` with respect to distance and
   shadowing, and symmetry, non-negativity, and upper bounds for `shadowingCovariance`.

## Source correspondence

- `Globecom.tex`, lines 301–374 and 812–828 (`arXiv:2410.03506v1`): Equations (1)–(3) and
  Equation (51).
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators ComplexConjugate

section ChannelEstimation

variable {N U M : Type*} {K : M → Type*}

/-! ### Channel Vectors, Pilot Inner Products, and Squared Norms -/

/-- The squared Euclidean norm of a complex vector in $\mathbb{C}^L$ is non-negative. -/
theorem complexVecNormSq_nonneg {L : ℕ} (v : Fin L → ℂ) :
    0 ≤ complexVecNormSq v := by
  rw [complexVecNormSq_def]
  exact Finset.sum_nonneg (fun l _ ↦ Complex.normSq_nonneg (v l))

/-- Scaling a complex vector by a real scalar $c$ scales its squared Euclidean norm by $c^2$. -/
theorem complexVecNormSq_real_smul {L : ℕ} (c : ℝ) (v : Fin L → ℂ) :
    complexVecNormSq (fun l ↦ (c : ℂ) * v l) = c ^ 2 * complexVecNormSq v := by
  simp only [complexVecNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ ↦ ?_)
  rw [map_mul, Complex.normSq_ofReal, sq]

/-- Conjugating every entry of a complex vector preserves its squared Euclidean norm. -/
theorem complexVecNormSq_star {L : ℕ} (v : Fin L → ℂ) :
    complexVecNormSq (fun l ↦ star (v l)) = complexVecNormSq v := by
  simp only [complexVecNormSq_def]
  refine Finset.sum_congr rfl (fun l _ ↦ ?_)
  rw [Complex.star_def, Complex.normSq_conj]

/-- For $\beta_{n,u} \ge 0$, the squared Euclidean norm of the unicast channel vector
$\mathbf{c}_{n,u} = \beta_{n,u}^{1/2} \mathbf{h}_{n,u}$ satisfies
$\|\mathbf{c}_{n,u}\|^2 = \beta_{n,u} \|\mathbf{h}_{n,u}\|^2$. -/
theorem complexVecNormSq_unicastChannelVec {L : ℕ} (β_nu : ℝ) (h_nu : Fin L → ℂ)
    (hβ : 0 ≤ β_nu) :
    complexVecNormSq (unicastChannelVec β_nu h_nu) = β_nu * complexVecNormSq h_nu := by
  have h_eq : unicastChannelVec β_nu h_nu = fun l ↦ (Real.sqrt β_nu : ℂ) * h_nu l :=
    funext (unicastChannelVec_apply β_nu h_nu)
  rw [h_eq, complexVecNormSq_real_smul, Real.sq_sqrt hβ]

/-- For $\lambda_{n,m,k} \ge 0$, the squared Euclidean norm of the multicast channel vector
$\mathbf{t}_{n,m,k} = \lambda_{n,m,k}^{1/2} \mathbf{h}_{n,m,k}$ satisfies
$\|\mathbf{t}_{n,m,k}\|^2 = \lambda_{n,m,k} \|\mathbf{h}_{n,m,k}\|^2$. -/
theorem complexVecNormSq_multicastChannelVec {L : ℕ} (lam_nmk : ℝ) (h_nmk : Fin L → ℂ)
    (hlam : 0 ≤ lam_nmk) :
    complexVecNormSq (multicastChannelVec lam_nmk h_nmk) = lam_nmk * complexVecNormSq h_nmk := by
  have h_eq : multicastChannelVec lam_nmk h_nmk = fun l ↦ (Real.sqrt lam_nmk : ℂ) * h_nmk l :=
    funext (multicastChannelVec_apply lam_nmk h_nmk)
  rw [h_eq, complexVecNormSq_real_smul, Real.sq_sqrt hlam]

/-- Conjugate symmetry of the pilot Hermitian inner product:
$(\boldsymbol{\phi}^H \boldsymbol{\psi})^* = \boldsymbol{\psi}^H \boldsymbol{\phi}$. -/
theorem star_pilotInner {τ : ℕ} (φ ψ : Fin τ → ℂ) :
    star (pilotInner φ ψ) = pilotInner ψ φ := by
  simp only [pilotInner_def, star_sum]
  refine Finset.sum_congr rfl (fun t _ ↦ ?_)
  rw [star_mul, star_star]

/-- The Hermitian inner product of a pilot sequence with itself equals its squared Euclidean norm:
$\boldsymbol{\phi}^H \boldsymbol{\phi} = \|\boldsymbol{\phi}\|^2$. -/
theorem pilotInner_self_eq_complexVecNormSq {τ : ℕ} (φ : Fin τ → ℂ) :
    pilotInner φ φ = (complexVecNormSq φ : ℂ) := by
  rw [pilotInner_def, complexVecNormSq_def]
  push_cast
  refine Finset.sum_congr rfl (fun t _ ↦ ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

/-! ### Uplink Pilot Projection Identities and Orthonormal Pilot Books -/

/-- Every unicast pilot sequence in an orthonormal pilot book has unit squared norm:
$\|\boldsymbol{\phi}_u\|^2 = 1$. -/
theorem isOrthonormalPilotBook_unicast_normSq [DecidableEq U] [DecidableEq M] {τ : ℕ}
    {φ : U → Fin τ → ℂ} {φ_mc : M → Fin τ → ℂ}
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (u : U) :
    complexVecNormSq (φ u) = 1 := by
  have h := h_orth.unicast_orth u u
  rw [pilotInner_self_eq_complexVecNormSq] at h
  simp only [↓reduceIte] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- Every shared multicast pilot sequence in an orthonormal pilot book has unit squared norm:
$\|\boldsymbol{\varphi}_m\|^2 = 1$. -/
theorem isOrthonormalPilotBook_multicast_normSq [DecidableEq U] [DecidableEq M] {τ : ℕ}
    {φ : U → Fin τ → ℂ} {φ_mc : M → Fin τ → ℂ}
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (m : M) :
    complexVecNormSq (φ_mc m) = 1 := by
  have h := h_orth.multicast_orth m m
  rw [pilotInner_self_eq_complexVecNormSq] at h
  simp only [↓reduceIte] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- Projecting the received uplink pilot matrix $\mathbf{Y}_{n,p}$ onto the $u$-th unicast pilot
$\boldsymbol{\phi}_u$ under an orthonormal pilot book yields
$\mathbf{\check{y}}_{n,p,u} = \sqrt{\tau p_{\mathrm{ul}}}\,\mathbf{c}_{n,u} +
\mathbf{W}_{n,p}\boldsymbol{\phi}_u$. -/
theorem projectPilot_unicast_eq [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    [DecidableEq U] [DecidableEq M] {L τ : ℕ} (p_ul : ℝ)
    (c_n : U → Fin L → ℂ) (t_n : ∀ m : M, K m → Fin L → ℂ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (W_np : Fin L → Fin τ → ℂ)
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (u : U) (l : Fin L) :
    projectPilot (receivedPilotMatrix p_ul c_n t_n φ φ_mc W_np) (φ u) l =
      (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) * c_n u l + projectPilot W_np (φ u) l := by
  simp only [projectPilot_apply, receivedPilotMatrix_apply]
  have h_split :
      (∑ s : Fin τ,
        ((Real.sqrt ((τ : ℝ) * p_ul) : ℂ) * ∑ u' : U, c_n u' l * star (φ u' s) +
         (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) * ∑ m : M, ∑ k : K m, t_n m k l * star (φ_mc m s) +
         W_np l s) * φ u s) =
      (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) *
        (∑ u' : U, c_n u' l * pilotInner (φ u') (φ u)) +
      (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) *
        (∑ m : M, ∑ k : K m, t_n m k l * pilotInner (φ_mc m) (φ u)) +
      ∑ s : Fin τ, W_np l s * φ u s := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    congr 1
    · simp_rw [pilotInner_def, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u' _ ↦ ?_)
      refine Finset.sum_congr rfl (fun s _ ↦ by ring)
    · simp_rw [pilotInner_def, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m _ ↦ ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      refine Finset.sum_congr rfl (fun s _ ↦ by ring)
  rw [h_split]
  simp only [h_orth.unicast_orth, h_orth.cross_multicast_unicast, mul_zero,
    Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Projecting the received uplink pilot matrix $\mathbf{Y}_{n,p}$ onto the $m$-th shared multicast
pilot $\boldsymbol{\varphi}_m$ under an orthonormal pilot book yields
$\mathbf{\check{y}}_{n,p,m} = \sqrt{\tau p_{\mathrm{ul}}} \sum_{k \in \mathcal{K}_m}
\mathbf{t}_{n,m,k} + \mathbf{W}_{n,p}\boldsymbol{\varphi}_m$. -/
theorem projectPilot_multicast_eq [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    [DecidableEq U] [DecidableEq M] {L τ : ℕ} (p_ul : ℝ)
    (c_n : U → Fin L → ℂ) (t_n : ∀ m : M, K m → Fin L → ℂ)
    (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)
    (W_np : Fin L → Fin τ → ℂ)
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (m : M) (l : Fin L) :
    projectPilot (receivedPilotMatrix p_ul c_n t_n φ φ_mc W_np) (φ_mc m) l =
      (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) * (∑ k : K m, t_n m k l) +
      projectPilot W_np (φ_mc m) l := by
  simp only [projectPilot_apply, receivedPilotMatrix_apply]
  have h_split :
      (∑ s : Fin τ,
        ((Real.sqrt ((τ : ℝ) * p_ul) : ℂ) * ∑ u' : U, c_n u' l * star (φ u' s) +
         (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) * ∑ m' : M, ∑ k : K m', t_n m' k l * star (φ_mc m' s) +
         W_np l s) * φ_mc m s) =
      (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) *
        (∑ u' : U, c_n u' l * pilotInner (φ u') (φ_mc m)) +
      (Real.sqrt ((τ : ℝ) * p_ul) : ℂ) *
        (∑ m' : M, (∑ k : K m', t_n m' k l) * pilotInner (φ_mc m') (φ_mc m)) +
      ∑ s : Fin τ, W_np l s * φ_mc m s := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    congr 1
    · simp_rw [pilotInner_def, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u' _ ↦ ?_)
      refine Finset.sum_congr rfl (fun s _ ↦ by ring)
    · simp_rw [pilotInner_def]
      simp_rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m' _ ↦ ?_)
      refine Finset.sum_congr rfl (fun s _ ↦ ?_)
      refine Finset.sum_congr rfl (fun k _ ↦ by ring)
  rw [h_split]
  simp only [h_orth.cross_unicast_multicast, h_orth.multicast_orth, mul_zero,
    Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Standard coordinate basis vector $\mathbf{e}_i \in \mathbb{C}^\tau$ used to construct mutually
orthogonal length-$\tau$ pilot sequences when $U + M \le \tau$. -/
def stdBasisPilot {τ : ℕ} (i : Fin τ) : Fin τ → ℂ :=
  fun t ↦ if t = i then 1 else 0

/-- Coordinate evaluation of `stdBasisPilot`. -/
@[simp]
lemma stdBasisPilot_apply {τ : ℕ} (i t : Fin τ) :
    stdBasisPilot i t = if t = i then 1 else 0 := by rfl

/-- The pilot Hermitian inner product of two standard coordinate basis vectors is the Kronecker
delta $\delta_{i,j}$. -/
theorem pilotInner_stdBasisPilot {τ : ℕ} (i j : Fin τ) :
    pilotInner (stdBasisPilot i) (stdBasisPilot j) = if i = j then 1 else 0 := by
  rw [pilotInner_def]
  simp only [stdBasisPilot_apply]
  have h_eq :
      (∑ t : Fin τ, star (if t = i then (1 : ℂ) else 0) * (if t = j then 1 else 0)) =
      ∑ t : Fin τ, if t = i then (if t = j then (1 : ℂ) else 0) else 0 := by
    refine Finset.sum_congr rfl (fun t _ ↦ ?_)
    split_ifs <;> simp
  rw [h_eq]
  simp

/-- Standard orthonormal unicast pilot sequence $\boldsymbol{\phi}_u \in \mathbb{C}^\tau$ for
$u \in \mathrm{Fin}\,U_{\mathrm{card}}$ when $U_{\mathrm{card}} + M_{\mathrm{card}} \le \tau$. -/
def stdUnicastPilot {U_card M_card τ : ℕ} (h_tau : U_card + M_card ≤ τ)
    (u : Fin U_card) : Fin τ → ℂ :=
  stdBasisPilot ⟨u.1, by omega⟩

/-- Definitional expansion of `stdUnicastPilot`. -/
lemma stdUnicastPilot_def {U_card M_card τ : ℕ} (h_tau : U_card + M_card ≤ τ)
    (u : Fin U_card) :
    stdUnicastPilot h_tau u = stdBasisPilot ⟨u.1, by omega⟩ := by rfl

/-- Standard orthonormal shared multicast pilot sequence
$\boldsymbol{\varphi}_m \in \mathbb{C}^\tau$ for $m \in \mathrm{Fin}\,M_{\mathrm{card}}$ when
$U_{\mathrm{card}} + M_{\mathrm{card}} \le \tau$. -/
def stdMulticastPilot {U_card M_card τ : ℕ} (h_tau : U_card + M_card ≤ τ)
    (m : Fin M_card) : Fin τ → ℂ :=
  stdBasisPilot ⟨U_card + m.1, by omega⟩

/-- Definitional expansion of `stdMulticastPilot`. -/
lemma stdMulticastPilot_def {U_card M_card τ : ℕ} (h_tau : U_card + M_card ≤ τ)
    (m : Fin M_card) :
    stdMulticastPilot h_tau m = stdBasisPilot ⟨U_card + m.1, by omega⟩ := by rfl

/-- Whenever $U_{\mathrm{card}} + M_{\mathrm{card}} \le \tau$, `stdUnicastPilot` and
`stdMulticastPilot` form an orthonormal pilot book of $U_{\mathrm{card}}$ unicast pilots and
$M_{\mathrm{card}}$ multicast pilots in $\mathbb{C}^\tau$. -/
theorem isOrthonormalPilotBook_std {U_card M_card τ : ℕ} (h_tau : U_card + M_card ≤ τ) :
    IsOrthonormalPilotBook (stdUnicastPilot h_tau) (stdMulticastPilot h_tau) where
  unicast_orth u' u := by
    rw [stdUnicastPilot_def, stdUnicastPilot_def, pilotInner_stdBasisPilot]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; exact Fin.ext (Fin.mk.inj_iff.mp h1)
    · exfalso; apply h1; exact Fin.ext (by simp [h2])
    · rfl
  multicast_orth m' m := by
    rw [stdMulticastPilot_def, stdMulticastPilot_def, pilotInner_stdBasisPilot]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; exact Fin.ext (by have := Fin.mk.inj_iff.mp h1; omega)
    · exfalso; apply h1; exact Fin.ext (by simp [h2])
    · rfl
  cross_unicast_multicast u m := by
    rw [stdUnicastPilot_def, stdMulticastPilot_def, pilotInner_stdBasisPilot]
    split_ifs with h1
    · exfalso
      have := Fin.mk.inj_iff.mp h1
      omega
    · rfl
  cross_multicast_unicast m u := by
    rw [stdMulticastPilot_def, stdUnicastPilot_def, pilotInner_stdBasisPilot]
    split_ifs with h1
    · exfalso
      have := Fin.mk.inj_iff.mp h1
      omega
    · rfl

/-- For any finite index types $U$ and $M$ satisfying $|U| + |M| \le \tau$, there exists a
mutually orthonormal pilot book $(\boldsymbol{\phi}, \boldsymbol{\varphi})$ of length $\tau$. -/
theorem exists_isOrthonormalPilotBook [Fintype U] [Fintype M] [DecidableEq U] [DecidableEq M]
    {τ : ℕ} (h_tau : Fintype.card U + Fintype.card M ≤ τ) :
    ∃ (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ), IsOrthonormalPilotBook φ φ_mc := by
  let eU := Fintype.equivFin U
  let eM := Fintype.equivFin M
  have h_std := isOrthonormalPilotBook_std h_tau
  refine ⟨fun u ↦ stdUnicastPilot h_tau (eU u), fun m ↦ stdMulticastPilot h_tau (eM m), ?_⟩
  refine
    { unicast_orth := fun u' u ↦ by
        rw [h_std.unicast_orth (eU u') (eU u)]
        simp [eU.injective.eq_iff]
      multicast_orth := fun m' m ↦ by
        rw [h_std.multicast_orth (eM m') (eM m)]
        simp [eM.injective.eq_iff]
      cross_unicast_multicast := fun u m ↦ h_std.cross_unicast_multicast (eU u) (eM m)
      cross_multicast_unicast := fun m u ↦ h_std.cross_multicast_unicast (eM m) (eU u) }

/-! ### MMSE Channel Estimation, Scalar Optimality, and Proportionality Identities -/

/-- The aggregate multicast group MMSE coefficient equals the sum of the individual multicast user
MMSE coefficients across $k \in \mathcal{K}_m$. -/
theorem multicastGroupMMSECoeff_eq_sum {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) :
    multicastGroupMMSECoeff τ p_ul lam_nm =
      ∑ k : K m, multicastUserMMSECoeff τ p_ul lam_nm k := by
  simp_rw [multicastGroupMMSECoeff_def, multicastUserMMSECoeff_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- The aggregate multicast group channel estimate $\mathbf{\hat{t}}_{n,m}$ equals the sum of the
individual user MMSE channel estimates $\sum_{k \in \mathcal{K}_m} \mathbf{\hat{t}}_{n,m,k}$. -/
theorem multicastGroupChannelEst_eq_sum {L : ℕ} {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (y_npm : Fin L → ℂ) (l : Fin L) :
    multicastGroupChannelEst τ p_ul lam_nm y_npm l =
      ∑ k : K m, multicastUserChannelEst τ p_ul lam_nm k y_npm l := by
  simp only [multicastGroupChannelEst_apply, multicastUserChannelEst_apply,
    multicastGroupMMSECoeff_eq_sum, Complex.ofReal_sum, Finset.sum_mul]

/-- For $\tau p_{\mathrm{ul}} \ge 0$, the aggregate multicast group estimation mean-square
$\zeta_{n,m}$ simplifies to
$\frac{\tau p_{\mathrm{ul}} (\sum_{k \in \mathcal{K}_m} \lambda_{n,m,k})^2}
{\tau p_{\mathrm{ul}} \sum_{k \in \mathcal{K}_m} \lambda_{n,m,k} + 1}$. -/
theorem multicastGroupEstVar_eq {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (h_tp : 0 ≤ τ * p_ul) :
    multicastGroupEstVar τ p_ul lam_nm =
      τ * p_ul * (∑ k : K m, lam_nm k) ^ 2 / (τ * p_ul * (∑ k : K m, lam_nm k) + 1) := by
  rw [multicastGroupEstVar_def, mul_pow, Real.sq_sqrt h_tp]

/-- Scalar mean-square estimation error $\mathbb{E}[|c_{n,u,l} - \alpha \check{y}_{n,p,u,l}|^2]$ for
a linear scalar estimator $\alpha \in \mathbb{R}$ of a zero-mean channel component with variance
$\beta_{n,u}$ from a pilot observation with $\mathbb{E}[|\check{y}_{n,p,u,l}|^2] =
\tau p_{\mathrm{ul}} \beta_{n,u} + 1$ and
$\mathbb{E}[\mathrm{Re}(c_{n,u,l} \check{y}_{n,p,u,l}^*)] =
\sqrt{\tau p_{\mathrm{ul}}}\,\beta_{n,u}$. -/
noncomputable def unicastScalarMSE (τ p_ul β_nu α : ℝ) : ℝ :=
  β_nu - 2 * α * Real.sqrt (τ * p_ul) * β_nu + α ^ 2 * (τ * p_ul * β_nu + 1)

/-- Definitional expansion of `unicastScalarMSE`. -/
lemma unicastScalarMSE_def (τ p_ul β_nu α : ℝ) :
    unicastScalarMSE τ p_ul β_nu α =
      β_nu - 2 * α * Real.sqrt (τ * p_ul) * β_nu + α ^ 2 * (τ * p_ul * β_nu + 1) := by rfl

/-- The unicast MMSE estimation error variance $\beta_{n,u} - \gamma_{n,u}$ equals
$\frac{\beta_{n,u}}{\tau p_{\mathrm{ul}} \beta_{n,u} + 1}$. -/
theorem unicastEstErrorVar_eq (τ p_ul β_nu : ℝ) (h_denom : τ * p_ul * β_nu + 1 ≠ 0) :
    β_nu - unicastEstVar τ p_ul β_nu = β_nu / (τ * p_ul * β_nu + 1) := by
  rw [unicastEstVar_def, sub_eq_iff_eq_add, ← add_div, eq_div_iff h_denom]
  ring

private lemma completion_of_sq_div (S α num D : ℝ) (hD : D ≠ 0) :
    S - 2 * α * num + α ^ 2 * D =
      D * (α - num / D) ^ 2 + (S - num ^ 2 / D) := by
  have h1 : D * (α - num / D) ^ 2 = D * α ^ 2 - 2 * α * num + num ^ 2 / D := by
    calc
      D * (α - num / D) ^ 2
        = D * α ^ 2 - 2 * α * (D * (num / D)) + D * (num / D) * (num / D) := by ring
      _ = D * α ^ 2 - 2 * α * num + num * (num / D) := by
        rw [mul_div_cancel₀ num hD]
      _ = D * α ^ 2 - 2 * α * num + num ^ 2 / D := by ring
  linarith

/-- Completion-of-the-square identity for the unicast scalar MSE around `unicastMMSECoeff`. -/
theorem unicastScalarMSE_eq_sq_add (τ p_ul β_nu α : ℝ)
    (h_tp : 0 ≤ τ * p_ul) (h_denom : τ * p_ul * β_nu + 1 ≠ 0) :
    unicastScalarMSE τ p_ul β_nu α =
      (τ * p_ul * β_nu + 1) * (α - unicastMMSECoeff τ p_ul β_nu) ^ 2 +
      (β_nu - unicastEstVar τ p_ul β_nu) := by
  rw [unicastScalarMSE_def, unicastMMSECoeff_def, unicastEstVar_def]
  have h_sq : τ * p_ul * β_nu ^ 2 = (Real.sqrt (τ * p_ul) * β_nu) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h_tp]
  rw [h_sq, mul_assoc (2 * α)]
  exact completion_of_sq_div β_nu α (Real.sqrt (τ * p_ul) * β_nu) (τ * p_ul * β_nu + 1) h_denom

/-- Evaluating `unicastScalarMSE` at `unicastMMSECoeff` achieves the MMSE error variance
$\beta_{n,u} - \gamma_{n,u}$. -/
theorem unicastScalarMSE_at_mmseCoeff (τ p_ul β_nu : ℝ)
    (h_tp : 0 ≤ τ * p_ul) (h_denom : τ * p_ul * β_nu + 1 ≠ 0) :
    unicastScalarMSE τ p_ul β_nu (unicastMMSECoeff τ p_ul β_nu) =
      β_nu - unicastEstVar τ p_ul β_nu := by
  rw [unicastScalarMSE_eq_sq_add τ p_ul β_nu _ h_tp h_denom]
  ring

/-- `unicastMMSECoeff` globally minimizes `unicastScalarMSE` over all $\alpha \in \mathbb{R}$. -/
theorem unicastScalarMSE_min (τ p_ul β_nu α : ℝ)
    (h_tp : 0 ≤ τ * p_ul) (h_β : 0 ≤ β_nu) :
    unicastScalarMSE τ p_ul β_nu (unicastMMSECoeff τ p_ul β_nu) ≤
      unicastScalarMSE τ p_ul β_nu α := by
  have h_pos : 0 < τ * p_ul * β_nu + 1 := by positivity
  rw [unicastScalarMSE_at_mmseCoeff τ p_ul β_nu h_tp (ne_of_gt h_pos),
    unicastScalarMSE_eq_sq_add τ p_ul β_nu α h_tp (ne_of_gt h_pos)]
  linarith [mul_nonneg (le_of_lt h_pos) (sq_nonneg (α - unicastMMSECoeff τ p_ul β_nu))]

/-- `unicastMMSECoeff` is the unique minimizer of `unicastScalarMSE`. -/
theorem unicastScalarMSE_eq_min_iff (τ p_ul β_nu α : ℝ)
    (h_tp : 0 ≤ τ * p_ul) (h_β : 0 ≤ β_nu) :
    unicastScalarMSE τ p_ul β_nu α = β_nu - unicastEstVar τ p_ul β_nu ↔
      α = unicastMMSECoeff τ p_ul β_nu := by
  have h_pos : 0 < τ * p_ul * β_nu + 1 := by positivity
  rw [unicastScalarMSE_eq_sq_add τ p_ul β_nu α h_tp (ne_of_gt h_pos)]
  constructor
  · intro h
    have h_zero : (τ * p_ul * β_nu + 1) * (α - unicastMMSECoeff τ p_ul β_nu) ^ 2 = 0 := by
      linarith
    rcases mul_eq_zero.mp h_zero with h_d | h_sq
    · linarith
    · linarith [sq_eq_zero_iff.mp h_sq]
  · rintro rfl
    ring

/-- Scalar mean-square estimation error $\mathbb{E}[|t_{n,m,k,l} - \alpha \check{y}_{n,p,m,l}|^2]$
for a linear scalar estimator $\alpha \in \mathbb{R}$ of multicast user $k$'s channel component from
the shared multicast pilot observation $\check{y}_{n,p,m,l}$. -/
noncomputable def multicastUserScalarMSE {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) (α : ℝ) : ℝ :=
  lam_nm k - 2 * α * Real.sqrt (τ * p_ul) * lam_nm k +
    α ^ 2 * (τ * p_ul * (∑ t : K m, lam_nm t) + 1)

/-- Definitional expansion of `multicastUserScalarMSE`. -/
lemma multicastUserScalarMSE_def {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) (α : ℝ) :
    multicastUserScalarMSE τ p_ul lam_nm k α =
      lam_nm k - 2 * α * Real.sqrt (τ * p_ul) * lam_nm k +
        α ^ 2 * (τ * p_ul * (∑ t : K m, lam_nm t) + 1) := by rfl

/-- Completion-of-the-square identity for the multicast user scalar MSE around
`multicastUserMMSECoeff`. -/
theorem multicastUserScalarMSE_eq_sq_add {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) (α : ℝ)
    (h_tp : 0 ≤ τ * p_ul) (h_denom : τ * p_ul * (∑ t : K m, lam_nm t) + 1 ≠ 0) :
    multicastUserScalarMSE τ p_ul lam_nm k α =
      (τ * p_ul * (∑ t : K m, lam_nm t) + 1) *
        (α - multicastUserMMSECoeff τ p_ul lam_nm k) ^ 2 +
      (lam_nm k - multicastUserEstVar τ p_ul lam_nm k) := by
  rw [multicastUserScalarMSE_def, multicastUserMMSECoeff_def, multicastUserEstVar_def]
  have h_sq : τ * p_ul * (lam_nm k) ^ 2 = (Real.sqrt (τ * p_ul) * lam_nm k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h_tp]
  rw [h_sq, mul_assoc (2 * α)]
  exact completion_of_sq_div (lam_nm k) α (Real.sqrt (τ * p_ul) * lam_nm k)
    (τ * p_ul * (∑ t : K m, lam_nm t) + 1) h_denom

/-- `multicastUserMMSECoeff` globally minimizes `multicastUserScalarMSE` over all
$\alpha \in \mathbb{R}$ with minimum error variance $\lambda_{n,m,k} - \xi_{n,m,k}$. -/
theorem multicastUserScalarMSE_min {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) (α : ℝ)
    (h_tp : 0 ≤ τ * p_ul) (h_sum : 0 ≤ ∑ t : K m, lam_nm t) :
    lam_nm k - multicastUserEstVar τ p_ul lam_nm k ≤
      multicastUserScalarMSE τ p_ul lam_nm k α := by
  have h_pos : 0 < τ * p_ul * (∑ t : K m, lam_nm t) + 1 := by positivity
  rw [multicastUserScalarMSE_eq_sq_add τ p_ul lam_nm k α h_tp (ne_of_gt h_pos)]
  linarith [mul_nonneg (le_of_lt h_pos) (sq_nonneg (α - multicastUserMMSECoeff τ p_ul lam_nm k))]

/-- Scalar mean-square estimation error
$\mathbb{E}[|\sum_{k \in \mathcal{K}_m} t_{n,m,k,l} - \alpha \check{y}_{n,p,m,l}|^2]$ for a linear
scalar estimator $\alpha \in \mathbb{R}$ of the aggregate multicast group channel component. -/
noncomputable def multicastGroupScalarMSE {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (α : ℝ) : ℝ :=
  (∑ k : K m, lam_nm k) - 2 * α * Real.sqrt (τ * p_ul) * (∑ k : K m, lam_nm k) +
    α ^ 2 * (τ * p_ul * (∑ k : K m, lam_nm k) + 1)

/-- Definitional expansion of `multicastGroupScalarMSE`. -/
lemma multicastGroupScalarMSE_def {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (α : ℝ) :
    multicastGroupScalarMSE τ p_ul lam_nm α =
      (∑ k : K m, lam_nm k) - 2 * α * Real.sqrt (τ * p_ul) * (∑ k : K m, lam_nm k) +
        α ^ 2 * (τ * p_ul * (∑ k : K m, lam_nm k) + 1) := by rfl

/-- Completion-of-the-square identity for the aggregate multicast group scalar MSE around
`multicastGroupMMSECoeff`. -/
theorem multicastGroupScalarMSE_eq_sq_add {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (α : ℝ)
    (h_denom : τ * p_ul * (∑ k : K m, lam_nm k) + 1 ≠ 0) :
    multicastGroupScalarMSE τ p_ul lam_nm α =
      (τ * p_ul * (∑ k : K m, lam_nm k) + 1) *
        (α - multicastGroupMMSECoeff τ p_ul lam_nm) ^ 2 +
      ((∑ k : K m, lam_nm k) - multicastGroupEstVar τ p_ul lam_nm) := by
  rw [multicastGroupScalarMSE_def, multicastGroupMMSECoeff_def, multicastGroupEstVar_def,
    mul_assoc (2 * α)]
  exact completion_of_sq_div (∑ k : K m, lam_nm k) α
    (Real.sqrt (τ * p_ul) * (∑ k : K m, lam_nm k))
    (τ * p_ul * (∑ k : K m, lam_nm k) + 1) h_denom

/-- The aggregate multicast group estimation error variance
$(\sum_{k \in \mathcal{K}_m} \lambda_{n,m,k}) - \zeta_{n,m}$ equals
$\frac{\sum_{k \in \mathcal{K}_m} \lambda_{n,m,k}}
{\tau p_{\mathrm{ul}} \sum_{k \in \mathcal{K}_m} \lambda_{n,m,k} + 1}$. -/
theorem multicastGroupEstErrorVar_eq {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (h_tp : 0 ≤ τ * p_ul)
    (h_denom : τ * p_ul * (∑ k : K m, lam_nm k) + 1 ≠ 0) :
    (∑ k : K m, lam_nm k) - multicastGroupEstVar τ p_ul lam_nm =
      (∑ k : K m, lam_nm k) / (τ * p_ul * (∑ k : K m, lam_nm k) + 1) := by
  rw [multicastGroupEstVar_eq τ p_ul lam_nm h_tp]
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff h_denom]
  ring

/-- Non-negativity of the unicast channel estimate variance $\gamma_{n,u} \ge 0$. -/
theorem unicastEstVar_nonneg (τ p_ul β_nu : ℝ)
    (h_tp : 0 ≤ τ * p_ul) (h_β : 0 ≤ β_nu) :
    0 ≤ unicastEstVar τ p_ul β_nu := by
  rw [unicastEstVar_def]
  positivity

/-- The unicast channel estimate variance never exceeds the true channel variance:
$\gamma_{n,u} \le \beta_{n,u}$. -/
theorem unicastEstVar_le (τ p_ul β_nu : ℝ)
    (h_tp : 0 ≤ τ * p_ul) (h_β : 0 ≤ β_nu) :
    unicastEstVar τ p_ul β_nu ≤ β_nu := by
  have h_pos : 0 < τ * p_ul * β_nu + 1 := by positivity
  have h_diff := unicastEstErrorVar_eq τ p_ul β_nu (ne_of_gt h_pos)
  have h_nonneg : 0 ≤ β_nu / (τ * p_ul * β_nu + 1) := div_nonneg h_β (le_of_lt h_pos)
  linarith

/-- For $\beta_{n,u} > 0$, the unicast channel estimate variance is strictly smaller than the true
channel variance: $\gamma_{n,u} < \beta_{n,u}$. -/
theorem unicastEstVar_lt (τ p_ul β_nu : ℝ)
    (h_tp : 0 ≤ τ * p_ul) (h_β : 0 < β_nu) :
    unicastEstVar τ p_ul β_nu < β_nu := by
  have h_pos : 0 < τ * p_ul * β_nu + 1 := by positivity
  have h_diff := unicastEstErrorVar_eq τ p_ul β_nu (ne_of_gt h_pos)
  have h_div_pos : 0 < β_nu / (τ * p_ul * β_nu + 1) := div_pos h_β h_pos
  linarith

/-- Non-negativity of the multicast user channel estimate variance $\xi_{n,m,k} \ge 0$. -/
theorem multicastUserEstVar_nonneg {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m)
    (h_tp : 0 ≤ τ * p_ul) (h_sum : 0 ≤ ∑ t : K m, lam_nm t) :
    0 ≤ multicastUserEstVar τ p_ul lam_nm k := by
  rw [multicastUserEstVar_def]
  positivity

/-- The multicast user channel estimate variance never exceeds the true channel variance:
$\xi_{n,m,k} \le \lambda_{n,m,k}$. -/
theorem multicastUserEstVar_le {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m)
    (h_tp : 0 ≤ τ * p_ul) (h_lam : ∀ t : K m, 0 ≤ lam_nm t) :
    multicastUserEstVar τ p_ul lam_nm k ≤ lam_nm k := by
  rw [multicastUserEstVar_def]
  have h_sum_nonneg : 0 ≤ ∑ t : K m, lam_nm t := Finset.sum_nonneg (fun t _ ↦ h_lam t)
  have h_pos : 0 < τ * p_ul * (∑ t : K m, lam_nm t) + 1 := by positivity
  rw [div_le_iff₀ h_pos]
  have h_le_sum : lam_nm k ≤ ∑ t : K m, lam_nm t :=
    Finset.single_le_sum (fun t _ ↦ h_lam t) (Finset.mem_univ k)
  have h_mul : τ * p_ul * (lam_nm k) ^ 2 ≤ τ * p_ul * lam_nm k * (∑ t : K m, lam_nm t) := by
    have h1 : (lam_nm k) ^ 2 ≤ lam_nm k * (∑ t : K m, lam_nm t) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left h_le_sum (h_lam k)
    calc
      τ * p_ul * (lam_nm k) ^ 2 ≤ τ * p_ul * (lam_nm k * (∑ t : K m, lam_nm t)) :=
        mul_le_mul_of_nonneg_left h1 h_tp
      _ = τ * p_ul * lam_nm k * (∑ t : K m, lam_nm t) := by ring
  linarith [h_lam k]

/-- Non-negativity of the aggregate multicast group channel estimate variance
$\zeta_{n,m} \ge 0$. -/
theorem multicastGroupEstVar_nonneg {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (h_tp : 0 ≤ τ * p_ul) (h_sum : 0 ≤ ∑ t : K m, lam_nm t) :
    0 ≤ multicastGroupEstVar τ p_ul lam_nm := by
  rw [multicastGroupEstVar_def]
  positivity

/-- Proportionality between the individual multicast user MMSE filter coefficient and the aggregate
multicast group MMSE filter coefficient:
$(\sum_{t \in \mathcal{K}_m} \lambda_{n,m,t}) \alpha_{n,m,k} = \lambda_{n,m,k} \alpha_{n,m}$. -/
theorem multicastUserChannelEst_proportional {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) :
    (∑ t : K m, lam_nm t) * multicastUserMMSECoeff τ p_ul lam_nm k =
      lam_nm k * multicastGroupMMSECoeff τ p_ul lam_nm := by
  rw [multicastUserMMSECoeff_def, multicastGroupMMSECoeff_def]
  ring

/-- Collinearity of the individual multicast user channel estimate $\mathbf{\hat{t}}_{n,m,k}$ and
the aggregate group channel estimate $\mathbf{\hat{t}}_{n,m}$:
$(\sum_{t \in \mathcal{K}_m} \lambda_{n,m,t}) \mathbf{\hat{t}}_{n,m,k} =
\lambda_{n,m,k} \mathbf{\hat{t}}_{n,m}$. -/
theorem multicastUserChannelEst_collinear {L : ℕ} {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) (y_npm : Fin L → ℂ) (l : Fin L) :
    ((∑ t : K m, lam_nm t : ℝ) : ℂ) * multicastUserChannelEst τ p_ul lam_nm k y_npm l =
      (lam_nm k : ℂ) * multicastGroupChannelEst τ p_ul lam_nm y_npm l := by
  simp only [multicastUserChannelEst_apply, multicastGroupChannelEst_apply, ← mul_assoc]
  congr 1
  exact_mod_cast multicastUserChannelEst_proportional τ p_ul lam_nm k

/-- Variance proportionality linking $\xi_{n,m,k}$ and $\zeta_{n,m}$:
$\xi_{n,m,k} (\sum_{t \in \mathcal{K}_m} \lambda_{n,m,t})^2 = \lambda_{n,m,k}^2 \zeta_{n,m}$. -/
theorem multicastUserEstVar_mul_groupEstVar {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m) (h_tp : 0 ≤ τ * p_ul) :
    multicastUserEstVar τ p_ul lam_nm k * (∑ t : K m, lam_nm t) ^ 2 =
      (lam_nm k) ^ 2 * multicastGroupEstVar τ p_ul lam_nm := by
  rw [multicastGroupEstVar_eq τ p_ul lam_nm h_tp, multicastUserEstVar_def]
  ring

/-- Closed-form square root of the aggregate multicast group variance $\sqrt{\zeta_{n,m}}$. -/
theorem sqrt_multicastGroupEstVar {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (h_sum : 0 ≤ ∑ t : K m, lam_nm t) :
    Real.sqrt (multicastGroupEstVar τ p_ul lam_nm) =
      Real.sqrt (τ * p_ul) * (∑ t : K m, lam_nm t) /
        Real.sqrt (τ * p_ul * (∑ t : K m, lam_nm t) + 1) := by
  rw [multicastGroupEstVar_def, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) h_sum)]

/-- Closed-form ratio $\frac{\xi_{n,m,k}}{\sqrt{\zeta_{n,m}}}$ appearing in the reformulated
multicast SINR numerator $U_{m,k}(\boldsymbol{\theta})$. -/
theorem multicastUserEstVar_div_sqrt_groupEstVar {m : M} [Fintype (K m)] (τ p_ul : ℝ)
    (lam_nm : K m → ℝ) (k : K m)
    (h_tp : 0 < τ * p_ul) (h_sum : 0 < ∑ t : K m, lam_nm t) :
    multicastUserEstVar τ p_ul lam_nm k / Real.sqrt (multicastGroupEstVar τ p_ul lam_nm) =
      Real.sqrt (τ * p_ul) * (lam_nm k) ^ 2 /
        ((∑ t : K m, lam_nm t) * Real.sqrt (τ * p_ul * (∑ t : K m, lam_nm t) + 1)) := by
  rw [sqrt_multicastGroupEstVar τ p_ul lam_nm (le_of_lt h_sum), multicastUserEstVar_def]
  have h_denom_pos : 0 < τ * p_ul * (∑ t : K m, lam_nm t) + 1 := by positivity
  have h_sqrt_tp_ne : Real.sqrt (τ * p_ul) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h_tp)
  have h_sum_ne : (∑ t : K m, lam_nm t) ≠ 0 := ne_of_gt h_sum
  have h_sqrt_d_ne : Real.sqrt (τ * p_ul * (∑ t : K m, lam_nm t) + 1) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr h_denom_pos)
  have h_tp_sq : τ * p_ul * (lam_nm k) ^ 2 =
      Real.sqrt (τ * p_ul) * Real.sqrt (τ * p_ul) * (lam_nm k) ^ 2 := by
    rw [Real.mul_self_sqrt (le_of_lt h_tp)]
  have h_d_sq : τ * p_ul * (∑ t : K m, lam_nm t) + 1 =
      Real.sqrt (τ * p_ul * (∑ t : K m, lam_nm t) + 1) *
        Real.sqrt (τ * p_ul * (∑ t : K m, lam_nm t) + 1) := by
    rw [Real.mul_self_sqrt (le_of_lt h_denom_pos)]
  rw [h_tp_sq]
  nth_rw 1 [h_d_sq]
  field_simp

end ChannelEstimation

/-! ### Section IV: Large-Scale Fading and Correlated Shadowing Model -/

section LargeScaleModel

/-- The large-scale fading coefficient $\beta_{n,u} = 10^{\mathrm{PL}^d / 10} 10^{F / 10}$ is
strictly positive for all distances $d$ and shadowing values $F_{\mathrm{dB}}$. -/
theorem largeScaleFadingCoeff_pos (d F_dB : ℝ) :
    0 < largeScaleFadingCoeff d F_dB := by
  rw [largeScaleFadingCoeff_def]
  positivity

/-- The path loss $\mathrm{PL}^d = -30.5 - 36.7 \log_{10}(d)$ is strictly decreasing with respect
to distance $d > 0$. -/
theorem pathLossDB_strictAntiOn {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    pathLossDB d₂ < pathLossDB d₁ := by
  rw [pathLossDB_def, pathLossDB_def]
  have h_log : Real.log d₁ < Real.log d₂ := Real.log_lt_log hd₁ hd
  have h_log10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h_div : Real.log d₁ / Real.log 10 < Real.log d₂ / Real.log 10 :=
    div_lt_div_of_pos_right h_log h_log10
  linarith

/-- The large-scale fading coefficient `largeScaleFadingCoeff d F_dB` is strictly decreasing with
respect to distance $d > 0$ for fixed shadowing $F_{\mathrm{dB}}$. -/
theorem largeScaleFadingCoeff_strictAnti_dist {d₁ d₂ : ℝ} (F_dB : ℝ)
    (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    largeScaleFadingCoeff d₂ F_dB < largeScaleFadingCoeff d₁ F_dB := by
  rw [largeScaleFadingCoeff_def, largeScaleFadingCoeff_def]
  have h_pl : pathLossDB d₂ / 10 < pathLossDB d₁ / 10 := by
    linarith [pathLossDB_strictAntiOn hd₁ hd]
  have h_pow : (10 : ℝ) ^ (pathLossDB d₂ / 10) < (10 : ℝ) ^ (pathLossDB d₁ / 10) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h_pl
  have h_sh_pos : 0 < (10 : ℝ) ^ (F_dB / 10) := by positivity
  exact mul_lt_mul_of_pos_right h_pow h_sh_pos

/-- The large-scale fading coefficient `largeScaleFadingCoeff d F_dB` is strictly increasing with
respect to the shadowing term $F_{\mathrm{dB}}$ for fixed distance $d$. -/
theorem largeScaleFadingCoeff_strictMono_shadowing (d : ℝ) {F₁ F₂ : ℝ} (hF : F₁ < F₂) :
    largeScaleFadingCoeff d F₁ < largeScaleFadingCoeff d F₂ := by
  rw [largeScaleFadingCoeff_def, largeScaleFadingCoeff_def]
  have h_exp : F₁ / 10 < F₂ / 10 := by linarith
  have h_pow : (10 : ℝ) ^ (F₁ / 10) < (10 : ℝ) ^ (F₂ / 10) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h_exp
  have h_pl_pos : 0 < (10 : ℝ) ^ (pathLossDB d / 10) := by positivity
  exact mul_lt_mul_of_pos_left h_pow h_pl_pos

/-- At zero user separation ($\omega = 0$) and the same AP ($j = n$), the shadowing variance
equals $4^2 = 16$ ($\mathrm{dB}^2$). -/
@[simp]
theorem shadowingCovariance_self_zero {N : Type*} [DecidableEq N] (n : N) :
    shadowingCovariance n n 0 = 16 := by
  rw [shadowingCovariance_def]
  norm_num

/-- The shadowing covariance $\mathbb{E}\{F_{n,h} F_{j,h'}\}$ is always non-negative. -/
theorem shadowingCovariance_nonneg {N : Type*} [DecidableEq N] (n j : N) (ω : ℝ) :
    0 ≤ shadowingCovariance n j ω := by
  rw [shadowingCovariance_def]
  split_ifs <;> positivity

/-- Symmetry of the shadowing covariance in the AP indices $n$ and $j$. -/
theorem shadowingCovariance_comm {N : Type*} [DecidableEq N] (n j : N) (ω : ℝ) :
    shadowingCovariance n j ω = shadowingCovariance j n ω := by
  rw [shadowingCovariance_def, shadowingCovariance_def]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 h1.symm
  · exfalso; exact h1 h2.symm
  · rfl

/-- For non-negative physical user distance $\omega \ge 0$, the shadowing covariance is bounded
above by the variance $4^2 = 16$. -/
theorem shadowingCovariance_le_sixteen {N : Type*} [DecidableEq N] (n j : N) {ω : ℝ} (hω : 0 ≤ ω) :
    shadowingCovariance n j ω ≤ 16 := by
  rw [shadowingCovariance_def]
  split_ifs
  · have h_exp : -ω / 9 ≤ (0 : ℝ) := by linarith
    have h_pow : (2 : ℝ) ^ (-ω / 9) ≤ (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h_exp
    rw [Real.rpow_zero] at h_pow
    linarith
  · norm_num

end LargeScaleModel

end Papers.arxiv_2410_03506

end
