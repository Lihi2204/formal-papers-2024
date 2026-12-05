module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Bozanis, Dimitrios Tyrovolas,
   Vasilis K. Papanikolaou, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Christos K. Liaskos,
   Robert Schober, George K. Karagiannidis, "Location-Driven Programmable Wireless Environments
   through Light-emitting RIS (LeRIS)", arXiv:2412.04989 (v1), https://arxiv.org/abs/2412.04989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# System Geometry and Localization-Driven Beam Steering for Light-Emitting RIS

This module formalizes under standard Lean axioms the three-dimensional indoor geometry,
reconfigurable intelligent surface (RIS) far-field scattering model, localization-driven
beam-steering phase configuration, positional offset mismatch analysis, and radio-frequency (RF)
achievable spectral efficiency from the paper *"Location-Driven Programmable Wireless Environments
through Light-emitting RIS (LeRIS)"* by D. Bozanis et al. (`arXiv:2412.04989v1`).

## Main declarations

* `Point3D`, `point3D`, `risCenter`, `euclideanDist`: Three-dimensional Euclidean space
  $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), Cartesian constructor, RIS center
  $O = (x_c, 0, z_c)$ in the $xz$-plane, and Euclidean metric with basic properties.
* `wavenumber`, `relativePhaseShift`: Free-space wavenumber $k_0 = 2\pi / \lambda$ and relative
  element phase shift $\zeta_{mn}(\theta, \phi)$, together with the center-invariance identity
  `relativePhaseShift_sub_relativePhaseShift`.
* `impingingPhase`, `inducedPhaseShift`, `elementTotalPhase`: Impinging phase $\omega_{mn}$ from
  the access point, beam-steering phase configuration $\Phi_{mn}$ for estimated user direction
  $(\hat{\theta}_r, \hat{\phi}_r)$ with hardware phase offset $\tilde{\theta}_{\mathrm{hw}}$,
  impinging-phase cancellation `elementTotalPhase_with_inducedPhaseShift`, and coherent alignment
  `elementTotalPhase_aligned`.
* `farField`, `farFieldSteered`: Complex far-field scattering sum $F(\theta, \phi)$ over the
  $M \times N$ reflecting array, general upper bounds `norm_farField_le` and
  `normSq_farField_le`, and exact coherent-steering attainment `norm_farFieldSteered_aligned` and
  `normSq_farFieldSteered_aligned`.
* `radiatedPowerIntegral`, `risGain`, `risGainUE`: Radiated power integral over the hemisphere
  $[0, 2\pi] \times [0, \pi/2]$ (`radiatedPowerIntegral_nonneg`,
  `radiatedPowerIntegral_pos_of_aligned`), directional RIS gain $G(\theta, \phi)$ and
  user-direction RIS gain $G(\theta_u, \phi_u)$, hemisphere conservation `integral_risGain_sin`,
  and beam-steering optimality `risGain_le_of_aligned`.
* `elementTotalPhaseWithOffset`, `farFieldWithPositionalOffset`: Positional offset model analyzing
  the phase shift when the RIS is configured assuming center $(0, 0, 0)$ while displaced by
  $(\Delta_x, 0, \Delta_z)$.
* `risEffectiveArea`, `referencePathLoss`, `totalPathLoss`, `receivedSignal`, `receivedSNR`,
  `spectralEfficiency`: RF link budget, baseband received signal model $y$, received signal-to-noise
  ratio, achievable spectral efficiency $R$, monotonicity properties, and maximization under perfect
  localization `spectralEfficiency_le_perfectAlignment`.

## Source correspondence

* Section II (`\label{SM}`, line 221): Indoor programmable wireless environment geometry and RIS
  center $O \equiv (x_c, 0, z_c)$ in the $xz$-plane (`Point3D`, `point3D`, `risCenter`,
  `euclideanDist`).
* Section III (`\label{S3}`, Eq. (1), lines 235–237): Achievable RIS directional gain
  $G(\theta, \phi)$ (`radiatedPowerIntegral`, `radiatedPowerIntegral_nonneg`,
  `radiatedPowerIntegral_pos_of_aligned`, `risGain`, `integral_risGain_sin`).
* Section III (Eq. (2), lines 238–241): Far-field scattering function
  $F(\theta, \phi)$ (`farField`, `farFieldSteered`, `norm_farField_le`, `normSq_farField_le`).
* Section III (Eq. (3), lines 242–248): Wavenumber $k_0 = 2\pi/\lambda$ and element relative phase
  shift $\zeta_{mn}(\theta, \phi)$ (`wavenumber`, `relativePhaseShift`,
  `relativePhaseShift_sub_relativePhaseShift`).
* Section III (Eq. (4), lines 249–254): Impinging phase $\omega_{mn}$ from the access point
  (`impingingPhase`, `impingingPhase_nonneg`).
* Section III (Eq. (5), lines 255–263): Induced beam-steering phase shift
  $\Phi_{mn}$ and coherent alignment (`inducedPhaseShift`, `elementTotalPhase`,
  `elementTotalPhase_with_inducedPhaseShift`, `elementTotalPhase_aligned`,
  `norm_farFieldSteered_aligned`, `normSq_farFieldSteered_aligned`).
* Section III (Eq. (6), lines 264–270): RIS gain $G(\theta_u, \phi_u)$ at user
  direction $(\theta_u, \phi_u)$ under estimated steering $(\hat{\theta}_r, \hat{\phi}_r)$
  (`risGainUE`, `risGainUE_eq_formula`, `risGain_le_of_aligned`).
* Section III (Eqs. (7)–(9), lines 271–285): Received baseband
  signal $y$, RIS effective area $A_{\mathrm{eff}}$, path loss $C_0$ and $l_p$, and achievable
  spectral efficiency $R$ (`risEffectiveArea`, `referencePathLoss`, `totalPathLoss`,
  `receivedSignal`, `receivedSNR`, `spectralEfficiency`, `spectralEfficiency_le_perfectAlignment`).
* Section V (lines 1208–1209, Fig. 6): Positional offset $\Delta_o$ between assumed RIS center
  $(0, 0, 0)$ and actual RIS center (`elementTotalPhaseWithOffset`,
  `elementTotalPhaseWithOffset_sub_nominal`, `farFieldWithPositionalOffset`).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2412_04989

open scoped BigOperators

/-! ### Three-Dimensional Spatial Coordinates and RIS Center -/

/-- A point in three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Point3D := EuclideanSpace ℝ (Fin 3)

/-- Construct a point $(x, y, z) \in \mathbb{R}^3$ in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def point3D (x y z : ℝ) : Point3D := WithLp.toLp 2 ![x, y, z]

theorem point3D_def (x y z : ℝ) : point3D x y z = WithLp.toLp 2 ![x, y, z] := by rfl

/-- The $x$-coordinate (index `0`) of `point3D x y z` is `x`. -/
@[simp, grind =]
theorem point3D_apply_zero (x y z : ℝ) : point3D x y z 0 = x := by rfl

/-- The $y$-coordinate (index `1`) of `point3D x y z` is `y`. -/
@[simp, grind =]
theorem point3D_apply_one (x y z : ℝ) : point3D x y z 1 = y := by rfl

/-- The $z$-coordinate (index `2`) of `point3D x y z` is `z`. -/
@[simp, grind =]
theorem point3D_apply_two (x y z : ℝ) : point3D x y z 2 = z := by rfl

/-- Two points in $\mathbb{R}^3$ coincide if and only if their three Cartesian coordinates
agree. -/
theorem point3D_ext_iff (P Q : Point3D) : P = Q ↔ P 0 = Q 0 ∧ P 1 = Q 1 ∧ P 2 = Q 2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> assumption

/-- The center $O = (x_c, 0, z_c)$ of a reconfigurable intelligent surface deployed in the
$xz$-plane ($y = 0$). -/
noncomputable def risCenter (x_c z_c : ℝ) : Point3D := point3D x_c 0 z_c

theorem risCenter_def (x_c z_c : ℝ) : risCenter x_c z_c = point3D x_c 0 z_c := by rfl

/-- The $x$-coordinate of `risCenter x_c z_c` is `x_c`. -/
@[simp, grind =]
theorem risCenter_x (x_c z_c : ℝ) : risCenter x_c z_c 0 = x_c := by simp [risCenter]

/-- The $y$-coordinate of `risCenter x_c z_c` vanishes because the RIS lies in the $xz$-plane. -/
@[simp, grind =]
theorem risCenter_y (x_c z_c : ℝ) : risCenter x_c z_c 1 = 0 := by simp [risCenter]

/-- The $z$-coordinate of `risCenter x_c z_c` is `z_c`. -/
@[simp, grind =]
theorem risCenter_z (x_c z_c : ℝ) : risCenter x_c z_c 2 = z_c := by simp [risCenter]

/-- The three-dimensional Euclidean distance between two spatial points $P, Q \in \mathbb{R}^3$. -/
noncomputable abbrev euclideanDist (P Q : Point3D) : ℝ := dist P Q

theorem euclideanDist_def (P Q : Point3D) : euclideanDist P Q = dist P Q := by rfl

/-- Coordinate expression for the three-dimensional Euclidean distance between $P$ and $Q$. -/
theorem euclideanDist_eq_sqrt (P Q : Point3D) :
    euclideanDist P Q =
      Real.sqrt ((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 + (P 2 - Q 2) ^ 2) := by
  rw [euclideanDist_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

/-- The Euclidean distance between any two points is non-negative. -/
theorem euclideanDist_nonneg (P Q : Point3D) : 0 ≤ euclideanDist P Q := dist_nonneg

/-- The Euclidean distance from a point to itself is zero. -/
theorem euclideanDist_self (P : Point3D) : euclideanDist P P = 0 := dist_self P

/-- The Euclidean distance is symmetric. -/
theorem euclideanDist_comm (P Q : Point3D) : euclideanDist P Q = euclideanDist Q P := dist_comm P Q

/-- The square of the Euclidean distance equals the sum of squared coordinate differences. -/
@[simp, grind =]
theorem sq_euclideanDist (P Q : Point3D) :
    euclideanDist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 + (P 2 - Q 2) ^ 2 := by
  rw [euclideanDist_eq_sqrt]; exact Real.sq_sqrt (by positivity)

/-- The Euclidean distance vanishes if and only if the two points coincide. -/
theorem euclideanDist_eq_zero_iff (P Q : Point3D) : euclideanDist P Q = 0 ↔ P = Q := dist_eq_zero

/-- The Euclidean distance is strictly positive if and only if the two points are distinct. -/
theorem euclideanDist_pos_iff (P Q : Point3D) : 0 < euclideanDist P Q ↔ P ≠ Q := dist_pos

/-! ### Wavenumber and Element Relative Phase Shift -/

/-- The free-space wavenumber $k_0 = \frac{2\pi}{\lambda}$ associated with wavelength $\lambda$. -/
noncomputable def wavenumber (lam : ℝ) : ℝ := 2 * Real.pi / lam

theorem wavenumber_def (lam : ℝ) : wavenumber lam = 2 * Real.pi / lam := by rfl

/-- The wavenumber is strictly positive for any positive wavelength $\lambda > 0$. -/
theorem wavenumber_pos {lam : ℝ} (hlam : 0 < lam) : 0 < wavenumber lam := by
  unfold wavenumber; positivity

/-- The wavenumber is non-negative for $\lambda \ge 0$. -/
theorem wavenumber_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ wavenumber lam := by
  unfold wavenumber; positivity

/-- Multiplying the wavenumber by a nonzero wavelength recovers $2\pi$. -/
@[simp, grind =]
theorem wavenumber_mul_wavelength {lam : ℝ} (hlam : lam ≠ 0) :
    wavenumber lam * lam = 2 * Real.pi := by
  unfold wavenumber; exact div_mul_cancel₀ (2 * Real.pi) hlam

/-- The relative phase-shift spatial path term $\zeta_{mn}(\theta, \phi)$ of the $(m, n)$-th
reflecting element with element side length $D$ and RIS center $(x_c, 0, z_c)$ in the direction
with elevation $\theta$ and azimuth $\phi$:
$$\zeta_{mn}(\theta, \phi) = D \sin\theta \left[\left(m - \frac{1}{2}\right)\cos\phi +
  \left(n - \frac{1}{2}\right)\sin\phi\right] + x_c \sin\theta \cos\phi + z_c \cos\theta.$$ -/
noncomputable def relativePhaseShift (D x_c z_c m n θ φ : ℝ) : ℝ :=
  D * Real.sin θ * ((m - 1 / 2) * Real.cos φ + (n - 1 / 2) * Real.sin φ) +
    x_c * Real.sin θ * Real.cos φ + z_c * Real.cos θ

theorem relativePhaseShift_def (D x_c z_c m n θ φ : ℝ) :
    relativePhaseShift D x_c z_c m n θ φ =
      D * Real.sin θ * ((m - 1 / 2) * Real.cos φ + (n - 1 / 2) * Real.sin φ) +
        x_c * Real.sin θ * Real.cos φ + z_c * Real.cos θ := by rfl

/-- At zero elevation angle $\theta = 0$, the relative phase shift collapses to $z_c$. -/
@[simp, grind =]
theorem relativePhaseShift_zero_elevation (D x_c z_c m n φ : ℝ) :
    relativePhaseShift D x_c z_c m n 0 φ = z_c := by simp [relativePhaseShift]

/-- The difference in relative phase shift between two reflecting elements $(m, n)$ and $(m', n')$
depends only on the inter-element index differences $(m - m')$ and $(n - n')$ and is independent
of the RIS center coordinates $(x_c, z_c)$. -/
theorem relativePhaseShift_sub_relativePhaseShift (D x_c z_c m n m' n' θ φ : ℝ) :
    relativePhaseShift D x_c z_c m n θ φ - relativePhaseShift D x_c z_c m' n' θ φ =
      D * Real.sin θ * ((m - m') * Real.cos φ + (n - n') * Real.sin φ) := by
  unfold relativePhaseShift; ring

/-- Displacing the RIS center from $(0, 0, 0)$ to $(x_c, 0, z_c)$ shifts $\zeta_{mn}(\theta, \phi)$
uniformly across all elements by $x_c \sin\theta \cos\phi + z_c \cos\theta$. -/
theorem relativePhaseShift_sub_origin (D x_c z_c m n θ φ : ℝ) :
    relativePhaseShift D x_c z_c m n θ φ - relativePhaseShift D 0 0 m n θ φ =
      x_c * Real.sin θ * Real.cos φ + z_c * Real.cos θ := by
  unfold relativePhaseShift; ring

/-! ### Impinging Phase and Induced Beam-Steering Phase Shift -/

/-- The phase $\omega_{mn}$ of the wave impinging from the access point at
$(x_{\mathrm{AP}}, y_{\mathrm{AP}}, z_{\mathrm{AP}})$ onto the $(m, n)$-th reflecting element:
$$\omega_{mn} = k_0 \left(
  \left(x_{\mathrm{AP}} - D\left(m - \frac{1}{2}\right)\sin\theta\cos\phi - x_c\right)^2 +
  y_{\mathrm{AP}}^2 +
  \left(z_{\mathrm{AP}} - D\left(m - \frac{1}{2}\right)\sin\theta\sin\phi - z_c\right)^2
\right)^{1/2}.$$ -/
noncomputable def impingingPhase (k_0 D x_c z_c x_AP y_AP z_AP m θ φ : ℝ) : ℝ :=
  k_0 * Real.sqrt ((x_AP - D * (m - 1 / 2) * Real.sin θ * Real.cos φ - x_c) ^ 2 +
    y_AP ^ 2 + (z_AP - D * (m - 1 / 2) * Real.sin θ * Real.sin φ - z_c) ^ 2)

theorem impingingPhase_def (k_0 D x_c z_c x_AP y_AP z_AP m θ φ : ℝ) :
    impingingPhase k_0 D x_c z_c x_AP y_AP z_AP m θ φ =
      k_0 * Real.sqrt ((x_AP - D * (m - 1 / 2) * Real.sin θ * Real.cos φ - x_c) ^ 2 +
        y_AP ^ 2 + (z_AP - D * (m - 1 / 2) * Real.sin θ * Real.sin φ - z_c) ^ 2) := by
  rfl

/-- The impinging phase $\omega_{mn}$ is non-negative whenever $k_0 \ge 0$. -/
theorem impingingPhase_nonneg {k_0 : ℝ} (hk : 0 ≤ k_0)
    (D x_c z_c x_AP y_AP z_AP m θ φ : ℝ) :
    0 ≤ impingingPhase k_0 D x_c z_c x_AP y_AP z_AP m θ φ := by
  unfold impingingPhase
  exact mul_nonneg hk (Real.sqrt_nonneg _)

/-- The impinging phase $\omega_{mn}$ is strictly positive when $k_0 > 0$ and the access point lies
strictly outside the $xz$-plane ($y_{\mathrm{AP}} \ne 0$). -/
theorem impingingPhase_pos {k_0 y_AP : ℝ} (hk : 0 < k_0) (hy : y_AP ≠ 0)
    (D x_c z_c x_AP z_AP m θ φ : ℝ) :
    0 < impingingPhase k_0 D x_c z_c x_AP y_AP z_AP m θ φ := by
  unfold impingingPhase
  apply mul_pos hk
  apply Real.sqrt_pos.mpr
  have hy2 : 0 < y_AP ^ 2 := sq_pos_of_ne_zero hy
  linarith [sq_nonneg (x_AP - D * (m - 1 / 2) * Real.sin θ * Real.cos φ - x_c),
    sq_nonneg (z_AP - D * (m - 1 / 2) * Real.sin θ * Real.sin φ - z_c)]

/-- The phase shift $\Phi_{mn}$ induced by the $(m, n)$-th reflecting element to steer the
reflected beam toward estimated direction $(\hat{\theta}_r, \hat{\phi}_r)$ in the presence of
impinging phase $\omega_{mn}$ and hardware phase error $\tilde{\theta}_{\mathrm{hw}}$:
$$\Phi_{mn} = -k_0 D \left(m \cos\hat{\phi}_r \sin\hat{\theta}_r +
  n \sin\hat{\phi}_r \sin\hat{\theta}_r\right) - \omega_{mn} - \tilde{\theta}_{\mathrm{hw}}.$$ -/
noncomputable def inducedPhaseShift (k_0 D θ_hat φ_hat ω_mn θ_hw m n : ℝ) : ℝ :=
  -k_0 * D * (m * Real.cos φ_hat * Real.sin θ_hat + n * Real.sin φ_hat * Real.sin θ_hat) -
    ω_mn - θ_hw

theorem inducedPhaseShift_def (k_0 D θ_hat φ_hat ω_mn θ_hw m n : ℝ) :
    inducedPhaseShift k_0 D θ_hat φ_hat ω_mn θ_hw m n =
      -k_0 * D * (m * Real.cos φ_hat * Real.sin θ_hat + n * Real.sin φ_hat * Real.sin θ_hat) -
        ω_mn - θ_hw := by
  rfl

/-- The total phase argument $k_0 \zeta_{mn}(\theta, \phi) + \omega_{mn} + \Phi_{mn}$ of the
$(m, n)$-th reflecting element in observation direction $(\theta, \phi)$. -/
noncomputable def elementTotalPhase (k_0 D x_c z_c θ φ ω_mn Φ_mn m n : ℝ) : ℝ :=
  k_0 * relativePhaseShift D x_c z_c m n θ φ + ω_mn + Φ_mn

theorem elementTotalPhase_def (k_0 D x_c z_c θ φ ω_mn Φ_mn m n : ℝ) :
    elementTotalPhase k_0 D x_c z_c θ φ ω_mn Φ_mn m n =
      k_0 * relativePhaseShift D x_c z_c m n θ φ + ω_mn + Φ_mn := by
  rfl

/-- When the induced phase shift $\Phi_{mn}$ is configured according to `inducedPhaseShift`, the
impinging phase $\omega_{mn}$ cancels out identically from the total element phase. -/
theorem elementTotalPhase_with_inducedPhaseShift
    (k_0 D x_c z_c θ φ θ_hat φ_hat ω_mn θ_hw m n : ℝ) :
    elementTotalPhase k_0 D x_c z_c θ φ ω_mn
        (inducedPhaseShift k_0 D θ_hat φ_hat ω_mn θ_hw m n) m n =
      k_0 * relativePhaseShift D x_c z_c m n θ φ -
        k_0 * D * (m * Real.cos φ_hat * Real.sin θ_hat + n * Real.sin φ_hat * Real.sin θ_hat) -
        θ_hw := by
  unfold elementTotalPhase inducedPhaseShift
  ring

/-- When the estimated steering direction aligns with the observation direction
$(\hat{\theta}_r, \hat{\phi}_r) = (\theta, \phi)$, the element-index linear phase terms $m$ and $n$
cancel completely, leaving a common phase independent of $(m, n)$:
$$k_0 \left(-\frac{D}{2}\sin\theta(\cos\phi + \sin\phi) + x_c\sin\theta\cos\phi +
  z_c\cos\theta\right) - \tilde{\theta}_{\mathrm{hw}}.$$ -/
theorem elementTotalPhase_aligned (k_0 D x_c z_c θ φ ω_mn θ_hw m n : ℝ) :
    elementTotalPhase k_0 D x_c z_c θ φ ω_mn
        (inducedPhaseShift k_0 D θ φ ω_mn θ_hw m n) m n =
      k_0 * (-(D / 2) * Real.sin θ * (Real.cos φ + Real.sin φ) +
        x_c * Real.sin θ * Real.cos φ + z_c * Real.cos θ) - θ_hw := by
  unfold elementTotalPhase inducedPhaseShift relativePhaseShift
  ring

/-- In the aligned steering direction $(\hat{\theta}_r, \hat{\phi}_r) = (\theta, \phi)$ under
common hardware phase error $\tilde{\theta}_{\mathrm{hw}}$, any two elements $(m, n)$ and
$(m', n')$ share the exact same total phase, regardless of their individual impinging phases
$\omega_{mn}$ and $\omega_{m'n'}$. -/
theorem elementTotalPhase_aligned_eq
    (k_0 D x_c z_c θ φ ω_mn ω_m'n' θ_hw m n m' n' : ℝ) :
    elementTotalPhase k_0 D x_c z_c θ φ ω_mn
        (inducedPhaseShift k_0 D θ φ ω_mn θ_hw m n) m n =
      elementTotalPhase k_0 D x_c z_c θ φ ω_m'n'
        (inducedPhaseShift k_0 D θ φ ω_m'n' θ_hw m' n') m' n' := by
  rw [elementTotalPhase_aligned, elementTotalPhase_aligned]

/-! ### Far-Field Scattering Function $F(\theta, \phi)$ -/

/-- Helper lemma: a complex exponential of $i$ times a real phase has unit norm. -/
private theorem norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

/-- The far-field scattering function $F(\theta, \phi)$ radiated by an $M \times N$ RIS with
impinging phases $\omega_{mn}$ and induced phase shifts $\Phi_{mn}$:
$$F(\theta, \phi) = \sum_{m=1}^{M} \sum_{n=1}^{N}
  e^{j \left(k_0 \zeta_{mn}(\theta, \phi) + \omega_{mn} + \Phi_{mn}\right)}.$$ -/
noncomputable def farField (M N : ℕ) (k_0 D x_c z_c : ℝ) (ω Φ : ℕ → ℕ → ℝ) (θ φ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
    Complex.exp (Complex.I *
      ↑(k_0 * relativePhaseShift D x_c z_c (m : ℝ) (n : ℝ) θ φ + ω m n + Φ m n))

theorem farField_def (M N : ℕ) (k_0 D x_c z_c : ℝ) (ω Φ : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    farField M N k_0 D x_c z_c ω Φ θ φ =
      ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        Complex.exp (Complex.I *
          ↑(k_0 * relativePhaseShift D x_c z_c (m : ℝ) (n : ℝ) θ φ + ω m n + Φ m n)) := by
  rfl

/-- An empty row count $M = 0$ yields zero far-field scattering. -/
@[simp, grind =]
theorem farField_zero_left (N : ℕ) (k_0 D x_c z_c : ℝ) (ω Φ : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    farField 0 N k_0 D x_c z_c ω Φ θ φ = 0 := by
  simp [farField]

/-- An empty column count $N = 0$ yields zero far-field scattering. -/
@[simp, grind =]
theorem farField_zero_right (M : ℕ) (k_0 D x_c z_c : ℝ) (ω Φ : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    farField M 0 k_0 D x_c z_c ω Φ θ φ = 0 := by
  simp [farField]

/-- The far-field scattering function $F(\theta, \phi)$ when the RIS is configured via
`inducedPhaseShift` to steer toward estimated direction $(\hat{\theta}_r, \hat{\phi}_r)$. -/
noncomputable def farFieldSteered (M N : ℕ) (k_0 D x_c z_c θ_hat φ_hat : ℝ)
    (ω θ_hw : ℕ → ℕ → ℝ) (θ φ : ℝ) : ℂ :=
  farField M N k_0 D x_c z_c ω
    (fun m n ↦ inducedPhaseShift k_0 D θ_hat φ_hat (ω m n) (θ_hw m n) (m : ℝ) (n : ℝ)) θ φ

theorem farFieldSteered_def (M N : ℕ) (k_0 D x_c z_c θ_hat φ_hat : ℝ)
    (ω θ_hw : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    farFieldSteered M N k_0 D x_c z_c θ_hat φ_hat ω θ_hw θ φ =
      farField M N k_0 D x_c z_c ω
        (fun m n ↦ inducedPhaseShift k_0 D θ_hat φ_hat (ω m n) (θ_hw m n) (m : ℝ) (n : ℝ))
        θ φ := by
  rfl

/-- When the RIS phase shifts $\Phi_{mn}$ compensate for the impinging phases $\omega_{mn}$, the
resulting steered far-field scattering pattern is invariant to $\omega$. -/
theorem farFieldSteered_independent_of_impingingPhase (M N : ℕ)
    (k_0 D x_c z_c θ_hat φ_hat : ℝ) (ω₁ ω₂ θ_hw : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    farFieldSteered M N k_0 D x_c z_c θ_hat φ_hat ω₁ θ_hw θ φ =
      farFieldSteered M N k_0 D x_c z_c θ_hat φ_hat ω₂ θ_hw θ φ := by
  unfold farFieldSteered farField
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  congr 3
  unfold inducedPhaseShift
  ring

/-- The magnitude of the far-field scattering function $F(\theta, \phi)$ is bounded above by the
total number of reflecting elements $M N$. -/
theorem norm_farField_le (M N : ℕ) (k_0 D x_c z_c : ℝ) (ω Φ : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    ‖farField M N k_0 D x_c z_c ω Φ θ φ‖ ≤ (M : ℝ) * (N : ℝ) := by
  unfold farField
  calc
    ‖∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        Complex.exp (Complex.I *
          ↑(k_0 * relativePhaseShift D x_c z_c (m : ℝ) (n : ℝ) θ φ + ω m n + Φ m n))‖
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖∑ n ∈ Finset.Icc 1 N,
          Complex.exp (Complex.I *
            ↑(k_0 * relativePhaseShift D x_c z_c (m : ℝ) (n : ℝ) θ φ + ω m n + Φ m n))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
          ‖Complex.exp (Complex.I *
            ↑(k_0 * relativePhaseShift D x_c z_c (m : ℝ) (n : ℝ) θ φ + ω m n + Φ m n))‖ := by
      gcongr with m _
      exact norm_sum_le _ _
    _ = ∑ _m ∈ Finset.Icc 1 M, ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      exact norm_exp_I_mul_ofReal _
    _ = (M : ℝ) * (N : ℝ) := by
      simp [Nat.card_Icc]

/-- The squared magnitude $\lvert F(\theta, \phi)\rvert^2$ of the far-field scattering function is
bounded above by $(M N)^2$. -/
theorem normSq_farField_le (M N : ℕ) (k_0 D x_c z_c : ℝ) (ω Φ : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    Complex.normSq (farField M N k_0 D x_c z_c ω Φ θ φ) ≤ ((M : ℝ) * (N : ℝ)) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_farField_le M N k_0 D x_c z_c ω Φ θ φ) 2

/-- The magnitude of the steered far-field scattering function is bounded above by $M N$. -/
theorem norm_farFieldSteered_le (M N : ℕ) (k_0 D x_c z_c θ_hat φ_hat : ℝ)
    (ω θ_hw : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    ‖farFieldSteered M N k_0 D x_c z_c θ_hat φ_hat ω θ_hw θ φ‖ ≤ (M : ℝ) * (N : ℝ) := by
  exact norm_farField_le M N k_0 D x_c z_c ω _ θ φ

/-- The squared magnitude of the steered far-field scattering function is bounded above by
$(M N)^2$. -/
theorem normSq_farFieldSteered_le (M N : ℕ) (k_0 D x_c z_c θ_hat φ_hat : ℝ)
    (ω θ_hw : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    Complex.normSq (farFieldSteered M N k_0 D x_c z_c θ_hat φ_hat ω θ_hw θ φ) ≤
      ((M : ℝ) * (N : ℝ)) ^ 2 := by
  exact normSq_farField_le M N k_0 D x_c z_c ω _ θ φ

/-- In the aligned direction $(\hat{\theta}_r, \hat{\phi}_r) = (\theta, \phi)$ under uniform
hardware phase error $\tilde{\theta}_{\mathrm{hw}}$, all $M \times N$ elements add coherently with
identical phase:
$$F(\theta, \phi) = M N \exp\left(j\left(k_0\left(-\frac{D}{2}\sin\theta(\cos\phi + \sin\phi) +
  x_c\sin\theta\cos\phi + z_c\cos\theta\right) - \tilde{\theta}_{\mathrm{hw}}\right)\right).$$ -/
theorem farFieldSteered_aligned_eq (M N : ℕ) (k_0 D x_c z_c θ φ : ℝ)
    (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ) :
    farFieldSteered M N k_0 D x_c z_c θ φ ω (fun _ _ ↦ θ_hw_0) θ φ =
      (M : ℂ) * (N : ℂ) *
        Complex.exp (Complex.I *
          ↑(k_0 * (-(D / 2) * Real.sin θ * (Real.cos φ + Real.sin φ) +
            x_c * Real.sin θ * Real.cos φ + z_c * Real.cos θ) - θ_hw_0)) := by
  unfold farFieldSteered farField
  have hterm : ∀ m n : ℕ,
      k_0 * relativePhaseShift D x_c z_c (m : ℝ) (n : ℝ) θ φ + ω m n +
        inducedPhaseShift k_0 D θ φ (ω m n) θ_hw_0 (m : ℝ) (n : ℝ) =
      k_0 * (-(D / 2) * Real.sin θ * (Real.cos φ + Real.sin φ) +
        x_c * Real.sin θ * Real.cos φ + z_c * Real.cos θ) - θ_hw_0 := by
    intro m n
    exact elementTotalPhase_aligned k_0 D x_c z_c θ φ (ω m n) θ_hw_0 (m : ℝ) (n : ℝ)
  simp_rw [hterm]
  simp [Nat.card_Icc, mul_assoc]

/-- Coherent beam steering in the aligned direction
$(\hat{\theta}_r, \hat{\phi}_r) = (\theta, \phi)$ with uniform hardware phase offset achieves the
maximum possible far-field magnitude $\lvert F(\theta, \phi)\rvert = M N$. -/
@[simp]
theorem norm_farFieldSteered_aligned (M N : ℕ) (k_0 D x_c z_c θ φ : ℝ)
    (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ) :
    ‖farFieldSteered M N k_0 D x_c z_c θ φ ω (fun _ _ ↦ θ_hw_0) θ φ‖ = (M : ℝ) * (N : ℝ) := by
  rw [farFieldSteered_aligned_eq, norm_mul, norm_mul, norm_exp_I_mul_ofReal, mul_one,
    Complex.norm_natCast, Complex.norm_natCast]

/-- Coherent beam steering in the aligned direction
$(\hat{\theta}_r, \hat{\phi}_r) = (\theta, \phi)$ with uniform hardware phase offset achieves the
maximum possible far-field power $\lvert F(\theta, \phi)\rvert^2 = (M N)^2$. -/
@[simp]
theorem normSq_farFieldSteered_aligned (M N : ℕ) (k_0 D x_c z_c θ φ : ℝ)
    (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ) :
    Complex.normSq (farFieldSteered M N k_0 D x_c z_c θ φ ω (fun _ _ ↦ θ_hw_0) θ φ) =
      ((M : ℝ) * (N : ℝ)) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, norm_farFieldSteered_aligned]

/-! ### Achievable RIS Directional Gain $G(\theta, \phi)$ and $G(\theta_u, \phi_u)$ -/

/-- The total scattered power integral over the upper hemisphere
$(\theta, \phi) \in [0, \pi/2] \times [0, 2\pi]$:
$$\int_{0}^{2\pi} \int_{0}^{\pi/2} \lvert F(\theta, \phi)\rvert^2 \sin\theta\, d\theta\, d\phi.$$ -/
noncomputable def radiatedPowerIntegral (M N : ℕ) (k_0 D x_c z_c : ℝ) (ω Φ : ℕ → ℕ → ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..2 * Real.pi,
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Complex.normSq (farField M N k_0 D x_c z_c ω Φ θ φ) * Real.sin θ

theorem radiatedPowerIntegral_def (M N : ℕ) (k_0 D x_c z_c : ℝ) (ω Φ : ℕ → ℕ → ℝ) :
    radiatedPowerIntegral M N k_0 D x_c z_c ω Φ =
      ∫ φ in (0 : ℝ)..2 * Real.pi,
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Complex.normSq (farField M N k_0 D x_c z_c ω Φ θ φ) * Real.sin θ := by
  rfl

/-- The radiated power integral over the upper hemisphere $[0, 2\pi] \times [0, \pi/2]$ is
always non-negative. -/
theorem radiatedPowerIntegral_nonneg (M N : ℕ) (k_0 D x_c z_c : ℝ) (ω Φ : ℕ → ℕ → ℝ) :
    0 ≤ radiatedPowerIntegral M N k_0 D x_c z_c ω Φ := by
  rw [radiatedPowerIntegral_def]
  refine intervalIntegral.integral_nonneg (by positivity) fun φ _ ↦ ?_
  refine intervalIntegral.integral_nonneg (by positivity) fun θ hθ ↦ ?_
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  exact mul_nonneg (Complex.normSq_nonneg _) hsin

/-- Continuity of the far-field scattering sum in `(φ, θ)`. -/
private theorem continuous_farField (M N : ℕ) (k_0 D x_c z_c : ℝ) (ω Φ : ℕ → ℕ → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ farField M N k_0 D x_c z_c ω Φ p.2 p.1) := by
  unfold farField relativePhaseShift
  fun_prop

/-- For a non-empty $M \times N$ array ($M, N > 0$) steered toward any direction
$(\hat{\theta}_r, \hat{\phi}_r) \in [0, \pi/2] \times [0, 2\pi]$ under uniform hardware phase
offset, the total radiated power integral over the upper hemisphere is strictly positive. -/
theorem radiatedPowerIntegral_pos_of_aligned {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (k_0 D x_c z_c : ℝ) {θ_hat φ_hat : ℝ}
    (hθ : θ_hat ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hφ : φ_hat ∈ Set.Icc (0 : ℝ) (2 * Real.pi))
    (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ) :
    0 < radiatedPowerIntegral M N k_0 D x_c z_c ω
      (fun m n ↦ inducedPhaseShift k_0 D θ_hat φ_hat (ω m n) θ_hw_0 (m : ℝ) (n : ℝ)) := by
  set Φ : ℕ → ℕ → ℝ :=
    fun m n ↦ inducedPhaseShift k_0 D θ_hat φ_hat (ω m n) θ_hw_0 (m : ℝ) (n : ℝ)
  set g : ℝ → ℝ → ℝ := fun φ θ ↦
    Complex.normSq (farField M N k_0 D x_c z_c ω Φ θ φ) * Real.sin θ
  have hg_cont : Continuous (Function.uncurry g) := by
    have hnormSq : Continuous (fun p : ℝ × ℝ ↦
        Complex.normSq (farField M N k_0 D x_c z_c ω Φ p.2 p.1)) := by
      simp_rw [Complex.normSq_eq_norm_sq]
      exact (continuous_farField M N k_0 D x_c z_c ω Φ).norm.pow 2
    exact hnormSq.mul (Real.continuous_sin.comp continuous_snd)
  have hH_eq : (fun φ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), g φ θ) =
      fun φ ↦ ∫ θ in Set.Icc (0 : ℝ) (Real.pi / 2), g φ θ := by
    ext φ
    rw [intervalIntegral.integral_of_le (by positivity),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hH_cont : Continuous (fun φ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), g φ θ) := by
    rw [hH_eq]
    exact continuous_parametric_integral_of_continuous hg_cont isCompact_Icc
  have hH_nonneg : ∀ φ : ℝ, 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), g φ θ := by
    intro φ
    refine intervalIntegral.integral_nonneg (by positivity) fun θ hθ' ↦ ?_
    exact mul_nonneg (Complex.normSq_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 (by linarith [hθ'.2, Real.pi_pos]))
  have hnorm_at :
      0 < Complex.normSq (farField M N k_0 D x_c z_c ω Φ θ_hat φ_hat) := by
    have hval := normSq_farFieldSteered_aligned M N k_0 D x_c z_c θ_hat φ_hat ω θ_hw_0
    change Complex.normSq (farField M N k_0 D x_c z_c ω Φ θ_hat φ_hat) =
      ((M : ℝ) * (N : ℝ)) ^ 2 at hval
    rw [hval]
    positivity
  have hθ'_ex : ∃ θ' ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 < g φ_hat θ' := by
    by_cases hθ0 : 0 < θ_hat
    · refine ⟨θ_hat, hθ, mul_pos hnorm_at ?_⟩
      exact Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ.2, Real.pi_pos])
    · have hθ_eq : θ_hat = 0 := le_antisymm (not_lt.mp hθ0) hθ.1
      have hf_cont : Continuous (fun θ : ℝ ↦
          Complex.normSq (farField M N k_0 D x_c z_c ω Φ θ φ_hat)) := by
        simp_rw [Complex.normSq_eq_norm_sq]
        exact ((continuous_farField M N k_0 D x_c z_c ω Φ).comp
          (continuous_const.prodMk continuous_id)).norm.pow 2
      have hnhds : ∀ᶠ θ in nhds θ_hat,
          0 < Complex.normSq (farField M N k_0 D x_c z_c ω Φ θ φ_hat) :=
        hf_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hnorm_at)
      rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hδ_sub⟩
      set θ' : ℝ := min (Real.pi / 4) (δ / 2)
      have hθ'_pos : 0 < θ' := lt_min (by positivity) (by positivity)
      have hθ'_mem_ball : θ' ∈ Metric.ball θ_hat δ := by
        rw [Metric.mem_ball, hθ_eq, Real.dist_eq, sub_zero, abs_of_pos hθ'_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
      refine ⟨θ', ⟨hθ'_pos.le, by linarith [min_le_left (Real.pi / 4) (δ / 2), Real.pi_pos]⟩,
        mul_pos (hδ_sub hθ'_mem_ball) ?_⟩
      exact Real.sin_pos_of_pos_of_lt_pi hθ'_pos
        (by linarith [min_le_left (Real.pi / 4) (δ / 2), Real.pi_pos])
  rcases hθ'_ex with ⟨θ', hθ'_mem, hg_pos⟩
  have hH_pos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), g φ_hat θ := by
    refine intervalIntegral.integral_pos (by positivity)
      (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn ?_
      ⟨θ', hθ'_mem, hg_pos⟩
    intro θ hθ'
    exact mul_nonneg (Complex.normSq_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1.le (by linarith [hθ'.2, Real.pi_pos]))
  rw [radiatedPowerIntegral_def]
  exact intervalIntegral.integral_pos (by positivity) hH_cont.continuousOn
    (fun φ _ ↦ hH_nonneg φ) ⟨φ_hat, hφ, hH_pos⟩

/-- The achievable RIS gain $G(\theta, \phi)$ in direction $(\theta, \phi)$ with RIS efficiency
$\eta_{\mathrm{eff}}$:
$$G(\theta, \phi) = \eta_{\mathrm{eff}} \frac{4\pi \lvert F(\theta, \phi)\rvert^2}
  {\int_{0}^{2\pi} \int_{0}^{\pi/2}
    \lvert F(\theta, \phi)\rvert^2 \sin\theta\, d\theta\, d\phi}.$$ -/
noncomputable def risGain (η_eff : ℝ) (M N : ℕ) (k_0 D x_c z_c : ℝ)
    (ω Φ : ℕ → ℕ → ℝ) (θ φ : ℝ) : ℝ :=
  η_eff * (4 * Real.pi * Complex.normSq (farField M N k_0 D x_c z_c ω Φ θ φ) /
    radiatedPowerIntegral M N k_0 D x_c z_c ω Φ)

theorem risGain_def (η_eff : ℝ) (M N : ℕ) (k_0 D x_c z_c : ℝ)
    (ω Φ : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    risGain η_eff M N k_0 D x_c z_c ω Φ θ φ =
      η_eff * (4 * Real.pi * Complex.normSq (farField M N k_0 D x_c z_c ω Φ θ φ) /
        radiatedPowerIntegral M N k_0 D x_c z_c ω Φ) := by
  rfl

/-- The RIS gain $G(\theta_u, \phi_u)$ provided to a user equipment at actual direction
$(\theta_u, \phi_u)$ when the RIS phase shifts $\Phi_{mn}$ are configured for estimated direction
$(\hat{\theta}_r, \hat{\phi}_r)$. -/
noncomputable def risGainUE (η_eff : ℝ) (M N : ℕ) (k_0 D x_c z_c θ_hat φ_hat : ℝ)
    (ω θ_hw : ℕ → ℕ → ℝ) (θ_u φ_u : ℝ) : ℝ :=
  risGain η_eff M N k_0 D x_c z_c ω
    (fun m n ↦ inducedPhaseShift k_0 D θ_hat φ_hat (ω m n) (θ_hw m n) (m : ℝ) (n : ℝ)) θ_u φ_u

theorem risGainUE_def (η_eff : ℝ) (M N : ℕ) (k_0 D x_c z_c θ_hat φ_hat : ℝ)
    (ω θ_hw : ℕ → ℕ → ℝ) (θ_u φ_u : ℝ) :
    risGainUE η_eff M N k_0 D x_c z_c θ_hat φ_hat ω θ_hw θ_u φ_u =
      risGain η_eff M N k_0 D x_c z_c ω
        (fun m n ↦ inducedPhaseShift k_0 D θ_hat φ_hat (ω m n) (θ_hw m n) (m : ℝ) (n : ℝ))
        θ_u φ_u := by
  rfl

/-- Explicit expansion of `risGainUE` matching the closed-form quotient of squared complex double
sums over the hemisphere integral. -/
theorem risGainUE_eq_formula (η_eff : ℝ) (M N : ℕ) (k_0 D x_c z_c θ_hat φ_hat : ℝ)
    (ω θ_hw : ℕ → ℕ → ℝ) (θ_u φ_u : ℝ) :
    risGainUE η_eff M N k_0 D x_c z_c θ_hat φ_hat ω θ_hw θ_u φ_u =
      η_eff * (4 * Real.pi *
        Complex.normSq (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
          Complex.exp (Complex.I *
            ↑(ω m n + k_0 * relativePhaseShift D x_c z_c (m : ℝ) (n : ℝ) θ_u φ_u +
              inducedPhaseShift k_0 D θ_hat φ_hat (ω m n) (θ_hw m n) (m : ℝ) (n : ℝ)))) /
        ∫ φ in (0 : ℝ)..2 * Real.pi,
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            Complex.normSq (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
              Complex.exp (Complex.I *
                ↑(ω m n + k_0 * relativePhaseShift D x_c z_c (m : ℝ) (n : ℝ) θ φ +
                  inducedPhaseShift k_0 D θ_hat φ_hat (ω m n) (θ_hw m n)
                    (m : ℝ) (n : ℝ)))) *
              Real.sin θ) := by
  unfold risGainUE risGain radiatedPowerIntegral farField
  have hadd : ∀ (θ' φ' : ℝ) (m n : ℕ),
      k_0 * relativePhaseShift D x_c z_c (m : ℝ) (n : ℝ) θ' φ' + ω m n +
        inducedPhaseShift k_0 D θ_hat φ_hat (ω m n) (θ_hw m n) (m : ℝ) (n : ℝ) =
      ω m n + k_0 * relativePhaseShift D x_c z_c (m : ℝ) (n : ℝ) θ' φ' +
        inducedPhaseShift k_0 D θ_hat φ_hat (ω m n) (θ_hw m n) (m : ℝ) (n : ℝ) := by
    intro θ' φ' m n
    ring
  simp_rw [hadd]

/-- The RIS gain $G(\theta, \phi)$ is non-negative when $\eta_{\mathrm{eff}} \ge 0$. -/
theorem risGain_nonneg {η_eff : ℝ} (hη : 0 ≤ η_eff) (M N : ℕ) (k_0 D x_c z_c : ℝ)
    (ω Φ : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    0 ≤ risGain η_eff M N k_0 D x_c z_c ω Φ θ φ := by
  unfold risGain
  have hnum : 0 ≤ 4 * Real.pi * Complex.normSq (farField M N k_0 D x_c z_c ω Φ θ φ) :=
    mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  exact mul_nonneg hη (div_nonneg hnum (radiatedPowerIntegral_nonneg M N k_0 D x_c z_c ω Φ))

/-- The user-direction RIS gain $G(\theta_u, \phi_u)$ is non-negative when
$\eta_{\mathrm{eff}} \ge 0$. -/
theorem risGainUE_nonneg {η_eff : ℝ} (hη : 0 ≤ η_eff) (M N : ℕ)
    (k_0 D x_c z_c θ_hat φ_hat : ℝ) (ω θ_hw : ℕ → ℕ → ℝ) (θ_u φ_u : ℝ) :
    0 ≤ risGainUE η_eff M N k_0 D x_c z_c θ_hat φ_hat ω θ_hw θ_u φ_u :=
  risGain_nonneg hη M N k_0 D x_c z_c ω _ θ_u φ_u

/-- For any observation direction $(\theta, \phi)$, the RIS gain $G(\theta, \phi)$ is bounded above
by the coherent array maximum
$\eta_{\mathrm{eff}} \frac{4\pi (M N)^2}{\mathrm{radiatedPowerIntegral}}$. -/
theorem risGain_le_max {η_eff : ℝ} (hη : 0 ≤ η_eff) (M N : ℕ) (k_0 D x_c z_c : ℝ)
    (ω Φ : ℕ → ℕ → ℝ) (θ φ : ℝ) :
    risGain η_eff M N k_0 D x_c z_c ω Φ θ φ ≤
      η_eff * (4 * Real.pi * ((M : ℝ) * (N : ℝ)) ^ 2 /
        radiatedPowerIntegral M N k_0 D x_c z_c ω Φ) := by
  have hI := radiatedPowerIntegral_nonneg M N k_0 D x_c z_c ω Φ
  unfold risGain
  gcongr
  exact normSq_farField_le M N k_0 D x_c z_c ω Φ θ φ

/-- When the user direction aligns with the steered direction
$(\theta_u, \phi_u) = (\hat{\theta}_r, \hat{\phi}_r)$ under uniform hardware phase offset,
`risGainUE` attains the coherent array upper bound. -/
theorem risGainUE_aligned_eq (η_eff : ℝ) (M N : ℕ) (k_0 D x_c z_c θ_hat φ_hat : ℝ)
    (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ) :
    risGainUE η_eff M N k_0 D x_c z_c θ_hat φ_hat ω (fun _ _ ↦ θ_hw_0) θ_hat φ_hat =
      η_eff * (4 * Real.pi * ((M : ℝ) * (N : ℝ)) ^ 2 /
        radiatedPowerIntegral M N k_0 D x_c z_c ω
          (fun m n ↦ inducedPhaseShift k_0 D θ_hat φ_hat (ω m n) θ_hw_0 (m : ℝ) (n : ℝ))) := by
  unfold risGainUE risGain
  congr 3
  exact normSq_farFieldSteered_aligned M N k_0 D x_c z_c θ_hat φ_hat ω θ_hw_0

/-- Under uniform hardware phase offset, beam steering toward $(\hat{\theta}_r, \hat{\phi}_r)$
maximizes the RIS gain at $(\theta_u, \phi_u) = (\hat{\theta}_r, \hat{\phi}_r)$ over all user
directions $(\theta_u, \phi_u)$. -/
theorem risGain_le_of_aligned {η_eff : ℝ} (hη : 0 ≤ η_eff) (M N : ℕ)
    (k_0 D x_c z_c θ_hat φ_hat : ℝ) (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ) (θ_u φ_u : ℝ) :
    risGainUE η_eff M N k_0 D x_c z_c θ_hat φ_hat ω (fun _ _ ↦ θ_hw_0) θ_u φ_u ≤
      risGainUE η_eff M N k_0 D x_c z_c θ_hat φ_hat ω (fun _ _ ↦ θ_hw_0) θ_hat φ_hat := by
  rw [risGainUE_aligned_eq]
  exact risGain_le_max hη M N k_0 D x_c z_c ω _ θ_u φ_u

/-- Integrating the RIS directional gain $G(\theta, \phi)\sin\theta$ over the upper hemisphere
$[0, 2\pi] \times [0, \pi/2]$ recovers $4\pi \eta_{\mathrm{eff}}$. -/
theorem integral_risGain_sin (η_eff : ℝ) (M N : ℕ) (k_0 D x_c z_c : ℝ)
    (ω Φ : ℕ → ℕ → ℝ) (hI : radiatedPowerIntegral M N k_0 D x_c z_c ω Φ ≠ 0) :
    (∫ φ in (0 : ℝ)..2 * Real.pi,
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        risGain η_eff M N k_0 D x_c z_c ω Φ θ φ * Real.sin θ) =
      4 * Real.pi * η_eff := by
  have hfactor : ∀ φ θ : ℝ,
      risGain η_eff M N k_0 D x_c z_c ω Φ θ φ * Real.sin θ =
        (4 * Real.pi * η_eff / radiatedPowerIntegral M N k_0 D x_c z_c ω Φ) *
          (Complex.normSq (farField M N k_0 D x_c z_c ω Φ θ φ) * Real.sin θ) := by
    intro φ θ
    unfold risGain
    ring
  simp_rw [hfactor, intervalIntegral.integral_const_mul]
  change (4 * Real.pi * η_eff / radiatedPowerIntegral M N k_0 D x_c z_c ω Φ) *
    radiatedPowerIntegral M N k_0 D x_c z_c ω Φ = 4 * Real.pi * η_eff
  exact div_mul_cancel₀ (4 * Real.pi * η_eff) hI

/-! ### Positional Offset Model $\Delta_o$ -/

/-- A displaced RIS center $(\Delta_x, 0, \Delta_z)$ representing a positional offset of the RIS
from the assumed origin $(0, 0, 0)$ in the $xz$-plane. -/
noncomputable def displacedRisCenter (Δ_x Δ_z : ℝ) : Point3D := risCenter Δ_x Δ_z

theorem displacedRisCenter_def (Δ_x Δ_z : ℝ) :
    displacedRisCenter Δ_x Δ_z = risCenter Δ_x Δ_z := by rfl

/-- The Euclidean displacement magnitude of `displacedRisCenter Δ_x Δ_z` from the origin
$(0, 0, 0)$. -/
theorem euclideanDist_displacedRisCenter_origin (Δ_x Δ_z : ℝ) :
    euclideanDist (displacedRisCenter Δ_x Δ_z) (risCenter 0 0) =
      Real.sqrt (Δ_x ^ 2 + Δ_z ^ 2) := by
  rw [euclideanDist_eq_sqrt, displacedRisCenter_def]; simp

/-- The total element phase when the RIS is physically centered at $(\Delta_x, 0, \Delta_z)$ with
actual impinging phase $\omega_{\mathrm{actual}}$, while the PWE controller configures $\Phi_{mn}$
assuming the RIS is centered at $(0, 0, 0)$ with assumed impinging phase
$\omega_{\mathrm{assumed}}$. -/
noncomputable def elementTotalPhaseWithOffset
    (k_0 D Δ_x Δ_z θ_u φ_u θ_hat φ_hat ω_actual ω_assumed θ_hw m n : ℝ) : ℝ :=
  elementTotalPhase k_0 D Δ_x Δ_z θ_u φ_u ω_actual
    (inducedPhaseShift k_0 D θ_hat φ_hat ω_assumed θ_hw m n) m n

theorem elementTotalPhaseWithOffset_def
    (k_0 D Δ_x Δ_z θ_u φ_u θ_hat φ_hat ω_actual ω_assumed θ_hw m n : ℝ) :
    elementTotalPhaseWithOffset k_0 D Δ_x Δ_z θ_u φ_u θ_hat φ_hat ω_actual ω_assumed θ_hw m n =
      elementTotalPhase k_0 D Δ_x Δ_z θ_u φ_u ω_actual
        (inducedPhaseShift k_0 D θ_hat φ_hat ω_assumed θ_hw m n) m n := by rfl

/-- At zero positional offset ($\Delta_x = 0$, $\Delta_z = 0$) and matched impinging phase
($\omega_{\mathrm{actual}} = \omega_{\mathrm{assumed}}$), the offset element phase reduces to the
nominal total element phase at the origin. -/
@[simp, grind =]
theorem elementTotalPhaseWithOffset_zero
    (k_0 D θ_u φ_u θ_hat φ_hat ω_mn θ_hw m n : ℝ) :
    elementTotalPhaseWithOffset k_0 D 0 0 θ_u φ_u θ_hat φ_hat ω_mn ω_mn θ_hw m n =
      elementTotalPhase k_0 D 0 0 θ_u φ_u ω_mn
        (inducedPhaseShift k_0 D θ_hat φ_hat ω_mn θ_hw m n) m n := by rfl

/-- A positional offset $(\Delta_x, 0, \Delta_z)$ shifts the $(m, n)$-th element's total phase
relative to the nominal origin-centered configuration by the sum of the spatial translation term
$k_0 (\Delta_x \sin\theta_u \cos\phi_u + \Delta_z \cos\theta_u)$ and the impinging-phase mismatch
$\omega_{\mathrm{actual}} - \omega_{\mathrm{assumed}}$. -/
theorem elementTotalPhaseWithOffset_sub_nominal
    (k_0 D Δ_x Δ_z θ_u φ_u θ_hat φ_hat ω_actual ω_assumed θ_hw m n : ℝ) :
    elementTotalPhaseWithOffset k_0 D Δ_x Δ_z θ_u φ_u θ_hat φ_hat ω_actual ω_assumed θ_hw m n -
      elementTotalPhase k_0 D 0 0 θ_u φ_u ω_assumed
        (inducedPhaseShift k_0 D θ_hat φ_hat ω_assumed θ_hw m n) m n =
      k_0 * (Δ_x * Real.sin θ_u * Real.cos φ_u + Δ_z * Real.cos θ_u) +
        (ω_actual - ω_assumed) := by
  unfold elementTotalPhaseWithOffset elementTotalPhase inducedPhaseShift relativePhaseShift
  ring

/-- The far-field scattering function under positional offset $(\Delta_x, 0, \Delta_z)$, where the
RIS is physically located at $(\Delta_x, 0, \Delta_z)$ with actual impinging phases
$\omega_{\mathrm{actual}}$ but configured using assumed impinging phases
$\omega_{\mathrm{assumed}}$. -/
noncomputable def farFieldWithPositionalOffset (M N : ℕ)
    (k_0 D Δ_x Δ_z θ_hat φ_hat : ℝ) (ω_actual ω_assumed θ_hw : ℕ → ℕ → ℝ) (θ_u φ_u : ℝ) : ℂ :=
  farField M N k_0 D Δ_x Δ_z ω_actual
    (fun m n ↦ inducedPhaseShift k_0 D θ_hat φ_hat (ω_assumed m n) (θ_hw m n) (m : ℝ) (n : ℝ))
    θ_u φ_u

theorem farFieldWithPositionalOffset_def (M N : ℕ)
    (k_0 D Δ_x Δ_z θ_hat φ_hat : ℝ) (ω_actual ω_assumed θ_hw : ℕ → ℕ → ℝ) (θ_u φ_u : ℝ) :
    farFieldWithPositionalOffset M N k_0 D Δ_x Δ_z θ_hat φ_hat ω_actual ω_assumed θ_hw θ_u φ_u =
      farField M N k_0 D Δ_x Δ_z ω_actual
        (fun m n ↦ inducedPhaseShift k_0 D θ_hat φ_hat (ω_assumed m n) (θ_hw m n) (m : ℝ) (n : ℝ))
        θ_u φ_u := by rfl

/-- At zero positional offset ($\Delta_x = 0$, $\Delta_z = 0$) and matched impinging phases
($\omega_{\mathrm{actual}} = \omega_{\mathrm{assumed}}$), `farFieldWithPositionalOffset` reduces to
`farFieldSteered` at the origin. -/
@[simp, grind =]
theorem farFieldWithPositionalOffset_zero (M N : ℕ)
    (k_0 D θ_hat φ_hat : ℝ) (ω θ_hw : ℕ → ℕ → ℝ) (θ_u φ_u : ℝ) :
    farFieldWithPositionalOffset M N k_0 D 0 0 θ_hat φ_hat ω ω θ_hw θ_u φ_u =
      farFieldSteered M N k_0 D 0 0 θ_hat φ_hat ω θ_hw θ_u φ_u := by rfl

/-! ### RF Channel, Effective Area, Path Loss, and Achievable Spectral Efficiency -/

/-- The effective aperture area $A_{\mathrm{eff}}$ of an $M \times N$ RIS with element gain $G_e$
at operating wavelength $\lambda$:
$$A_{\mathrm{eff}} = \frac{M N G_e \lambda^2}{4\pi}.$$ -/
noncomputable def risEffectiveArea (M N : ℕ) (G_e lam : ℝ) : ℝ :=
  (M : ℝ) * (N : ℝ) * G_e * lam ^ 2 / (4 * Real.pi)

theorem risEffectiveArea_def (M N : ℕ) (G_e lam : ℝ) :
    risEffectiveArea M N G_e lam = (M : ℝ) * (N : ℝ) * G_e * lam ^ 2 / (4 * Real.pi) := by rfl

/-- The RIS effective area is non-negative whenever $G_e \ge 0$. -/
theorem risEffectiveArea_nonneg (M N : ℕ) {G_e : ℝ} (hGe : 0 ≤ G_e) (lam : ℝ) :
    0 ≤ risEffectiveArea M N G_e lam := by unfold risEffectiveArea; positivity

/-- The RIS effective area is strictly positive for a non-empty array ($M > 0, N > 0$) with
positive element gain $G_e > 0$ and nonzero wavelength $\lambda \ne 0$. -/
theorem risEffectiveArea_pos {M N : ℕ} {G_e lam : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hGe : 0 < G_e) (hlam : lam ≠ 0) :
    0 < risEffectiveArea M N G_e lam := by
  unfold risEffectiveArea
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  positivity

/-- The RIS effective area is monotone increasing in the array dimensions $M$ and $N$ when
$G_e \ge 0$. -/
theorem risEffectiveArea_mono_elements {M₁ M₂ N₁ N₂ : ℕ} {G_e lam : ℝ}
    (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) (hGe : 0 ≤ G_e) :
    risEffectiveArea M₁ N₁ G_e lam ≤ risEffectiveArea M₂ N₂ G_e lam := by
  unfold risEffectiveArea; gcongr

/-- The free-space reference path loss $C_0 = \frac{\lambda^2}{(4\pi d_0)^2}$ at reference distance
$d_0$. -/
noncomputable def referencePathLoss (lam d_0 : ℝ) : ℝ := lam ^ 2 / (4 * Real.pi * d_0) ^ 2

theorem referencePathLoss_def (lam d_0 : ℝ) :
    referencePathLoss lam d_0 = lam ^ 2 / (4 * Real.pi * d_0) ^ 2 := by rfl

/-- The reference path loss $C_0$ is always non-negative. -/
theorem referencePathLoss_nonneg (lam d_0 : ℝ) : 0 ≤ referencePathLoss lam d_0 := by
  unfold referencePathLoss; positivity

/-- The reference path loss $C_0$ is strictly positive when $\lambda \ne 0$ and $d_0 \ne 0$. -/
theorem referencePathLoss_pos {lam d_0 : ℝ} (hlam : lam ≠ 0) (hd0 : d_0 ≠ 0) :
    0 < referencePathLoss lam d_0 := by
  unfold referencePathLoss
  have h1 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  have h2 : 4 * Real.pi * d_0 ≠ 0 := mul_ne_zero (by positivity) hd0
  have h3 : 0 < (4 * Real.pi * d_0) ^ 2 := sq_pos_of_ne_zero h2
  positivity

/-- The total cascaded AP-RIS-UE path loss $l_p = \left(\frac{C_0}{d_1 d_2}\right)^2$, where $d_1$
is the AP-to-RIS-center distance and $d_2$ is the RIS-center-to-UE distance. -/
noncomputable def totalPathLoss (C_0 d_1 d_2 : ℝ) : ℝ := (C_0 / (d_1 * d_2)) ^ 2

theorem totalPathLoss_def (C_0 d_1 d_2 : ℝ) :
    totalPathLoss C_0 d_1 d_2 = (C_0 / (d_1 * d_2)) ^ 2 := by rfl

/-- The total cascaded path loss $l_p$ is always non-negative. -/
theorem totalPathLoss_nonneg (C_0 d_1 d_2 : ℝ) : 0 ≤ totalPathLoss C_0 d_1 d_2 := by
  unfold totalPathLoss; positivity

/-- The total cascaded path loss $l_p$ is strictly positive when $C_0 \ne 0$, $d_1 \ne 0$, and
$d_2 \ne 0$. -/
theorem totalPathLoss_pos {C_0 d_1 d_2 : ℝ} (hC0 : C_0 ≠ 0) (hd1 : d_1 ≠ 0) (hd2 : d_2 ≠ 0) :
    0 < totalPathLoss C_0 d_1 d_2 := by
  unfold totalPathLoss; exact sq_pos_of_ne_zero (div_ne_zero hC0 (mul_ne_zero hd1 hd2))

/-- The total path loss decreases monotonically as the link distances $d_1$ and $d_2$ increase. -/
theorem totalPathLoss_anti_distances {C_0 d_1 d_1' d_2 d_2' : ℝ}
    (hC0 : 0 ≤ C_0) (hd1 : 0 < d_1) (hd2 : 0 < d_2) (h1 : d_1 ≤ d_1') (h2 : d_2 ≤ d_2') :
    totalPathLoss C_0 d_1' d_2' ≤ totalPathLoss C_0 d_1 d_2 := by
  unfold totalPathLoss
  have hd1' : 0 < d_1' := lt_of_lt_of_le hd1 h1
  have hd2' : 0 < d_2' := lt_of_lt_of_le hd2 h2
  have hdiv : C_0 / (d_1' * d_2') ≤ C_0 / (d_1 * d_2) := by gcongr
  exact pow_le_pow_left₀ (by positivity) hdiv 2

/-- The complex baseband received signal $y$ at the user equipment:
$$y = \sqrt{l_p G_t G_r P_t A_{\mathrm{eff}} G(\theta_u, \phi_u)}\, x + w_n,$$
where $x \in \mathbb{C}$ is the transmitted symbol and $w_n \in \mathbb{C}$ is additive noise. -/
noncomputable def receivedSignal (l_p G_t G_r P_t A_eff G_u : ℝ) (x w_n : ℂ) : ℂ :=
  ↑(Real.sqrt (l_p * G_t * G_r * P_t * A_eff * G_u)) * x + w_n

theorem receivedSignal_def (l_p G_t G_r P_t A_eff G_u : ℝ) (x w_n : ℂ) :
    receivedSignal l_p G_t G_r P_t A_eff G_u x w_n =
      ↑(Real.sqrt (l_p * G_t * G_r * P_t * A_eff * G_u)) * x + w_n := by rfl

/-- In the absence of noise ($w_n = 0$), the received signal is the scaled transmitted symbol. -/
@[simp, grind =]
theorem receivedSignal_zero_noise (l_p G_t G_r P_t A_eff G_u : ℝ) (x : ℂ) :
    receivedSignal l_p G_t G_r P_t A_eff G_u x 0 =
      ↑(Real.sqrt (l_p * G_t * G_r * P_t * A_eff * G_u)) * x := by simp [receivedSignal]

/-- In the noiseless case ($w_n = 0$) with a unit-energy symbol ($\lvert x\rvert^2 = 1$) and
non-negative channel gain product, the squared magnitude of the received signal equals the
received signal power $l_p G_t G_r P_t A_{\mathrm{eff}} G_u$. -/
theorem normSq_receivedSignal_zero_noise {l_p G_t G_r P_t A_eff G_u : ℝ}
    (hprod : 0 ≤ l_p * G_t * G_r * P_t * A_eff * G_u) {x : ℂ} (hx : Complex.normSq x = 1) :
    Complex.normSq (receivedSignal l_p G_t G_r P_t A_eff G_u x 0) =
      l_p * G_t * G_r * P_t * A_eff * G_u := by
  rw [receivedSignal_zero_noise, map_mul, Complex.normSq_ofReal, hx, mul_one,
    ← sq, Real.sq_sqrt hprod]

/-- The received signal-to-noise ratio (SNR) at the user equipment:
$$\mathrm{SNR} = \frac{l_p G_t G_r P_t A_{\mathrm{eff}} G(\theta_u, \phi_u)}{\sigma_n^2}.$$ -/
noncomputable def receivedSNR (l_p G_t G_r P_t A_eff G_u σ_n_sq : ℝ) : ℝ :=
  l_p * G_t * G_r * P_t * A_eff * G_u / σ_n_sq

theorem receivedSNR_def (l_p G_t G_r P_t A_eff G_u σ_n_sq : ℝ) :
    receivedSNR l_p G_t G_r P_t A_eff G_u σ_n_sq =
      l_p * G_t * G_r * P_t * A_eff * G_u / σ_n_sq := by rfl

/-- At zero RIS gain ($G_u = 0$), the received SNR vanishes. -/
@[simp, grind =]
theorem receivedSNR_zero_gain (l_p G_t G_r P_t A_eff σ_n_sq : ℝ) :
    receivedSNR l_p G_t G_r P_t A_eff 0 σ_n_sq = 0 := by simp [receivedSNR]

/-- The received SNR is non-negative when all link parameters are non-negative. -/
theorem receivedSNR_nonneg {l_p G_t G_r P_t A_eff G_u σ_n_sq : ℝ}
    (hlp : 0 ≤ l_p) (hGt : 0 ≤ G_t) (hGr : 0 ≤ G_r) (hPt : 0 ≤ P_t)
    (hA : 0 ≤ A_eff) (hGu : 0 ≤ G_u) (hσ : 0 ≤ σ_n_sq) :
    0 ≤ receivedSNR l_p G_t G_r P_t A_eff G_u σ_n_sq := by unfold receivedSNR; positivity

/-- The received SNR is strictly positive when all link parameters are strictly positive. -/
theorem receivedSNR_pos {l_p G_t G_r P_t A_eff G_u σ_n_sq : ℝ}
    (hlp : 0 < l_p) (hGt : 0 < G_t) (hGr : 0 < G_r) (hPt : 0 < P_t)
    (hA : 0 < A_eff) (hGu : 0 < G_u) (hσ : 0 < σ_n_sq) :
    0 < receivedSNR l_p G_t G_r P_t A_eff G_u σ_n_sq := by unfold receivedSNR; positivity

/-- The received SNR is monotone non-decreasing with respect to the RIS gain $G_u$. -/
theorem receivedSNR_mono_gain {l_p G_t G_r P_t A_eff G_u₁ G_u₂ σ_n_sq : ℝ}
    (hlp : 0 ≤ l_p) (hGt : 0 ≤ G_t) (hGr : 0 ≤ G_r) (hPt : 0 ≤ P_t)
    (hA : 0 ≤ A_eff) (hσ : 0 ≤ σ_n_sq) (hG : G_u₁ ≤ G_u₂) :
    receivedSNR l_p G_t G_r P_t A_eff G_u₁ σ_n_sq ≤
      receivedSNR l_p G_t G_r P_t A_eff G_u₂ σ_n_sq := by unfold receivedSNR; gcongr

/-- The received SNR is strictly increasing with respect to the RIS gain $G_u$ when all other
channel parameters are strictly positive. -/
theorem receivedSNR_strictMono_gain {l_p G_t G_r P_t A_eff G_u₁ G_u₂ σ_n_sq : ℝ}
    (hlp : 0 < l_p) (hGt : 0 < G_t) (hGr : 0 < G_r) (hPt : 0 < P_t)
    (hA : 0 < A_eff) (hσ : 0 < σ_n_sq) (hG : G_u₁ < G_u₂) :
    receivedSNR l_p G_t G_r P_t A_eff G_u₁ σ_n_sq <
      receivedSNR l_p G_t G_r P_t A_eff G_u₂ σ_n_sq := by unfold receivedSNR; gcongr

/-- The achievable spectral efficiency $R$ (in bps/Hz) of the RIS-assisted wireless link:
$$R = \log_2 \left(1 +
  \frac{l_p G_t G_r P_t A_{\mathrm{eff}} G(\theta_u, \phi_u)}{\sigma_n^2}\right).$$ -/
noncomputable def spectralEfficiency (l_p G_t G_r P_t A_eff G_u σ_n_sq : ℝ) : ℝ :=
  Real.logb 2 (1 + l_p * G_t * G_r * P_t * A_eff * G_u / σ_n_sq)

theorem spectralEfficiency_def (l_p G_t G_r P_t A_eff G_u σ_n_sq : ℝ) :
    spectralEfficiency l_p G_t G_r P_t A_eff G_u σ_n_sq =
      Real.logb 2 (1 + l_p * G_t * G_r * P_t * A_eff * G_u / σ_n_sq) := by rfl

/-- The achievable spectral efficiency expressed directly in terms of `receivedSNR`. -/
theorem spectralEfficiency_eq_logb_receivedSNR (l_p G_t G_r P_t A_eff G_u σ_n_sq : ℝ) :
    spectralEfficiency l_p G_t G_r P_t A_eff G_u σ_n_sq =
      Real.logb 2 (1 + receivedSNR l_p G_t G_r P_t A_eff G_u σ_n_sq) := by rfl

/-- When the RIS gain vanishes ($G_u = 0$), the achievable spectral efficiency is zero. -/
@[simp, grind =]
theorem spectralEfficiency_zero_gain (l_p G_t G_r P_t A_eff σ_n_sq : ℝ) :
    spectralEfficiency l_p G_t G_r P_t A_eff 0 σ_n_sq = 0 := by simp [spectralEfficiency]

/-- The achievable spectral efficiency $R$ is non-negative when all link parameters are
non-negative. -/
theorem spectralEfficiency_nonneg {l_p G_t G_r P_t A_eff G_u σ_n_sq : ℝ}
    (hlp : 0 ≤ l_p) (hGt : 0 ≤ G_t) (hGr : 0 ≤ G_r) (hPt : 0 ≤ P_t)
    (hA : 0 ≤ A_eff) (hGu : 0 ≤ G_u) (hσ : 0 ≤ σ_n_sq) :
    0 ≤ spectralEfficiency l_p G_t G_r P_t A_eff G_u σ_n_sq := by
  rw [spectralEfficiency_eq_logb_receivedSNR]
  apply Real.logb_nonneg (by norm_num)
  linarith [receivedSNR_nonneg hlp hGt hGr hPt hA hGu hσ]

/-- The achievable spectral efficiency $R$ is strictly positive when all link parameters are
strictly positive. -/
theorem spectralEfficiency_pos {l_p G_t G_r P_t A_eff G_u σ_n_sq : ℝ}
    (hlp : 0 < l_p) (hGt : 0 < G_t) (hGr : 0 < G_r) (hPt : 0 < P_t)
    (hA : 0 < A_eff) (hGu : 0 < G_u) (hσ : 0 < σ_n_sq) :
    0 < spectralEfficiency l_p G_t G_r P_t A_eff G_u σ_n_sq := by
  rw [spectralEfficiency_eq_logb_receivedSNR]
  apply Real.logb_pos (by norm_num)
  linarith [receivedSNR_pos hlp hGt hGr hPt hA hGu hσ]

/-- The achievable spectral efficiency $R$ is monotone non-decreasing with respect to the RIS gain
$G_u$. -/
theorem spectralEfficiency_mono_gain {l_p G_t G_r P_t A_eff G_u₁ G_u₂ σ_n_sq : ℝ}
    (hlp : 0 ≤ l_p) (hGt : 0 ≤ G_t) (hGr : 0 ≤ G_r) (hPt : 0 ≤ P_t)
    (hA : 0 ≤ A_eff) (hGu₁ : 0 ≤ G_u₁) (hσ : 0 ≤ σ_n_sq) (hG : G_u₁ ≤ G_u₂) :
    spectralEfficiency l_p G_t G_r P_t A_eff G_u₁ σ_n_sq ≤
      spectralEfficiency l_p G_t G_r P_t A_eff G_u₂ σ_n_sq := by
  rw [spectralEfficiency_eq_logb_receivedSNR, spectralEfficiency_eq_logb_receivedSNR]
  have hsnr1 : 0 ≤ receivedSNR l_p G_t G_r P_t A_eff G_u₁ σ_n_sq :=
    receivedSNR_nonneg hlp hGt hGr hPt hA hGu₁ hσ
  have hsnr_le := receivedSNR_mono_gain hlp hGt hGr hPt hA hσ hG
  exact (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).monotoneOn
    (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)

/-- The achievable spectral efficiency $R$ is strictly increasing with respect to the RIS gain
$G_u$ when all other channel parameters are strictly positive. -/
theorem spectralEfficiency_strictMono_gain {l_p G_t G_r P_t A_eff G_u₁ G_u₂ σ_n_sq : ℝ}
    (hlp : 0 < l_p) (hGt : 0 < G_t) (hGr : 0 < G_r) (hPt : 0 < P_t)
    (hA : 0 < A_eff) (hGu₁ : 0 ≤ G_u₁) (hσ : 0 < σ_n_sq) (hG : G_u₁ < G_u₂) :
    spectralEfficiency l_p G_t G_r P_t A_eff G_u₁ σ_n_sq <
      spectralEfficiency l_p G_t G_r P_t A_eff G_u₂ σ_n_sq := by
  rw [spectralEfficiency_eq_logb_receivedSNR, spectralEfficiency_eq_logb_receivedSNR]
  have hsnr1 : 0 ≤ receivedSNR l_p G_t G_r P_t A_eff G_u₁ σ_n_sq :=
    receivedSNR_nonneg hlp.le hGt.le hGr.le hPt.le hA.le hGu₁ hσ.le
  have hsnr_lt := receivedSNR_strictMono_gain hlp hGt hGr hPt hA hσ hG
  exact Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)
    (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)

/-- The achievable spectral efficiency $R$ is monotone non-decreasing with respect to the AP
transmit power $P_t$. -/
theorem spectralEfficiency_mono_power {l_p G_t G_r P_t₁ P_t₂ A_eff G_u σ_n_sq : ℝ}
    (hlp : 0 ≤ l_p) (hGt : 0 ≤ G_t) (hGr : 0 ≤ G_r) (hPt₁ : 0 ≤ P_t₁)
    (hA : 0 ≤ A_eff) (hGu : 0 ≤ G_u) (hσ : 0 ≤ σ_n_sq) (hP : P_t₁ ≤ P_t₂) :
    spectralEfficiency l_p G_t G_r P_t₁ A_eff G_u σ_n_sq ≤
      spectralEfficiency l_p G_t G_r P_t₂ A_eff G_u σ_n_sq := by
  unfold spectralEfficiency
  have hsnr1 : 0 ≤ l_p * G_t * G_r * P_t₁ * A_eff * G_u / σ_n_sq := by positivity
  have hle : 1 + l_p * G_t * G_r * P_t₁ * A_eff * G_u / σ_n_sq ≤
      1 + l_p * G_t * G_r * P_t₂ * A_eff * G_u / σ_n_sq := by gcongr
  exact (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).monotoneOn
    (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hle

/-- The achievable spectral efficiency $R$ is monotone non-decreasing in the RIS array dimensions
$M$ and $N$ via the effective area $A_{\mathrm{eff}}(M, N)$. -/
theorem spectralEfficiency_mono_elements {M₁ M₂ N₁ N₂ : ℕ}
    {l_p G_t G_r P_t G_e lam G_u σ_n_sq : ℝ}
    (hlp : 0 ≤ l_p) (hGt : 0 ≤ G_t) (hGr : 0 ≤ G_r) (hPt : 0 ≤ P_t)
    (hGe : 0 ≤ G_e) (hGu : 0 ≤ G_u) (hσ : 0 ≤ σ_n_sq) (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) :
    spectralEfficiency l_p G_t G_r P_t (risEffectiveArea M₁ N₁ G_e lam) G_u σ_n_sq ≤
      spectralEfficiency l_p G_t G_r P_t (risEffectiveArea M₂ N₂ G_e lam) G_u σ_n_sq := by
  unfold spectralEfficiency
  have hA1 : 0 ≤ risEffectiveArea M₁ N₁ G_e lam := risEffectiveArea_nonneg M₁ N₁ hGe lam
  have hsnr1 : 0 ≤ l_p * G_t * G_r * P_t * risEffectiveArea M₁ N₁ G_e lam * G_u / σ_n_sq := by
    positivity
  have hA_le := risEffectiveArea_mono_elements (lam := lam) hM hN hGe
  have hle : 1 + l_p * G_t * G_r * P_t * risEffectiveArea M₁ N₁ G_e lam * G_u / σ_n_sq ≤
      1 + l_p * G_t * G_r * P_t * risEffectiveArea M₂ N₂ G_e lam * G_u / σ_n_sq := by gcongr
  exact (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).monotoneOn
    (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hle

/-- Under non-negative link parameters and uniform hardware phase offset, perfect localization
alignment $(\hat{\theta}_r, \hat{\phi}_r) = (\theta_u, \phi_u)$ maximizes the achievable spectral
efficiency $R$ across all observation directions $(\theta_u, \phi_u)$. -/
theorem spectralEfficiency_le_perfectAlignment
    {l_p G_t G_r P_t A_eff σ_n_sq η_eff : ℝ}
    (hlp : 0 ≤ l_p) (hGt : 0 ≤ G_t) (hGr : 0 ≤ G_r) (hPt : 0 ≤ P_t)
    (hA : 0 ≤ A_eff) (hσ : 0 ≤ σ_n_sq) (hη : 0 ≤ η_eff)
    (M N : ℕ) (k_0 D x_c z_c θ_hat φ_hat : ℝ) (ω : ℕ → ℕ → ℝ) (θ_hw_0 : ℝ) (θ_u φ_u : ℝ) :
    spectralEfficiency l_p G_t G_r P_t A_eff
        (risGainUE η_eff M N k_0 D x_c z_c θ_hat φ_hat ω (fun _ _ ↦ θ_hw_0) θ_u φ_u) σ_n_sq ≤
      spectralEfficiency l_p G_t G_r P_t A_eff
        (risGainUE η_eff M N k_0 D x_c z_c θ_hat φ_hat ω (fun _ _ ↦ θ_hw_0) θ_hat φ_hat)
        σ_n_sq := by
  exact spectralEfficiency_mono_gain hlp hGt hGr hPt hA
    (risGainUE_nonneg hη M N k_0 D x_c z_c θ_hat φ_hat ω (fun _ _ ↦ θ_hw_0) θ_u φ_u) hσ
    (risGain_le_of_aligned hη M N k_0 D x_c z_c θ_hat φ_hat ω θ_hw_0 θ_u φ_u)

end Papers.arxiv_2412_04989

end
