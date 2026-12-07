module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Xiaodan Shao,
   Bingli Jiao, Rui Zhang, "Movable Antenna-Aided Near-Field Integrated Sensing and
   Communication", arXiv:2412.19470 (v2), https://arxiv.org/abs/2412.19470, DOI:
   https://doi.org/10.1109/TWC.2025.3584833. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import PaperLib.Analysis.Matrix.OperatorInterpolation

/-!
# Near-Field Spherical-Wave Channel and Signal Models

This module formalizes Sections II-A and II-B of `arXiv:2412.19470v2` (*Movable Antenna-Aided
Near-Field Integrated Sensing and Communication*), covering complex outer products and Hermitian
quadratic forms on `EuclideanSpace ℂ m`, planar square MA moving regions and the Rayleigh distance,
the uniform spherical-wave (USW) near-field self-interference, downlink/uplink communication, and
round-trip sensing channels (1)--(5), the deterministic Frobenius-ball sensing CSI uncertainty set,
the downlink ISAC and full-duplex BS received signal models (6)--(8), the transmit covariance
matrix $\mathbf{R}$, and the echo-plus-self-interference channels $\mathbf{A}_l$ and $\mathbf{A}$.

## Main declarations

- `Papers.arxiv_2412_19470.outerProd`, `quadForm`: complex outer product $x y^H$ and real
  Hermitian quadratic form $u^H Q u$.
- `Papers.arxiv_2412_19470.planarSquareRegion`, `rayleighDistance`, `InNearField`: square MA
  moving regions in the $z = 0$ plane and Rayleigh near-field boundary $4 A^2 / \lambda$.
- `Papers.arxiv_2412_19470.sphericalPhase`, `siChannel`, `dlChannel`, `ulChannel`,
  `txNearFieldVec`, `rxNearFieldVec`, `sensingChannel`: USW near-field channels (1)--(5).
- `Papers.arxiv_2412_19470.frobeniusNormSq`, `sensingUncertaintySet`: deterministic CSI
  Frobenius-ball uncertainty set $\mathcal{G}_l$.
- `Papers.arxiv_2412_19470.dlTransmitSignal`, `dlReceivedSignal`, `bsReceivedSignal`,
  `txCovariance`, `txCovarianceMat`, `sensingInterfChannel`, `totalEchoChannel`: signal models
  (6)--(8), transmit covariances, and clutter-plus-SI channel matrices.

## Source correspondence

- Section II, `MA_ISAC.tex:62-70`: moving regions $\mathcal{C}_{\mathrm{t}},
  \mathcal{C}_{\mathrm{r}}$ and Rayleigh distance $4 A^2 / \lambda$.
- Section II-A, `MA_ISAC.tex:70-99`, equations (1)--(5): near-field USW channels and deterministic
  Frobenius-ball sensing CSI uncertainty set $\mathcal{G}_l$.
- Section II-B & II-C, `MA_ISAC.tex:100-131`, equations (6)--(8): downlink ISAC transmit signal,
  DL received signal, BS received signal, transmit covariance
  $\mathbf{R}$, and interference channels $\mathbf{A}_l, \mathbf{A}$.

## Formalization Notes

None in Sections II-A and II-B.
-/

public section

namespace Papers.arxiv_2412_19470

open Matrix Complex BigOperators
open scoped ComplexOrder ComplexInnerProductSpace

noncomputable section

/-! ### Complex Outer Products and Hermitian Quadratic Forms -/

/-- Complex outer product $x y^H \in \mathbb{C}^{m \times n}$ of Euclidean vectors $x$ and $y$. -/
def outerProd {m n : Type*} (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) : Matrix m n ℂ :=
  Matrix.vecMulVec x.ofLp (star y.ofLp)

theorem outerProd_def {m n : Type*} (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    outerProd x y = Matrix.vecMulVec x.ofLp (star y.ofLp) := by
  rfl

@[simp]
theorem outerProd_apply {m n : Type*} (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n)
    (i : m) (j : n) : outerProd x y i j = x.ofLp i * star (y.ofLp j) := by
  rfl

@[simp]
theorem conjTranspose_outerProd {m n : Type*} (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    (outerProd x y)ᴴ = outerProd y x := by
  ext i j
  simp [outerProd_apply, mul_comm]

@[simp]
theorem outerProd_zero_left {m n : Type*} (y : EuclideanSpace ℂ n) :
    outerProd (0 : EuclideanSpace ℂ m) y = 0 := by
  ext i j
  simp

@[simp]
theorem outerProd_zero_right {m n : Type*} (x : EuclideanSpace ℂ m) :
    outerProd x (0 : EuclideanSpace ℂ n) = 0 := by
  ext i j
  simp

theorem outerProd_smul_left {m n : Type*} (c : ℂ) (x : EuclideanSpace ℂ m)
    (y : EuclideanSpace ℂ n) : outerProd (c • x) y = c • outerProd x y := by
  ext i j
  simp [mul_assoc]

theorem outerProd_smul_right {m n : Type*} (c : ℂ) (x : EuclideanSpace ℂ m)
    (y : EuclideanSpace ℂ n) : outerProd x (c • y) = star c • outerProd x y := by
  ext i j
  simp [mul_left_comm]

/-- Self outer product $x x^H$ is Hermitian positive semidefinite. -/
theorem posSemidef_outerProd_self {m : Type*} [Finite m] (x : EuclideanSpace ℂ m) :
    (outerProd x x).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_star_self (star x.ofLp)
  simpa [outerProd_def] using h

/-- Rank of any outer product $x y^H$ is at most $1$. -/
theorem rank_outerProd_le_one {m n : Type*} [Fintype n]
    (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) : (outerProd x y).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le x.ofLp (star y.ofLp)

private lemma re_star_mul_self (z : ℂ) : RCLike.re (star z * z) = ‖z‖ ^ 2 := by
  rw [RCLike.star_def, Complex.conj_mul', RCLike.re_eq_complex_re]
  norm_cast

/-- Trace of $x x^H$ has real part equal to $\|x\|_2^2$. -/
@[simp]
theorem re_trace_outerProd_self {m : Type*} [Fintype m] (x : EuclideanSpace ℂ m) :
    (outerProd x x).trace.re = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag_apply, outerProd_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← RCLike.re_eq_complex_re, re_star_mul_self]

theorem rclike_re_trace_outerProd_self {m : Type*} [Fintype m] (x : EuclideanSpace ℂ m) :
    RCLike.re (outerProd x x).trace = ‖x‖ ^ 2 := by
  simp

/-- Real part of the sesquilinear quadratic form $u^H Q u = \sum_{i,j} \overline{u_i} Q_{ij} u_j$.
For Hermitian $Q$, $u^H Q u$ is purely real and equals `(quadForm Q u : ℂ)`. -/
def quadForm {m : Type*} [Fintype m] (Q : Matrix m m ℂ) (u : EuclideanSpace ℂ m) : ℝ :=
  RCLike.re (star u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp))

theorem quadForm_def {m : Type*} [Fintype m] (Q : Matrix m m ℂ) (u : EuclideanSpace ℂ m) :
    quadForm Q u = RCLike.re (star u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)) := by
  rfl

@[simp]
theorem quadForm_zero_left {m : Type*} [Fintype m] (u : EuclideanSpace ℂ m) :
    quadForm (0 : Matrix m m ℂ) u = 0 := by
  simp [quadForm_def]

@[simp]
theorem quadForm_zero_right {m : Type*} [Fintype m] (Q : Matrix m m ℂ) :
    quadForm Q (0 : EuclideanSpace ℂ m) = 0 := by
  simp [quadForm_def]

theorem quadForm_add_left {m : Type*} [Fintype m] (P Q : Matrix m m ℂ)
    (u : EuclideanSpace ℂ m) : quadForm (P + Q) u = quadForm P u + quadForm Q u := by
  simp [quadForm_def, Matrix.add_mulVec, dotProduct_add]

theorem quadForm_sub_left {m : Type*} [Fintype m] (P Q : Matrix m m ℂ)
    (u : EuclideanSpace ℂ m) : quadForm (P - Q) u = quadForm P u - quadForm Q u := by
  simp [quadForm_def, Matrix.sub_mulVec, dotProduct_sub]

theorem quadForm_sum_left {m ι : Type*} [Fintype m] (s : Finset ι) (Q : ι → Matrix m m ℂ)
    (u : EuclideanSpace ℂ m) :
    quadForm (∑ i ∈ s, Q i) u = ∑ i ∈ s, quadForm (Q i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, quadForm_add_left, ih, Finset.sum_insert ha]

theorem quadForm_smul_real_left {m : Type*} [Fintype m] (c : ℝ) (Q : Matrix m m ℂ)
    (u : EuclideanSpace ℂ m) : quadForm ((c : ℂ) • Q) u = c * quadForm Q u := by
  have h : star u.ofLp ⬝ᵥ (((c : ℂ) • Q) *ᵥ u.ofLp) =
      (c : ℂ) * (star u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)) := by
    simp [Matrix.smul_mulVec, dotProduct_smul]
  rw [quadForm_def, quadForm_def, h]
  simp

@[simp]
theorem quadForm_one {m : Type*} [Fintype m] [DecidableEq m] (u : EuclideanSpace ℂ m) :
    quadForm (1 : Matrix m m ℂ) u = ‖u‖ ^ 2 := by
  rw [quadForm_def, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => re_star_mul_self (u.ofLp i)

/-- Quadratic form of $v v^H$ at $u$ equals $|\langle v, u \rangle_{\mathbb{C}}|^2 = |v^H u|^2$. -/
@[simp]
theorem quadForm_outerProd_self {m : Type*} [Fintype m]
    (v u : EuclideanSpace ℂ m) : quadForm (outerProd v v) u = ‖inner ℂ v u‖ ^ 2 := by
  have hmul : outerProd v v *ᵥ u.ofLp = (star v.ofLp ⬝ᵥ u.ofLp) • v.ofLp := by
    ext i
    simp [outerProd_def, Matrix.vecMulVec_mulVec, mul_comm]
  have hinner : inner ℂ v u = star v.ofLp ⬝ᵥ u.ofLp := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hdot : star u.ofLp ⬝ᵥ ((star v.ofLp ⬝ᵥ u.ofLp) • v.ofLp) =
      star (inner ℂ v u) * inner ℂ v u := by
    rw [dotProduct_smul, smul_eq_mul, hinner]
    have hst : star (star v.ofLp ⬝ᵥ u.ofLp) = star u.ofLp ⬝ᵥ v.ofLp := by
      simp [dotProduct, mul_comm]
    rw [hst, mul_comm]
  rw [quadForm_def, hmul, hdot, re_star_mul_self]

/-- Cyclic trace identity $u^H Q u = \mathrm{Re}\,\mathrm{Tr}(Q u u^H)$. -/
theorem quadForm_eq_re_trace_mul_outerProd {m : Type*} [Fintype m]
    (Q : Matrix m m ℂ) (u : EuclideanSpace ℂ m) :
    quadForm Q u = RCLike.re (Q * outerProd u u).trace := by
  rw [quadForm_def, outerProd_def, Matrix.trace_mul_vecMulVec]

/-- Cyclic trace identity $u^H Q u = \mathrm{Re}\,\mathrm{Tr}(u u^H Q)$. -/
theorem quadForm_eq_re_trace_outerProd_mul {m : Type*} [Fintype m]
    (Q : Matrix m m ℂ) (u : EuclideanSpace ℂ m) :
    quadForm Q u = RCLike.re (outerProd u u * Q).trace := by
  rw [quadForm_def, outerProd_def, Matrix.trace_vecMulVec_mul]

/-- Congruence identity $u^H (A R A^H) u = (A^H u)^H R (A^H u)$. -/
theorem quadForm_conj_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (R : Matrix n n ℂ) (u : EuclideanSpace ℂ m) :
    quadForm (A * R * Aᴴ) u = quadForm R (WithLp.toLp 2 (Aᴴ.mulVec u.ofLp)) := by
  rw [quadForm_def, quadForm_def]
  congr 1
  calc
    star u.ofLp ⬝ᵥ ((A * R * Aᴴ) *ᵥ u.ofLp)
      = star u.ofLp ⬝ᵥ (A *ᵥ (R *ᵥ (Aᴴ *ᵥ u.ofLp))) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (star u.ofLp ᵥ* A) ⬝ᵥ (R *ᵥ (Aᴴ *ᵥ u.ofLp)) := by
          rw [Matrix.dotProduct_mulVec]
    _ = star (Aᴴ *ᵥ u.ofLp) ⬝ᵥ (R *ᵥ (Aᴴ *ᵥ u.ofLp)) := by
          rw [Matrix.star_mulVec, conjTranspose_conjTranspose]

/-- For a Hermitian matrix $Q$, $u^H Q u$ has zero imaginary part, so `(quadForm Q u : ℂ)` equals
the exact complex dot product `star u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)`. -/
theorem coe_quadForm_of_isHermitian {m : Type*} [Fintype m] {Q : Matrix m m ℂ}
    (hQ : Q.IsHermitian) (u : EuclideanSpace ℂ m) :
    (quadForm Q u : ℂ) = star u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) := by
  have hself : star (star u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)) = star u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) := by
    calc
      star (star u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp))
        = star (Q *ᵥ u.ofLp) ⬝ᵥ u.ofLp := by
            rw [Matrix.star_dotProduct, star_star, dotProduct_comm]
      _ = (star u.ofLp ᵥ* Qᴴ) ⬝ᵥ u.ofLp := by
            rw [Matrix.star_mulVec]
      _ = star u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) := by
            rw [hQ.eq, Matrix.dotProduct_mulVec]
  exact RCLike.conj_eq_iff_re.mp hself

/-- Positive semidefinite matrices induce nonnegative quadratic forms. -/
theorem quadForm_nonneg_of_posSemidef {m : Type*} [Fintype m] {Q : Matrix m m ℂ}
    (hQ : Q.PosSemidef) (u : EuclideanSpace ℂ m) : 0 ≤ quadForm Q u :=
  hQ.re_dotProduct_nonneg u.ofLp

/-- Positive definite matrices induce strictly positive quadratic forms on nonzero vectors. -/
theorem quadForm_pos_of_posDef {m : Type*} [Fintype m] {Q : Matrix m m ℂ}
    (hQ : Q.PosDef) {u : EuclideanSpace ℂ m} (hu : u ≠ 0) : 0 < quadForm Q u := by
  have hu' : u.ofLp ≠ 0 := by
    intro h0
    apply hu
    exact (WithLp.ofLp_injective 2) h0
  have hpos : (0 : ℂ) < star u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) := hQ.dotProduct_mulVec_pos hu'
  rw [← coe_quadForm_of_isHermitian hQ.isHermitian u] at hpos
  exact (Complex.zero_lt_real).mp hpos

/-! ### Spatial Moving Regions and Near-Field USW Channel Model (Section II-A) -/

/-- Square MA moving region of side length $A$ centered at `center` in the $z = 0$ array plane. -/
def planarSquareRegion (center : ℝ × ℝ) (A : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p.ofLp 0 - center.1| ≤ A / 2 ∧ |p.ofLp 1 - center.2| ≤ A / 2 ∧ p.ofLp 2 = 0}

@[simp]
theorem mem_planarSquareRegion_iff (center : ℝ × ℝ) (A : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ planarSquareRegion center A ↔
      |p.ofLp 0 - center.1| ≤ A / 2 ∧ |p.ofLp 1 - center.2| ≤ A / 2 ∧ p.ofLp 2 = 0 := by
  rfl

/-- Rayleigh distance $4 A^2 / \lambda$ separating the near-field and far-field regimes of a square
MA moving region of side length $A$. -/
def rayleighDistance (A lam : ℝ) : ℝ :=
  4 * A ^ 2 / lam

theorem rayleighDistance_def (A lam : ℝ) : rayleighDistance A lam = 4 * A ^ 2 / lam := by
  rfl

/-- Predicate stating that position $q \in \mathbb{R}^3$ lies strictly inside the BS near-field
ball $\|q\|_2 < 4 A^2 / \lambda$. -/
def InNearField (A lam : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ‖q‖ < rayleighDistance A lam

@[simp]
theorem inNearField_iff (A lam : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    InNearField A lam q ↔ ‖q‖ < rayleighDistance A lam := by
  rfl

/-- Spherical-wave propagation phase $\exp(\mathrm{j} \frac{2\pi}{\lambda} \|p - q\|_2)$ between
3D points $p$ and $q$ at carrier wavelength $\lambda$. -/
def sphericalPhase (lam : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * (((2 * Real.pi / lam) * ‖p - q‖ : ℝ) : ℂ))

theorem sphericalPhase_def (lam : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    sphericalPhase lam p q =
      Complex.exp (Complex.I * (((2 * Real.pi / lam) * ‖p - q‖ : ℝ) : ℂ)) := by
  rfl

@[simp]
theorem norm_sphericalPhase (lam : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    ‖sphericalPhase lam p q‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem sphericalPhase_comm (lam : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    sphericalPhase lam p q = sphericalPhase lam q p := by
  simp [sphericalPhase_def, norm_sub_rev]

@[simp]
theorem sphericalPhase_self (lam : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    sphericalPhase lam p p = 1 := by
  simp [sphericalPhase_def]

/-- Near-field self-interference (SI) channel matrix
$\mathbf{H}_{\mathrm{SI}}(\mathbf{t},\mathbf{r}) \in \mathbb{C}^{M \times N}$ under the USW
spherical-wave model. -/
def siChannel {N M : ℕ} (lam rhoSI : ℝ)
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n => (rhoSI : ℂ) * sphericalPhase lam (t n) (r m)

@[simp]
theorem siChannel_apply {N M : ℕ} (lam rhoSI : ℝ)
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin M) (n : Fin N) :
    siChannel lam rhoSI t r m n = (rhoSI : ℂ) * sphericalPhase lam (t n) (r m) := by
  rfl

/-- Downlink communication channel vector $\mathbf{h}_k(\mathbf{t}) \in \mathbb{C}^N$ of downlink
user $k$ under the USW spherical-wave model. -/
def dlChannel {N : ℕ} (lam : ℝ) (rhoDk : ℂ) (qDk : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n => rhoDk * sphericalPhase lam (t n) qDk

@[simp]
theorem dlChannel_ofLp_apply {N : ℕ} (lam : ℝ) (rhoDk : ℂ) (qDk : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    (dlChannel lam rhoDk qDk t).ofLp n = rhoDk * sphericalPhase lam (t n) qDk := by
  rfl

/-- Uplink communication channel vector $\mathbf{f}_j(\mathbf{r}) \in \mathbb{C}^M$ of uplink
user $j$ under the USW spherical-wave model. -/
def ulChannel {M : ℕ} (lam : ℝ) (rhoUj : ℂ) (qUj : EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun m => rhoUj * sphericalPhase lam (r m) qUj

@[simp]
theorem ulChannel_ofLp_apply {M : ℕ} (lam : ℝ) (rhoUj : ℂ) (qUj : EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    (ulChannel lam rhoUj qUj r).ofLp m = rhoUj * sphericalPhase lam (r m) qUj := by
  rfl

/-- Transmit near-field response vector $\mathbf{g}_{\mathrm{t},l}(\mathbf{t}) \in \mathbb{C}^N$
toward sensing target $l$. -/
def txNearFieldVec {N : ℕ} (lam : ℝ) (qSl : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n => sphericalPhase lam (t n) qSl

@[simp]
theorem txNearFieldVec_ofLp_apply {N : ℕ} (lam : ℝ) (qSl : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    (txNearFieldVec lam qSl t).ofLp n = sphericalPhase lam (t n) qSl := by
  rfl

@[simp]
theorem norm_sq_txNearFieldVec {N : ℕ} (lam : ℝ) (qSl : EuclideanSpace ℝ (Fin 3))
    (t : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ‖txNearFieldVec lam qSl t‖ ^ 2 = (N : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- Receive near-field response vector $\mathbf{g}_{\mathrm{r},l}(\mathbf{r}) \in \mathbb{C}^M$
from sensing target $l$. -/
def rxNearFieldVec {M : ℕ} (lam : ℝ) (qSl : EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun m => sphericalPhase lam (r m) qSl

@[simp]
theorem rxNearFieldVec_ofLp_apply {M : ℕ} (lam : ℝ) (qSl : EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    (rxNearFieldVec lam qSl r).ofLp m = sphericalPhase lam (r m) qSl := by
  rfl

@[simp]
theorem norm_sq_rxNearFieldVec {M : ℕ} (lam : ℝ) (qSl : EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) :
    ‖rxNearFieldVec lam qSl r‖ ^ 2 = (M : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

theorem rxNearFieldVec_ne_zero {M : ℕ} [NeZero M] (lam : ℝ) (qSl : EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) : rxNearFieldVec lam qSl r ≠ 0 := by
  intro h0
  have hnorm : ‖rxNearFieldVec lam qSl r‖ ^ 2 = (M : ℝ) := norm_sq_rxNearFieldVec lam qSl r
  rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
  exact (Nat.cast_ne_zero.mpr (NeZero.ne M)) hnorm.symm

/-- Round-trip sensing channel matrix $\mathbf{G}_l(\mathbf{t},\mathbf{r}) =
\rho_{\mathrm{S}_l} \mathbf{g}_{\mathrm{r},l}(\mathbf{r}) \mathbf{g}_{\mathrm{t},l}(\mathbf{t})^H
\in \mathbb{C}^{M \times N}$ for target $l$. -/
def sensingChannel {N M : ℕ} (lam : ℝ) (rhoSl : ℂ)
    (qSl : EuclideanSpace ℝ (Fin 3)) (t : Fin N → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin M) (Fin N) ℂ :=
  rhoSl • outerProd (rxNearFieldVec lam qSl r) (txNearFieldVec lam qSl t)

theorem sensingChannel_def {N M : ℕ} (lam : ℝ) (rhoSl : ℂ)
    (qSl : EuclideanSpace ℝ (Fin 3)) (t : Fin N → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) :
    sensingChannel lam rhoSl qSl t r =
      rhoSl • outerProd (rxNearFieldVec lam qSl r) (txNearFieldVec lam qSl t) := by
  rfl

@[simp]
theorem sensingChannel_apply {N M : ℕ} (lam : ℝ) (rhoSl : ℂ)
    (qSl : EuclideanSpace ℝ (Fin 3)) (t : Fin N → EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin M) (n : Fin N) :
    sensingChannel lam rhoSl qSl t r m n =
      rhoSl * (sphericalPhase lam (r m) qSl * star (sphericalPhase lam (t n) qSl)) := by
  rfl

/-- Squared Frobenius norm $\|G\|_F^2 = \sum_{i,j} |G_{ij}|^2$ of a complex matrix. -/
def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖G i j‖ ^ 2

/-- Deterministic Frobenius-ball sensing CSI uncertainty set
$\mathcal{G}_l = \{\mathbf{G}_l \in \mathbb{C}^{M \times N} :
\|\mathbf{G}_l - \widehat{\mathbf{G}}_l\|_F \le \varepsilon_l\}$ around estimate $\widehat{G}$.
-/
def sensingUncertaintySet {N M : ℕ} (Ghat : Matrix (Fin M) (Fin N) ℂ) (eps : ℝ) :
    Set (Matrix (Fin M) (Fin N) ℂ) :=
  {G | Real.sqrt (frobeniusNormSq (G - Ghat)) ≤ eps}

/-! ### Signal Model, Transmit Covariance, and Interference Channels (Section II-B & II-C) -/

/-- Downlink ISAC transmit signal $\mathbf{x} = \sum_{l \in \mathcal{L}} \mathbf{s}_l +
\sum_{k \in \mathcal{K}} d_{\mathrm{D}_k} \mathbf{w}_k \in \mathbb{C}^N$. -/
def dlTransmitSignal {N K L : ℕ} (s : Fin L → EuclideanSpace ℂ (Fin N))
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (dD : Fin K → ℂ) : EuclideanSpace ℂ (Fin N) :=
  (∑ l, s l) + ∑ k, dD k • w k

theorem dlTransmitSignal_def {N K L : ℕ} (s : Fin L → EuclideanSpace ℂ (Fin N))
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (dD : Fin K → ℂ) :
    dlTransmitSignal s w dD = (∑ l, s l) + ∑ k, dD k • w k := by
  rfl

/-- Received signal $y_k$ at downlink user $k$ decomposed into desired signal, multi-user
interference, dedicated sensing signal, and AWGN. -/
def dlReceivedSignal {N K L : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin L → EuclideanSpace ℂ (Fin N)) (w : Fin K → EuclideanSpace ℂ (Fin N))
    (dD : Fin K → ℂ) (nDL : Fin K → ℂ) (k : Fin K) : ℂ :=
  inner ℂ (h k) (w k) * dD k + (∑ i ∈ Finset.univ.erase k, inner ℂ (h k) (w i) * dD i) +
    (∑ l, inner ℂ (h k) (s l)) + nDL k

/-- Algebraic identity equating the expanded downlink received signal with
$\mathbf{h}_k^H \mathbf{x} + n_k$. -/
theorem dlReceivedSignal_eq_inner_dlTransmitSignal {N K L : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (s : Fin L → EuclideanSpace ℂ (Fin N))
    (w : Fin K → EuclideanSpace ℂ (Fin N)) (dD : Fin K → ℂ) (nDL : Fin K → ℂ) (k : Fin K) :
    dlReceivedSignal h s w dD nDL k = inner ℂ (h k) (dlTransmitSignal s w dD) + nDL k := by
  rw [dlReceivedSignal, dlTransmitSignal_def, inner_add_right, inner_sum, inner_sum]
  have hk : ∑ i : Fin K, inner ℂ (h k) (dD i • w i) =
      inner ℂ (h k) (w k) * dD k + ∑ i ∈ Finset.univ.erase k, inner ℂ (h k) (w i) * dD i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    · rw [inner_smul_right, mul_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, mul_comm]
  rw [hk]
  ring

/-- Received signal $\mathbf{y}_{\mathrm{BS}} \in \mathbb{C}^M$ at the full-duplex BS
superposing uplink communication signals, target echoes, self-interference, and AWGN. -/
def bsReceivedSignal {N M J L : ℕ} (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (p : Fin J → ℝ) (dU : Fin J → ℂ) (x : EuclideanSpace ℂ (Fin N))
    (nBS : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  (∑ j, ((Real.sqrt (p j) : ℂ) * dU j) • f j) +
    (∑ l, WithLp.toLp 2 ((G l).mulVec x.ofLp)) + WithLp.toLp 2 (H_SI.mulVec x.ofLp) + nBS

/-- Transmit signal covariance matrix $\mathbf{R} = \sum_{l \in \mathcal{L}} \mathbf{S}_l +
\sum_{k \in \mathcal{K}} \mathbf{w}_k \mathbf{w}_k^H \in \mathbb{C}^{N \times N}$. -/
def txCovariance {N K L : ℕ} (S : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ l, S l) + ∑ k, outerProd (w k) (w k)

theorem txCovariance_def {N K L : ℕ} (S : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin N)) :
    txCovariance S w = (∑ l, S l) + ∑ k, outerProd (w k) (w k) := by
  rfl

/-- Matrix-lifted transmit covariance $\mathbf{R} = \sum_{l \in \mathcal{L}} \mathbf{S}_l +
\sum_{k \in \mathcal{K}} \mathbf{W}_k \in \mathbb{C}^{N \times N}$ over lifted covariance
matrices $\mathbf{W}_k$. -/
def txCovarianceMat {N K L : ℕ} (S : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ l, S l) + ∑ k, W k

theorem txCovarianceMat_def {N K L : ℕ} (S : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    txCovarianceMat S W = (∑ l, S l) + ∑ k, W k := by
  rfl

@[simp]
theorem txCovarianceMat_outerProd {N K L : ℕ} (S : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin N)) :
    txCovarianceMat S (fun k => outerProd (w k) (w k)) = txCovariance S w := by
  rfl

private lemma posSemidef_finset_sum {m ι : Type*} (s : Finset ι)
    (A : ι → Matrix m m ℂ) (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

theorem posSemidef_txCovarianceMat {N K L : ℕ} {S : Fin L → Matrix (Fin N) (Fin N) ℂ}
    {W : Fin K → Matrix (Fin N) (Fin N) ℂ} (hS : ∀ l, (S l).PosSemidef)
    (hW : ∀ k, (W k).PosSemidef) : (txCovarianceMat S W).PosSemidef :=
  (posSemidef_finset_sum Finset.univ S fun l _ => hS l).add
    (posSemidef_finset_sum Finset.univ W fun k _ => hW k)

theorem posSemidef_txCovariance {N K L : ℕ} {S : Fin L → Matrix (Fin N) (Fin N) ℂ}
    (hS : ∀ l, (S l).PosSemidef) (w : Fin K → EuclideanSpace ℂ (Fin N)) :
    (txCovariance S w).PosSemidef :=
  posSemidef_txCovarianceMat hS fun k => posSemidef_outerProd_self (w k)

/-- Clutter-plus-SI channel $\mathbf{A}_l = \sum_{i \in \mathcal{L} \setminus \{l\}} \mathbf{G}_i +
\mathbf{H}_{\mathrm{SI}}$ for sensing target $l$. -/
def sensingInterfChannel {N M L : ℕ} (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) (l : Fin L) : Matrix (Fin M) (Fin N) ℂ :=
  (∑ i ∈ Finset.univ.erase l, G i) + H_SI

theorem sensingInterfChannel_def {N M L : ℕ} (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) (l : Fin L) :
    sensingInterfChannel G H_SI l = (∑ i ∈ Finset.univ.erase l, G i) + H_SI := by
  rfl

/-- Total echo-plus-SI channel $\mathbf{A} = \sum_{l \in \mathcal{L}} \mathbf{G}_l +
\mathbf{H}_{\mathrm{SI}}$ interfering with uplink reception. -/
def totalEchoChannel {N M L : ℕ} (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  (∑ l, G l) + H_SI

theorem totalEchoChannel_def {N M L : ℕ} (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) :
    totalEchoChannel G H_SI = (∑ l, G l) + H_SI := by
  rfl

theorem add_sensingInterfChannel_eq_totalEchoChannel {N M L : ℕ}
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ) (l : Fin L) :
    G l + sensingInterfChannel G H_SI l = totalEchoChannel G H_SI := by
  rw [sensingInterfChannel_def, totalEchoChannel_def, ← add_assoc,
    Finset.add_sum_erase _ _ (Finset.mem_univ l)]

end

end Papers.arxiv_2412_19470
