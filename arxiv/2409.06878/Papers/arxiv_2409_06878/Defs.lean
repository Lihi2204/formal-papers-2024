module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Homogeneous
   Polynomials and the Generalized $q$-Exponential Operator", arXiv:2409.06878,
   https://arxiv.org/abs/2409.06878, DOI: https://doi.org/10.46298/cm.16723. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Deformed
public import PaperLib.Analysis.QCalculus.Hahn
public import PaperLib.Analysis.QCalculus.Laguerre
public import PaperLib.Analysis.QCalculus.QExponential

/-!
# Core Definitions for Deformed Homogeneous Polynomials and Operators

Core definitions and basic algebraic APIs for Ronald Orozco López's paper
*Deformed homogeneous polynomials and the deformed $q$-exponential operator*
(`arXiv:2409.06878`, Communications in Mathematics 34 (2026), no. 2, 7), built directly on
canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib.Analysis.QCalculus`:

1. **Deformed homogeneous polynomials**: `deformedHomogPoly₂` ($\mathrm{R}_n(x, y; u, v \mid q)$),
   `deformedHomogPoly` ($\mathrm{R}_n(x, y; u \mid q) = \mathrm{R}_n(x, y; 1, u \mid q)$), and the
   specializations `rogersSzegoUnivar` ($\mathrm{h}_n(x \mid q)$), `cauchyPoly`
   ($\mathrm{P}_n(x, y) = \prod_{k=0}^{n-1} (x - q^k y)$, bridged to `QCalculus.qAddPow`),
   `homogStieltjesWigert` ($\mathrm{S}_n(x, y; q)$, bridged to `QCalculus.stieltjesWigert`), and
   `extonPoly` ($\mathrm{E}_n(x, y; q)$).
2. **Polynomial-weighted basic hypergeometric series**: `deformedBasicHypergeomPoly`
   (${}_r\mathcal{R}_s$) and its specializations `rogersSzegoHypergeom`, `cauchyHypergeom`,
   `stieltjesWigertHypergeom`, and `extonHypergeom`.
3. **Deformed $q$-exponential operator**: `deformedQExpOp` ($\mathrm{E}(y D_q \mid u)$) acting via
   `QCalculus.chenLiuDeriv`, together with `chenOp`, `saadOp`, `extonOp`, and `rogersRamanujanOp`.

## Source correspondence

* `cimart.tex:410-439`: `deformedHomogPoly₂`, `deformedHomogPoly`, `rogersSzegoUnivar`,
  `cauchyPoly`, `homogStieltjesWigert`, `extonPoly`.
* `cimart.tex:626-650`: `deformedQExpOp`, `chenOp`, `saadOp`, `extonOp`, `rogersRamanujanOp`.
* `cimart.tex:1061-1114`: `deformedBasicHypergeomPoly`, `rogersSzegoHypergeom`, `cauchyHypergeom`,
  `stieltjesWigertHypergeom`, `extonHypergeom`.
-/

public section

namespace Papers.arxiv_2409_06878

section DeformedPolynomials

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The $(u, v)$-deformed homogeneous polynomial
$\mathrm{R}_n(x, y; u, v \mid q) = \sum_{k=0}^n \binom{n}{k}_q u^{\binom{n-k}{2}}
v^{\binom{k}{2}} x^{n-k} y^k$ over a commutative semiring `R`. -/
def deformedHomogPoly₂ (x y u v q : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1),
    QAnalogue.qBinom q n k * u ^ ((n - k).choose 2) * v ^ (k.choose 2) * x ^ (n - k) * y ^ k

/-- Explicit finite-sum definition of `deformedHomogPoly₂`. -/
theorem deformedHomogPoly₂_def (x y u v q : R) (n : ℕ) :
    deformedHomogPoly₂ x y u v q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * u ^ ((n - k).choose 2) * v ^ (k.choose 2) *
          x ^ (n - k) * y ^ k := by
  rfl

@[simp, grind =]
theorem deformedHomogPoly₂_zero (x y u v q : R) : deformedHomogPoly₂ x y u v q 0 = 1 := by
  simp [deformedHomogPoly₂_def]

@[simp, grind =]
theorem deformedHomogPoly₂_one (x y u v q : R) :
    deformedHomogPoly₂ x y u v q 1 = x + y := by
  rw [deformedHomogPoly₂_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

@[simp, grind =]
theorem deformedHomogPoly₂_zero_left (y u v q : R) (n : ℕ) :
    deformedHomogPoly₂ 0 y u v q n = v ^ (n.choose 2) * y ^ n := by
  rw [deformedHomogPoly₂_def, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero, zero_mul]
  · simp

@[simp, grind =]
theorem deformedHomogPoly₂_zero_right (x u v q : R) (n : ℕ) :
    deformedHomogPoly₂ x 0 u v q n = u ^ (n.choose 2) * x ^ n := by
  rw [deformedHomogPoly₂_def, Finset.sum_eq_single 0]
  · simp [mul_comm]
  · intro k _ hk
    rw [zero_pow hk, mul_zero]
  · simp

/-- Homogeneous scaling $\mathrm{R}_n(c x, c y; u, v \mid q) = c^n \mathrm{R}_n(x, y; u, v \mid q)$.
-/
theorem deformedHomogPoly₂_smul (c x y u v q : R) (n : ℕ) :
    deformedHomogPoly₂ (c * x) (c * y) u v q n = c ^ n * deformedHomogPoly₂ x y u v q n := by
  rw [deformedHomogPoly₂_def, deformedHomogPoly₂_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_pow, mul_pow, show c ^ n = c ^ (n - k) * c ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]
  ring

/-- Ring homomorphisms preserve `deformedHomogPoly₂`. -/
theorem map_deformedHomogPoly₂ (f : R →+* S) (x y u v q : R) (n : ℕ) :
    f (deformedHomogPoly₂ x y u v q n) =
      deformedHomogPoly₂ (f x) (f y) (f u) (f v) (f q) n := by
  simp [deformedHomogPoly₂_def, QAnalogue.map_qBinom]

/-- The $u$-deformed homogeneous polynomial $\mathrm{R}_n(x, y; u \mid q) =
\mathrm{R}_n(x, y; 1, u \mid q) = \sum_{k=0}^n \binom{n}{k}_q u^{\binom{k}{2}} x^{n-k} y^k$. -/
def deformedHomogPoly (x y u q : R) (n : ℕ) : R :=
  deformedHomogPoly₂ x y 1 u q n

/-- Explicit finite-sum formula for `deformedHomogPoly`. -/
theorem deformedHomogPoly_def (x y u q : R) (n : ℕ) :
    deformedHomogPoly x y u q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * u ^ (k.choose 2) * x ^ (n - k) * y ^ k := by
  rw [deformedHomogPoly, deformedHomogPoly₂_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Reduction from two-parameter to one-parameter deformed homogeneous polynomials:
$\mathrm{R}_n(x, y; 1, u \mid q) = \mathrm{R}_n(x, y; u \mid q)$. -/
theorem deformedHomogPoly₂_one_left (x y u q : R) (n : ℕ) :
    deformedHomogPoly₂ x y 1 u q n = deformedHomogPoly x y u q n := by
  rfl

@[simp, grind =]
theorem deformedHomogPoly_zero (x y u q : R) : deformedHomogPoly x y u q 0 = 1 := by
  simp [deformedHomogPoly]

@[simp, grind =]
theorem deformedHomogPoly_one (x y u q : R) : deformedHomogPoly x y u q 1 = x + y := by
  simp [deformedHomogPoly]

@[simp, grind =]
theorem deformedHomogPoly_zero_left (y u q : R) (n : ℕ) :
    deformedHomogPoly 0 y u q n = u ^ (n.choose 2) * y ^ n := by
  simp [deformedHomogPoly]

@[simp, grind =]
theorem deformedHomogPoly_zero_right (x u q : R) (n : ℕ) :
    deformedHomogPoly x 0 u q n = x ^ n := by
  simp [deformedHomogPoly]

/-- Homogeneous scaling $\mathrm{R}_n(c x, c y; u \mid q) = c^n \mathrm{R}_n(x, y; u \mid q)$. -/
theorem deformedHomogPoly_smul (c x y u q : R) (n : ℕ) :
    deformedHomogPoly (c * x) (c * y) u q n = c ^ n * deformedHomogPoly x y u q n :=
  deformedHomogPoly₂_smul c x y 1 u q n

/-- Ring homomorphisms preserve `deformedHomogPoly`. -/
theorem map_deformedHomogPoly (f : R →+* S) (x y u q : R) (n : ℕ) :
    f (deformedHomogPoly x y u q n) = deformedHomogPoly (f x) (f y) (f u) (f q) n := by
  simpa [deformedHomogPoly] using map_deformedHomogPoly₂ f x y 1 u q n

/-- The classical univariate Rogers--Szegő polynomial $\mathrm{h}_n(x \mid q) =
\mathrm{R}_n(1, x; 1 \mid q)$. -/
def rogersSzegoUnivar (x q : R) (n : ℕ) : R :=
  deformedHomogPoly 1 x 1 q n

/-- Explicit finite-sum expansion of `rogersSzegoUnivar`. -/
theorem rogersSzegoUnivar_def (x q : R) (n : ℕ) :
    rogersSzegoUnivar x q n = ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * x ^ k := by
  rw [rogersSzegoUnivar, deformedHomogPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ by simp

@[simp, grind =]
theorem rogersSzegoUnivar_zero (x q : R) : rogersSzegoUnivar x q 0 = 1 := by
  simp [rogersSzegoUnivar]

@[simp, grind =]
theorem rogersSzegoUnivar_one (x q : R) : rogersSzegoUnivar x q 1 = 1 + x := by
  simp [rogersSzegoUnivar]

private lemma two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  cases k with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; ring

/-- The homogeneous Stieltjes--Wigert polynomial
$\mathrm{S}_n(x, y; q) = \sum_{k=0}^n \binom{n}{k}_q q^{k^2} x^{n-k} y^k$. -/
def homogStieltjesWigert (x y q : R) (n : ℕ) : R :=
  deformedHomogPoly x (q * y) (q ^ 2) q n

/-- Explicit finite-sum expansion of `homogStieltjesWigert`. -/
theorem homogStieltjesWigert_def (x y q : R) (n : ℕ) :
    homogStieltjesWigert x y q n =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * q ^ (k ^ 2) * x ^ (n - k) * y ^ k := by
  rw [homogStieltjesWigert, deformedHomogPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, mul_pow, ← two_mul_choose_two_add k, pow_add]
  ring

@[simp, grind =]
theorem homogStieltjesWigert_zero (x y q : R) : homogStieltjesWigert x y q 0 = 1 := by
  simp [homogStieltjesWigert]

/-- Bridge between `homogStieltjesWigert` and `deformedHomogPoly`. -/
theorem homogStieltjesWigert_eq_deformedHomogPoly (x y q : R) (n : ℕ) :
    homogStieltjesWigert x y q n = deformedHomogPoly x (q * y) (q ^ 2) q n := by
  rfl

end DeformedPolynomials

section CauchyAndStieltjesCommRing

variable {R : Type*} [CommRing R]

/-- Specialization at $u = 1$: `deformedHomogPoly x y 1 q n` equals `QCalculus.rogersSzego n q x y`.
-/
@[simp, grind =]
theorem deformedHomogPoly_one_mid (x y q : R) (n : ℕ) :
    deformedHomogPoly x y 1 q n = QCalculus.rogersSzego n q x y := by
  rw [deformedHomogPoly_def, QCalculus.rogersSzego_comm, QCalculus.rogersSzego_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [one_pow, mul_one]
  ring

/-- Specialization at $u = q$: `deformedHomogPoly x y q q n` equals `QCalculus.qAddPow q x y n`. -/
@[simp, grind =]
theorem deformedHomogPoly_self_mid (x y q : R) (n : ℕ) :
    deformedHomogPoly x y q q n = QCalculus.qAddPow q x y n := by
  rw [deformedHomogPoly_def, QCalculus.qAddPow_def]

/-- Bridge between `rogersSzegoUnivar` and `QCalculus.rogersSzego`. -/
theorem rogersSzegoUnivar_eq_rogersSzego (x q : R) (n : ℕ) :
    rogersSzegoUnivar x q n = QCalculus.rogersSzego n q 1 x := by
  rw [rogersSzegoUnivar, deformedHomogPoly_one_mid]

/-- The Cauchy polynomial $\mathrm{P}_n(x, y) = \prod_{k=0}^{n-1} (x - q^k y)$ over a commutative
ring `R`. -/
def cauchyPoly (x y q : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, (x - q ^ k * y)

/-- Explicit product definition of `cauchyPoly`. -/
theorem cauchyPoly_def (x y q : R) (n : ℕ) :
    cauchyPoly x y q n = ∏ k ∈ Finset.range n, (x - q ^ k * y) := by
  rfl

@[simp, grind =]
theorem cauchyPoly_zero (x y q : R) : cauchyPoly x y q 0 = 1 := by
  simp [cauchyPoly_def]

@[simp, grind =]
theorem cauchyPoly_one (x y q : R) : cauchyPoly x y q 1 = x - y := by
  simp [cauchyPoly_def]

private lemma cauchyPoly_succ_left (x y q : R) (n : ℕ) :
    cauchyPoly x y q (n + 1) = (x - y) * cauchyPoly x (q * y) q n := by
  rw [cauchyPoly_def, Finset.prod_range_succ', pow_zero, one_mul, mul_comm, cauchyPoly_def]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_succ']
  ring

/-- Identity $\mathrm{P}_n(x, y) = \mathrm{R}_n(x, -y; q \mid q)$ over any commutative ring `R`. -/
theorem cauchyPoly_eq_deformedHomogPoly (x y q : R) (n : ℕ) :
    cauchyPoly x y q n = deformedHomogPoly x (-y) q q n := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [cauchyPoly_succ_left, ih (q * y), deformedHomogPoly_def, deformedHomogPoly_def,
      sub_mul, Finset.mul_sum, Finset.mul_sum]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q (n + 1) (k + 1) * q ^ ((k + 1).choose 2) *
            x ^ (n + 1 - (k + 1)) * (-y) ^ (k + 1)) =
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n (k + 1) * q ^ ((k + 1).choose 2 + (k + 1)) *
            x ^ (n + 1 - (k + 1)) * (-y) ^ (k + 1)) +
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * q ^ ((k + 1).choose 2) *
            x ^ (n + 1 - (k + 1)) * (-y) ^ (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [QAnalogue.qBinom_succ_succ, pow_add]
      ring
    have h1 :
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n (k + 1) * q ^ ((k + 1).choose 2 + (k + 1)) *
            x ^ (n + 1 - (k + 1)) * (-y) ^ (k + 1)) +
          x ^ (n + 1) =
        ∑ k ∈ Finset.range (n + 1),
          x * (QAnalogue.qBinom q n k * q ^ (k.choose 2) * x ^ (n - k) * (-(q * y)) ^ k) := by
      rw [Finset.sum_range_succ _ n, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
        zero_mul, zero_mul, zero_mul, add_zero, Finset.sum_range_succ' _ n]
      simp only [QAnalogue.qBinom_zero_right, Nat.choose_zero_succ, pow_zero, Nat.sub_zero,
        one_mul, mul_one, ← pow_succ']
      refine congrArg (· + x ^ (n + 1)) (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
      rw [Nat.succ_sub_succ_eq_sub, show x ^ (n - k) = x * x ^ (n - (k + 1)) by
        rw [← pow_succ', show n - (k + 1) + 1 = n - k by omega],
        show -(q * y) = q * (-y) by ring, mul_pow, pow_add q _ (k + 1)]
      ring
    have h2 :
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * q ^ ((k + 1).choose 2) *
            x ^ (n + 1 - (k + 1)) * (-y) ^ (k + 1)) =
        -(∑ k ∈ Finset.range (n + 1),
          y * (QAnalogue.qBinom q n k * q ^ (k.choose 2) * x ^ (n - k) * (-(q * y)) ^ k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
      rw [Nat.succ_sub_succ_eq_sub, hch, pow_add q (k.choose 2) k,
        show -(q * y) = q * (-y) by ring, mul_pow, pow_succ' (-y) k]
      ring
    rw [Finset.sum_range_succ' _ (n + 1), hsplit]
    simp only [Nat.choose_zero_succ, QAnalogue.qBinom_zero_right, pow_zero, Nat.sub_zero, one_mul,
      mul_one]
    rw [sub_eq_add_neg, ← h2, ← h1]
    ring

/-- Bridge between `cauchyPoly` and the canonical carrier `QCalculus.qAddPow`:
$\mathrm{P}_n(x, y) = (x - y)_q^n$ over any commutative ring `R`. -/
theorem cauchyPoly_eq_qAddPow (x y q : R) (n : ℕ) :
    cauchyPoly x y q n = QCalculus.qAddPow q x (-y) n := by
  rw [cauchyPoly_eq_deformedHomogPoly, deformedHomogPoly_self_mid]

/-- Bridge between `cauchyPoly 1 x q n` and `TauCeti.qPochhammer x q n`. -/
theorem cauchyPoly_one_left (x q : R) (n : ℕ) :
    cauchyPoly 1 x q n = TauCeti.qPochhammer x q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cauchyPoly_def, Finset.prod_range_succ, ← cauchyPoly_def, ih,
      TauCeti.qPochhammer_succ, mul_comm (q ^ n) x]

end CauchyAndStieltjesCommRing

section ExtonAndStieltjesBridge

/-- The Exton polynomial $\mathrm{E}_n(x, y; q) = \mathrm{R}_n(x, y; q^{1/2} \mid q)$ over
$\mathbb{C}$. -/
noncomputable def extonPoly (x y q : ℂ) (n : ℕ) : ℂ :=
  deformedHomogPoly x y (q ^ (1 / 2 : ℂ)) q n

/-- Explicit finite-sum formula for `extonPoly`. -/
theorem extonPoly_def (x y q : ℂ) (n : ℕ) :
    extonPoly x y q n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (q ^ (1 / 2 : ℂ)) ^ (k.choose 2) * x ^ (n - k) * y ^ k := by
  rw [extonPoly, deformedHomogPoly_def]

@[simp, grind =]
theorem extonPoly_zero (x y q : ℂ) : extonPoly x y q 0 = 1 := by
  simp [extonPoly]

private lemma qPochhammer_ne_zero_of_le' {R : Type*} [CommRing R] [IsDomain R] {a q : R}
    {n k : ℕ} (h : TauCeti.qPochhammer a q n ≠ 0) (hk : k ≤ n) :
    TauCeti.qPochhammer a q k ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj ↦
    TauCeti.qPochhammer_ne_zero_iff.mp h j (lt_of_lt_of_le hj hk)

/-- Bridge between `homogStieltjesWigert 1 x q n` and `QCalculus.stieltjesWigert n q (-x)` over any
normed field `𝕜` with `q ≠ 0` and `(q; q)_n ≠ 0`. -/
theorem homogStieltjesWigert_one_left {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : q ≠ 0)
    (n : ℕ) (hqq : TauCeti.qPochhammer q q n ≠ 0) (x : 𝕜) :
    homogStieltjesWigert 1 x q n = TauCeti.qPochhammer q q n * QCalculus.stieltjesWigert n q (-x) :=
  by
  rw [homogStieltjesWigert_def, QCalculus.stieltjesWigert_eq_sum_range hq, ← mul_assoc,
    mul_inv_cancel₀ hqq, one_mul, Finset.sum_congr rfl]
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqk : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le' hqq hkn
  have hqnk : TauCeti.qPochhammer q q (n - k) ≠ 0 :=
    qPochhammer_ne_zero_of_le' hqq (Nat.sub_le n k)
  rw [one_pow, mul_one, QCalculus.qPochhammer_inv_pow_eq hq hkn hqnk,
    QCalculus.qBinom_eq_qPochhammer_div hkn hqk hqnk]
  have hpow : q ^ (n * k) ≠ 0 := pow_ne_zero _ hq
  have hpow_split :
      q ^ k.choose 2 * (q ^ (n * k))⁻¹ * q ^ k.choose 2 * (q ^ (n + 1)) ^ k = q ^ (k ^ 2) := by
    rw [← pow_mul, add_mul, one_mul, pow_add q (n * k) k]
    calc
      q ^ k.choose 2 * (q ^ (n * k))⁻¹ * q ^ k.choose 2 * (q ^ (n * k) * q ^ k)
          = (q ^ k.choose 2 * q ^ k.choose 2 * q ^ k) * ((q ^ (n * k))⁻¹ * q ^ (n * k)) := by ring
      _ = q ^ (k ^ 2) := by
          rw [inv_mul_cancel₀ hpow, mul_one, ← pow_add, ← pow_add, ← two_mul,
            two_mul_choose_two_add]
  have hneg : (-1 : 𝕜) ^ k * (-x) ^ k = x ^ k := by
    rw [← mul_pow, neg_one_mul, neg_neg]
  calc
    TauCeti.qPochhammer q q n / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k)) *
        q ^ (k ^ 2) * x ^ k
        = TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - k) /
            TauCeti.qPochhammer q q k * q ^ (k ^ 2) * x ^ k := by
            rw [div_div, mul_comm (TauCeti.qPochhammer q q (n - k))]
    _ = TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - k) /
            TauCeti.qPochhammer q q k *
            (q ^ k.choose 2 * (q ^ (n * k))⁻¹ * q ^ k.choose 2 * (q ^ (n + 1)) ^ k) *
            ((-1 : 𝕜) ^ k * (-x) ^ k) := by rw [hpow_split, hneg]
    _ = (-1 : 𝕜) ^ k * q ^ k.choose 2 * (q ^ (n * k))⁻¹ *
            (TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - k)) /
              TauCeti.qPochhammer q q k * q ^ k.choose 2 * (q ^ (n + 1) * (-x)) ^ k := by
            rw [mul_pow]; ring

/-- Bridge between `homogStieltjesWigert 1 x q n` and `QCalculus.stieltjesWigert n q (-x)` when
`q ≠ 0` and `‖q‖ < 1`. -/
theorem homogStieltjesWigert_one_left_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) (x : 𝕜) :
    homogStieltjesWigert 1 x q n = TauCeti.qPochhammer q q n * QCalculus.stieltjesWigert n q (-x) :=
  by
  refine homogStieltjesWigert_one_left hq0 n ?_ x
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ hk
  have hnorm : ‖q * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow, ← pow_succ']
    exact pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero k)
  rw [hk, norm_one] at hnorm
  exact (lt_irrefl 1 hnorm).elim

end ExtonAndStieltjesBridge

section DeformedHypergeomPoly

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The $n$-th term of the deformed homogeneous polynomial hypergeometric series
${}_r\mathcal{R}_s$. -/
noncomputable def deformedBasicHypergeomPolyTerm {r s : ℕ} (x y u : 𝕜) (a : Fin r → 𝕜)
    (b : Fin s → 𝕜) (q t : 𝕜) (n : ℕ) : 𝕜 :=
  deformedHomogPoly x y u q n * QCalculus.basicHypergeomTerm a b q t n

/-- Explicit formula for `deformedBasicHypergeomPolyTerm`. -/
theorem deformedBasicHypergeomPolyTerm_def {r s : ℕ} (x y u : 𝕜) (a : Fin r → 𝕜)
    (b : Fin s → 𝕜) (q t : 𝕜) (n : ℕ) :
    deformedBasicHypergeomPolyTerm x y u a b q t n =
      deformedHomogPoly x y u q n * QCalculus.basicHypergeomTerm a b q t n := by
  rfl

@[simp, grind =]
theorem deformedBasicHypergeomPolyTerm_zero {r s : ℕ} (x y u : 𝕜) (a : Fin r → 𝕜)
    (b : Fin s → 𝕜) (q t : 𝕜) :
    deformedBasicHypergeomPolyTerm x y u a b q t 0 = 1 := by
  simp [deformedBasicHypergeomPolyTerm_def]

/-- The deformed homogeneous polynomial basic hypergeometric series
${}_r\mathcal{R}_s\bigl(x, y; u; a_1, \dots, a_r; b_1, \dots, b_s; q, t\bigr) =
\sum_{n=0}^{\infty} \mathrm{R}_n(x, y; u \mid q)
\frac{(a_1, \dots, a_r; q)_n}{(q, b_1, \dots, b_s; q)_n}
\bigl[(-1)^n q^{\binom{n}{2}}\bigr]^{1 + s - r} t^n$. -/
noncomputable def deformedBasicHypergeomPoly {r s : ℕ} (x y u : 𝕜) (a : Fin r → 𝕜)
    (b : Fin s → 𝕜) (q t : 𝕜) : 𝕜 :=
  ∑' n : ℕ, deformedBasicHypergeomPolyTerm x y u a b q t n

/-- Explicit series definition of `deformedBasicHypergeomPoly`. -/
theorem deformedBasicHypergeomPoly_def {r s : ℕ} (x y u : 𝕜) (a : Fin r → 𝕜)
    (b : Fin s → 𝕜) (q t : 𝕜) :
    deformedBasicHypergeomPoly x y u a b q t =
      ∑' n : ℕ, deformedBasicHypergeomPolyTerm x y u a b q t n := by
  rfl

/-- Series expansion of `deformedBasicHypergeomPoly` in terms of `deformedHomogPoly` and
`QCalculus.basicHypergeomTerm`. -/
theorem deformedBasicHypergeomPoly_eq_tsum {r s : ℕ} (x y u : 𝕜) (a : Fin r → 𝕜)
    (b : Fin s → 𝕜) (q t : 𝕜) :
    deformedBasicHypergeomPoly x y u a b q t =
      ∑' n : ℕ, deformedHomogPoly x y u q n * QCalculus.basicHypergeomTerm a b q t n := by
  rfl

@[simp, grind =]
theorem deformedBasicHypergeomPoly_zero_right {r s : ℕ} (x y u : 𝕜) (a : Fin r → 𝕜)
    (b : Fin s → 𝕜) (q : 𝕜) : deformedBasicHypergeomPoly x y u a b q 0 = 1 := by
  rw [deformedBasicHypergeomPoly_def, tsum_eq_single 0]
  · exact deformedBasicHypergeomPolyTerm_zero x y u a b q 0
  · intro n hn
    rw [deformedBasicHypergeomPolyTerm_def, QCalculus.basicHypergeomTerm_def, zero_pow hn,
      mul_zero, mul_zero]

/-- The Rogers--Szegő polynomial hypergeometric series ${}_r\mathrm{R}_s$ ($u = 1$). -/
noncomputable def rogersSzegoHypergeom {r s : ℕ} (x y : 𝕜) (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q t : 𝕜) : 𝕜 :=
  deformedBasicHypergeomPoly x y 1 a b q t

/-- Unfolding identity for `rogersSzegoHypergeom`. -/
theorem rogersSzegoHypergeom_def {r s : ℕ} (x y : 𝕜) (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q t : 𝕜) :
    rogersSzegoHypergeom x y a b q t = deformedBasicHypergeomPoly x y 1 a b q t := by
  rfl

/-- Series formula for `rogersSzegoHypergeom` weighted by `QCalculus.rogersSzego`. -/
theorem rogersSzegoHypergeom_eq_tsum {r s : ℕ} (x y : 𝕜) (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q t : 𝕜) :
    rogersSzegoHypergeom x y a b q t =
      ∑' n : ℕ, QCalculus.rogersSzego n q x y * QCalculus.basicHypergeomTerm a b q t n := by
  rw [rogersSzegoHypergeom_def, deformedBasicHypergeomPoly_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [deformedHomogPoly_one_mid]

@[simp, grind =]
theorem rogersSzegoHypergeom_zero_right {r s : ℕ} (x y : 𝕜) (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q : 𝕜) : rogersSzegoHypergeom x y a b q 0 = 1 := by
  simp [rogersSzegoHypergeom_def]

/-- The Cauchy polynomial hypergeometric series ${}_r\mathrm{P}_s$ ($u = q$, $y \mapsto -y$). -/
noncomputable def cauchyHypergeom {r s : ℕ} (x y : 𝕜) (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q t : 𝕜) : 𝕜 :=
  deformedBasicHypergeomPoly x (-y) q a b q t

/-- Unfolding identity for `cauchyHypergeom`. -/
theorem cauchyHypergeom_def {r s : ℕ} (x y : 𝕜) (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q t : 𝕜) :
    cauchyHypergeom x y a b q t = deformedBasicHypergeomPoly x (-y) q a b q t := by
  rfl

/-- Series formula for `cauchyHypergeom` weighted by `cauchyPoly`. -/
theorem cauchyHypergeom_eq_tsum {r s : ℕ} (x y : 𝕜) (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q t : 𝕜) :
    cauchyHypergeom x y a b q t =
      ∑' n : ℕ, cauchyPoly x y q n * QCalculus.basicHypergeomTerm a b q t n := by
  rw [cauchyHypergeom_def, deformedBasicHypergeomPoly_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [cauchyPoly_eq_deformedHomogPoly]

@[simp, grind =]
theorem cauchyHypergeom_zero_right {r s : ℕ} (x y : 𝕜) (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q : 𝕜) : cauchyHypergeom x y a b q 0 = 1 := by
  simp [cauchyHypergeom_def]

/-- The Stieltjes--Wigert polynomial hypergeometric series ${}_r\mathrm{S}_s$
($u = q^2$, $y \mapsto q y$). -/
noncomputable def stieltjesWigertHypergeom {r s : ℕ} (x y : 𝕜) (a : Fin r → 𝕜)
    (b : Fin s → 𝕜) (q t : 𝕜) : 𝕜 :=
  deformedBasicHypergeomPoly x (q * y) (q ^ 2) a b q t

/-- Unfolding identity for `stieltjesWigertHypergeom`. -/
theorem stieltjesWigertHypergeom_def {r s : ℕ} (x y : 𝕜) (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q t : 𝕜) :
    stieltjesWigertHypergeom x y a b q t =
      deformedBasicHypergeomPoly x (q * y) (q ^ 2) a b q t := by
  rfl

/-- Series formula for `stieltjesWigertHypergeom` weighted by `homogStieltjesWigert`. -/
theorem stieltjesWigertHypergeom_eq_tsum {r s : ℕ} (x y : 𝕜) (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q t : 𝕜) :
    stieltjesWigertHypergeom x y a b q t =
      ∑' n : ℕ, homogStieltjesWigert x y q n * QCalculus.basicHypergeomTerm a b q t n := by
  rfl

@[simp, grind =]
theorem stieltjesWigertHypergeom_zero_right {r s : ℕ} (x y : 𝕜) (a : Fin r → 𝕜)
    (b : Fin s → 𝕜) (q : 𝕜) : stieltjesWigertHypergeom x y a b q 0 = 1 := by
  simp [stieltjesWigertHypergeom_def]

/-- The Exton polynomial hypergeometric series ${}_r\mathrm{E}_s$ ($u = q^{1/2}$) over `ℂ`. -/
noncomputable def extonHypergeom {r s : ℕ} (x y : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ)
    (q t : ℂ) : ℂ :=
  deformedBasicHypergeomPoly x y (q ^ (1 / 2 : ℂ)) a b q t

/-- Unfolding identity for `extonHypergeom`. -/
theorem extonHypergeom_def {r s : ℕ} (x y : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ) (q t : ℂ) :
    extonHypergeom x y a b q t = deformedBasicHypergeomPoly x y (q ^ (1 / 2 : ℂ)) a b q t := by
  rfl

/-- Series formula for `extonHypergeom` weighted by `extonPoly`. -/
theorem extonHypergeom_eq_tsum {r s : ℕ} (x y : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ) (q t : ℂ) :
    extonHypergeom x y a b q t =
      ∑' n : ℕ, extonPoly x y q n * QCalculus.basicHypergeomTerm a b q t n := by
  rfl

@[simp, grind =]
theorem extonHypergeom_zero_right {r s : ℕ} (x y : ℂ) (a : Fin r → ℂ) (b : Fin s → ℂ) (q : ℂ) :
    extonHypergeom x y a b q 0 = 1 := by
  simp [extonHypergeom_def]

end DeformedHypergeomPoly

section DeformedQExpOperator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The $n$-th term $u^{\binom{n}{2}} \frac{y^n}{(q; q)_n} D_q^n\{f\}(x)$ of the $u$-deformed
$q$-exponential operator $\mathrm{E}(y D_q \mid u)\{f\}(x)$. -/
noncomputable def deformedQExpOpTerm (q u y : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) (n : ℕ) : 𝕜 :=
  u ^ (n.choose 2) * (y ^ n / TauCeti.qPochhammer q q n) * (QCalculus.chenLiuDeriv q)^[n] f x

/-- Explicit formula for `deformedQExpOpTerm`. -/
theorem deformedQExpOpTerm_def (q u y : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) (n : ℕ) :
    deformedQExpOpTerm q u y f x n =
      u ^ (n.choose 2) * (y ^ n / TauCeti.qPochhammer q q n) *
        (QCalculus.chenLiuDeriv q)^[n] f x := by
  rfl

@[simp, grind =]
theorem deformedQExpOpTerm_zero (q u y : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deformedQExpOpTerm q u y f x 0 = f x := by
  simp [deformedQExpOpTerm_def]

/-- The $u$-deformed $q$-exponential operator
$\mathrm{E}(y D_q \mid u)\{f\}(x) = \sum_{n=0}^{\infty} u^{\binom{n}{2}} \frac{y^n}{(q; q)_n}
D_q^n\{f\}(x)$ acting on `f : 𝕜 → 𝕜` via `QCalculus.chenLiuDeriv`. -/
noncomputable def deformedQExpOp (q u y : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  ∑' n : ℕ, deformedQExpOpTerm q u y f x n

/-- Explicit series definition of `deformedQExpOp`. -/
theorem deformedQExpOp_def (q u y : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deformedQExpOp q u y f x = ∑' n : ℕ, deformedQExpOpTerm q u y f x n := by
  rfl

/-- Series formula for `deformedQExpOp`. -/
theorem deformedQExpOp_eq_tsum (q u y : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deformedQExpOp q u y f x =
      ∑' n : ℕ,
        u ^ (n.choose 2) * (y ^ n / TauCeti.qPochhammer q q n) *
          (QCalculus.chenLiuDeriv q)^[n] f x := by
  rfl

@[simp, grind =]
theorem deformedQExpOp_zero_right (q u : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deformedQExpOp q u 0 f x = f x := by
  rw [deformedQExpOp_def, tsum_eq_single 0]
  · exact deformedQExpOpTerm_zero q u 0 f x
  · intro n hn
    rw [deformedQExpOpTerm_def, zero_pow hn, zero_div, mul_zero, zero_mul]

/-- Action of `deformedQExpOp` on a constant function `t ↦ c`. -/
theorem deformedQExpOp_const (q u y c x : 𝕜) :
    deformedQExpOp q u y (fun _ ↦ c) x = c := by
  rw [deformedQExpOp_def, tsum_eq_single 0]
  · exact deformedQExpOpTerm_zero q u y (fun _ ↦ c) x
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hzero : QCalculus.chenLiuDeriv q (fun _ : 𝕜 ↦ c) = fun _ ↦ (0 : 𝕜) :=
      funext (QCalculus.chenLiuDeriv_const q c)
    rw [deformedQExpOpTerm_def, Function.iterate_succ_apply, hzero,
      QCalculus.iterate_chenLiuDeriv_zero_fun, mul_zero]

/-- Specialization of `deformedQExpOp` at `u = 0`:
$\mathrm{E}(y D_q \mid 0)\{f\}(x) = f(x) + \frac{y}{1 - q} D_q f(x)$. -/
@[simp, grind =]
theorem deformedQExpOp_zero_mid (q y : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deformedQExpOp q 0 y f x = f x + y / (1 - q) * QCalculus.chenLiuDeriv q f x := by
  rw [deformedQExpOp_def, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, deformedQExpOpTerm_def, TauCeti.qPochhammer_succ]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hpos : 0 < n.choose 2 := by
      rw [Nat.choose_two_right]
      rcases n with _ | _ | k
      · omega
      · omega
      · exact Nat.div_pos (by simp only [Nat.add_one_sub_one]; nlinarith) (by norm_num)
    rw [deformedQExpOpTerm_def, zero_pow hpos.ne', zero_mul, zero_mul]

/-- The Chen $q$-exponential operator $\mathrm{T}(b D_q) = \mathrm{E}(b D_q \mid 1)$. -/
noncomputable def chenOp (q b : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  deformedQExpOp q 1 b f x

/-- Unfolding identity for `chenOp`. -/
theorem chenOp_def (q b : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    chenOp q b f x = deformedQExpOp q 1 b f x := by
  rfl

/-- Explicit series expansion of `chenOp`. -/
theorem chenOp_eq_tsum (q b : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    chenOp q b f x =
      ∑' n : ℕ, (b ^ n / TauCeti.qPochhammer q q n) * (QCalculus.chenLiuDeriv q)^[n] f x := by
  rw [chenOp_def, deformedQExpOp_eq_tsum]
  exact tsum_congr fun n ↦ by simp

/-- The Saad $q$-exponential operator $\mathrm{R}(b D_q) = \mathrm{E}(-b D_q \mid q)$. -/
noncomputable def saadOp (q b : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  deformedQExpOp q q (-b) f x

/-- Unfolding identity for `saadOp`. -/
theorem saadOp_def (q b : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    saadOp q b f x = deformedQExpOp q q (-b) f x := by
  rfl

/-- Explicit series expansion of `saadOp`. -/
theorem saadOp_eq_tsum (q b : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    saadOp q b f x =
      ∑' n : ℕ,
        (-1 : 𝕜) ^ n * (q ^ (n.choose 2) * b ^ n / TauCeti.qPochhammer q q n) *
          (QCalculus.chenLiuDeriv q)^[n] f x := by
  rw [saadOp_def, deformedQExpOp_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [neg_pow b n]
  ring

/-- The Exton $q$-exponential operator $\mathcal{E}(y D_q) = \mathrm{E}(y D_q \mid q^{1/2})$ over
`ℂ`. -/
noncomputable def extonOp (q y : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  deformedQExpOp q (q ^ (1 / 2 : ℂ)) y f x

/-- Unfolding identity for `extonOp`. -/
theorem extonOp_def (q y : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    extonOp q y f x = deformedQExpOp q (q ^ (1 / 2 : ℂ)) y f x := by
  rfl

/-- Explicit series expansion of `extonOp`. -/
theorem extonOp_eq_tsum (q y : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    extonOp q y f x =
      ∑' n : ℕ,
        q ^ ((n.choose 2 : ℂ) / 2) * (y ^ n / TauCeti.qPochhammer q q n) *
          (QCalculus.chenLiuDeriv q)^[n] f x := by
  rw [extonOp_def, deformedQExpOp_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [← Complex.cpow_nat_mul]
  congr 3
  ring

/-- The Rogers--Ramanujan $q$-exponential operator
$\mathcal{R}(y D_q) = \mathrm{E}(q y D_q \mid q^2)$. -/
noncomputable def rogersRamanujanOp (q y : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  deformedQExpOp q (q ^ 2) (q * y) f x

/-- Unfolding identity for `rogersRamanujanOp`. -/
theorem rogersRamanujanOp_def (q y : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    rogersRamanujanOp q y f x = deformedQExpOp q (q ^ 2) (q * y) f x := by
  rfl

/-- Explicit series expansion of `rogersRamanujanOp`:
$\mathcal{R}(y D_q)\{f\}(x) = \sum_{n=0}^{\infty} q^{n^2} \frac{y^n}{(q; q)_n} D_q^n\{f\}(x)$. -/
theorem rogersRamanujanOp_eq_tsum (q y : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    rogersRamanujanOp q y f x =
      ∑' n : ℕ, q ^ (n ^ 2) * (y ^ n / TauCeti.qPochhammer q q n) *
        (QCalculus.chenLiuDeriv q)^[n] f x := by
  rw [rogersRamanujanOp_def, deformedQExpOp_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [← pow_mul, mul_pow, ← two_mul_choose_two_add n]
  calc
    q ^ (2 * n.choose 2) * (q ^ n * y ^ n / TauCeti.qPochhammer q q n) *
        (QCalculus.chenLiuDeriv q)^[n] f x
        = (q ^ (2 * n.choose 2) * q ^ n) * (y ^ n / TauCeti.qPochhammer q q n) *
            (QCalculus.chenLiuDeriv q)^[n] f x := by ring
    _ = q ^ (2 * n.choose 2 + n) * (y ^ n / TauCeti.qPochhammer q q n) *
          (QCalculus.chenLiuDeriv q)^[n] f x := by rw [pow_add]

end DeformedQExpOperator

section NonVacuityWitnesses

/-- Concrete non-vacuity and sharpness evaluations of the core polynomials and deformed
$q$-exponential operator at non-degenerate rational parameters. -/
theorem core_defs_witness :
    deformedHomogPoly₂ (1 : ℚ) 1 2 3 (1 / 2) 2 = 13 / 2 ∧
      deformedHomogPoly (1 : ℝ) 1 (1 / 2) (1 / 2) 2 = 3 ∧
      homogStieltjesWigert (1 : ℝ) 1 (1 / 2) 2 = 29 / 16 ∧
      cauchyPoly (1 : ℝ) 1 (1 / 2) 2 = 0 ∧
      deformedQExpOp (1 / 2 : ℝ) (1 / 2) 1 (fun t ↦ t ^ 2) 1 = 3 := by
  have h1 : deformedHomogPoly₂ (1 : ℚ) 1 2 3 (1 / 2) 2 = 13 / 2 := by
    rw [deformedHomogPoly₂_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [QAnalogue.qBinom_succ_succ, Nat.choose]
    norm_num
  have h2 : deformedHomogPoly (1 : ℝ) 1 (1 / 2) (1 / 2) 2 = 3 := by
    rw [deformedHomogPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [QAnalogue.qBinom_succ_succ, Nat.choose]
    norm_num
  have h3 : homogStieltjesWigert (1 : ℝ) 1 (1 / 2) 2 = 29 / 16 := by
    rw [homogStieltjesWigert_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [QAnalogue.qBinom_succ_succ]
    norm_num
  have h4 : cauchyPoly (1 : ℝ) 1 (1 / 2) 2 = 0 := by
    rw [cauchyPoly_def, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have h5 : deformedQExpOp (1 / 2 : ℝ) (1 / 2) 1 (fun t ↦ t ^ 2) 1 = 3 := by
    rw [deformedQExpOp_def, tsum_eq_sum (s := Finset.range 3)]
    · simp only [Finset.sum_range_succ, deformedQExpOpTerm_def,
        QCalculus.iterate_chenLiuDeriv_pow, QAnalogue.qBinom_succ_succ,
        QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, TauCeti.qPochhammer_zero,
        TauCeti.qPochhammer_succ]
      norm_num
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [deformedQExpOpTerm_def, QCalculus.iterate_chenLiuDeriv_pow,
        QAnalogue.qBinom_eq_zero_of_lt _ (by omega), zero_mul, zero_mul, mul_zero]
  exact ⟨h1, h2, h3, h4, h5⟩

end NonVacuityWitnesses

end Papers.arxiv_2409_06878
