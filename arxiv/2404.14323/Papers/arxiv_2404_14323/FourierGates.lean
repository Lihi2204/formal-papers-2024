module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiping Liu, Chengkai Zhu, Hua-Lei Yin, Xin
   Wang, "Quantum Coherence and Distinguishability as Complementary Resources: A
   Resource-Theoretic Perspective from Wave-Particle Duality", arXiv:2404.14323 (v4),
   https://arxiv.org/abs/2404.14323, DOI: https://doi.org/10.1103/PhysRevA.111.062215. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14323.Robustness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Generalized Qudit Pauli and Hadamard Gates, Fourier Basis States, and Saturating MIO Channel

Formalization of the $d$-dimensional generalized Pauli and Hadamard gates, the mutually orthogonal
maximally coherent Fourier basis states $|\phi_j\rangle = H X^j |0\rangle = Z^j |\Psi_d\rangle$,
and the saturating maximally incoherent operation $\mathcal{N}$ for uniform partial Fourier
ensembles from `Main.tex` (`arXiv:2404.14323v4`, Section V, lines 540–546; Appendix D, lines
908–937):

1. **Qudit root of unity and Weyl–Heisenberg / Hadamard gates**: `quditRootOfUnity`,
   `quditHadamard`, `quditPauliX`, `quditPauliZ`, and `quditFourierVec`.
2. **Fourier maximally coherent basis**: explicit coordinate formula for $|\phi_j\rangle$, the
   identity $H X^j |0\rangle = Z^j |\Psi_d\rangle$, unit normalization, mutual orthogonality for
   $i \ne j < d$, completeness $\sum_{j=0}^{d-1} |\phi_j\rangle\langle\phi_j| = I_d$, and maximal
   robustness of coherence $C_R(|\phi_j\rangle\langle\phi_j|) = d - 1$.
3. **Saturating MIO discrimination channel**: `quditSaturationState` ($\sigma$) with
   $C_R(\sigma) = (d - k)/k$, `quditComplementState` ($\sigma'$), and `quditSaturationChannel`
   ($\mathcal{N}$) satisfying $\mathcal{N} \in \mathrm{MIO}$ and
   $\mathcal{N}(|\phi_i\rangle\langle\phi_i|) = |i\rangle\langle i| \otimes \sigma$ for all $i < k$.

## Main declarations

- `Papers.arxiv_2404_14323.quditRootOfUnity`, `Papers.arxiv_2404_14323.quditHadamard`,
  `Papers.arxiv_2404_14323.quditPauliX`, `Papers.arxiv_2404_14323.quditPauliZ`,
  `Papers.arxiv_2404_14323.quditFourierVec`
- `Papers.arxiv_2404_14323.quditFourierVec_zero`,
  `Papers.arxiv_2404_14323.quditPauliZ_pow_mulVec_maxCoherentVec`,
  `Papers.arxiv_2404_14323.quditFourierVec_unit_norm`,
  `Papers.arxiv_2404_14323.quditFourierVec_orthogonal`
- `Papers.arxiv_2404_14323.sum_pureState_quditFourierVec`,
  `Papers.arxiv_2404_14323.robustnessOfCoherence_pureState_quditFourierVec`
- `Papers.arxiv_2404_14323.quditSaturationState`,
  `Papers.arxiv_2404_14323.quditComplementState`,
  `Papers.arxiv_2404_14323.le_robustnessOfCoherence_quditSaturationState`,
  `Papers.arxiv_2404_14323.robustnessOfCoherence_quditSaturationState`
- `Papers.arxiv_2404_14323.quditSaturationChannel`,
  `Papers.arxiv_2404_14323.isMIO_quditSaturationChannel`,
  `Papers.arxiv_2404_14323.quditSaturationChannel_apply_fourier`

## Source correspondence

- `Main.tex` (`arXiv:2404.14323v4`), Section V (Proposition 4
  `\label{prop:max_exam}`, lines 540–546) and Appendix D (Proposition 3, lines 908–937).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

namespace Papers.arxiv_2404_14323

/-! ### 1. Qudit root of unity and generalized Pauli / Hadamard gates -/

section QuditGates

/-- The canonical $d$-th root of unity $\omega_d = \exp(2\pi i / d) \in \mathbb{C}$
(equal to $1$ when $d = 0$). -/
def quditRootOfUnity (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

/-- Definitional unfolding of `quditRootOfUnity`. -/
theorem quditRootOfUnity_def (d : ℕ) :
    quditRootOfUnity d = Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) := rfl

/-- Every `quditRootOfUnity d` lies on the complex unit circle. -/
@[simp] theorem norm_quditRootOfUnity (d : ℕ) : ‖quditRootOfUnity d‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / (d : ℂ) =
      ((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [quditRootOfUnity_def, h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma quditRootOfUnity_mul_star (d : ℕ) :
    quditRootOfUnity d * star (quditRootOfUnity d) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_quditRootOfUnity,
    one_pow, Complex.ofReal_one]

/-- Unit-modulus cancellation $\omega_d^m \overline{\omega_d^m} = 1$. -/
theorem quditRootOfUnity_pow_mul_star_self (d m : ℕ) :
    quditRootOfUnity d ^ m * star (quditRootOfUnity d ^ m) = 1 := by
  rw [star_pow, ← mul_pow, quditRootOfUnity_mul_star, one_pow]

/-- Unit-modulus cancellation $\overline{\omega_d^m} \omega_d^m = 1$. -/
theorem star_quditRootOfUnity_pow_mul_self (d m : ℕ) :
    star (quditRootOfUnity d ^ m) * quditRootOfUnity d ^ m = 1 := by
  rw [mul_comm, quditRootOfUnity_pow_mul_star_self]

/-- For positive `d`, $\omega_d^d = 1$. -/
@[simp] theorem quditRootOfUnity_pow_self (d : ℕ) [NeZero d] : quditRootOfUnity d ^ d = 1 := by
  rw [quditRootOfUnity_def, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]
  exact Complex.exp_two_pi_mul_I

/-- Exponents of `quditRootOfUnity d` depend only on their residue modulo `d`. -/
theorem quditRootOfUnity_pow_mod (d m : ℕ) [NeZero d] :
    quditRootOfUnity d ^ (m % d) = quditRootOfUnity d ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m d]
  rw [pow_add, pow_mul, quditRootOfUnity_pow_self, one_pow, mul_one]

/-- Complex conjugation of powers of `quditRootOfUnity d`:
$\overline{\omega_d^m} = \omega_d^{d - (m \bmod d)}$. -/
theorem star_quditRootOfUnity_pow (d m : ℕ) :
    star (quditRootOfUnity d ^ m) = quditRootOfUnity d ^ (d - m % d) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [quditRootOfUnity_def]
  · have : NeZero d := ⟨hd⟩
    rw [← quditRootOfUnity_pow_mod d m]
    have hle : m % d ≤ d := le_of_lt (Nat.mod_lt m (NeZero.pos d))
    calc star (quditRootOfUnity d ^ (m % d))
        = star (quditRootOfUnity d ^ (m % d)) *
            (quditRootOfUnity d ^ (m % d) * quditRootOfUnity d ^ (d - m % d)) := by
          rw [← pow_add, Nat.add_sub_of_le hle, quditRootOfUnity_pow_self, mul_one]
      _ = quditRootOfUnity d ^ (d - m % d) := by
          rw [← mul_assoc, star_quditRootOfUnity_pow_mul_self, one_mul]

/-- Primitivity of `quditRootOfUnity d`: for $0 < m < d$, $\omega_d^m \ne 1$. -/
theorem quditRootOfUnity_pow_ne_one {d m : ℕ} (hm0 : 0 < m) (hmd : m < d) :
    quditRootOfUnity d ^ m ≠ 1 := by
  intro h1
  rw [quditRootOfUnity_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (m : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) =
      ((n : ℂ) * (d : ℂ)) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) := by
    calc (m : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I)
        = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)) * (d : ℂ) := by field_simp
      _ = ((n : ℂ) * (d : ℂ)) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) := by rw [hn]; ring
  have hz : (m : ℤ) = n * (d : ℤ) := by exact_mod_cast mul_right_cancel₀ h2pi hmul
  have hn_pos : 1 ≤ n := by
    by_contra hn_le
    have := mul_nonpos_of_nonpos_of_nonneg (a := n) (b := (d : ℤ)) (by omega) (by omega)
    omega
  have hge : (d : ℤ) ≤ n * (d : ℤ) := le_mul_of_one_le_left (by omega) hn_pos
  omega

/-- Discrete character sum $\sum_{k=0}^{d-1} \omega_d^{m k} = d$ if $d \mid m$ and $0$ otherwise. -/
theorem sum_quditRootOfUnity_pow (d : ℕ) [NeZero d] (m : ℕ) :
    (∑ k : Fin d, quditRootOfUnity d ^ (m * k.val)) = if m % d = 0 then (d : ℂ) else 0 := by
  by_cases hmod : m % d = 0
  · simp only [hmod, ↓reduceIte]
    have hterm (k : Fin d) : quditRootOfUnity d ^ (m * k.val) = 1 := by
      rw [← quditRootOfUnity_pow_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, pow_zero]
    simp_rw [hterm]; simp
  · simp only [hmod, ↓reduceIte]
    let ζ : ℂ := quditRootOfUnity d ^ (m % d)
    have hζ_ne : ζ ≠ 1 :=
      quditRootOfUnity_pow_ne_one (Nat.pos_of_ne_zero hmod) (Nat.mod_lt m (NeZero.pos d))
    have hζ_pow : ζ ^ d = 1 := by
      dsimp only [ζ]; rw [← pow_mul, mul_comm, pow_mul, quditRootOfUnity_pow_self, one_pow]
    have hsum_eq : (∑ k : Fin d, quditRootOfUnity d ^ (m * k.val)) =
        ∑ k ∈ Finset.range d, ζ ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) d]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [ζ]
      rw [← pow_mul, ← quditRootOfUnity_pow_mod d (m * k.val),
        ← quditRootOfUnity_pow_mod d (m % d * k.val), Nat.mul_mod m k.val d,
        Nat.mul_mod (m % d) k.val d, Nat.mod_mod]
    rw [hsum_eq]
    have hgeom_id (n : ℕ) : (∑ k ∈ Finset.range n, ζ ^ k) * (ζ - 1) = ζ ^ n - 1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
    have hgeom : (∑ k ∈ Finset.range d, ζ ^ k) * (ζ - 1) = 0 := by rw [hgeom_id, hζ_pow, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- The $d$-dimensional quantum Fourier / Hadamard gate
$H = \frac{1}{\sqrt{d}} \sum_{r,s=0}^{d-1} \omega_d^{rs} |r\rangle\langle s|$. -/
def quditHadamard (d : ℕ) : CStarMatrix (Fin d) (Fin d) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun r s ↦
    ((Real.sqrt d : ℝ) : ℂ)⁻¹ * quditRootOfUnity d ^ (r.val * s.val))

/-- Definitional unfolding of `quditHadamard`. -/
theorem quditHadamard_def (d : ℕ) :
    quditHadamard d = CStarMatrix.ofMatrix (Matrix.of fun r s ↦
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ * quditRootOfUnity d ^ (r.val * s.val)) := rfl

@[simp, grind =] theorem quditHadamard_apply (d : ℕ) (r s : Fin d) :
    quditHadamard d r s = ((Real.sqrt d : ℝ) : ℂ)⁻¹ * quditRootOfUnity d ^ (r.val * s.val) := rfl

/-- The $d$-dimensional generalized Pauli shift gate
$X = \sum_{j=0}^{d-1} |(j + 1) \bmod d\rangle\langle j|$. -/
def quditPauliX (d : ℕ) [NeZero d] : CStarMatrix (Fin d) (Fin d) ℂ :=
  ∑ j : Fin d, CStarMatrix.stdBasis ⟨(j.val + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ j

/-- Definitional unfolding of `quditPauliX`. -/
theorem quditPauliX_def (d : ℕ) [NeZero d] :
    quditPauliX d =
      ∑ j : Fin d, CStarMatrix.stdBasis ⟨(j.val + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ j := rfl

@[simp, grind =] theorem quditPauliX_apply (d : ℕ) [NeZero d] (r s : Fin d) :
    quditPauliX d r s = if r.val = (s.val + 1) % d then 1 else 0 := by
  rw [quditPauliX_def, CStarMatrix.sum_apply, Finset.sum_eq_single s]
  · rw [CStarMatrix.stdBasis_apply]
    by_cases h : r.val = (s.val + 1) % d
    · have hr : (⟨(s.val + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ : Fin d) = r := Fin.ext h.symm
      simp [hr, h]
    · have hr : (⟨(s.val + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩ : Fin d) ≠ r :=
        fun heq ↦ h (congrArg Fin.val heq).symm
      simp [hr, h]
  · intro j _ hjs; simp [CStarMatrix.stdBasis_apply, hjs]
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- The $d$-dimensional generalized Pauli clock gate
$Z = \sum_{j=0}^{d-1} \omega_d^j |j\rangle\langle j|$. -/
def quditPauliZ (d : ℕ) : CStarMatrix (Fin d) (Fin d) ℂ :=
  ∑ j : Fin d, (quditRootOfUnity d ^ j.val) • CStarMatrix.stdBasis j j

/-- Definitional unfolding of `quditPauliZ`. -/
theorem quditPauliZ_def (d : ℕ) :
    quditPauliZ d = ∑ j : Fin d, (quditRootOfUnity d ^ j.val) • CStarMatrix.stdBasis j j := rfl

@[simp, grind =] theorem quditPauliZ_apply (d : ℕ) (r s : Fin d) :
    quditPauliZ d r s = if r = s then quditRootOfUnity d ^ r.val else 0 := by
  rw [quditPauliZ_def, CStarMatrix.sum_apply, Finset.sum_eq_single r]
  · by_cases hrs : r = s
    · subst hrs; simp
    · simp [CStarMatrix.stdBasis_apply, hrs]
  · intro j _ hjr; simp [CStarMatrix.stdBasis_apply, hjr]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- The $j$-th Fourier maximally coherent state vector $|\phi_j\rangle = H X^j |0\rangle$. -/
def quditFourierVec (d : ℕ) [NeZero d] (j : ℕ) : Fin d → ℂ :=
  fun r ↦ (quditHadamard d * (quditPauliX d ^ j)) r ⟨0, NeZero.pos d⟩

/-- Definitional unfolding of `quditFourierVec`. -/
theorem quditFourierVec_def (d : ℕ) [NeZero d] (j : ℕ) :
    quditFourierVec d j =
      fun r ↦ (quditHadamard d * (quditPauliX d ^ j)) r ⟨0, NeZero.pos d⟩ := rfl

end QuditGates

/-! ### 2. Exact evaluation, $Z^j |\Psi_d\rangle$ identity, orthonormality, and maximal coherence -/

section FourierBasis

/-- Action of $X^j$ on $|0\rangle$: entry `(r, 0)` of `quditPauliX d ^ j` selects
$r \equiv j \pmod d$. -/
theorem quditPauliX_pow_apply_zero (d : ℕ) [NeZero d] (j : ℕ) (r : Fin d) :
    (quditPauliX d ^ j) r ⟨0, NeZero.pos d⟩ = if r.val = j % d then 1 else 0 := by
  induction j generalizing r with
  | zero =>
    rw [pow_zero, CStarMatrix.one_apply, Nat.zero_mod]
    by_cases hr : r.val = 0
    · have hr0 : r = ⟨0, NeZero.pos d⟩ := Fin.ext hr; simp [hr0]
    · have hr0 : r ≠ ⟨0, NeZero.pos d⟩ := fun h ↦ hr (congrArg Fin.val h)
      simp only [hr0, hr, ↓reduceIte]
  | succ j ih =>
    rw [pow_succ', CStarMatrix.mul_apply]
    let s₀ : Fin d := ⟨j % d, Nat.mod_lt j (NeZero.pos d)⟩
    rw [Finset.sum_eq_single s₀]
    · rw [ih s₀, quditPauliX_apply]; simp only [s₀, ↓reduceIte, mul_one, Nat.mod_add_mod]
    · intro s _ hs; rw [ih s]; simp [show s.val ≠ j % d from fun h ↦ hs (Fin.ext h)]
    · intro hs₀; exact absurd (Finset.mem_univ s₀) hs₀

/-- Explicit Fourier coordinate formula
$\langle r | \phi_j \rangle = \frac{1}{\sqrt{d}} \omega_d^{r j}$. -/
@[simp, grind =] theorem quditFourierVec_apply (d : ℕ) [NeZero d] (j : ℕ) (r : Fin d) :
    quditFourierVec d j r = ((Real.sqrt d : ℝ) : ℂ)⁻¹ * quditRootOfUnity d ^ (r.val * j) := by
  rw [quditFourierVec_def]; dsimp only; rw [CStarMatrix.mul_apply]
  let s₀ : Fin d := ⟨j % d, Nat.mod_lt j (NeZero.pos d)⟩
  rw [Finset.sum_eq_single s₀]
  · rw [quditPauliX_pow_apply_zero, quditHadamard_apply]; simp only [s₀, ↓reduceIte, mul_one]
    congr 1
    rw [← quditRootOfUnity_pow_mod d (r.val * (j % d)), ← quditRootOfUnity_pow_mod d (r.val * j),
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  · intro s _ hs
    rw [quditPauliX_pow_apply_zero]; simp [show s.val ≠ j % d from fun h ↦ hs (Fin.ext h)]
  · intro hs₀; exact absurd (Finset.mem_univ s₀) hs₀

@[simp, grind =] theorem quditPauliZ_pow_apply (d : ℕ) (j : ℕ) (r s : Fin d) :
    (quditPauliZ d ^ j) r s = if r = s then quditRootOfUnity d ^ (r.val * j) else 0 := by
  induction j generalizing r s with
  | zero => rw [pow_zero, CStarMatrix.one_apply, mul_zero, pow_zero]
  | succ j ih =>
    rw [pow_succ, CStarMatrix.mul_apply, Finset.sum_eq_single r]
    · rw [ih r r, quditPauliZ_apply]
      by_cases hrs : r = s
      · subst hrs; simp [mul_add, mul_one, pow_add]
      · simp [hrs]
    · intro k _ hkr; rw [ih r k]; simp [hkr.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr

/-- At $j = 0$, the Fourier state vector $H |0\rangle$ equals the canonical maximally coherent
state vector $|\Psi_d\rangle$. -/
@[simp] theorem quditFourierVec_zero (d : ℕ) [NeZero d] :
    quditFourierVec d 0 = maxCoherentVec (Fin d) := by
  ext r; simp [quditFourierVec_apply, maxCoherentVec_apply]

/-- Clock-gate generation of the Fourier basis: $Z^j |\Psi_d\rangle = H X^j |0\rangle$. -/
theorem quditPauliZ_pow_mulVec_maxCoherentVec (d : ℕ) [NeZero d] (j : ℕ) (r : Fin d) :
    (∑ s : Fin d, (quditPauliZ d ^ j) r s * maxCoherentVec (Fin d) s) = quditFourierVec d j r := by
  rw [Finset.sum_eq_single r]
  · simp [quditPauliZ_pow_apply, maxCoherentVec_apply, quditFourierVec_apply, mul_comm]
  · intro s _ hsr; simp [quditPauliZ_pow_apply, hsr.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma quditFourierVec_mul_star (d : ℕ) [NeZero d] (i j : ℕ) (r s : Fin d) :
    quditFourierVec d i r * star (quditFourierVec d j s) =
      (d : ℂ)⁻¹ * (quditRootOfUnity d ^ (r.val * i) *
        star (quditRootOfUnity d ^ (s.val * j))) := by
  rw [quditFourierVec_apply, quditFourierVec_apply, star_mul]
  have hinv : ((Real.sqrt d : ℝ) : ℂ)⁻¹ * star ((Real.sqrt d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    have hstar : star ((Real.sqrt d : ℝ) : ℂ)⁻¹ = ((Real.sqrt d : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    rw [hstar, ← mul_inv, hsq]
  calc ((Real.sqrt d : ℝ) : ℂ)⁻¹ * quditRootOfUnity d ^ (r.val * i) *
        (star (quditRootOfUnity d ^ (s.val * j)) * star ((Real.sqrt d : ℝ) : ℂ)⁻¹)
      = (((Real.sqrt d : ℝ) : ℂ)⁻¹ * star ((Real.sqrt d : ℝ) : ℂ)⁻¹) *
          (quditRootOfUnity d ^ (r.val * i) * star (quditRootOfUnity d ^ (s.val * j))) := by ring
    _ = (d : ℂ)⁻¹ * (quditRootOfUnity d ^ (r.val * i) *
          star (quditRootOfUnity d ^ (s.val * j))) := by rw [hinv]

private lemma pureState_quditFourierVec_diag (d : ℕ) [NeZero d] (j : ℕ) (r : Fin d) :
    CStarMatrix.pureState (quditFourierVec d j) r r = (d : ℂ)⁻¹ := by
  rw [CStarMatrix.pureState_apply, quditFourierVec_mul_star,
    quditRootOfUnity_pow_mul_star_self, mul_one]

/-- Every Fourier vector `quditFourierVec d j` has unit Euclidean norm. -/
theorem quditFourierVec_unit_norm (d : ℕ) [NeZero d] (j : ℕ) :
    ∑ r : Fin d, quditFourierVec d j r * star (quditFourierVec d j r) = 1 := by
  simp_rw [show ∀ r : Fin d, quditFourierVec d j r * star (quditFourierVec d j r) = (d : ℂ)⁻¹ from
    pureState_quditFourierVec_diag d j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))

/-- Every rank-one Fourier projection $|\phi_j\rangle\langle\phi_j|$ is a density matrix. -/
theorem isDensityMatrix_pureState_quditFourierVec (d : ℕ) [NeZero d] (j : ℕ) :
    CStarMatrix.IsDensityMatrix (CStarMatrix.pureState (quditFourierVec d j)) :=
  CStarMatrix.isDensityMatrix_pureState (quditFourierVec_unit_norm d j)

private lemma quditFourierVec_orthogonal_of_lt (d : ℕ) [NeZero d] {i j : ℕ}
    (hij : i < j) (hj : j < d) :
    ∑ r : Fin d, star (quditFourierVec d i r) * quditFourierVec d j r = 0 := by
  have hterm (r : Fin d) :
      star (quditFourierVec d i r) * quditFourierVec d j r =
        (d : ℂ)⁻¹ * quditRootOfUnity d ^ ((j - i) * r.val) := by
    rw [mul_comm, quditFourierVec_mul_star]
    have hsplit : r.val * j = (j - i) * r.val + r.val * i := by
      calc r.val * j = r.val * ((j - i) + i) := by rw [Nat.sub_add_cancel (le_of_lt hij)]
        _ = (j - i) * r.val + r.val * i := by ring
    rw [hsplit, pow_add, mul_assoc (quditRootOfUnity d ^ ((j - i) * r.val)),
      quditRootOfUnity_pow_mul_star_self, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_quditRootOfUnity_pow]
  simp [show (j - i) % d ≠ 0 by rw [Nat.mod_eq_of_lt (by omega)]; omega]

/-- Mutual orthogonality $\langle \phi_i | \phi_j \rangle = 0$ for distinct indices $i, j < d$. -/
theorem quditFourierVec_orthogonal (d : ℕ) [NeZero d] {i j : ℕ} (hi : i < d) (hj : j < d)
    (hij : i ≠ j) :
    ∑ r : Fin d, star (quditFourierVec d i r) * quditFourierVec d j r = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact quditFourierVec_orthogonal_of_lt d hlt hj
  · have hswap := congrArg star (quditFourierVec_orthogonal_of_lt d hgt hi)
    rw [star_sum, star_zero] at hswap
    simpa only [star_mul, star_star, mul_comm] using hswap

private lemma pureState_mul_pureState_apply {n : Type*} [Fintype n] (u v : n → ℂ) (r s : n) :
    (CStarMatrix.pureState u * CStarMatrix.pureState v) r s =
      (∑ t : n, star (u t) * v t) * (u r * star (v s)) := by
  rw [CStarMatrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [CStarMatrix.pureState_apply]; ring

@[simp] theorem pureState_quditFourierVec_mul_self (d : ℕ) [NeZero d] (j : ℕ) :
    CStarMatrix.pureState (quditFourierVec d j) * CStarMatrix.pureState (quditFourierVec d j) =
      CStarMatrix.pureState (quditFourierVec d j) := by
  ext r s
  rw [pureState_mul_pureState_apply]
  have hunit : (∑ t : Fin d, star (quditFourierVec d j t) * quditFourierVec d j t) = 1 := by
    simpa only [mul_comm] using quditFourierVec_unit_norm d j
  rw [hunit, one_mul, CStarMatrix.pureState_apply]

/-- Orthogonality of distinct rank-one Fourier projectors for $i \ne j < d$. -/
theorem pureState_quditFourierVec_mul_of_ne (d : ℕ) [NeZero d] {i j : ℕ}
    (hi : i < d) (hj : j < d) (hij : i ≠ j) :
    CStarMatrix.pureState (quditFourierVec d i) * CStarMatrix.pureState (quditFourierVec d j) =
      0 := by
  ext r s
  rw [pureState_mul_pureState_apply, quditFourierVec_orthogonal d hi hj hij, zero_mul,
    CStarMatrix.zero_apply]

/-- Completeness relation $\sum_{j=0}^{d-1} |\phi_j\rangle\langle\phi_j| = I_d$ for the Fourier
basis. -/
theorem sum_pureState_quditFourierVec (d : ℕ) [NeZero d] :
    ∑ j : Fin d, CStarMatrix.pureState (quditFourierVec d j.val) = 1 := by
  have hsymm (j r : Fin d) : quditFourierVec d j.val r = quditFourierVec d r.val j := by
    simp only [quditFourierVec_apply, Nat.mul_comm]
  ext r s
  rw [CStarMatrix.sum_apply, CStarMatrix.one_apply]
  simp_rw [CStarMatrix.pureState_apply, hsymm]
  by_cases hrs : r = s
  · subst hrs; simpa only [↓reduceIte] using quditFourierVec_unit_norm d r.val
  · simp only [hrs, ↓reduceIte]
    simpa only [mul_comm] using
      quditFourierVec_orthogonal d s.isLt r.isLt (fun h ↦ hrs (Fin.ext h.symm))

/-- Projective quantum observable formed by the $d$ rank-one Fourier basis states
$j \mapsto |\phi_j\rangle\langle\phi_j|$. -/
def quditFourierObservable (d : ℕ) [NeZero d] : QuantumObservable (Fin d) (Fin d) :=
  QuantumObservable.mk (fun j ↦ CStarMatrix.pureState (quditFourierVec d j.val))
    (fun _ ↦ CStarMatrix.pureState_nonneg _) (sum_pureState_quditFourierVec d)

@[simp, grind =] theorem quditFourierObservable_apply (d : ℕ) [NeZero d] (j : Fin d) :
    quditFourierObservable d j = CStarMatrix.pureState (quditFourierVec d j.val) := rfl

/-- Each Fourier basis pure state $|\phi_j\rangle\langle\phi_j|$ has maximal robustness of
coherence $d - 1$. -/
theorem robustnessOfCoherence_pureState_quditFourierVec (d : ℕ) [NeZero d] (j : ℕ) :
    robustnessOfCoherence (CStarMatrix.pureState (quditFourierVec d j)) = (d : ℝ) - 1 := by
  let Ψ : CStarMatrix (Fin d) (Fin d) ℂ := CStarMatrix.pureState (quditFourierVec d j)
  have hΨ : CStarMatrix.IsDensityMatrix Ψ := isDensityMatrix_pureState_quditFourierVec d j
  refine le_antisymm (by simpa only [Fintype.card_fin] using
    robustnessOfCoherence_le_card_sub_one hΨ) ?_
  let S : CStarMatrix (Fin d) (Fin d) ℂ := (d : ℝ) • Ψ
  have hS_diag : ∀ r : Fin d, S r r = 1 := fun r ↦ by
    simp only [S, Ψ, CStarMatrix.smul_apply, pureState_quditFourierVec_diag, Complex.real_smul,
      Complex.ofReal_natCast]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  have hlow := le_one_add_robustnessOfCoherence_of_posSemidef hΨ
    (smul_nonneg (Nat.cast_nonneg d) hΨ.nonneg) hS_diag
  have htr : (CStarMatrix.trace (Ψ * S)).re = (d : ℝ) := by
    have hmul : Ψ * S = (d : ℝ) • Ψ := by
      dsimp only [S, Ψ]; rw [mul_smul_comm, pureState_quditFourierVec_mul_self]
    rw [hmul, trace_real_smul, hΨ.trace_eq_one, mul_one, Complex.ofReal_re]
  linarith

end FourierBasis

/-! ### 3. Saturating MIO channel construction -/

section SaturationChannel

/-- The degraded coherent output state
$\sigma = \frac{d - k}{k(d - 1)} \Psi_d + \frac{d(k - 1)}{k(d - 1)} \frac{I_d}{d}$ prepared on the
data register when discriminating $k \le d$ Fourier states. -/
def quditSaturationState (d k : ℕ) : CStarMatrix (Fin d) (Fin d) ℂ :=
  if 2 ≤ d then
    (((d : ℝ) - (k : ℝ)) / ((k : ℝ) * ((d : ℝ) - 1))) • maxCoherentState (Fin d) +
      (((d : ℝ) * ((k : ℝ) - 1)) / ((k : ℝ) * ((d : ℝ) - 1))) •
        ((d : ℝ)⁻¹ • (1 : CStarMatrix (Fin d) (Fin d) ℂ))
  else
    maxCoherentState (Fin d)

/-- Definitional unfolding of `quditSaturationState`. -/
theorem quditSaturationState_def (d k : ℕ) :
    quditSaturationState d k =
      if 2 ≤ d then
        (((d : ℝ) - (k : ℝ)) / ((k : ℝ) * ((d : ℝ) - 1))) • maxCoherentState (Fin d) +
          (((d : ℝ) * ((k : ℝ) - 1)) / ((k : ℝ) * ((d : ℝ) - 1))) •
            ((d : ℝ)⁻¹ • (1 : CStarMatrix (Fin d) (Fin d) ℂ))
      else maxCoherentState (Fin d) := rfl

/-- The complementary density matrix $\sigma' = \frac{1}{d - 1}(I_d - \Psi_d)$ for $2 \le d$
(and $\Psi_1$ for $d = 1$). -/
def quditComplementState (d : ℕ) : CStarMatrix (Fin d) (Fin d) ℂ :=
  if 2 ≤ d then
    (((d : ℝ) - 1)⁻¹) • ((1 : CStarMatrix (Fin d) (Fin d) ℂ) - maxCoherentState (Fin d))
  else maxCoherentState (Fin d)

/-- Definitional unfolding of `quditComplementState`. -/
theorem quditComplementState_def (d : ℕ) :
    quditComplementState d =
      if 2 ≤ d then
        (((d : ℝ) - 1)⁻¹) • ((1 : CStarMatrix (Fin d) (Fin d) ℂ) - maxCoherentState (Fin d))
      else maxCoherentState (Fin d) := rfl

/-- For $1 \le k \le d$, `quditSaturationState d k` is a valid density matrix. -/
theorem isDensityMatrix_quditSaturationState (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d) :
    CStarMatrix.IsDensityMatrix (quditSaturationState d k) := by
  rw [quditSaturationState_def]
  split_ifs with h2
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (NeZero.pos k)
    have hkd : (k : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hk
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr h2
    have hden : 0 < (k : ℝ) * ((d : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    set α : ℝ := ((d : ℝ) - (k : ℝ)) / ((k : ℝ) * ((d : ℝ) - 1))
    set β : ℝ := ((d : ℝ) * ((k : ℝ) - 1)) / ((k : ℝ) * ((d : ℝ) - 1))
    have hsum : α + β = 1 := by
      dsimp only [α, β]; rw [← add_div, div_eq_iff (ne_of_gt hden)]; ring
    have h₁ := isDensityMatrix_maxCoherentState (Fin d)
    have h₂ : CStarMatrix.IsDensityMatrix ((d : ℝ)⁻¹ • (1 : CStarMatrix (Fin d) (Fin d) ℂ)) := by
      simpa only [Fintype.card_fin] using
        (CStarMatrix.isDensityMatrix_inv_card_smul_one (n := Fin d))
    rw [CStarMatrix.isDensityMatrix_iff]
    refine ⟨add_nonneg (smul_nonneg (div_nonneg (by linarith) (le_of_lt hden)) h₁.nonneg)
      (smul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hden))
        h₂.nonneg), ?_⟩
    rw [trace_add, trace_real_smul, trace_real_smul, h₁.trace_eq_one, h₂.trace_eq_one,
      mul_one, mul_one, ← Complex.ofReal_add, hsum, Complex.ofReal_one]
  · exact isDensityMatrix_maxCoherentState (Fin d)

private lemma sub_maxCoherentState_nonneg (d : ℕ) [NeZero d] :
    0 ≤ (1 : CStarMatrix (Fin d) (Fin d) ℂ) - maxCoherentState (Fin d) := by
  have hdom := le_card_smul_dephasingChannel_of_nonneg
    (isDensityMatrix_maxCoherentState (Fin d)).nonneg
  have hdeph : (Fintype.card (Fin d) : ℝ) • dephasingChannel (Fin d) (maxCoherentState (Fin d)) =
      (1 : CStarMatrix (Fin d) (Fin d) ℂ) := by
    ext r s
    rw [CStarMatrix.smul_apply, dephasingChannel_apply, CStarMatrix.one_apply]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, maxCoherentState_apply, Fintype.card_fin, Complex.real_smul,
        Complex.ofReal_natCast]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))
    · simp [hrs]
  rw [hdeph] at hdom
  exact sub_nonneg.mpr hdom

/-- `quditComplementState d` is a valid density matrix for every positive dimension `d`. -/
theorem isDensityMatrix_quditComplementState (d : ℕ) [NeZero d] :
    CStarMatrix.IsDensityMatrix (quditComplementState d) := by
  rw [quditComplementState_def]
  split_ifs with h2
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr h2
    have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
    rw [CStarMatrix.isDensityMatrix_iff]
    refine ⟨smul_nonneg (inv_nonneg.mpr (le_of_lt hd1_pos)) (sub_maxCoherentState_nonneg d), ?_⟩
    rw [trace_real_smul, trace_sub, CStarMatrix.trace_one, Fintype.card_fin,
      (isDensityMatrix_maxCoherentState (Fin d)).trace_eq_one,
      ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (ne_of_gt hd1_pos), Complex.ofReal_one]
  · exact isDensityMatrix_maxCoherentState (Fin d)

/-- Resolution of the identity $k \sigma + (d - k) \sigma' = I_d$ linking `quditSaturationState`
and `quditComplementState`. -/
theorem smul_quditSaturationState_add_smul_quditComplementState
    (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d) :
    (k : ℝ) • quditSaturationState d k + ((d - k : ℕ) : ℝ) • quditComplementState d = 1 := by
  rw [quditSaturationState_def, quditComplementState_def]
  split_ifs with h2
  · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr h2; linarith
    set c₁ : ℝ := ((d : ℝ) - (k : ℝ)) / ((d : ℝ) - 1)
    set c₂ : ℝ := ((k : ℝ) - 1) / ((d : ℝ) - 1)
    have h1 : (k : ℝ) * (((d : ℝ) - (k : ℝ)) / ((k : ℝ) * ((d : ℝ) - 1))) = c₁ := by
      dsimp only [c₁]; field_simp
    have h2' : (k : ℝ) * (((d : ℝ) * ((k : ℝ) - 1)) / ((k : ℝ) * ((d : ℝ) - 1))) * (d : ℝ)⁻¹ =
        c₂ := by dsimp only [c₂]; field_simp
    have h3 : ((d - k : ℕ) : ℝ) * ((d : ℝ) - 1)⁻¹ = c₁ := by
      rw [Nat.cast_sub hk, ← div_eq_mul_inv]
    have hc : c₂ + c₁ = 1 := by dsimp only [c₁, c₂]; rw [← add_div, div_eq_iff hd1_ne]; ring
    rw [smul_add, smul_smul, smul_smul, smul_smul, h1, h2', smul_smul, h3, smul_sub]
    calc (c₁ • maxCoherentState (Fin d) + c₂ • (1 : CStarMatrix (Fin d) (Fin d) ℂ)) +
          (c₁ • (1 : CStarMatrix (Fin d) (Fin d) ℂ) - c₁ • maxCoherentState (Fin d))
        = (c₂ + c₁) • (1 : CStarMatrix (Fin d) (Fin d) ℂ) := by rw [add_smul]; abel
      _ = 1 := by rw [hc, one_smul]
  · obtain ⟨rfl, rfl⟩ : d = 1 ∧ k = 1 := ⟨by have := NeZero.pos d; omega,
      by have := NeZero.pos k; omega⟩
    ext r s; fin_cases r; fin_cases s; simp

/-- Lower bound $C_R(\sigma) \ge (d - k)/k$ on the robustness of coherence of
`quditSaturationState d k`. -/
theorem le_robustnessOfCoherence_quditSaturationState
    (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d) :
    ((d : ℝ) - (k : ℝ)) / (k : ℝ) ≤ robustnessOfCoherence (quditSaturationState d k) := by
  by_cases h2 : 2 ≤ d
  · have hσ := isDensityMatrix_quditSaturationState d k hk
    have hΨ := isDensityMatrix_maxCoherentState (Fin d)
    let S : CStarMatrix (Fin d) (Fin d) ℂ := (d : ℝ) • maxCoherentState (Fin d)
    have hS_diag : ∀ r : Fin d, S r r = 1 := fun r ↦ by
      simp only [S, CStarMatrix.smul_apply, maxCoherentState_apply, Fintype.card_fin,
        Complex.real_smul]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne d)))
    have hΨ_mul : maxCoherentState (Fin d) * S = (d : ℝ) • maxCoherentState (Fin d) := by
      dsimp only [S]; rw [mul_smul_comm]; congr 1
      rw [maxCoherentState_def, ← quditFourierVec_zero d, pureState_quditFourierVec_mul_self]
    have hone_mul :
        ((d : ℝ)⁻¹ • (1 : CStarMatrix (Fin d) (Fin d) ℂ)) * S = maxCoherentState (Fin d) := by
      dsimp only [S]; rw [smul_mul_assoc, one_mul, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), one_smul]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr h2; linarith
    have htr : (CStarMatrix.trace (quditSaturationState d k * S)).re = (d : ℝ) / (k : ℝ) := by
      rw [quditSaturationState_def]; simp only [h2, ↓reduceIte]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, hΨ_mul, hone_mul, trace_add, trace_real_smul,
        trace_real_smul, trace_real_smul, hΨ.trace_eq_one, mul_one, mul_one, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, Complex.ofReal_re]
      field_simp; ring
    have hlow := le_one_add_robustnessOfCoherence_of_posSemidef hσ
      (smul_nonneg (Nat.cast_nonneg d) hΨ.nonneg) hS_diag
    have hsub : (d : ℝ) / (k : ℝ) - 1 = ((d : ℝ) - (k : ℝ)) / (k : ℝ) := by field_simp
    linarith
  · obtain ⟨rfl, rfl⟩ : d = 1 ∧ k = 1 := ⟨by have := NeZero.pos d; omega,
      by have := NeZero.pos k; omega⟩
    simpa using robustnessOfCoherence_nonneg (quditSaturationState 1 1)

/-- Exact robustness of coherence $C_R(\sigma) = (d - k)/k$ of `quditSaturationState d k`. -/
theorem robustnessOfCoherence_quditSaturationState
    (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d) :
    robustnessOfCoherence (quditSaturationState d k) = ((d : ℝ) - (k : ℝ)) / (k : ℝ) := by
  refine le_antisymm ?_ (le_robustnessOfCoherence_quditSaturationState d k hk)
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hkd : (k : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hk
  set s : ℝ := ((d : ℝ) - (k : ℝ)) / (k : ℝ)
  refine robustnessOfCoherence_le_of_mem ⟨div_nonneg (by linarith) (le_of_lt hk_pos),
    quditComplementState d, isDensityMatrix_quditComplementState d, ?_⟩
  have hcomb : ((1 + s)⁻¹ : ℝ) • (quditSaturationState d k + s • quditComplementState d) =
      (Fintype.card (Fin d) : ℝ)⁻¹ • (1 : CStarMatrix (Fin d) (Fin d) ℂ) := by
    have h1s : 1 + s = (d : ℝ) / (k : ℝ) := by dsimp only [s]; field_simp; ring
    have hlin := congrArg ((k : ℝ)⁻¹ • ·)
      (smul_quditSaturationState_add_smul_quditComplementState d k hk)
    rw [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul, smul_smul,
      Nat.cast_sub hk, show (k : ℝ)⁻¹ * ((d : ℝ) - (k : ℝ)) = s by dsimp only [s]; ring] at hlin
    rw [hlin, smul_smul, h1s, Fintype.card_fin]; congr 1; field_simp
  exact hcomb ▸ isIncoherentState_inv_card_smul_one

private lemma isDensityMatrix_kronecker {m n : Type*} [Fintype m] [Fintype n]
    {ρ₁ : CStarMatrix m m ℂ} {ρ₂ : CStarMatrix n n ℂ}
    (h₁ : CStarMatrix.IsDensityMatrix ρ₁) (h₂ : CStarMatrix.IsDensityMatrix ρ₂) :
    CStarMatrix.IsDensityMatrix
      (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm ρ₁ ⊗ₖ CStarMatrix.ofMatrix.symm ρ₂)) := by
  rw [CStarMatrix.isDensityMatrix_iff, CStarMatrix.nonneg_iff_posSemidef,
    CStarMatrix.ofMatrix.symm_apply_apply, CStarMatrix.trace_ofMatrix, Matrix.trace_kronecker]
  exact ⟨(CStarMatrix.nonneg_iff_posSemidef.mp h₁.nonneg).kronecker
    (CStarMatrix.nonneg_iff_posSemidef.mp h₂.nonneg),
    by rw [← CStarMatrix.trace_def, ← CStarMatrix.trace_def, h₁.trace_eq_one, h₂.trace_eq_one,
      mul_one]⟩

/-- The saturating maximally incoherent quantum channel $\mathcal{N}$ from `Fin d` to
`Fin k × Fin d` that measures in the $d$-dimensional Fourier basis and prepares
$|i\rangle\langle i| \otimes \sigma$ for $i < k$ and $\Pi \otimes \sigma'$ for $k \le j < d$. -/
def quditSaturationChannel (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d) :
    QuantumChannel (Fin d) (Fin k × Fin d) :=
  let τ (r : Fin d) : CStarMatrix (Fin k × Fin d) (Fin k × Fin d) ℂ :=
    if hr : r.val < k then
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis (⟨r.val, hr⟩ : Fin k) ⟨r.val, hr⟩) ⊗ₖ
          CStarMatrix.ofMatrix.symm (quditSaturationState d k))
    else
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (((k : ℝ)⁻¹ : ℝ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ)) ⊗ₖ
          CStarMatrix.ofMatrix.symm (quditComplementState d))
  let hτ (r : Fin d) : CStarMatrix.IsDensityMatrix (τ r) := by
    dsimp only [τ]; split_ifs with hr
    · exact isDensityMatrix_kronecker
        (CStarMatrix.isDensityMatrix_pure_stdBasis (⟨r.val, hr⟩ : Fin k))
        (isDensityMatrix_quditSaturationState d k hk)
    · refine isDensityMatrix_kronecker ?_ (isDensityMatrix_quditComplementState d)
      simpa only [Fintype.card_fin] using
        (CStarMatrix.isDensityMatrix_inv_card_smul_one (n := Fin k))
  let I (r : Fin d) := QuantumInstrument.measureAndPrepare (quditFourierObservable d) (τ r) (hτ r) r
  QuantumChannel.mk (CompletelyPositiveMap.sumCP Finset.univ I) fun X ↦ by
    change CStarMatrix.trace ((CompletelyPositiveMap.sumCP Finset.univ I) X) = CStarMatrix.trace X
    rw [CompletelyPositiveMap.sumCP_apply, CStarMatrix.trace_sum]
    have hterm (r : Fin d) :
        CStarMatrix.trace (I r X) = CStarMatrix.trace (X * quditFourierObservable d r) := by
      rw [QuantumInstrument.measureAndPrepare_apply, CStarMatrix.trace_smul, smul_eq_mul,
        (hτ r).trace_eq_one, mul_one]
    simp_rw [hterm]
    rw [← CStarMatrix.trace_sum, ← Finset.mul_sum, (quditFourierObservable d).sum_eq_one, mul_one]

private lemma filter_lt_eq_image_castLE {d k : ℕ} (hk : k ≤ d) :
    Finset.univ.filter (fun r : Fin d ↦ r.val < k) = Finset.univ.image (Fin.castLE hk) := by
  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩

/-- Explicit two-sum expansion of `quditSaturationChannel d k hk` into its discriminated block
($0 \le i < k$) and complementary block ($k \le j < d$). -/
theorem quditSaturationChannel_apply (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d)
    (X : CStarMatrix (Fin d) (Fin d) ℂ) :
    quditSaturationChannel d k hk X =
      (∑ i : Fin k,
        CStarMatrix.trace (CStarMatrix.pureState (quditFourierVec d i.val) * X) •
          CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis i i) ⊗ₖ
              CStarMatrix.ofMatrix.symm (quditSaturationState d k))) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k ≤ j.val),
        CStarMatrix.trace (CStarMatrix.pureState (quditFourierVec d j.val) * X) •
          CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (((k : ℝ)⁻¹ : ℝ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ)) ⊗ₖ
              CStarMatrix.ofMatrix.symm (quditComplementState d))) := by
  rw [show quditSaturationChannel d k hk X = _ from
      CompletelyPositiveMap.sumCP_apply Finset.univ _ X,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin d ↦ r.val < k)]
  congr 1
  · rw [filter_lt_eq_image_castLE hk, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [QuantumInstrument.measureAndPrepare_apply, quditFourierObservable_apply,
      CStarMatrix.trace_mul_comm]
    simp only [Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]
  · rw [show Finset.univ.filter (fun r : Fin d ↦ ¬ r.val < k) =
        Finset.univ.filter (fun j : Fin d ↦ k ≤ j.val) by ext r; simp]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [QuantumInstrument.measureAndPrepare_apply, quditFourierObservable_apply,
      CStarMatrix.trace_mul_comm]
    simp only [not_lt.mpr (Finset.mem_filter.mp hj).2, ↓reduceDIte]

/-- Action of `quditSaturationChannel` on any computational basis state $|m\rangle\langle m|$:
$\mathcal{N}(|m\rangle\langle m|) = \Pi \otimes (I_d / d)$. -/
theorem quditSaturationChannel_apply_stdBasis (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d)
    (m : Fin d) :
    quditSaturationChannel d k hk (CStarMatrix.stdBasis m m) =
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (((k : ℝ)⁻¹ : ℝ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ)) ⊗ₖ
          CStarMatrix.ofMatrix.symm (((d : ℝ)⁻¹ : ℝ) • (1 : CStarMatrix (Fin d) (Fin d) ℂ))) := by
  rw [quditSaturationChannel_apply]
  have htr (j : ℕ) : CStarMatrix.trace
      (CStarMatrix.pureState (quditFourierVec d j) * CStarMatrix.stdBasis m m) = (d : ℂ)⁻¹ := by
    rw [CStarMatrix.trace_mul_stdBasis, pureState_quditFourierVec_diag]
  simp_rw [htr, ← Finset.smul_sum]
  have hcard_filter : (Finset.univ.filter (fun j : Fin d ↦ k ≤ j.val)).card = d - k := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun j : Fin d ↦ j.val < k)
    rw [filter_lt_eq_image_castLE hk, Finset.card_image_of_injective _ (Fin.castLE_injective hk),
      show Finset.univ.filter (fun j : Fin d ↦ ¬ j.val < k) =
        Finset.univ.filter (fun j : Fin d ↦ k ≤ j.val) by ext j; simp,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hpart
    omega
  rw [Finset.sum_const, hcard_filter, ← Nat.cast_smul_eq_nsmul ℂ]
  ext ⟨a, r⟩ ⟨b, s⟩
  have hsum_basis : (∑ i : Fin k, CStarMatrix.stdBasis i i a b * quditSaturationState d k r s) =
      (1 : CStarMatrix (Fin k) (Fin k) ℂ) a b * quditSaturationState d k r s := by
    rw [← Finset.sum_mul, ← CStarMatrix.sum_apply, ← CStarMatrix.one_eq_sum_stdBasis]
  have hid := congrArg (fun M : CStarMatrix (Fin d) (Fin d) ℂ ↦ M r s)
    (smul_quditSaturationState_add_smul_quditComplementState d k hk)
  simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, Complex.real_smul,
    Complex.ofReal_natCast] at hid
  simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.sum_apply,
    CStarMatrix.ofMatrix_apply, Matrix.kroneckerMap_apply, CStarMatrix.ofMatrix_symm_apply,
    smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hsum_basis]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  set u : ℂ := (1 : CStarMatrix (Fin k) (Fin k) ℂ) a b
  calc (d : ℂ)⁻¹ * (u * quditSaturationState d k r s) +
        (d : ℂ)⁻¹ * (((d - k : ℕ) : ℂ) * ((k : ℂ)⁻¹ * u * quditComplementState d r s))
      = (d : ℂ)⁻¹ * ((k : ℂ)⁻¹ * u) * ((k : ℂ) * quditSaturationState d k r s +
          ((d - k : ℕ) : ℂ) * quditComplementState d r s) := by field_simp
    _ = ((k : ℂ)⁻¹ * u) * ((d : ℂ)⁻¹ * (1 : CStarMatrix (Fin d) (Fin d) ℂ) r s) := by
        rw [hid]; ring

/-- The saturating discrimination channel `quditSaturationChannel d k hk` is a maximally incoherent
operation ($\mathcal{N} \in \mathrm{MIO}$). -/
theorem isMIO_quditSaturationChannel (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d) :
    IsMIO (quditSaturationChannel d k hk) := by
  rw [isMIO_iff_forall_stdBasis]; intro m; rw [quditSaturationChannel_apply_stdBasis]
  exact isIncoherentState_kronecker
    (by simpa only [Fintype.card_fin] using (isIncoherentState_inv_card_smul_one (n := Fin k)))
    (by simpa only [Fintype.card_fin] using (isIncoherentState_inv_card_smul_one (n := Fin d)))

/-- On each of the first $k$ Fourier basis states $|\phi_i\rangle\langle\phi_i|$
($i : \mathrm{Fin}\,k$), `quditSaturationChannel d k hk` produces $|i\rangle\langle i| \otimes
\sigma$ with zero discrimination error. -/
theorem quditSaturationChannel_apply_fourier (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d)
    (i : Fin k) :
    quditSaturationChannel d k hk (CStarMatrix.pureState (quditFourierVec d i.val)) =
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis i i) ⊗ₖ
          CStarMatrix.ofMatrix.symm (quditSaturationState d k)) := by
  rw [quditSaturationChannel_apply, Finset.sum_eq_single i]
  · rw [pureState_quditFourierVec_mul_self,
      (isDensityMatrix_pureState_quditFourierVec d i.val).trace_eq_one, one_smul,
      Finset.sum_eq_zero, add_zero]
    intro j hj
    have hkj : k ≤ j.val := (Finset.mem_filter.mp hj).2
    rw [pureState_quditFourierVec_mul_of_ne d j.isLt (lt_of_lt_of_le i.isLt hk) (by omega),
      CStarMatrix.trace_zero, zero_smul]
  · intro i' _ hi'
    rw [pureState_quditFourierVec_mul_of_ne d (lt_of_lt_of_le i'.isLt hk)
      (lt_of_lt_of_le i.isLt hk) (fun h ↦ hi' (Fin.ext h)), CStarMatrix.trace_zero, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end SaturationChannel

end Papers.arxiv_2404_14323
