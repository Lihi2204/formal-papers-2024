module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Mallick, Alexei Andreanov, "Flat
   bands in tight-binding lattices with anisotropic potentials", arXiv:2409.11336 (v1),
   https://arxiv.org/abs/2409.11336, DOI: https://doi.org/10.1103/PhysRevB.111.014201. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2409_11336.LatticeExamples
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Anisotropic Potentials, Participation Entropy, CLS Conjecture, and Aubry–André Duality

Formalizes the three concrete odd potentials studied in Section IV, the participation entropy
and its localization bounds, the conjecture on absence of compact localized states (CLS), and
the exact Aubry–André modified Fourier duality transformation of Appendix B.

## Main declarations

* `Papers.arxiv_2409_11336.aaPotential`: Quasiperiodic Aubry–André potential
  $V(z) = \lambda \sin(2\pi \beta z)$ (`eq:1D_sin_aa`), proved odd and bounded.
* `Papers.arxiv_2409_11336.arctanPotential`: Inverse-tangent potential
  $V(z) = \lambda \arctan(z / \xi)$ (`eq:arctan_pot`), proved odd and bounded.
* `Papers.arxiv_2409_11336.oddQuadPotential`: Unbounded odd quadratic polynomial potential
  $V(z) = \lambda \mathrm{sgn}(z) z^2$ (`eq:poly_pot`), proved odd and unbounded.
* `Papers.arxiv_2409_11336.participationEntropy`: Participation entropy
  $\mathcal{S}(\psi) = -\ln(\sum_z |\psi_z|^4)$ (`eq:ipr_ent`), together with exact single-site
  ($\mathcal{S} = 0$), uniform ($\mathcal{S} = \ln L$), and general bounds
  $0 \le \mathcal{S}(\psi) \le \ln L$.
* `Papers.arxiv_2409_11336.IsCompactLocalizedState`,
  `Papers.arxiv_2409_11336.NoCompactLocalizedStatesConjecture`: Open conjecture stating that
  anti-$\mathcal{PT}$ flat bands with non-constant anisotropic potentials host no compact
  localized states.
* `Papers.arxiv_2409_11336.modifiedFourier`,
  `Papers.arxiv_2409_11336.aaBloch11Op_modifiedFourier`: Exact modified Fourier duality
  transformation mapping the $(1, 1)$ Aubry–André Bloch operator at momentum $k$ to its dual
  operator with $\lambda \leftrightarrow 4\cos(k/2)$ (`app:transition_deriv`).
* `Papers.arxiv_2409_11336.aa_mobility_edge_momentum`: Exact mobility-edge momentum relation
  $k_c = 2\arccos(\lambda / 4)$ and $4\cos(k_c / 2) = \lambda$ for $0 \le \lambda \le 4$.

## Source correspondence

* Section IV (`sec:numerical`), Eqs. `(14)`–`(18)` (`eq:ipr_ent`, `eq:1D_sin_aa`,
  `eq:arctan_pot`, `eq:poly_pot`) and Section V (`sec:concl`) in
  `aa_fb_2_Jan_2025.tex` (`arXiv:2409.11336v1`).
* Appendix B (`app:transition_deriv`), Eqs. `(B1)`–`(B6)` (`eq:eigen_2d_AA`,
  `eq:app_fourier`, `eq:app_aa_trans`, `eq:app_kc`).

## Formalization Notes

* Eq. `(B1)` (`eq:eigen_2d_AA`, line 674) writes $\lambda \sin(\beta z)$ omitting the factor of
  $2\pi$ present in Eq. `(15)` (`eq:1D_sin_aa`, line 332) and in the modified Fourier transform
  Eq. `(B2)` (`eq:app_fourier`, line 682). With $\lambda \sin(2\pi \beta z)$, the duality
  transformation Eqs. `(B3)`–`(B4)` holds identically.
-/

namespace Papers.arxiv_2409_11336

open Complex Finset Matrix

public section

/-- Quasiperiodic Aubry–André potential $V_{\mathrm{AA}}(z) = \lambda \sin(2\pi \beta z)$
(Eq. `eq:1D_sin_aa`). -/
@[expose] noncomputable def aaPotential (lam beta : ℝ) (z : ℤ) : ℝ :=
  lam * Real.sin (2 * Real.pi * beta * (z : ℝ))

lemma aaPotential_odd (lam beta : ℝ) : IsOddPotential (aaPotential lam beta) := by
  intro z
  simp only [aaPotential, Int.cast_neg, mul_neg, Real.sin_neg]

lemma abs_aaPotential_le (lam beta : ℝ) (z : ℤ) :
    |aaPotential lam beta z| ≤ |lam| := by
  simp only [aaPotential, abs_mul]
  calc
    |lam| * |Real.sin (2 * Real.pi * beta * (z : ℝ))| ≤ |lam| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg lam)
    _ = |lam| := mul_one _

/-- Inverse-tangent potential $V_{\arctan}(z) = \lambda \arctan(z / \xi)$
(Eq. `eq:arctan_pot`). -/
@[expose] noncomputable def arctanPotential (lam xi : ℝ) (z : ℤ) : ℝ :=
  lam * Real.arctan ((z : ℝ) / xi)

lemma arctanPotential_odd (lam xi : ℝ) : IsOddPotential (arctanPotential lam xi) := by
  intro z
  simp only [arctanPotential, Int.cast_neg, neg_div, Real.arctan_neg]
  ring

lemma abs_arctanPotential_le (lam xi : ℝ) (z : ℤ) :
    |arctanPotential lam xi z| ≤ |lam| * (Real.pi / 2) := by
  simp only [arctanPotential, abs_mul]
  have harc : |Real.arctan ((z : ℝ) / xi)| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan _),
      le_of_lt (Real.arctan_lt_pi_div_two _)⟩
  exact mul_le_mul_of_nonneg_left harc (abs_nonneg lam)

/-- Unbounded odd quadratic polynomial potential (Eq. `eq:poly_pot`):
$V(z) = \lambda z^2$ for $z > 0$, $0$ for $z = 0$, and $-\lambda z^2$ for $z < 0$. -/
@[expose] def oddQuadPotential (lam : ℝ) (z : ℤ) : ℝ :=
  lam * (if 0 < z then (z : ℝ) ^ 2 else if z < 0 then -((z : ℝ) ^ 2) else 0)

lemma oddQuadPotential_odd (lam : ℝ) : IsOddPotential (oddQuadPotential lam) := by
  intro z
  simp only [oddQuadPotential, Int.cast_neg, neg_sq]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hnot_z : ¬ (0 : ℤ) < z := by omega
    simp [hz, hnot_z]
  · simp
  · have h3 : ¬ z < 0 := by omega
    simp [hz, h3]

/-- The odd quadratic potential is unbounded on $\mathbb{Z}$ whenever $\lambda \neq 0$. -/
theorem oddQuadPotential_unbounded {lam : ℝ} (hlam : lam ≠ 0) (B : ℝ) :
    ∃ z : ℤ, B < |oddQuadPotential lam z| := by
  have habs : 0 < |lam| := abs_pos.mpr hlam
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (|B| / |lam|))
  refine ⟨(N : ℤ), ?_⟩
  have hN1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hNB : |B| / |lam| < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hpos : (0 : ℤ) < (N : ℤ) := by
    have : (0 : ℝ) < (N : ℝ) := by linarith
    exact Int.cast_pos.mp this
  have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hB : |B| < |lam| * (N : ℝ) ^ 2 := by
    have h1 : |B| < |lam| * (N : ℝ) := by
      simpa [mul_comm] using (div_lt_iff₀ habs).mp hNB
    have h2 : |lam| * (N : ℝ) ≤ |lam| * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hNsq (le_of_lt habs)
    linarith
  simp only [oddQuadPotential, hpos, ↓reduceIte, Int.cast_natCast, abs_mul, abs_pow, Nat.abs_cast]
  exact lt_of_le_of_lt (le_abs_self B) hB

/-- Exact $E(k) = 0$ flat band for the $(1, 1)$ and $(3, 1)$ square lattices with the
Aubry–André potential. -/
theorem flatBand_square_aa (lam beta : ℝ) (M : ℕ) (k : ℝ) :
    (∃ ψ : SlabIndex M → ℂ, ψ ≠ 0 ∧
      (blochMatrix frameSquare11 (aaPotential lam beta) squareNNHopping M (fun _ => k)) *ᵥ ψ = 0) ∧
    (∃ ψ : SlabIndex M → ℂ, ψ ≠ 0 ∧
      (blochMatrix frameSquare31 (aaPotential lam beta) squareNNHopping M (fun _ => k)) *ᵥ ψ = 0) :=
  ⟨flatBand_square_11 (aaPotential_odd lam beta) M k,
   flatBand_square_31 (aaPotential_odd lam beta) M k⟩

/-- Exact $E(k) = 0$ flat band for the $(1, 1)$ and $(3, 1)$ square lattices with the
inverse-tangent potential. -/
theorem flatBand_square_arctan (lam xi : ℝ) (M : ℕ) (k : ℝ) :
    (∃ ψ : SlabIndex M → ℂ, ψ ≠ 0 ∧
      (blochMatrix frameSquare11 (arctanPotential lam xi) squareNNHopping M
        (fun _ => k)) *ᵥ ψ = 0) ∧
    (∃ ψ : SlabIndex M → ℂ, ψ ≠ 0 ∧
      (blochMatrix frameSquare31 (arctanPotential lam xi) squareNNHopping M
        (fun _ => k)) *ᵥ ψ = 0) :=
  ⟨flatBand_square_11 (arctanPotential_odd lam xi) M k,
   flatBand_square_31 (arctanPotential_odd lam xi) M k⟩

/-- Exact $E(k) = 0$ flat band for the $(1, 1)$ and $(3, 1)$ square lattices with the
unbounded odd quadratic potential. -/
theorem flatBand_square_oddQuad (lam : ℝ) (M : ℕ) (k : ℝ) :
    (∃ ψ : SlabIndex M → ℂ, ψ ≠ 0 ∧
      (blochMatrix frameSquare11 (oddQuadPotential lam) squareNNHopping M
        (fun _ => k)) *ᵥ ψ = 0) ∧
    (∃ ψ : SlabIndex M → ℂ, ψ ≠ 0 ∧
      (blochMatrix frameSquare31 (oddQuadPotential lam) squareNNHopping M
        (fun _ => k)) *ᵥ ψ = 0) :=
  ⟨flatBand_square_11 (oddQuadPotential_odd lam) M k,
   flatBand_square_31 (oddQuadPotential_odd lam) M k⟩

/-- Participation entropy $\mathcal{S}(\psi) = -\ln\left(\sum_z |\psi_z|^4\right)$
(Eq. `eq:ipr_ent`). -/
@[expose] noncomputable def participationEntropy {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : ℝ :=
  -Real.log (∑ z : ι, ‖ψ z‖ ^ 4)

/-- A normalized state localized on a single site $z_0$ has participation entropy
$\mathcal{S} = 0$. -/
theorem participationEntropy_single_site {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ : ι) (c : ℂ) (hc : ‖c‖ = 1) :
    participationEntropy (fun z => if z = z₀ then c else 0) = 0 := by
  simp only [participationEntropy]
  rw [Finset.sum_eq_single z₀]
  · simp [hc]
  · intro b _ hb
    simp [hb]
  · intro habs
    exact False.elim (habs (Finset.mem_univ z₀))

/-- A uniform state with $|\psi_z| = 1 / \sqrt{L}$ on a nonempty domain of size $L$ has
participation entropy $\mathcal{S} = \ln L$. -/
theorem participationEntropy_uniform {ι : Type*} [Fintype ι] [Nonempty ι] (ψ : ι → ℂ)
    (hunif : ∀ z : ι, ‖ψ z‖ = (Real.sqrt (Fintype.card ι : ℝ))⁻¹) :
    participationEntropy ψ = Real.log (Fintype.card ι : ℝ) := by
  have hLpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ z : ι, ‖ψ z‖ ^ 4) = (Fintype.card ι : ℝ)⁻¹ := by
    have hterm : ∀ z : ι, ‖ψ z‖ ^ 4 = ((Fintype.card ι : ℝ) ^ 2)⁻¹ := by
      intro z
      rw [hunif z, inv_pow]
      congr 1
      have hsq : Real.sqrt (Fintype.card ι : ℝ) ^ 2 = (Fintype.card ι : ℝ) :=
        Real.sq_sqrt (le_of_lt hLpos)
      calc
        Real.sqrt (Fintype.card ι : ℝ) ^ 4 = (Real.sqrt (Fintype.card ι : ℝ) ^ 2) ^ 2 := by ring
        _ = (Fintype.card ι : ℝ) ^ 2 := by rw [hsq]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [ne_of_gt hLpos]
  simp only [participationEntropy, hsum, Real.log_inv, neg_neg]

/-- For every normalized state $\sum_z |\psi_z|^2 = 1$ on a nonempty domain of size $L$, the
participation entropy satisfies $0 \le \mathcal{S}(\psi) \le \ln L$. -/
theorem participationEntropy_bounds {ι : Type*} [Fintype ι] [Nonempty ι] (ψ : ι → ℂ)
    (hnorm : (∑ z : ι, ‖ψ z‖ ^ 2) = 1) :
    0 ≤ participationEntropy ψ ∧ participationEntropy ψ ≤ Real.log (Fintype.card ι : ℝ) := by
  have hLpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs :
      (∑ z : ι, (1 : ℝ) * ‖ψ z‖ ^ 2) ^ 2 ≤
        (∑ _z : ι, (1 : ℝ) ^ 2) * ∑ z : ι, (‖ψ z‖ ^ 2) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun z => ‖ψ z‖ ^ 2)
  simp only [one_mul, hnorm, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hcs
  have hpow4 : ∀ z : ι, (‖ψ z‖ ^ 2) ^ 2 = ‖ψ z‖ ^ 4 := fun z => by ring
  simp only [hpow4] at hcs
  have hsum_pos : 0 < ∑ z : ι, ‖ψ z‖ ^ 4 := by
    have : 0 < (Fintype.card ι : ℝ) * ∑ z : ι, ‖ψ z‖ ^ 4 := by linarith
    exact pos_of_mul_pos_right this (le_of_lt hLpos)
  have hlower : (Fintype.card ι : ℝ)⁻¹ ≤ ∑ z : ι, ‖ψ z‖ ^ 4 := by
    have hmul_le : 1 ≤ (∑ z : ι, ‖ψ z‖ ^ 4) * (Fintype.card ι : ℝ) := by linarith
    exact (inv_le_iff_one_le_mul₀ hLpos).mpr hmul_le
  have hupper : ∑ z : ι, ‖ψ z‖ ^ 4 ≤ 1 := by
    calc
      ∑ z : ι, ‖ψ z‖ ^ 4 ≤ ∑ z : ι, ‖ψ z‖ ^ 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        have hle1 : ‖ψ z‖ ^ 2 ≤ 1 := by
          rw [← hnorm]
          exact Finset.single_le_sum (fun w _ => sq_nonneg ‖ψ w‖) (Finset.mem_univ z)
        nlinarith [sq_nonneg ‖ψ z‖]
      _ = 1 := hnorm
  refine ⟨?_, ?_⟩
  · simp only [participationEntropy]
    have hlog : Real.log (∑ z : ι, ‖ψ z‖ ^ 4) ≤ 0 := Real.log_nonpos (le_of_lt hsum_pos) hupper
    linarith
  · simp only [participationEntropy]
    have hlog : Real.log ((Fintype.card ι : ℝ)⁻¹) ≤ Real.log (∑ z : ι, ‖ψ z‖ ^ 4) :=
      Real.log_le_log (inv_pos.mpr hLpos) hlower
    rw [Real.log_inv] at hlog
    linarith

/-- A compact localized state (CLS) at $E = 0$: a nonzero finitely supported eigenstate of
$\mathcal{H}$ with eigenvalue $0$. -/
@[expose] def IsCompactLocalizedState {d : ℕ} (α : Fin d → ℤ) (V : ℤ → ℝ)
    (t : (Fin d → ℤ) →₀ ℂ) (ψ : (Fin d → ℤ) → ℂ) : Prop :=
  (∃ n : Fin d → ℤ, ψ n ≠ 0) ∧
    Set.Finite (Function.support ψ) ∧
    ∀ n : Fin d → ℤ, bravaisHamiltonianOp α V t ψ n = 0

/-- Open conjecture (Sections IV and V): anti-$\mathcal{PT}$ symmetric tight-binding models on
$\mathbb{Z}^d$ with non-constant anisotropic potentials and nonzero hopping host no compact
localized states at $E = 0$. -/
@[expose] def NoCompactLocalizedStatesConjecture : Prop :=
  ∀ (d : ℕ) (α : Fin d → ℤ) (V : ℤ → ℝ) (t : (Fin d → ℤ) →₀ ℂ),
    IsHermitianHopping t →
    t.support.Nonempty →
    IsOddPotential V →
    (∃ z : ℤ, V z ≠ 0) →
    IsAntiPTHopping α t →
    ∀ ψ : (Fin d → ℤ) → ℂ, ¬ IsCompactLocalizedState α V t ψ

@[simp]
lemma noCompactLocalizedStatesConjecture_iff :
    NoCompactLocalizedStatesConjecture ↔
      ∀ (d : ℕ) (α : Fin d → ℤ) (V : ℤ → ℝ) (t : (Fin d → ℤ) →₀ ℂ),
        IsHermitianHopping t →
        t.support.Nonempty →
        IsOddPotential V →
        (∃ z : ℤ, V z ≠ 0) →
        IsAntiPTHopping α t →
        ∀ ψ : (Fin d → ℤ) → ℂ, ¬ IsCompactLocalizedState α V t ψ :=
  Iff.rfl

/-- Longitudinal 1D Bloch operator at momentum $k$ for the $(1, 1)$ square lattice with
Aubry–André potential $V(z) = \lambda \sin(2\pi \beta z)$ (Eq. `eq:eigen_2d_AA` with
Eq. `eq:1D_sin_aa`):
$$(H_{\mathrm{AA}}(k)\psi)_z = \lambda \sin(2\pi\beta z)\psi_z
  - 2\cos\left(\frac{k}{2}\right)\left(e^{ik/2}\psi_{z+1} + e^{-ik/2}\psi_{z-1}\right).$$ -/
@[expose] noncomputable def aaBloch11Op (lam beta k : ℝ) (ψ : ℤ → ℂ) (z : ℤ) : ℂ :=
  ((lam * Real.sin (2 * Real.pi * beta * (z : ℝ)) : ℝ) : ℂ) * ψ z -
    2 * (Real.cos (k / 2) : ℂ) *
      (Complex.exp (Complex.I * ((k : ℂ) / 2)) * ψ (z + 1) +
        Complex.exp (-Complex.I * ((k : ℂ) / 2)) * ψ (z - 1))

/-- Dual Aubry–André operator at momentum $k$ (Appendix B, Eq. `(B4)`):
$$(\widetilde{H}_{\mathrm{AA}}(k)g)_m = 4\cos\left(\frac{k}{2}\right)\sin(2\pi\beta m) g_m
  - \frac{\lambda}{2}\left(e^{-ik/2} g_{m-1} + e^{ik/2} g_{m+1}\right).$$ -/
@[expose] noncomputable def aaDual11Op (lam beta k : ℝ) (g : ℤ → ℂ) (m : ℤ) : ℂ :=
  ((4 * Real.cos (k / 2) * Real.sin (2 * Real.pi * beta * (m : ℝ)) : ℝ) : ℂ) * g m -
    ((lam : ℂ) / 2) *
      (Complex.exp (-Complex.I * ((k : ℂ) / 2)) * g (m - 1) +
        Complex.exp (Complex.I * ((k : ℂ) / 2)) * g (m + 1))

/-- Modified Fourier transformation connecting dual space $m \in [-N, N]$ to real space $z$
(Eq. `eq:app_fourier`):
$$\psi_z = \frac{1}{\sqrt{L}} e^{i\gamma z}
  \sum_{m = -N}^{N} g_m e^{2\pi i m \beta z} i^m e^{i m k / 2}.$$ -/
@[expose] noncomputable def modifiedFourier (L gamma beta k : ℝ) (N : ℕ)
    (g : ℤ → ℂ) (z : ℤ) : ℂ :=
  ((Real.sqrt L)⁻¹ : ℂ) * Complex.exp (Complex.I * (gamma : ℂ) * (z : ℂ)) *
    ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      g m *
        Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) * (z : ℂ)) *
        (Complex.I ^ m) *
        Complex.exp (Complex.I * (m : ℂ) * ((k : ℂ) / 2))

private lemma complex_sin_two_pi_mul (x : ℝ) :
    ((Real.sin x : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ))) /
        (2 * Complex.I) := by
  rw [Complex.ofReal_sin x, Complex.sin]
  have h1 : -(x : ℂ) * Complex.I = -Complex.I * (x : ℂ) := by ring
  have h2 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := by ring
  rw [h1, h2]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  rw [Complex.I_sq]
  ring

private lemma sum_Icc_shift_add_one (N : ℕ) (f : ℤ → ℂ)
    (hlo : f (-(N : ℤ)) = 0) (hhi : f ((N : ℤ) + 1) = 0) :
    (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m + 1)) =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m := by
  have h1 :
      (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m + 1)) =
        ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) + 1), f m := by
    refine Finset.sum_nbij (fun m => m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨ha, hb⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m₁ _ m₂ _ h
      exact add_right_cancel h
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨ha, hb⟩
      exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, sub_add_cancel m 1⟩
    · intro _ _
      rfl
  rw [h1]
  have htop :
      Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) + 1) =
        insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ) + 1) (N : ℤ)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hbot :
      Finset.Icc (-(N : ℤ)) (N : ℤ) =
        insert (-(N : ℤ)) (Finset.Icc (-(N : ℤ) + 1) (N : ℤ)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot_top : ((N : ℤ) + 1) ∉ Finset.Icc (-(N : ℤ) + 1) (N : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  have hnot_bot : (-(N : ℤ)) ∉ Finset.Icc (-(N : ℤ) + 1) (N : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  rw [htop, hbot, Finset.sum_insert hnot_top, Finset.sum_insert hnot_bot, hhi, hlo, zero_add]

private lemma sum_Icc_shift_sub_one (N : ℕ) (f : ℤ → ℂ)
    (hlo : f (-(N : ℤ) - 1) = 0) (hhi : f (N : ℤ) = 0) :
    (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m - 1)) =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m := by
  have h1 :
      (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (m - 1)) =
        ∑ m ∈ Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) - 1), f m := by
    refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨ha, hb⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m₁ _ m₂ _ h
      exact sub_left_inj.mp h
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨ha, hb⟩
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, add_sub_cancel_right m 1⟩
    · intro _ _
      rfl
  rw [h1]
  have hbot :
      Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) - 1) =
        insert (-(N : ℤ) - 1) (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have htop :
      Finset.Icc (-(N : ℤ)) (N : ℤ) =
        insert (N : ℤ) (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot_bot : (-(N : ℤ) - 1) ∉ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hnot_top : (N : ℤ) ∉ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hbot, htop, Finset.sum_insert hnot_bot, Finset.sum_insert hnot_top, hlo, hhi, zero_add]

/-- Exact Aubry–André duality theorem (Appendix B, Eqs. `(B1)`–`(B4)`): for any dual profile
$g : \mathbb{Z} \to \mathbb{C}$ supported in the interior of $[-N, N]$ (vanishing on
$\{-N-1, -N, N, N+1\}$) and phase condition $\gamma + k/2 = \pi/2$, applying the $(1, 1)$
Aubry–André Bloch operator at momentum $k$ to the modified Fourier transform of $g$ yields
the modified Fourier transform of the dual operator with $\lambda$ and $4\cos(k/2)$ swapped. -/
theorem aaBloch11Op_modifiedFourier (L lam beta gamma k : ℝ) (N : ℕ) (g : ℤ → ℂ)
    (hg_lo1 : g (-(N : ℤ) - 1) = 0) (hg_lo : g (-(N : ℤ)) = 0)
    (hg_hi : g (N : ℤ) = 0) (hg_hi1 : g ((N : ℤ) + 1) = 0)
    (hphase : gamma + k / 2 = Real.pi / 2) (z : ℤ) :
    aaBloch11Op lam beta k (modifiedFourier L gamma beta k N g) z =
      modifiedFourier L gamma beta k N (aaDual11Op lam beta k g) z := by
  let E : ℤ → ℂ := fun m =>
    Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) * (z : ℂ)) *
      (Complex.I ^ m) * Complex.exp (Complex.I * (m : ℂ) * ((k : ℂ) / 2))
  let pre : ℂ := ((Real.sqrt L)⁻¹ : ℂ) * Complex.exp (Complex.I * (gamma : ℂ) * (z : ℂ))
  have hE_add : ∀ m : ℤ,
      E (m + 1) =
        E m * Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ)) *
          Complex.I * Complex.exp (Complex.I * ((k : ℂ) / 2)) := by
    intro m
    dsimp only [E]
    have h1 :
        Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (((m + 1 : ℤ) : ℂ)) * (z : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) * (z : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : (Complex.I ^ (m + 1)) = (Complex.I ^ m) * Complex.I := by
      rw [_root_.zpow_add₀ Complex.I_ne_zero, _root_.zpow_one]
    have h3 :
        Complex.exp (Complex.I * (((m + 1 : ℤ) : ℂ)) * ((k : ℂ) / 2)) =
          Complex.exp (Complex.I * (m : ℂ) * ((k : ℂ) / 2)) *
            Complex.exp (Complex.I * ((k : ℂ) / 2)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2, h3]
    ring
  have hE_sub : ∀ m : ℤ,
      E (m - 1) =
        E m * Complex.exp (-(2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ))) *
          (-Complex.I) * Complex.exp (-Complex.I * ((k : ℂ) / 2)) := by
    intro m
    dsimp only [E]
    have h1 :
        Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (((m - 1 : ℤ) : ℂ)) * (z : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) * (z : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : (Complex.I ^ (m - 1)) = (Complex.I ^ m) * (-Complex.I) := by
      rw [sub_eq_add_neg, _root_.zpow_add₀ Complex.I_ne_zero, _root_.zpow_neg, _root_.zpow_one,
        Complex.inv_I]
    have h3 :
        Complex.exp (Complex.I * (((m - 1 : ℤ) : ℂ)) * ((k : ℂ) / 2)) =
          Complex.exp (Complex.I * (m : ℂ) * ((k : ℂ) / 2)) *
            Complex.exp (-Complex.I * ((k : ℂ) / 2)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2, h3]
    ring
  have hpot :
      ((lam * Real.sin (2 * Real.pi * beta * (z : ℝ)) : ℝ) : ℂ) *
        (pre * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m * E m) =
      pre * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (-((lam : ℂ) / 2) *
          (Complex.exp (-Complex.I * ((k : ℂ) / 2)) * g (m - 1) +
            Complex.exp (Complex.I * ((k : ℂ) / 2)) * g (m + 1))) * E m := by
    rw [ofReal_mul, complex_sin_two_pi_mul]
    have hexp_pos :
        Complex.exp (Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ)) *
          (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m * E m) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (-Complex.I * Complex.exp (-Complex.I * ((k : ℂ) / 2)) * g (m - 1)) * E m := by
      have hshift_rhs := sum_Icc_shift_add_one N
        (fun m => (-Complex.I * Complex.exp (-Complex.I * ((k : ℂ) / 2)) * g (m - 1)) * E m)
        (by simp [hg_lo1])
        (by
          have hN : (N : ℤ) + 1 - 1 = (N : ℤ) := add_sub_cancel_right (N : ℤ) 1
          simp [hN, hg_hi])
      rw [← hshift_rhs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hE_add m]
      have harg :
          Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ) := by
        push_cast; ring
      rw [harg]
      have hII : Complex.I * (-Complex.I) = 1 := by
        rw [mul_neg, Complex.I_mul_I, neg_neg]
      have hexpk :
          Complex.exp (Complex.I * ((k : ℂ) / 2)) *
            Complex.exp (-Complex.I * ((k : ℂ) / 2)) = 1 := by
        have hzero : Complex.I * ((k : ℂ) / 2) + -Complex.I * ((k : ℂ) / 2) = 0 := by ring
        rw [← Complex.exp_add, hzero, Complex.exp_zero]
      have hgm : g (m + 1 - 1) = g m := by rw [add_sub_cancel_right]
      calc
        Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ)) * (g m * E m) =
            (g m * E m * Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ))) *
              ((Complex.I * (-Complex.I)) *
                (Complex.exp (Complex.I * ((k : ℂ) / 2)) *
                  Complex.exp (-Complex.I * ((k : ℂ) / 2)))) := by
          rw [hII, hexpk, mul_one, mul_one]; ring
        _ = (-Complex.I * Complex.exp (-Complex.I * ((k : ℂ) / 2)) * g m) *
              (E m * Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ)) *
                Complex.I * Complex.exp (Complex.I * ((k : ℂ) / 2))) := by ring
        _ = (-Complex.I * Complex.exp (-Complex.I * ((k : ℂ) / 2)) * g (m + 1 - 1)) *
              (E m * Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ)) *
                Complex.I * Complex.exp (Complex.I * ((k : ℂ) / 2))) := by rw [hgm]
    have hexp_neg :
        Complex.exp (-Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ)) *
          (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m * E m) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (Complex.I * Complex.exp (Complex.I * ((k : ℂ) / 2)) * g (m + 1)) * E m := by
      have hshift_rhs := sum_Icc_shift_sub_one N
        (fun m => (Complex.I * Complex.exp (Complex.I * ((k : ℂ) / 2)) * g (m + 1)) * E m)
        (by
          have hN : -(N : ℤ) - 1 + 1 = -(N : ℤ) := sub_add_cancel (-(N : ℤ)) 1
          simp [hN, hg_lo])
        (by simp [hg_hi1])
      rw [← hshift_rhs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hE_sub m]
      have harg :
          -Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ) =
            -(2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ)) := by
        push_cast; ring
      rw [harg]
      have hII : (-Complex.I) * Complex.I = 1 := by
        rw [neg_mul, Complex.I_mul_I, neg_neg]
      have hexpk :
          Complex.exp (-Complex.I * ((k : ℂ) / 2)) *
            Complex.exp (Complex.I * ((k : ℂ) / 2)) = 1 := by
        have hzero : -Complex.I * ((k : ℂ) / 2) + Complex.I * ((k : ℂ) / 2) = 0 := by ring
        rw [← Complex.exp_add, hzero, Complex.exp_zero]
      have hgm : g (m - 1 + 1) = g m := by rw [sub_add_cancel]
      calc
        Complex.exp (-(2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ))) * (g m * E m) =
            (g m * E m * Complex.exp (-(2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ)))) *
              (((-Complex.I) * Complex.I) *
                (Complex.exp (-Complex.I * ((k : ℂ) / 2)) *
                  Complex.exp (Complex.I * ((k : ℂ) / 2)))) := by
          rw [hII, hexpk, mul_one, mul_one]; ring
        _ = (Complex.I * Complex.exp (Complex.I * ((k : ℂ) / 2)) * g m) *
              (E m * Complex.exp (-(2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ))) *
                (-Complex.I) * Complex.exp (-Complex.I * ((k : ℂ) / 2))) := by ring
        _ = (Complex.I * Complex.exp (Complex.I * ((k : ℂ) / 2)) * g (m - 1 + 1)) *
              (E m * Complex.exp (-(2 * Real.pi * Complex.I * (beta : ℂ) * (z : ℂ))) *
                (-Complex.I) * Complex.exp (-Complex.I * ((k : ℂ) / 2))) := by rw [hgm]
    have hdiff :
        ((Complex.exp (Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ)) -
            Complex.exp (-Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ))) /
          (2 * Complex.I)) *
          (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m * E m) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (-(1 / 2 : ℂ) *
            (Complex.exp (-Complex.I * ((k : ℂ) / 2)) * g (m - 1) +
              Complex.exp (Complex.I * ((k : ℂ) / 2)) * g (m + 1))) * E m := by
      have hsub1 :
          ((Complex.exp (Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ)) -
              Complex.exp (-Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ))) /
            (2 * Complex.I)) *
            (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m * E m) =
          (Complex.exp (Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ)) *
              (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m * E m) -
            Complex.exp (-Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ)) *
              (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m * E m)) / (2 * Complex.I) := by
        ring
      rw [hsub1, hexp_pos, hexp_neg, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hI : (2 * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      field_simp [hI]
      ring
    calc
      (lam : ℂ) *
          ((Complex.exp (Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ)) -
              Complex.exp (-Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ))) /
            (2 * Complex.I)) *
          (pre * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m * E m) =
        pre * ((lam : ℂ) *
          (((Complex.exp (Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ)) -
              Complex.exp (-Complex.I * ((2 * Real.pi * beta * (z : ℝ) : ℝ) : ℂ))) /
            (2 * Complex.I)) *
            (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m * E m))) := by ring
      _ = pre * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (-((lam : ℂ) / 2) *
              (Complex.exp (-Complex.I * ((k : ℂ) / 2)) * g (m - 1) +
                Complex.exp (Complex.I * ((k : ℂ) / 2)) * g (m + 1))) * E m := by
        rw [hdiff, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
  have hhop :
      2 * (Real.cos (k / 2) : ℂ) *
        (Complex.exp (Complex.I * ((k : ℂ) / 2)) *
            modifiedFourier L gamma beta k N g (z + 1) +
          Complex.exp (-Complex.I * ((k : ℂ) / 2)) *
            modifiedFourier L gamma beta k N g (z - 1)) =
      pre * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (-((4 * Real.cos (k / 2) * Real.sin (2 * Real.pi * beta * (m : ℝ)) : ℝ) : ℂ) * g m) *
          E m := by
    have hshift_z : ∀ m : ℤ,
        Complex.exp (Complex.I * ((k : ℂ) / 2)) *
            (Complex.exp (Complex.I * (gamma : ℂ) * (((z + 1 : ℤ) : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) * (((z + 1 : ℤ) : ℂ)))) +
          Complex.exp (-Complex.I * ((k : ℂ) / 2)) *
            (Complex.exp (Complex.I * (gamma : ℂ) * (((z - 1 : ℤ) : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) * (((z - 1 : ℤ) : ℂ)))) =
        (Complex.exp (Complex.I * (gamma : ℂ) * (z : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) * (z : ℂ))) *
          (-2 * ((Real.sin (2 * Real.pi * beta * (m : ℝ)) : ℝ) : ℂ)) := by
      intro m
      have hp : ((gamma : ℂ) + (k : ℂ) / 2) = (Real.pi : ℂ) / 2 := by
        exact_mod_cast hphase
      have harg_plus :
          Complex.I * ((k : ℂ) / 2) +
            Complex.I * (gamma : ℂ) * (((z + 1 : ℤ) : ℂ)) +
            2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) * (((z + 1 : ℤ) : ℂ)) =
          (Complex.I * (gamma : ℂ) * (z : ℂ) +
              2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) * (z : ℂ)) +
            (Complex.I * ((2 * Real.pi * beta * (m : ℝ) : ℝ) : ℂ) +
              Complex.I * ((Real.pi : ℂ) / 2)) := by
        push_cast
        linear_combination Complex.I * hp
      have harg_minus :
          -Complex.I * ((k : ℂ) / 2) +
            Complex.I * (gamma : ℂ) * (((z - 1 : ℤ) : ℂ)) +
            2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) * (((z - 1 : ℤ) : ℂ)) =
          (Complex.I * (gamma : ℂ) * (z : ℂ) +
              2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) * (z : ℂ)) +
            (-Complex.I * ((2 * Real.pi * beta * (m : ℝ) : ℝ) : ℂ) -
              Complex.I * ((Real.pi : ℂ) / 2)) := by
        push_cast
        linear_combination -Complex.I * hp
      have hexp_half_pi : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
        rw [mul_comm, Complex.exp_pi_div_two_mul_I]
      rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, harg_plus,
        ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, harg_minus]
      simp only [Complex.exp_add, Complex.exp_sub, hexp_half_pi, complex_sin_two_pi_mul]
      have hI : (2 * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      field_simp [hI]
      rw [Complex.I_sq]
      ring
    simp only [modifiedFourier]
    have hcombine :
        Complex.exp (Complex.I * ((k : ℂ) / 2)) *
            (((Real.sqrt L)⁻¹ : ℂ) *
              Complex.exp (Complex.I * (gamma : ℂ) * (((z + 1 : ℤ) : ℂ))) *
              ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                g m *
                  Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) *
                    (((z + 1 : ℤ) : ℂ))) *
                  (Complex.I ^ m) * Complex.exp (Complex.I * (m : ℂ) * ((k : ℂ) / 2))) +
          Complex.exp (-Complex.I * ((k : ℂ) / 2)) *
            (((Real.sqrt L)⁻¹ : ℂ) *
              Complex.exp (Complex.I * (gamma : ℂ) * (((z - 1 : ℤ) : ℂ))) *
              ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                g m *
                  Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) *
                    (((z - 1 : ℤ) : ℂ))) *
                  (Complex.I ^ m) * Complex.exp (Complex.I * (m : ℂ) * ((k : ℂ) / 2))) =
        ((Real.sqrt L)⁻¹ : ℂ) *
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            g m * (Complex.I ^ m) * Complex.exp (Complex.I * (m : ℂ) * ((k : ℂ) / 2)) *
              (Complex.exp (Complex.I * ((k : ℂ) / 2)) *
                  (Complex.exp (Complex.I * (gamma : ℂ) * (((z + 1 : ℤ) : ℂ))) *
                    Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) *
                      (((z + 1 : ℤ) : ℂ)))) +
                Complex.exp (-Complex.I * ((k : ℂ) / 2)) *
                  (Complex.exp (Complex.I * (gamma : ℂ) * (((z - 1 : ℤ) : ℂ))) *
                    Complex.exp (2 * Real.pi * Complex.I * (beta : ℂ) * (m : ℂ) *
                      (((z - 1 : ℤ) : ℂ))))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hcombine]
    simp_rw [hshift_z]
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [pre, E]
    push_cast
    ring
  have hpot' :
      ((lam * Real.sin (2 * Real.pi * beta * (z : ℝ)) : ℝ) : ℂ) *
        modifiedFourier L gamma beta k N g z =
      pre * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (-((lam : ℂ) / 2) *
          (Complex.exp (-Complex.I * ((k : ℂ) / 2)) * g (m - 1) +
            Complex.exp (Complex.I * ((k : ℂ) / 2)) * g (m + 1))) * E m := by
    dsimp only [modifiedFourier, pre, E]
    simp only [mul_assoc]
    dsimp only [pre, E] at hpot
    simp only [mul_assoc] at hpot
    exact hpot
  simp only [aaBloch11Op]
  rw [hpot', hhop, ← mul_sub]
  simp only [aaDual11Op, modifiedFourier, pre, E, mul_assoc]
  congr 2
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Critical mobility-edge curve (Eqs. `eq:app_aa_trans` and `eq:app_kc`): for
$0 \le \lambda \le 4$, setting $k_c = 2 \arccos(\lambda / 4)$ yields $0 \le k_c \le \pi$ and
$4 \cos(k_c / 2) = \lambda$. -/
theorem aa_mobility_edge_momentum {lam : ℝ} (hlo : 0 ≤ lam) (hhi : lam ≤ 4) :
    let kc := 2 * Real.arccos (lam / 4)
    0 ≤ kc ∧ kc ≤ Real.pi ∧ 4 * Real.cos (kc / 2) = lam := by
  dsimp only
  have hdiv_lo : -1 ≤ lam / 4 := by linarith
  have hdiv_hi : lam / 4 ≤ 1 := by linarith
  have hhalf : (2 * Real.arccos (lam / 4)) / 2 = Real.arccos (lam / 4) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have := Real.arccos_nonneg (lam / 4)
    linarith
  · have hpos : 0 ≤ lam / 4 := by linarith
    have := Real.arccos_le_pi_div_two.mpr hpos
    linarith
  · rw [hhalf, Real.cos_arccos hdiv_lo hdiv_hi]
    ring

/-- Counterexample witnessing the missing $2\pi$ factor in Eq. `(B1)` (`eq:eigen_2d_AA`) of the
source preprint: for $\beta = 1$, $\lambda = 1$, and $z = 1$,
$\lambda \sin(\beta z) = \sin(1) \neq 0$, whereas the Aubry–André potential Eq. `(15)`
(`eq:1D_sin_aa`) gives $\lambda \sin(2\pi \beta z) = \sin(2\pi) = 0$. -/
theorem eq_eigen_2d_AA_missing_two_pi_counterexample :
    (1 : ℝ) * Real.sin ((1 : ℝ) * ((1 : ℤ) : ℝ)) ≠ aaPotential 1 1 1 := by
  simp only [aaPotential, Int.cast_one, mul_one, one_mul, Real.sin_two_pi]
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hpos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one hpi
  linarith

end

end Papers.arxiv_2409_11336
