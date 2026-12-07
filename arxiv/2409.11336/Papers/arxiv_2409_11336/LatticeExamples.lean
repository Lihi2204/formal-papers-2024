module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Mallick, Alexei Andreanov, "Flat
   bands in tight-binding lattices with anisotropic potentials", arXiv:2409.11336 (v2),
   https://arxiv.org/abs/2409.11336, DOI: https://doi.org/10.1103/PhysRevB.111.014201. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2409_11336.AntiPTFlatBand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Square-Lattice Realizations and Triangular-Lattice Impossibility

Formalizes the concrete 2D lattice constructions and no-go examples:
1. Nearest-neighbor square lattice with diagonal potential direction $(1, 1)$ (`frameSquare11`),
   explicit Bloch Hamiltonian $\mathcal{H}_{1,1}(k)$, flat band at $E = 0$, and vanishing
   hopping / purely diagonal localization at $k = \pm \pi$.
2. Nearest-neighbor square lattice with tilted potential direction $(3, 1)$ (`frameSquare31`),
   explicit Bloch Hamiltonian $\mathcal{H}_{3,1}(k)$, and flat band at $E = 0$.
3. Failure of the odd-$l_z$ anti-$\mathcal{PT}$ hopping condition for $(1, 1)$ with diagonal
   next-nearest-neighbor hoppings and for $(2, 1)$ with nearest-neighbor hoppings.
4. No-go theorem for the triangular lattice with nearest-neighbor hoppings: no direction
   $(\alpha_1, \alpha_2) \in \mathbb{Z}^2$ yields simultaneously odd longitudinal hopping steps.

## Main declarations

* `Papers.arxiv_2409_11336.squareNNHopping`: Unit nearest-neighbor hopping on $\mathbb{Z}^2$.
* `Papers.arxiv_2409_11336.blochMatrix11_apply`: Explicit formula for
  $\mathcal{H}_{1,1}(k)$.
* `Papers.arxiv_2409_11336.flatBand_square_11`: Exact $E = 0$ flat band for
  $\mathcal{H}_{1,1}(k)$.
* `Papers.arxiv_2409_11336.blochMatrix11_at_pi_diagonal`,
  `Papers.arxiv_2409_11336.blochMatrix11_at_neg_pi_diagonal`: Vanishing hopping and diagonal
  spectrum of $\mathcal{H}_{1,1}(\pm \pi)$.
* `Papers.arxiv_2409_11336.blochMatrix31_apply`: Explicit formula for
  $\mathcal{H}_{3,1}(k)$.
* `Papers.arxiv_2409_11336.flatBand_square_31`: Exact $E = 0$ flat band for
  $\mathcal{H}_{3,1}(k)$.
* `Papers.arxiv_2409_11336.square_11_diagonal_hopping_even`,
  `Papers.arxiv_2409_11336.square_21_nn_hopping_even`: Square-lattice counterexamples where
  even longitudinal steps $l_z = \pm 2$ violate anti-$\mathcal{PT}$ symmetry.
* `Papers.arxiv_2409_11336.triangular_no_antiPT_direction`: Impossibility of odd-step
  nearest-neighbor hoppings on the 2D triangular lattice for any direction $(\alpha_1, \alpha_2)$.

## Source correspondence

* Section III.A (`sec:tilted_square`), Eqs. `(7)`–`(13)` (`eq:2D_(1_1)`,
  `eq:coordinate_def_11`, `eq:2D_(1_1)_eta`, `eq:2D_(1_1)_k`, `eq:coordinate_def_31`,
  `eq:2D_(3_1)_k`, `eq:(3_1)_ham_square_k`) in
  `aa_fb_2_Jan_2025.tex` (`arXiv:2409.11336v2`).
* Appendix A (`app:general_lattice`), items `(i)`–`(ii)` (lines 621–625), and
  Appendix A.1 (`app:triangular`), Eqs. `(A6)`–`(A8)` (`eq:triang_ham`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_11336

open Complex Finset Matrix

public section

/-- The four nearest-neighbor hopping vectors $\{(\pm 1, 0), (0, \pm 1)\}$ on $\mathbb{Z}^2$. -/
@[expose] def squareNNVectors : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}

/-- Unit nearest-neighbor hopping amplitude $t(\vec{l}) = 1$ for
$\vec{l} \in \{(\pm 1, 0), (0, \pm 1)\}$ and $0$ otherwise. -/
@[expose] noncomputable def squareNNHopping : (Fin 2 → ℤ) →₀ ℂ :=
  Finsupp.onFinset squareNNVectors
    (fun l => if l ∈ squareNNVectors then 1 else 0)
    (fun l hl => by
      by_cases h : l ∈ squareNNVectors
      · exact h
      · simp [h] at hl)

@[simp]
lemma squareNNHopping_support : squareNNHopping.support = squareNNVectors := by
  ext l
  simp [squareNNHopping, Finsupp.mem_support_iff]

lemma squareNNHopping_apply (l : Fin 2 → ℤ) :
    squareNNHopping l = if l ∈ squareNNVectors then 1 else 0 := rfl

private lemma neg_mem_squareNNVectors_iff (l : Fin 2 → ℤ) :
    -l ∈ squareNNVectors ↔ l ∈ squareNNVectors := by
  have h1 : -(![1, 0] : Fin 2 → ℤ) = ![-1, 0] := by
    ext i; fin_cases i <;> rfl
  have h2 : -(![-1, 0] : Fin 2 → ℤ) = ![1, 0] := by
    ext i; fin_cases i <;> rfl
  have h3 : -(![0, 1] : Fin 2 → ℤ) = ![0, -1] := by
    ext i; fin_cases i <;> rfl
  have h4 : -(![0, -1] : Fin 2 → ℤ) = ![0, 1] := by
    ext i; fin_cases i <;> rfl
  simp only [squareNNVectors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · have : l = ![-1, 0] := by simpa [h1] using congr_arg Neg.neg h
      simp [this]
    · have : l = ![1, 0] := by simpa [h2] using congr_arg Neg.neg h
      simp [this]
    · have : l = ![0, -1] := by simpa [h3] using congr_arg Neg.neg h
      simp [this]
    · have : l = ![0, 1] := by simpa [h4] using congr_arg Neg.neg h
      simp [this]
  · rintro (rfl | rfl | rfl | rfl)
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp [h4]

/-- Nearest-neighbor square-lattice hopping is Hermitian ($[t(-\vec{l})]^* = t(\vec{l})$). -/
theorem squareNNHopping_isHermitian : IsHermitianHopping squareNNHopping := by
  intro l
  simp only [squareNNHopping_apply, neg_mem_squareNNVectors_iff]
  split_ifs <;> simp

/-- For the $(1, 1)$ diagonal direction, all nearest-neighbor steps satisfy $l_z \in \{\pm 1\}$
(odd), so anti-$\mathcal{PT}$ hopping holds. -/
theorem squareNNHopping_isAntiPT_11 : IsAntiPTHopping ![1, 1] squareNNHopping := by
  rw [isAntiPTHopping_iff_odd_step squareNNHopping_isHermitian, squareNNHopping_support]
  intro l hl
  simp only [squareNNVectors, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · refine ⟨0, ?_⟩; simp [zCoord_def, Fin.sum_univ_two]
  · refine ⟨-1, ?_⟩; simp [zCoord_def, Fin.sum_univ_two]
  · refine ⟨0, ?_⟩; simp [zCoord_def, Fin.sum_univ_two]
  · refine ⟨-1, ?_⟩; simp [zCoord_def, Fin.sum_univ_two]

private lemma sum_squareNNVectors (f : (Fin 2 → ℤ) → ℂ) :
    (∑ l ∈ squareNNVectors, f l) =
      f ![1, 0] + f ![-1, 0] + f ![0, 1] + f ![0, -1] := by
  have h1 : (![1, 0] : Fin 2 → ℤ) ∉ ({![-1, 0], ![0, 1], ![0, -1]} : Finset (Fin 2 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · have := congr_fun h 0; simp at this
    · have := congr_fun h 0; simp at this
    · have := congr_fun h 1; simp at this
  have h2 : (![-1, 0] : Fin 2 → ℤ) ∉ ({![0, 1], ![0, -1]} : Finset (Fin 2 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · have := congr_fun h 0; simp at this
    · have := congr_fun h 1; simp at this
  have h3 : (![0, 1] : Fin 2 → ℤ) ∉ ({![0, -1]} : Finset (Fin 2 → ℤ)) := by
    simp only [Finset.mem_singleton]
    intro h; have := congr_fun h 1; simp at this
  simp only [squareNNVectors]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton]
  ring

private lemma blochMatrix_two_squareNN {α : Fin 2 → ℤ} (F : UnimodularFrame 2 α)
    (V : ℤ → ℝ) (M : ℕ) (k : ℝ) (z z' : SlabIndex M) :
    blochMatrix F V squareNNHopping M (fun _ => k) z z' =
      (if z = z' then (V z.1 : ℂ) else 0) -
        ((if zCoord α ![1, 0] = z'.1 - z.1 then
            Complex.exp (Complex.I * ((k : ℂ) * (F.eta ![1, 0] 0 : ℤ))) else 0) +
          (if zCoord α ![-1, 0] = z'.1 - z.1 then
            Complex.exp (Complex.I * ((k : ℂ) * (F.eta ![-1, 0] 0 : ℤ))) else 0) +
          (if zCoord α ![0, 1] = z'.1 - z.1 then
            Complex.exp (Complex.I * ((k : ℂ) * (F.eta ![0, 1] 0 : ℤ))) else 0) +
          (if zCoord α ![0, -1] = z'.1 - z.1 then
            Complex.exp (Complex.I * ((k : ℂ) * (F.eta ![0, -1] 0 : ℤ))) else 0)) := by
  rw [blochMatrix_apply]
  congr 1
  rw [Finset.sum_filter, squareNNHopping_support, sum_squareNNVectors]
  have ht10 : squareNNHopping ![1, 0] = 1 := by simp [squareNNHopping_apply, squareNNVectors]
  have htm10 : squareNNHopping ![-1, 0] = 1 := by simp [squareNNHopping_apply, squareNNVectors]
  have ht01 : squareNNHopping ![0, 1] = 1 := by simp [squareNNHopping_apply, squareNNVectors]
  have ht0m1 : squareNNHopping ![0, -1] = 1 := by simp [squareNNHopping_apply, squareNNVectors]
  have hsum1 : ∀ l : Fin 2 → ℤ,
      (∑ j : Fin (2 - 1), (k : ℂ) * (F.eta l j : ℤ)) = (k : ℂ) * (F.eta l 0 : ℤ) := by
    intro l
    exact Fin.sum_univ_one _
  simp only [ht10, htm10, ht01, ht0m1, hsum1, one_mul]

/-- Explicit entry formula for the $(1, 1)$ square-lattice Bloch Hamiltonian $\mathcal{H}_{1,1}(k)$
(Eq. `eq:2D_(1_1)_k`):
$$\mathcal{H}_{1,1}(k)_{z, z'} = V(z)\delta_{z, z'}
  - (1 + e^{i k})\delta_{z', z + 1} - (1 + e^{-i k})\delta_{z', z - 1}.$$ -/
theorem blochMatrix11_apply (V : ℤ → ℝ) (M : ℕ) (k : ℝ) (z z' : SlabIndex M) :
    blochMatrix frameSquare11 V squareNNHopping M (fun _ => k) z z' =
      (if z = z' then (V z.1 : ℂ) else 0) -
        ((if z'.1 - z.1 = 1 then 1 + Complex.exp (Complex.I * k) else 0) +
          (if z'.1 - z.1 = -1 then 1 + Complex.exp (-Complex.I * k) else 0)) := by
  rw [blochMatrix_two_squareNN]
  congr 1
  have hz10 : zCoord ![1, 1] ![1, 0] = 1 := by simp [zCoord_def, Fin.sum_univ_two]
  have hzm10 : zCoord ![1, 1] ![-1, 0] = -1 := by simp [zCoord_def, Fin.sum_univ_two]
  have hz01 : zCoord ![1, 1] ![0, 1] = 1 := by simp [zCoord_def, Fin.sum_univ_two]
  have hz0m1 : zCoord ![1, 1] ![0, -1] = -1 := by simp [zCoord_def, Fin.sum_univ_two]
  have he10 : (frameSquare11.eta ![1, 0] 0 : ℤ) = 0 := rfl
  have hem10 : (frameSquare11.eta ![-1, 0] 0 : ℤ) = 0 := rfl
  have he01 : (frameSquare11.eta ![0, 1] 0 : ℤ) = 1 := rfl
  have he0m1 : (frameSquare11.eta ![0, -1] 0 : ℤ) = -1 := rfl
  rw [hz10, hzm10, hz01, hz0m1, he10, hem10, he01, he0m1]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, Complex.exp_zero,
    mul_one, mul_neg]
  set d := z'.1 - z.1
  by_cases h1 : d = 1
  · rw [h1]
    norm_num
  · by_cases hm1 : d = -1
    · rw [hm1]
      norm_num
    · have h1' : (1 : ℤ) ≠ d := Ne.symm h1
      have hm1' : (-1 : ℤ) ≠ d := Ne.symm hm1
      simp only [h1, hm1, h1', hm1', ↓reduceIte, add_zero]

/-- Existence of an exact $E(k) = 0$ flat band for the $(1, 1)$ square-lattice model for every
odd real potential $V$, odd slab size $2M + 1$, and momentum $k \in \mathbb{R}$. -/
theorem flatBand_square_11 {V : ℤ → ℝ} (hV : IsOddPotential V) (M : ℕ) (k : ℝ) :
    ∃ ψ : SlabIndex M → ℂ, ψ ≠ 0 ∧
      (blochMatrix frameSquare11 V squareNNHopping M (fun _ => k)) *ᵥ ψ = 0 :=
  exists_zero_mode_blochMatrix frameSquare11 squareNNHopping_isHermitian hV
    squareNNHopping_isAntiPT_11 M (fun _ => k)

/-- At $k = \pi$, the hopping amplitude $1 + e^{\pm i \pi} = 0$ vanishes identically in
$\mathcal{H}_{1,1}(\pi)$, rendering the Hamiltonian purely diagonal in $z$ with compactly
localized single-site eigenstates. -/
theorem blochMatrix11_at_pi_diagonal (V : ℤ → ℝ) (M : ℕ) (z z' : SlabIndex M) :
    blochMatrix frameSquare11 V squareNNHopping M (fun _ => Real.pi) z z' =
      if z = z' then (V z.1 : ℂ) else 0 := by
  rw [blochMatrix11_apply]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hnpi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    have hneg : -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) := by ring
    rw [hneg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hpi, hnpi]
  simp

/-- At $k = -\pi$, the hopping amplitude $1 + e^{\mp i \pi} = 0$ likewise vanishes identically
in $\mathcal{H}_{1,1}(-\pi)$. -/
theorem blochMatrix11_at_neg_pi_diagonal (V : ℤ → ℝ) (M : ℕ) (z z' : SlabIndex M) :
    blochMatrix frameSquare11 V squareNNHopping M (fun _ => -Real.pi) z z' =
      if z = z' then (V z.1 : ℂ) else 0 := by
  rw [blochMatrix11_apply]
  have hpi : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    have hneg : Complex.I * ((-Real.pi : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hneg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hnpi : Complex.exp (-Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    have hpos : -Complex.I * ((-Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [hpos, Complex.exp_pi_mul_I]
  rw [hpi, hnpi]
  simp

/-- For the $(3, 1)$ tilted direction, all nearest-neighbor steps satisfy
$l_z \in \{\pm 1, \pm 3\}$ (odd), so anti-$\mathcal{PT}$ hopping holds. -/
theorem squareNNHopping_isAntiPT_31 : IsAntiPTHopping ![3, 1] squareNNHopping := by
  rw [isAntiPTHopping_iff_odd_step squareNNHopping_isHermitian, squareNNHopping_support]
  intro l hl
  simp only [squareNNVectors, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · refine ⟨1, ?_⟩; simp [zCoord_def, Fin.sum_univ_two]
  · refine ⟨-2, ?_⟩; simp [zCoord_def, Fin.sum_univ_two]
  · refine ⟨0, ?_⟩; simp [zCoord_def, Fin.sum_univ_two]
  · refine ⟨-1, ?_⟩; simp [zCoord_def, Fin.sum_univ_two]

/-- Explicit entry formula for the $(3, 1)$ tilted square-lattice Bloch Hamiltonian
$\mathcal{H}_{3,1}(k)$ (Eq. `eq:(3_1)_ham_square_k`):
$$\mathcal{H}_{3,1}(k)_{z, z'} = V(z)\delta_{z, z'}
  - e^{i k}\delta_{z', z + 3} - e^{-i k}\delta_{z', z - 3}
  - \delta_{z', z + 1} - \delta_{z', z - 1}.$$ -/
theorem blochMatrix31_apply (V : ℤ → ℝ) (M : ℕ) (k : ℝ) (z z' : SlabIndex M) :
    blochMatrix frameSquare31 V squareNNHopping M (fun _ => k) z z' =
      (if z = z' then (V z.1 : ℂ) else 0) -
        ((if z'.1 - z.1 = 3 then Complex.exp (Complex.I * k) else 0) +
          (if z'.1 - z.1 = -3 then Complex.exp (-Complex.I * k) else 0) +
          (if z'.1 - z.1 = 1 then 1 else 0) +
          (if z'.1 - z.1 = -1 then 1 else 0)) := by
  rw [blochMatrix_two_squareNN]
  congr 1
  have hz10 : zCoord ![3, 1] ![1, 0] = 3 := by simp [zCoord_def, Fin.sum_univ_two]
  have hzm10 : zCoord ![3, 1] ![-1, 0] = -3 := by simp [zCoord_def, Fin.sum_univ_two]
  have hz01 : zCoord ![3, 1] ![0, 1] = 1 := by simp [zCoord_def, Fin.sum_univ_two]
  have hz0m1 : zCoord ![3, 1] ![0, -1] = -1 := by simp [zCoord_def, Fin.sum_univ_two]
  have he10 : (frameSquare31.eta ![1, 0] 0 : ℤ) = 1 := rfl
  have hem10 : (frameSquare31.eta ![-1, 0] 0 : ℤ) = -1 := rfl
  have he01 : (frameSquare31.eta ![0, 1] 0 : ℤ) = 0 := rfl
  have he0m1 : (frameSquare31.eta ![0, -1] 0 : ℤ) = 0 := rfl
  rw [hz10, hzm10, hz01, hz0m1, he10, hem10, he01, he0m1]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, Complex.exp_zero,
    mul_one, mul_neg]
  set d := z'.1 - z.1
  by_cases h3 : d = 3
  · rw [h3]
    norm_num
  · by_cases hm3 : d = -3
    · rw [hm3]
      norm_num
    · by_cases h1 : d = 1
      · rw [h1]
        norm_num
      · by_cases hm1 : d = -1
        · rw [hm1]
          norm_num
        · have h3' : (3 : ℤ) ≠ d := Ne.symm h3
          have hm3' : (-3 : ℤ) ≠ d := Ne.symm hm3
          have h1' : (1 : ℤ) ≠ d := Ne.symm h1
          have hm1' : (-1 : ℤ) ≠ d := Ne.symm hm1
          simp only [h3, hm3, h1, hm1, h3', hm3', h1', hm1', ↓reduceIte, add_zero]

/-- Existence of an exact $E(k) = 0$ flat band for the $(3, 1)$ tilted square-lattice model for
every odd real potential $V$, odd slab size $2M + 1$, and momentum $k \in \mathbb{R}$. -/
theorem flatBand_square_31 {V : ℤ → ℝ} (hV : IsOddPotential V) (M : ℕ) (k : ℝ) :
    ∃ ψ : SlabIndex M → ℂ, ψ ≠ 0 ∧
      (blochMatrix frameSquare31 V squareNNHopping M (fun _ => k)) *ᵥ ψ = 0 :=
  exists_zero_mode_blochMatrix frameSquare31 squareNNHopping_isHermitian hV
    squareNNHopping_isAntiPT_31 M (fun _ => k)

/-- Counterexample `(i)` from Appendix A: on the square lattice with potential along $(1, 1)$,
a diagonal hopping $\vec{l} = (1, 1)$ yields $l_z = 2$ (even), violating the odd-step
anti-$\mathcal{PT}$ condition. -/
theorem square_11_diagonal_hopping_even :
    ¬ Odd (zCoord ![1, 1] ![1, 1]) := by
  have hz : zCoord ![1, 1] ![1, 1] = 2 := by simp [zCoord_def, Fin.sum_univ_two]
  rw [hz]
  exact Int.not_odd_iff_even.mpr ⟨1, rfl⟩

/-- Counterexample `(ii)` from Appendix A: on the square lattice with potential along $(2, 1)$,
nearest-neighbor hopping $\vec{l} = (1, 0)$ yields $l_z = 2$ (even), violating the odd-step
anti-$\mathcal{PT}$ condition. -/
theorem square_21_nn_hopping_even :
    ¬ Odd (zCoord ![2, 1] ![1, 0]) := by
  have hz : zCoord ![2, 1] ![1, 0] = 2 := by simp [zCoord_def, Fin.sum_univ_two]
  rw [hz]
  exact Int.not_odd_iff_even.mpr ⟨1, rfl⟩

/-- Nearest-neighbor hopping vectors $\{(\pm 1, 0), (0, \pm 1), (1, -1), (-1, 1)\}$ on a 2D
triangular Bravais lattice. -/
@[expose] def triangularNNVectors : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]}

/-- Impossibility theorem (Appendix A.1): on a 2D triangular lattice with nearest-neighbor
hoppings, no lattice direction $(\alpha_1, \alpha_2) \in \mathbb{Z}^2$ satisfies the odd-step
anti-$\mathcal{PT}$ hopping condition, because $\alpha_1$, $\alpha_2$, and $\alpha_1 - \alpha_2$
cannot all be odd simultaneously. -/
theorem triangular_no_antiPT_direction (α : Fin 2 → ℤ) :
    ¬ ∀ l ∈ triangularNNVectors, Odd (zCoord α l) := by
  intro hall
  have h1 : Odd (zCoord α ![1, 0]) := hall ![1, 0] (by simp [triangularNNVectors])
  have h2 : Odd (zCoord α ![0, 1]) := hall ![0, 1] (by simp [triangularNNVectors])
  have h3 : Odd (zCoord α ![1, -1]) := hall ![1, -1] (by simp [triangularNNVectors])
  have hz1 : zCoord α ![1, 0] = α 0 := by simp [zCoord_def, Fin.sum_univ_two]
  have hz2 : zCoord α ![0, 1] = α 1 := by simp [zCoord_def, Fin.sum_univ_two]
  have hz3 : zCoord α ![1, -1] = α 0 - α 1 := by
    simp [zCoord_def, Fin.sum_univ_two, sub_eq_add_neg]
  rw [hz1] at h1
  rw [hz2] at h2
  rw [hz3] at h3
  rcases h1 with ⟨k₁, hk₁⟩
  rcases h2 with ⟨k₂, hk₂⟩
  rcases h3 with ⟨k₃, hk₃⟩
  omega

end

end Papers.arxiv_2409_11336
