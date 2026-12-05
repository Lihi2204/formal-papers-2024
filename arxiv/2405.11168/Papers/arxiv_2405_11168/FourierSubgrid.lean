module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alphonse Finel, "A fast and robust discrete
   FFT-based solver for computational homogenization", arXiv:2405.11168,
   https://arxiv.org/abs/2405.11168v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11168.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subgrid Fourier Identities, Tetrahedral Symbol Factorization, and Zero Locus

Fourier-space properties of the FCC subgrid transforms and tetrahedral symbol from Finel
(`arXiv:2405.11168`, Sections 2.2–2.3):

1. Unique $\Omega$-pairing (`piMode`, `omegaPartner`, `existsUnique_add_omegaSet`) and uniqueness of
   $\underline{q}(\underline{\pi}) = (\pi,\pi,\pi)^* \in \Omega$ (`qVec_mem_omegaSet_iff`).
2. Subgrid $\Omega$-phase invariance (`exp_neg_I_omega_strain`, `exp_neg_I_omega_disp`), shift
   identities (`dispSubgridDFT_add_piMode`, `strainSubgridDFT_add_piMode`), compatibility
   (`coeffE_mul_coeffC_eq`), and constancy of the $(\pi,\pi,\pi)^*$ mode (`dispChar_piMode_eq`).
3. Subgrid Fourier strain relation (`scDFT_fluctStrain`, `strainSubgridDFT_fluctStrain`).
4. Tetrahedral symbol shift (`tetSymbol_add_omega`), trig factorization (`tetSymbol_eq_trig_*`),
   and continuous/discrete zero loci (`tetSymbol_eq_zero_iff`, `tetSymbol_qVec_eq_zero_iff`).
5. Reality/conjugation identities with exact half-voxel sign `conjSign`.

## Source correspondence

* `main.tex` (`arXiv:2405.11168`), Section `\ref{subsec:FT}`
  (lines 382–529) and Section `\ref{subsec:Equi_in_FS}` (lines 649–678).
-/

public section

namespace Papers.arxiv_2405_11168

open scoped BigOperators ComplexConjugate

/-! ### 1. Nyquist Mode `piMode`, `omegaPartner`, and Unique $\Omega$-Pairing -/

section OmegaPairing

/-- Discrete Nyquist wavevector index $(N_1/2, N_2/2, N_3/2) \in \mathrm{Cell}\,N$, corresponding
to $\underline{q} = (\pi, \pi, \pi)^*$ when each $N_i$ is even. -/
def piMode (N : Fin 3 → ℕ) : Cell N := fun i ↦ ((N i / 2 : ℕ) : ZMod (N i))

theorem piMode_def (N : Fin 3 → ℕ) :
    piMode N = fun i ↦ ((N i / 2 : ℕ) : ZMod (N i)) := by rfl
@[simp, grind =] theorem piMode_apply (N : Fin 3 → ℕ) (i : Fin 3) :
    piMode N i = ((N i / 2 : ℕ) : ZMod (N i)) := by rfl

theorem piMode_val (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (i : Fin 3) :
    (piMode N i).val = N i / 2 := by
  have := NeZero.pos (N i); rw [piMode_apply, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem piMode_add_piMode (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) : piMode N + piMode N = 0 := by
  ext i; rcases hN i with ⟨m, hm⟩; simp only [Pi.add_apply, piMode_apply, Pi.zero_apply]
  rw [show N i / 2 = m by omega, ← Nat.cast_add, ← hm, ZMod.natCast_self]

theorem two_nsmul_piMode (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) : 2 • piMode N = 0 := by
  rw [two_nsmul, piMode_add_piMode N hN]

theorem neg_piMode (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) : -piMode N = piMode N :=
  neg_eq_of_add_eq_zero_right (piMode_add_piMode N hN)

theorem piMode_ne_zero (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) :
    piMode N ≠ 0 := by
  intro h; have h0 := congrArg ZMod.val (congrFun h 0)
  rw [piMode_val] at h0; simp only [Pi.zero_apply, ZMod.val_zero] at h0
  rcases hN 0 with ⟨m, hm⟩; have := NeZero.pos (N 0); omega

private lemma qVec_apply (N : Fin 3 → ℕ) (h : Cell N) (i : Fin 3) :
    qVec N h i = 2 * Real.pi * ((h i).val : ℝ) / (N i : ℝ) :=
  congrFun (qVec_def N h) i

theorem qVec_piMode (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) :
    qVec N (piMode N) = fun _ ↦ Real.pi := by
  ext i; rw [qVec_apply, piMode_val]; rcases hN i with ⟨m, hm⟩; have := NeZero.pos (N i)
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hNreal : (N i : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : N i = 2 * m)
  rw [show N i / 2 = m by omega, hNreal]; field_simp [hmne]

theorem qVec_injective (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] : Function.Injective (qVec N) := by
  intro h₁ h₂ hq; ext i; have hi := congrFun hq i; rw [qVec_apply, qVec_apply] at hi
  have hNpos : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N i))
  exact ZMod.val_injective (N i) (Nat.cast_injective (mul_left_cancel₀
    (mul_ne_zero two_ne_zero Real.pi_ne_zero) ((div_left_inj₀ hNpos).mp hi)))

private lemma add_piMode_val (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (h : Cell N) (i : Fin 3) : ((h + piMode N) i).val =
      if (h i).val < N i / 2 then (h i).val + N i / 2 else (h i).val - N i / 2 := by
  rcases hN i with ⟨m, hm⟩; have := NeZero.pos (N i); have := ZMod.val_lt (h i)
  rw [Pi.add_apply, ZMod.val_add, piMode_val]; split_ifs with hltm
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem qVec_add_piMode (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (h : Cell N) (i : Fin 3) : qVec N (h + piMode N) i =
      if (h i).val < N i / 2 then qVec N h i + Real.pi else qVec N h i - Real.pi := by
  rcases hN i with ⟨m, hm⟩; have := NeZero.pos (N i)
  have hdiv : N i / 2 = m := by omega
  have hNreal : (N i : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : N i = 2 * m)
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [qVec_apply, qVec_apply, add_piMode_val N hN h i]; split_ifs with hltm
  · rw [Nat.cast_add, hdiv, hNreal]; field_simp [hmne]
  · rw [Nat.cast_sub (by omega), hdiv, hNreal]; field_simp [hmne]

/-- The unique vector $\underline{Q} \in \Omega$ shifting $\underline{q}(h)$ to
$\underline{q}(h + \underline{\pi})$ inside $[0, 2\pi)^3$. -/
noncomputable def omegaPartner (N : Fin 3 → ℕ) (h : Cell N) (i : Fin 3) : ℝ :=
  if (h i).val < N i / 2 then Real.pi else -Real.pi

theorem omegaPartner_def (N : Fin 3 → ℕ) (h : Cell N) :
    omegaPartner N h = fun i ↦ if (h i).val < N i / 2 then Real.pi else -Real.pi := by rfl
@[simp, grind =] theorem omegaPartner_apply (N : Fin 3 → ℕ) (h : Cell N) (i : Fin 3) :
    omegaPartner N h i = if (h i).val < N i / 2 then Real.pi else -Real.pi := by rfl

theorem omegaPartner_mem_omegaSet (N : Fin 3 → ℕ) (h : Cell N) : omegaPartner N h ∈ omegaSet := by
  rw [mem_omegaSet_iff]; intro i; rw [omegaPartner_apply]; split_ifs <;> simp

theorem qVec_add_piMode_eq_add_omegaPartner (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (h : Cell N) : qVec N (h + piMode N) = qVec N h + omegaPartner N h := by
  ext i; rw [qVec_add_piMode N hN h i, Pi.add_apply, omegaPartner_apply]; split_ifs <;> ring

theorem omegaPartner_zero (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) :
    omegaPartner N 0 = fun _ ↦ Real.pi := by
  ext i; rcases hN i with ⟨m, hm⟩; have := NeZero.pos (N i)
  have hlt : ((0 : Cell N) i).val < N i / 2 := by simp only [Pi.zero_apply, ZMod.val_zero]; omega
  rw [omegaPartner_apply, ite_eq_left hlt]

theorem omegaPartner_add_piMode (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (h : Cell N) : omegaPartner N (h + piMode N) = -omegaPartner N h := by
  ext i; rcases hN i with ⟨m, hm⟩; have := NeZero.pos (N i); have := ZMod.val_lt (h i)
  rw [Pi.neg_apply, omegaPartner_apply, omegaPartner_apply, add_piMode_val N hN h i]
  by_cases hltm : (h i).val < N i / 2
  · rw [ite_eq_left hltm, ite_eq_left hltm, ite_eq_right (by omega)]
  · rw [ite_eq_right hltm, ite_eq_right hltm, ite_eq_left (by omega), neg_neg]

theorem eq_omegaPartner_of_qVec_eq_add_omegaSet (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) {h₁ h₂ : Cell N} {Q : Fin 3 → ℝ}
    (hQ : Q ∈ omegaSet) (heq : qVec N h₂ = qVec N h₁ + Q) : Q = omegaPartner N h₁ := by
  ext i; rcases hN i with ⟨m, hm⟩; have := NeZero.pos (N i)
  have hNreal : (N i : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : N i = 2 * m)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hi : qVec N h₂ i = qVec N h₁ i + Q i := by simpa only [Pi.add_apply] using congrFun heq i
  rcases (mem_omegaSet_iff.mp hQ) i with hQi | hQi <;> rw [omegaPartner_apply, hQi] <;>
    split_ifs with hlt
  · rfl
  · have : (m : ℝ) ≤ ((h₁ i).val : ℝ) := by exact_mod_cast (by omega : m ≤ (h₁ i).val)
    have : Real.pi ≤ qVec N h₁ i := by
      rw [qVec_apply, hNreal, le_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    linarith [qVec_lt_two_pi N h₂ i]
  · have : ((h₁ i).val : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : (h₁ i).val < m)
    have : qVec N h₁ i < Real.pi := by
      rw [qVec_apply, hNreal, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    linarith [qVec_nonneg N h₂ i]
  · rfl

theorem eq_add_piMode_of_qVec_eq_add_omegaSet (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) {h₁ h₂ : Cell N} {Q : Fin 3 → ℝ}
    (hQ : Q ∈ omegaSet) (heq : qVec N h₂ = qVec N h₁ + Q) : h₂ = h₁ + piMode N :=
  qVec_injective N (by rw [heq, eq_omegaPartner_of_qVec_eq_add_omegaSet N hN hQ heq,
    qVec_add_piMode_eq_add_omegaPartner N hN h₁])

/-- Unique $\Omega$-pairing in discrete reciprocal space (Section `subsec:FT`, line 476). -/
theorem existsUnique_add_omegaSet (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (h₁ : Cell N) :
    ∃! p : Cell N × (Fin 3 → ℝ), p.2 ∈ omegaSet ∧ qVec N p.1 = qVec N h₁ + p.2 :=
  ⟨(h₁ + piMode N, omegaPartner N h₁),
    ⟨omegaPartner_mem_omegaSet N h₁, qVec_add_piMode_eq_add_omegaPartner N hN h₁⟩,
    fun ⟨_, _⟩ ⟨hQ, heq⟩ ↦ Prod.ext (eq_add_piMode_of_qVec_eq_add_omegaSet N hN hQ heq)
      (eq_omegaPartner_of_qVec_eq_add_omegaSet N hN hQ heq)⟩

/-- Within the discrete reciprocal grid, $\underline{q} = (\pi, \pi, \pi)^*$ is the unique
wavevector belonging to $\Omega$ (Section `subsec:FT`, line 478). -/
theorem qVec_mem_omegaSet_iff (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (h : Cell N) : qVec N h ∈ omegaSet ↔ h = piMode N := by
  constructor
  · intro hmem; apply qVec_injective N; ext i; rw [qVec_piMode N hN]
    rcases (mem_omegaSet_iff.mp hmem) i with hi | hi
    · exact hi
    · linarith [qVec_nonneg N h i, Real.pi_pos]
  · rintro rfl; rw [qVec_piMode N hN, mem_omegaSet_iff]; exact fun _ ↦ Or.inl rfl

end OmegaPairing

/-! ### 2. Subgrid $\Omega$-Phase Invariance and Fourier Component Relations -/

section SubgridPhaseAndShift

private lemma exp_I_mul_int_mul_pi (m : ℤ) :
    Complex.exp (Complex.I * ((m : ℂ) * Real.pi)) = if Even m then 1 else -1 := by
  rw [show Complex.I * ((m : ℂ) * Real.pi) = (m : ℂ) * (Real.pi * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
  split_ifs with hev
  · rcases hev with ⟨k, rfl⟩
    rw [show (-1 : ℂ) ^ (k + k) = ((-1 : ℂ) ^ (2 : ℤ)) ^ k by rw [← zpow_mul]; congr 1; ring]
    norm_num
  · rcases Int.not_even_iff_odd.mp hev with ⟨k, rfl⟩
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num

private lemma exists_sign_of_mem_omegaSet {Q : Fin 3 → ℝ} (hQ : Q ∈ omegaSet) :
    ∃ s : Fin 3 → ℤ, (∀ i, (s i : ZMod 2) = 1) ∧ ∀ i, Q i = (s i : ℝ) * Real.pi := by
  have h := mem_omegaSet_iff.mp hQ
  have h1 : ∀ i, ∃ zi : ℤ, (zi : ZMod 2) = 1 ∧ Q i = (zi : ℝ) * Real.pi := fun i ↦ by
    rcases h i with hi | hi
    · exact ⟨1, rfl, by simp [hi]⟩
    · exact ⟨-1, rfl, by simp [hi]⟩
  rcases h1 0 with ⟨s0, hs0, hq0⟩; rcases h1 1 with ⟨s1, hs1, hq1⟩; rcases h1 2 with ⟨s2, hs2, hq2⟩
  refine ⟨![s0, s1, s2], fun i ↦ by fin_cases i <;> assumption,
    fun i ↦ by fin_cases i <;> assumption⟩

private lemma zmod2_cast_eq_zero_iff_even (m : ℤ) : (m : ZMod 2) = 0 ↔ Even m := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]; norm_cast

theorem coeffC_mul_star (k : DispSubgrid) (Q : Fin 3 → ℝ) :
    coeffC k Q * star (coeffC k Q) = 1 := by
  cases k <;> [rw [star_coeffC_one]; rw [star_coeffC_two]] <;>
    (rw [coeffC_one_def, coeffC_two_def, ← Complex.exp_add]; convert Complex.exp_zero; ring)

theorem star_mul_coeffC (k : DispSubgrid) (Q : Fin 3 → ℝ) :
    star (coeffC k Q) * coeffC k Q = 1 := by rw [mul_comm, coeffC_mul_star]

theorem coeffC_two_eq_neg_one {Q : Fin 3 → ℝ} (hQ : Q ∈ omegaSet) :
    coeffC .two Q = -coeffC .one Q := by
  rcases exists_sign_of_mem_omegaSet hQ with ⟨s, hs, hQs⟩
  have hodd : ¬ Even (∑ i : Fin 3, s i) := by
    rw [← zmod2_cast_eq_zero_iff_even]; push_cast
    rw [Finset.sum_congr rfl fun i _ ↦ hs i]; decide
  have hsumQ : (∑ i : Fin 3, (Q i : ℂ)) = ((∑ i : Fin 3, s i : ℤ) : ℂ) * Real.pi := by
    simp_rw [hQs, Complex.ofReal_mul, Complex.ofReal_intCast, ← Finset.sum_mul]; push_cast; rfl
  rw [coeffC_one_def, coeffC_two_def, show Complex.I * (∑ i : Fin 3, (Q i : ℂ)) / 2 =
    -Complex.I * (∑ i : Fin 3, (Q i : ℂ)) / 2 +
      Complex.I * (((∑ i : Fin 3, s i : ℤ) : ℂ) * Real.pi) by rw [hsumQ]; ring,
    Complex.exp_add, exp_I_mul_int_mul_pi, ite_eq_right hodd, mul_neg_one]

theorem star_coeffC_eq_neg (k : DispSubgrid) {Q : Fin 3 → ℝ} (hQ : Q ∈ omegaSet) :
    star (coeffC k Q) = -coeffC k Q := by
  cases k
  · rw [star_coeffC_one, coeffC_two_eq_neg_one hQ]
  · rw [star_coeffC_two, coeffC_two_eq_neg_one hQ, neg_neg]

theorem coeffC_sq_eq_neg_one (k : DispSubgrid) {Q : Fin 3 → ℝ} (hQ : Q ∈ omegaSet) :
    coeffC k Q * coeffC k Q = -1 := by
  have h := coeffC_mul_star k Q; rw [star_coeffC_eq_neg k hQ, mul_neg] at h
  exact neg_eq_iff_eq_neg.mp h

/-- Compatibility identity between `coeffE` and `coeffC` (Section `subsec:Equi_in_FS`,
line 667). -/
theorem coeffE_mul_coeffC_eq (k : DispSubgrid) {Q : Fin 3 → ℝ} (hQ : Q ∈ omegaSet) :
    coeffE .A Q * coeffC k Q = coeffE .B Q * star (coeffC k Q) := by
  rw [coeffE_A, coeffE_B, star_coeffC_eq_neg k hQ]; ring

private lemma cellParity_eq_sum_val (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (r : Cell N) :
    cellParity N hN r = ((∑ i : Fin 3, ((r i).val : ℤ) : ℤ) : ZMod 2) := by
  rw [cellParity_apply]; push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← ZMod.natCast_zmod_val (r i)]; simp only [map_natCast]

private lemma ite_even_eq_coeffE {N : Fin 3 → ℕ} (hN : ∀ i, Even (N i)) (K : StrainSubgrid)
    (Q : Fin 3 → ℝ) {r : Cell N} (hr : inStrainSubgrid N hN K r) {m : ℤ}
    (hm : (m : ZMod 2) = cellParity N hN r) : (if Even m then (1 : ℂ) else -1) = coeffE K Q := by
  rw [inStrainSubgrid_iff] at hr; cases K
  · rw [ite_eq_left ((zmod2_cast_eq_zero_iff_even m).mp (hm.trans hr)), coeffE_A]
  · have hnev : ¬ Even m := by
      rw [← zmod2_cast_eq_zero_iff_even, hm, hr, strainSubgridParity_B]; decide
    rw [ite_eq_right hnev, coeffE_B]

/-- Phase invariance on FCC strain subgrids (Eq. `eq:functions_E`): for $\underline{Q} \in \Omega$
and $\underline{r} \in K$, $\exp(-i\underline{Q}\cdot\underline{r}) = E^{(K)}(\underline{Q})$. -/
theorem exp_neg_I_omega_strain (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) {Q : Fin 3 → ℝ} (hQ : Q ∈ omegaSet) {r : Cell N}
    (hr : inStrainSubgrid N hN K r) :
    Complex.exp (-Complex.I * ∑ i : Fin 3, (Q i : ℂ) * ((r i).val : ℂ)) = coeffE K Q := by
  rcases exists_sign_of_mem_omegaSet hQ with ⟨s, hs, hQs⟩
  let m : ℤ := ∑ i : Fin 3, s i * ((r i).val : ℤ)
  have harg : -Complex.I * ∑ i : Fin 3, (Q i : ℂ) * ((r i).val : ℂ) =
      Complex.I * (((-m : ℤ) : ℂ) * Real.pi) := by
    rw [show Complex.I * (((-m : ℤ) : ℂ) * Real.pi) = -Complex.I * ((m : ℂ) * Real.pi) by
      push_cast; ring]
    congr 1; simp only [m, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hQs, Complex.ofReal_mul, Complex.ofReal_intCast]; ring
  have hm_mod : (m : ZMod 2) = cellParity N hN r := by
    rw [cellParity_eq_sum_val]; simp only [m, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hs i, one_mul]
  rw [harg, exp_I_mul_int_mul_pi]; simp only [even_neg]; exact ite_even_eq_coeffE hN K Q hr hm_mod

/-- Phase invariance on FCC displacement subgrids (Eq. `eq:functions_C`): for
$\underline{Q} \in \Omega$ and $\underline{r} \in k$,
$\exp(-i\underline{Q}\cdot(\underline{r}+\frac12(1,1,1))) = C^{(k)}(\underline{Q})$. -/
theorem exp_neg_I_omega_disp (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) {Q : Fin 3 → ℝ} (hQ : Q ∈ omegaSet) {r : Cell N}
    (hr : inDispSubgrid N hN k r) :
    Complex.exp (-Complex.I * ∑ i : Fin 3, (Q i : ℂ) * (((r i).val : ℂ) + 1 / 2)) =
      coeffC k Q := by
  rw [show -Complex.I * ∑ i : Fin 3, (Q i : ℂ) * (((r i).val : ℂ) + 1 / 2) =
      -Complex.I * (∑ i : Fin 3, (Q i : ℂ) * ((r i).val : ℂ)) +
        -Complex.I * (∑ i : Fin 3, (Q i : ℂ)) / 2 by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring,
    Complex.exp_add, ← coeffC_one_def]
  cases k
  · rw [exp_neg_I_omega_strain N hN .A hQ hr, coeffE_A, one_mul]
  · rw [exp_neg_I_omega_strain N hN .B hQ hr, coeffE_B, neg_one_mul, coeffC_two_eq_neg_one hQ]

theorem cellAddChar_piMode_of_inStrainSubgrid (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (K : StrainSubgrid) (Q : Fin 3 → ℝ) {r : Cell N}
    (hr : inStrainSubgrid N hN K r) : cellAddChar N (piMode N) r = coeffE K Q := by
  have hr0 : r = fun i ↦ (((r i).val : ℤ) : ZMod (N i)) := by ext i; simp
  rw [hr0, cellAddChar_eq_exp_int, qVec_piMode N hN,
    show Complex.I * ∑ i : Fin 3, (Real.pi : ℂ) * (((r i).val : ℤ) : ℂ) =
      Complex.I * (((∑ i : Fin 3, ((r i).val : ℤ) : ℤ) : ℂ) * Real.pi) by
      rw [← Finset.mul_sum]; push_cast; ring, exp_I_mul_int_mul_pi]
  exact ite_even_eq_coeffE hN K Q hr (cellParity_eq_sum_val N hN r).symm

theorem cellAddChar_piMode_neg_of_inStrainSubgrid (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (K : StrainSubgrid) (Q : Fin 3 → ℝ) {r : Cell N}
    (hr : inStrainSubgrid N hN K r) : cellAddChar N (piMode N) (-r) = coeffE K Q := by
  rw [← star_cellAddChar, cellAddChar_piMode_of_inStrainSubgrid N hN K Q hr]; cases K <;> simp

private lemma halfShiftPhase_eq (N : Fin 3 → ℕ) (h : Cell N) :
    halfShiftPhase N h = Complex.exp (Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) / 2) := by
  rw [← star_star (halfShiftPhase N h), star_halfShiftPhase, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_sum, map_div₀,
    Complex.conj_ofReal, map_ofNat]

private lemma dispChar_eq_exp_r (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h r : Cell N) :
    dispChar N h r =
      Complex.exp (Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) * (((r i).val : ℂ) + 1 / 2)) := by
  have hr0 : (0 : Cell N) + (fun i ↦ (((r i).val : ℤ) : ZMod (N i))) = r := by ext i; simp
  have h1 := dispChar_eq_exp_shift N h 0 (fun i ↦ ((r i).val : ℤ))
  rw [hr0, AddChar.map_zero_eq_one, one_mul] at h1
  simpa only [Int.cast_natCast] using h1

theorem dispChar_add_piMode_of_inDispSubgrid (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (k : DispSubgrid) (h : Cell N) {r : Cell N}
    (hr : inDispSubgrid N hN k r) :
    dispChar N (h + piMode N) r = star (coeffC k (omegaPartner N h)) * dispChar N h r := by
  rw [dispChar_eq_exp_r, dispChar_eq_exp_r, show Complex.I * ∑ i : Fin 3,
      (qVec N (h + piMode N) i : ℂ) * (((r i).val : ℂ) + 1 / 2) =
      Complex.I * ∑ i : Fin 3, (omegaPartner N h i : ℂ) * (((r i).val : ℂ) + 1 / 2) +
        Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) * (((r i).val : ℂ) + 1 / 2) by
      simp_rw [qVec_add_piMode_eq_add_omegaPartner N hN h, Pi.add_apply, Complex.ofReal_add,
        add_mul, Finset.sum_add_distrib, mul_add]; ring,
    Complex.exp_add]
  congr 1; rw [← exp_neg_I_omega_disp N hN k (omegaPartner_mem_omegaSet N h) hr,
    Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_sum, Complex.conj_ofReal,
    map_add, Complex.conj_natCast, map_div₀, map_one, map_ofNat]

theorem star_dispChar_add_piMode_of_inDispSubgrid (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (k : DispSubgrid) (h : Cell N) {r : Cell N}
    (hr : inDispSubgrid N hN k r) :
    star (dispChar N (h + piMode N) r) = coeffC k (omegaPartner N h) * star (dispChar N h r) := by
  rw [dispChar_add_piMode_of_inDispSubgrid N hN k h hr, star_mul', star_star, mul_comm]

/-- Subgrid strain DFT shift relation at `h + piMode N` (Eq. `eq:Fourier_component_relations_2`). -/
theorem strainSubgridDFT_add_piMode {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E] (A : Cell N → E) (h : Cell N) :
    strainSubgridDFT hN K A (h + piMode N) =
      coeffE K (omegaPartner N h) • strainSubgridDFT hN K A h := by
  have hsum : (∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K),
      cellAddChar N (h + piMode N) (-r) • A r) = coeffE K (omegaPartner N h) •
        ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K), cellAddChar N h (-r) • A r := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [cellAddChar_add_left, AddChar.add_apply,
      cellAddChar_piMode_neg_of_inStrainSubgrid N hN K (omegaPartner N h) hr, mul_comm, smul_smul]
  rw [strainSubgridDFT_apply_sum, strainSubgridDFT_apply_sum, hsum, smul_comm]

/-- Subgrid strain DFT shift relation for $\underline{q}(h_2) = \underline{q}(h_1) + \underline{Q}$
with $\underline{Q} \in \Omega$ (Eq. `eq:Fourier_component_relations_2`). -/
theorem strainSubgridDFT_of_qVec_add_omega {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (K : StrainSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : Cell N → E) {h₁ h₂ : Cell N} {Q : Fin 3 → ℝ}
    (hQ : Q ∈ omegaSet) (heq : qVec N h₂ = qVec N h₁ + Q) :
    strainSubgridDFT hN K A h₂ = coeffE K Q • strainSubgridDFT hN K A h₁ := by
  rw [eq_add_piMode_of_qVec_eq_add_omegaSet N hN hQ heq,
    eq_omegaPartner_of_qVec_eq_add_omegaSet N hN hQ heq]
  exact strainSubgridDFT_add_piMode hN K A h₁

/-- Subgrid displacement DFT shift relation at `h + piMode N`
(Eq. `eq:Fourier_component_relations_1`). -/
theorem dispSubgridDFT_add_piMode {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E] (u : Cell N → E) (h : Cell N) :
    dispSubgridDFT hN k u (h + piMode N) =
      coeffC k (omegaPartner N h) • dispSubgridDFT hN k u h := by
  have hsum : (∑ r ∈ Finset.univ.filter (inDispSubgrid N hN k),
      star (dispChar N (h + piMode N) r) • u r) = coeffC k (omegaPartner N h) •
        ∑ r ∈ Finset.univ.filter (inDispSubgrid N hN k), star (dispChar N h r) • u r := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [star_dispChar_add_piMode_of_inDispSubgrid N hN k h hr, smul_smul]
  rw [dispSubgridDFT_apply_sum, dispSubgridDFT_apply_sum, hsum, smul_comm]

/-- Subgrid displacement DFT shift relation for $\underline{q}(h_2) = \underline{q}(h_1) +
\underline{Q}$ with $\underline{Q} \in \Omega$ (Eq. `eq:Fourier_component_relations_1`). -/
theorem dispSubgridDFT_of_qVec_add_omega {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (k : DispSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (u : Cell N → E) {h₁ h₂ : Cell N} {Q : Fin 3 → ℝ}
    (hQ : Q ∈ omegaSet) (heq : qVec N h₂ = qVec N h₁ + Q) :
    dispSubgridDFT hN k u h₂ = coeffC k Q • dispSubgridDFT hN k u h₁ := by
  rw [eq_add_piMode_of_qVec_eq_add_omegaSet N hN hQ heq,
    eq_omegaPartner_of_qVec_eq_add_omegaSet N hN hQ heq]
  exact dispSubgridDFT_add_piMode hN k u h₁

theorem dispChar_piMode_of_inDispSubgrid (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (k : DispSubgrid) {r : Cell N} (hr : inDispSubgrid N hN k r) :
    dispChar N (piMode N) r = star (coeffC k (fun _ ↦ Real.pi)) := by
  have h := dispChar_add_piMode_of_inDispSubgrid N hN k 0 hr
  rw [zero_add, omegaPartner_zero N hN] at h
  have h0 : dispChar N 0 r = 1 := by rw [dispChar_eq_exp_r, qVec_zero]; simp
  rw [h, h0, mul_one]

/-- The Fourier basis function at $\underline{q} = (\pi, \pi, \pi)^*$ is spatially constant on
each FCC displacement subgrid `k`. -/
theorem dispChar_piMode_eq (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) {r r' : Cell N}
    (hr : inDispSubgrid N hN k r) (hr' : inDispSubgrid N hN k r') :
    dispChar N (piMode N) r = dispChar N (piMode N) r' := by
  rw [dispChar_piMode_of_inDispSubgrid N hN k hr, dispChar_piMode_of_inDispSubgrid N hN k hr']

/-- Translational invariance of the $(\pi, \pi, \pi)^*$ mode in `dispIFT` (Eq. `eq:q_0`). -/
theorem dispIFT_piMode_term_eq {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (uHat : Cell N → E) {r r' : Cell N}
    (hr : inDispSubgrid N hN k r) (hr' : inDispSubgrid N hN k r') :
    dispChar N (piMode N) r • uHat (piMode N) = dispChar N (piMode N) r' • uHat (piMode N) := by
  rw [dispChar_piMode_eq N hN k hr hr']

end SubgridPhaseAndShift

/-! ### 3. Subgrid Fourier Strain Relation (`eq:deps_Q`) -/

section FourierStrain

private lemma cornerHalfCoord_eq (a : Fin 4) (j : Fin 3) :
    cornerHalfCoord a j = (cornerOffset a j : ℝ) + 1 / 2 := by rfl

private lemma cornerOffset_val :
    cornerOffset 0 = ![0, 0, 0] ∧ cornerOffset 1 = ![0, -1, -1] ∧
      cornerOffset 2 = ![-1, 0, -1] ∧ cornerOffset 3 = ![-1, -1, 0] :=
  ⟨by rfl, by rfl, by rfl, by rfl⟩

private lemma tetSign_eval :
    (tetSign 0 0 = 1 ∧ tetSign 0 1 = 1 ∧ tetSign 0 2 = -1 ∧ tetSign 0 3 = -1) ∧
    (tetSign 1 0 = 1 ∧ tetSign 1 1 = -1 ∧ tetSign 1 2 = 1 ∧ tetSign 1 3 = -1) ∧
    (tetSign 2 0 = 1 ∧ tetSign 2 1 = -1 ∧ tetSign 2 2 = -1 ∧ tetSign 2 3 = 1) := by
  refine ⟨⟨tetSign_zero 0, tetSign_succ 0, ?_, ?_⟩,
    ⟨tetSign_zero 1, ?_, tetSign_succ 1, ?_⟩, ⟨tetSign_zero 2, ?_, ?_, tetSign_succ 2⟩⟩ <;> rfl

theorem scDFT_shift {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (g : Cell N → E) (s h : Cell N) :
    scDFT (fun r ↦ g (r + s)) h = cellAddChar N h s • scDFT g h := by
  have hsum : (∑ r : Cell N, cellAddChar N h (-r) • g (r + s)) =
      cellAddChar N h s • ∑ r : Cell N, cellAddChar N h (-r) • g r := by
    rw [Finset.smul_sum]; refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun r ↦ ?_
    change cellAddChar N h (-r) • g (r + s) =
      cellAddChar N h s • (cellAddChar N h (-(r + s)) • g (r + s))
    rw [smul_smul, ← AddChar.map_add_eq_mul]; congr 2; abel
  rw [scDFT_apply, scDFT_apply, hsum, smul_comm]

private lemma scDFT_sum {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {ι : Type*} (s : Finset ι) (g : ι → Cell N → ℂ) (h : Cell N) :
    scDFT (∑ a ∈ s, g a) h = ∑ a ∈ s, scDFT (g a) h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, scDFT_add, Pi.add_apply, ih]

private lemma cellAddChar_cornerShift_mul_halfShiftPhase (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (h : Cell N) (a : Fin 4) :
    cellAddChar N h (cornerShift N a) * halfShiftPhase N h =
      Complex.exp (Complex.I * ∑ j : Fin 3, (qVec N h j : ℂ) * (cornerHalfCoord a j : ℂ)) := by
  change cellAddChar N h (fun j ↦ (cornerOffset a j : ZMod (N j))) * halfShiftPhase N h = _
  rw [cellAddChar_eq_exp_int, halfShiftPhase_eq, ← Complex.exp_add]; congr 1
  simp only [cornerHalfCoord_eq, Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, mul_one]; ring

private lemma cellAddChar_reflCornerShift_mul_halfShiftPhase (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (h : Cell N) (a : Fin 4) :
    cellAddChar N h (reflCornerShift N a) * halfShiftPhase N h =
      star (Complex.exp (Complex.I * ∑ j : Fin 3,
        (qVec N h j : ℂ) * (cornerHalfCoord a j : ℂ))) := by
  change cellAddChar N h (fun j ↦ (reflCornerOffset a j : ZMod (N j))) * halfShiftPhase N h = _
  rw [cellAddChar_eq_exp_int, halfShiftPhase_eq, ← Complex.exp_add, Complex.star_def,
    ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal]
  have hsum : ∑ j : Fin 3, (qVec N h j : ℂ) * (reflCornerOffset a j : ℂ) +
      ∑ j : Fin 3, (qVec N h j : ℂ) / 2 =
      -(∑ j : Fin 3, (qVec N h j : ℂ) * (cornerHalfCoord a j : ℂ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrefl := congrArg Complex.ofReal (reflCornerHalfCoord_eq_neg a j)
    simp only [Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg] at hrefl
    rw [show (qVec N h j : ℂ) * (reflCornerOffset a j : ℂ) + (qVec N h j : ℂ) / 2 =
      (qVec N h j : ℂ) * ((reflCornerOffset a j : ℂ) + 1 / 2) by ring, hrefl, mul_neg]
  rw [← mul_add, hsum]; ring

private lemma scDFT_tetStencil {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (shift : Fin 4 → Cell N) (f : Cell N → ℝ) (i : Fin 3) (h : Cell N) :
    scDFT (fun r ↦ Complex.ofReal ((1 / 2 : ℝ) * ∑ a : Fin 4, tetSign i a * f (r + shift a))) h =
      ((1 / 2 : ℂ) * ∑ a : Fin 4,
        (tetSign i a : ℂ) * (cellAddChar N h (shift a) * halfShiftPhase N h)) *
        dispDFT (fun r ↦ (f r : ℂ)) h := by
  have hfun : (fun r ↦ Complex.ofReal ((1 / 2 : ℝ) *
      ∑ a : Fin 4, tetSign i a * f (r + shift a))) =
      (1 / 2 : ℂ) • ∑ a : Fin 4, (tetSign i a : ℂ) • (fun r ↦ (f (r + shift a) : ℂ)) := by
    ext r; simp [Finset.sum_apply]
  rw [hfun, scDFT_smul, Pi.smul_apply, scDFT_sum Finset.univ, smul_eq_mul, mul_assoc,
    Finset.sum_mul]
  refine congrArg ((1 / 2 : ℂ) * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
  have hshift := scDFT_shift (fun r ↦ (f r : ℂ)) (shift a) h
  rw [scDFT_smul, Pi.smul_apply, hshift, smul_eq_mul, smul_eq_mul, dispDFT_apply, smul_eq_mul]
  have hsc : scDFT (fun r ↦ (f r : ℂ)) h =
      halfShiftPhase N h * (star (halfShiftPhase N h) * scDFT (fun r ↦ (f r : ℂ)) h) := by
    rw [← mul_assoc, halfShiftPhase_mul_star, one_mul]
  (conv_lhs => rw [hsc]); ring

private lemma star_tetSymbol_eq (q : Fin 3 → ℝ) (i : Fin 3) :
    star (tetSymbol q i) = (1 / 2 : ℂ) * ∑ a : Fin 4,
      (tetSign i a : ℂ) * star (Complex.exp (Complex.I * ∑ j : Fin 3,
        (q j : ℂ) * (cornerHalfCoord a j : ℂ))) := by
  rw [tetSymbol_def, Complex.star_def, map_mul, map_sum,
    show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]]
  refine congrArg ((1 / 2 : ℂ) * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def]

theorem scDFT_tetOpA1 {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (f : Cell N → ℝ) (i : Fin 3) (h : Cell N) :
    scDFT (fun r ↦ (tetOpA1 f i r : ℂ)) h =
      tetSymbol (qVec N h) i * dispDFT (fun r ↦ (f r : ℂ)) h := by
  simp_rw [tetOpA1_def, scDFT_tetStencil (cornerShift N),
    cellAddChar_cornerShift_mul_halfShiftPhase, tetSymbol_def]

theorem scDFT_centralSymmTetOp {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (f : Cell N → ℝ) (i : Fin 3) (h : Cell N) :
    scDFT (fun r ↦ (centralSymmTetOp f i r : ℂ)) h =
      star (tetSymbol (qVec N h) i) * dispDFT (fun r ↦ (f r : ℂ)) h := by
  simp_rw [centralSymmTetOp_def, scDFT_tetStencil (reflCornerShift N),
    cellAddChar_reflCornerShift_mul_halfShiftPhase, star_tetSymbol_eq]

theorem scDFT_tetOp {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (K : StrainSubgrid) (k : DispSubgrid) (f : Cell N → ℝ) (i : Fin 3) (h : Cell N) :
    scDFT (fun r ↦ (tetOp K k f i r : ℂ)) h =
      tetSubSymbol K k (qVec N h) i * dispDFT (fun r ↦ (f r : ℂ)) h := by
  have hneg : ∀ g : Cell N → ℝ,
      scDFT (fun r ↦ ((-g r : ℝ) : ℂ)) h = -scDFT (fun r ↦ (g r : ℂ)) h := fun g ↦ by
    have : (fun r ↦ ((-g r : ℝ) : ℂ)) = (-1 : ℂ) • (fun r ↦ (g r : ℂ)) := by ext r; simp
    rw [this, scDFT_smul, Pi.smul_apply, neg_one_smul]
  cases K <;> cases k
  · simpa [tetOp_A_one, tetSubSymbol_A_one] using scDFT_tetOpA1 f i h
  · simp only [tetOp_A_two, tetSubSymbol_A_two]; rw [hneg, scDFT_centralSymmTetOp, neg_mul]
  · simp only [tetOp_B_one, tetSubSymbol_B_one]; rw [hneg, scDFT_centralSymmTetOp, neg_mul]
  · simpa [tetOp_B_two, tetSubSymbol_B_two] using scDFT_tetOpA1 f i h

/-- Restricting `tetOp K k f` to strain subgrid `K` coincides pointwise with applying `tetOp K k`
to `restrictDisp hN k f`. -/
theorem restrictStrain_tetOp {N : Fin 3 → ℕ} (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) (k : DispSubgrid) (f : Cell N → ℝ) (i : Fin 3) :
    restrictStrain hN K (fun r ↦ tetOp K k f i r) =
      fun r ↦ tetOp K k (restrictDisp hN k f) i r := by
  have hzero : ∀ (shift : Fin 4 → Cell N) (r : Cell N),
      (∀ a, ¬ inDispSubgrid N hN k (r + shift a)) →
      (1 / 2 : ℝ) * ∑ a : Fin 4, tetSign i a * restrictDisp hN k f (r + shift a) = 0 := by
    intro shift r hout
    simp_rw [fun a ↦ show restrictDisp hN k f (r + shift a) = 0 by
      rw [restrictDisp_apply, ite_eq_right (hout a)], mul_zero, Finset.sum_const_zero, mul_zero]
  ext r; rw [restrictStrain_apply]
  by_cases hr : inStrainSubgrid N hN K r
  · rw [ite_eq_left hr]; exact tetOp_depends_on_subgrid hN K k
      (fun s hs ↦ by rw [restrictDisp_apply, ite_eq_left hs]) i hr
  · rw [ite_eq_right hr]; symm
    have hpar : ∀ x : ZMod 2, x + 1 = 1 → x = 0 := by decide
    have hpar' : ∀ x : ZMod 2, x + 1 = 0 → x = 1 := by decide
    cases K <;> cases k
    · rw [tetOp_A_one, tetOpA1_def]; exact hzero (cornerShift N) r fun a hm ↦ hr (by
        rw [inDispSubgrid_iff, map_add, cellParity_cornerShift, add_zero] at hm; exact hm)
    · rw [tetOp_A_two, centralSymmTetOp_def, neg_eq_zero]
      exact hzero (reflCornerShift N) r fun a hm ↦ hr (by
        rw [inDispSubgrid_iff, map_add, cellParity_reflCornerShift] at hm; exact hpar _ hm)
    · rw [tetOp_B_one, centralSymmTetOp_def, neg_eq_zero]
      exact hzero (reflCornerShift N) r fun a hm ↦ hr (by
        rw [inDispSubgrid_iff, map_add, cellParity_reflCornerShift] at hm; exact hpar' _ hm)
    · rw [tetOp_B_two, tetOpA1_def]; exact hzero (cornerShift N) r fun a hm ↦ hr (by
        rw [inDispSubgrid_iff, map_add, cellParity_cornerShift, add_zero] at hm; exact hm)

theorem strainSubgridDFT_tetOp {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) (k : DispSubgrid) (f : Cell N → ℝ) (i : Fin 3) (h : Cell N) :
    strainSubgridDFT hN K (fun r ↦ (tetOp K k f i r : ℂ)) h =
      tetSubSymbol K k (qVec N h) i * dispSubgridDFT hN k (fun r ↦ (f r : ℂ)) h := by
  have h1 : restrictStrain hN K (fun r ↦ (tetOp K k f i r : ℂ)) =
      fun r ↦ (tetOp K k (restrictDisp hN k f) i r : ℂ) := by
    ext r; have hpt := congrFun (restrictStrain_tetOp hN K k f i) r
    rw [restrictStrain_apply] at hpt ⊢; rw [← hpt]; split_ifs <;> simp
  have h2 : (fun r ↦ ((restrictDisp hN k f r : ℝ) : ℂ)) =
      restrictDisp hN k (fun r ↦ (f r : ℂ)) := by
    ext r; simp only [restrictDisp_apply]; split_ifs <;> simp
  rw [strainSubgridDFT_def, h1, scDFT_tetOp, h2, ← dispSubgridDFT_def]

theorem scDFT_matrix_apply {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (A : Cell N → Matrix (Fin 3) (Fin 3) ℂ) (h : Cell N) (i j : Fin 3) :
    scDFT A h i j = scDFT (fun r ↦ A r i j) h := by
  simp only [scDFT_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

theorem strainSubgridDFT_matrix_apply {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) (A : Cell N → Matrix (Fin 3) (Fin 3) ℂ) (h : Cell N) (i j : Fin 3) :
    strainSubgridDFT hN K A h i j = strainSubgridDFT hN K (fun r ↦ A r i j) h := by
  rw [strainSubgridDFT_def, strainSubgridDFT_def, scDFT_matrix_apply]
  congr 1; ext r; simp only [restrictStrain_apply]; split_ifs <;> simp

theorem dispDFT_pi_apply {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (u : Cell N → Fin 3 → ℂ) (h : Cell N) (i : Fin 3) :
    dispDFT u h i = dispDFT (fun r ↦ u r i) h := by
  simp only [dispDFT_apply, scDFT_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

theorem dispSubgridDFT_pi_apply {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) (u : Cell N → Fin 3 → ℂ) (h : Cell N) (i : Fin 3) :
    dispSubgridDFT hN k u h i = dispSubgridDFT hN k (fun r ↦ u r i) h := by
  rw [dispSubgridDFT_def, dispSubgridDFT_def, dispDFT_pi_apply]
  congr 1; ext r; simp only [restrictDisp_apply]; split_ifs <;> simp

/-- Full-grid Fourier transform of the fluctuating tetrahedral strain. -/
theorem scDFT_fluctStrain {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (K : StrainSubgrid) (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) (h : Cell N) :
    scDFT (fun r ↦ (fluctStrain K k u r).map Complex.ofReal) h =
      symmProd (tetSubSymbol K k (qVec N h)) (dispDFT (fun r i ↦ (u r i : ℂ)) h) := by
  ext i j; rw [scDFT_matrix_apply, symmProd_apply, dispDFT_pi_apply, dispDFT_pi_apply]
  have hfun : (fun r ↦ ((fluctStrain K k u r).map Complex.ofReal) i j) =
      (1 / 2 : ℂ) • ((fun r ↦ (tetOp K k (fun s ↦ u s j) i r : ℂ)) +
        (fun r ↦ (tetOp K k (fun s ↦ u s i) j r : ℂ))) := by ext r; simp [fluctStrain_apply]
  rw [hfun, scDFT_smul, Pi.smul_apply, scDFT_add, Pi.add_apply, smul_eq_mul,
    scDFT_tetOp, scDFT_tetOp]

/-- Subgrid Fourier strain relation (Eq. `eq:deps_Q`):
$\delta\epsilon^{(Kk)}(\underline{q}) = \underline{D}^{(Kk)}(\underline{q}) \otimes_s
\underline{u}^{(k)}(\underline{q})$. -/
theorem strainSubgridDFT_fluctStrain {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) (h : Cell N) :
    strainSubgridDFT hN K (fun r ↦ (fluctStrain K k u r).map Complex.ofReal) h =
      symmProd (tetSubSymbol K k (qVec N h)) (dispSubgridDFT hN k (fun r i ↦ (u r i : ℂ)) h) := by
  ext i j; rw [strainSubgridDFT_matrix_apply, symmProd_apply,
    dispSubgridDFT_pi_apply, dispSubgridDFT_pi_apply]
  have hfun :
      restrictStrain hN K (fun r ↦ ((fluctStrain K k u r).map Complex.ofReal) i j) =
        (1 / 2 : ℂ) • (restrictStrain hN K (fun r ↦ (tetOp K k (fun s ↦ u s j) i r : ℂ)) +
          restrictStrain hN K (fun r ↦ (tetOp K k (fun s ↦ u s i) j r : ℂ))) := by
    ext r; simp only [Matrix.map_apply, fluctStrain_apply, restrictStrain_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]; split_ifs <;> simp
  rw [strainSubgridDFT_def, hfun, scDFT_smul, Pi.smul_apply, scDFT_add, Pi.add_apply, smul_eq_mul,
    ← strainSubgridDFT_def, ← strainSubgridDFT_def, strainSubgridDFT_tetOp, strainSubgridDFT_tetOp]

end FourierStrain

/-! ### 4. Properties of `tetSymbol`: Shift Relation, Trig Factorization, and Zero Locus -/

section TetSymbolProperties

/-- Shift relation for `tetSymbol` under $\underline{Q} \in \Omega$
(Eq. `eq:Fourier_component_relations_3`):
$\underline{D}(\underline{q} + \underline{Q}) = \overline{C^{(1)}(\underline{Q})}\,
\underline{D}(\underline{q})$. -/
theorem tetSymbol_add_omega (q : Fin 3 → ℝ) {Q : Fin 3 → ℝ} (hQ : Q ∈ omegaSet) :
    tetSymbol (q + Q) = star (coeffC .one Q) • tetSymbol q := by
  rcases exists_sign_of_mem_omegaSet hQ with ⟨s, hs, hQs⟩
  ext i; rw [tetSymbol_def, Pi.smul_apply, smul_eq_mul, tetSymbol_def]
  have hterm : ∀ a : Fin 4, Complex.exp (Complex.I * ∑ j : Fin 3,
      ((q j + Q j : ℝ) : ℂ) * (cornerHalfCoord a j : ℂ)) = star (coeffC .one Q) *
        Complex.exp (Complex.I * ∑ j : Fin 3, (q j : ℂ) * (cornerHalfCoord a j : ℂ)) := by
    intro a; rw [star_coeffC_one, coeffC_two_def, ← Complex.exp_add]
    have hev : Even (∑ j : Fin 3, s j * cornerOffset a j) := by
      rw [← zmod2_cast_eq_zero_iff_even, ← cornerOffset_sum_mod_two a]
      simp only [Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hs j, one_mul]
    have hone : Complex.exp (Complex.I * ∑ j : Fin 3, (Q j : ℂ) * (cornerOffset a j : ℂ)) =
        1 := by
      rw [show Complex.I * ∑ j : Fin 3, (Q j : ℂ) * (cornerOffset a j : ℂ) =
        Complex.I * (((∑ j : Fin 3, s j * cornerOffset a j : ℤ) : ℂ) * Real.pi) by
          simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
          exact congrArg (Complex.I * ·) (Finset.sum_congr rfl fun j _ ↦ by
            rw [hQs, Complex.ofReal_mul, Complex.ofReal_intCast]; ring),
        exp_I_mul_int_mul_pi, ite_eq_left hev]
    rw [show Complex.exp (Complex.I * ∑ j : Fin 3, ((q j + Q j : ℝ) : ℂ) *
        (cornerHalfCoord a j : ℂ)) =
        Complex.exp (Complex.I * ∑ j : Fin 3, (Q j : ℂ) * (cornerOffset a j : ℂ)) *
          Complex.exp (Complex.I * (∑ j : Fin 3, (Q j : ℂ)) / 2 +
            Complex.I * ∑ j : Fin 3, (q j : ℂ) * (cornerHalfCoord a j : ℂ)) by
        rw [← Complex.exp_add]; congr 1
        simp only [Complex.ofReal_add, cornerHalfCoord_eq, Complex.ofReal_intCast,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        simp_rw [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring, hone, one_mul]
  simp only [Pi.add_apply]; simp_rw [hterm]; rw [mul_left_comm (star (coeffC .one Q)) (1 / 2 : ℂ)]
  refine congrArg ((1 / 2 : ℂ) * ·) ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

theorem tetSubSymbol_A_add_omega (k : DispSubgrid) (q : Fin 3 → ℝ) {Q : Fin 3 → ℝ}
    (hQ : Q ∈ omegaSet) : tetSubSymbol .A k (q + Q) = star (coeffC k Q) • tetSubSymbol .A k q := by
  cases k
  · simpa [tetSubSymbol_A_one] using tetSymbol_add_omega q hQ
  · ext i; simp only [tetSubSymbol_A_two, Pi.smul_apply, smul_eq_mul]
    rw [tetSymbol_add_omega q hQ, Pi.smul_apply, smul_eq_mul, star_mul', star_star,
      star_coeffC_two]; ring

theorem tetSubSymbol_B_add_omega (k : DispSubgrid) (q : Fin 3 → ℝ) {Q : Fin 3 → ℝ}
    (hQ : Q ∈ omegaSet) : tetSubSymbol .B k (q + Q) = coeffC k Q • tetSubSymbol .B k q := by
  cases k
  · ext i; simp only [tetSubSymbol_B_one, Pi.smul_apply, smul_eq_mul]
    rw [tetSymbol_add_omega q hQ, Pi.smul_apply, smul_eq_mul, star_mul', star_star]; ring
  · ext i; simp only [tetSubSymbol_B_two, Pi.smul_apply, smul_eq_mul]
    rw [tetSymbol_add_omega q hQ, Pi.smul_apply, smul_eq_mul, star_coeffC_one]

private lemma exp_I_re_im (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma tetSymbol_trig_aux (a b c : ℝ) :
    (1 / 2 : ℂ) * (Complex.exp (Complex.I * ((a : ℂ) + (b : ℂ) + (c : ℂ))) +
      Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ) - (c : ℂ))) -
      Complex.exp (Complex.I * (-(a : ℂ) + (b : ℂ) - (c : ℂ))) -
      Complex.exp (Complex.I * (-(a : ℂ) - (b : ℂ) + (c : ℂ)))) =
    ((-2 * Real.cos a * Real.sin b * Real.sin c : ℝ) : ℂ) +
      ((2 * Real.sin a * Real.cos b * Real.cos c : ℝ) : ℂ) * Complex.I := by
  rw [show (a : ℂ) + (b : ℂ) + (c : ℂ) = ((a + b + c : ℝ) : ℂ) by push_cast; ring,
    show (a : ℂ) - (b : ℂ) - (c : ℂ) = ((a - b - c : ℝ) : ℂ) by push_cast; ring,
    show -(a : ℂ) + (b : ℂ) - (c : ℂ) = ((-a + b - c : ℝ) : ℂ) by push_cast; ring,
    show -(a : ℂ) - (b : ℂ) + (c : ℂ) = ((-a - b + c : ℝ) : ℂ) by push_cast; ring,
    exp_I_re_im, exp_I_re_im, exp_I_re_im, exp_I_re_im]
  simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  ring

private lemma tetExp_eq (q : Fin 3 → ℝ) :
    let a : ℂ := ((q 0 / 2 : ℝ) : ℂ); let b : ℂ := ((q 1 / 2 : ℝ) : ℂ)
    let c : ℂ := ((q 2 / 2 : ℝ) : ℂ)
    (Complex.exp (Complex.I * ∑ j : Fin 3, (q j : ℂ) * (cornerHalfCoord 0 j : ℂ)) =
      Complex.exp (Complex.I * (a + b + c))) ∧
    (Complex.exp (Complex.I * ∑ j : Fin 3, (q j : ℂ) * (cornerHalfCoord 1 j : ℂ)) =
      Complex.exp (Complex.I * (a - b - c))) ∧
    (Complex.exp (Complex.I * ∑ j : Fin 3, (q j : ℂ) * (cornerHalfCoord 2 j : ℂ)) =
      Complex.exp (Complex.I * (-a + b - c))) ∧
    (Complex.exp (Complex.I * ∑ j : Fin 3, (q j : ℂ) * (cornerHalfCoord 3 j : ℂ)) =
      Complex.exp (Complex.I * (-a - b + c))) := by
  rcases cornerOffset_val with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (congr 1; simp only [Fin.sum_univ_three, cornerHalfCoord_eq, h0, h1, h2, h3, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_neg,
      Int.cast_one, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_zero]; ring)

private lemma tetSymbol_perm (a b c : ℝ) {e0 e1 e2 e3 : ℂ}
    (h0 : e0 = Complex.exp (Complex.I * ((a : ℂ) + (b : ℂ) + (c : ℂ))))
    (h1 : e1 = Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ) - (c : ℂ))))
    (h2 : e2 = Complex.exp (Complex.I * (-(a : ℂ) + (b : ℂ) - (c : ℂ))))
    (h3 : e3 = Complex.exp (Complex.I * (-(a : ℂ) - (b : ℂ) + (c : ℂ)))) :
    (1 / 2 : ℂ) * (e0 + e1 - e2 - e3) =
      ((-2 * Real.cos a * Real.sin b * Real.sin c : ℝ) : ℂ) +
        ((2 * Real.sin a * Real.cos b * Real.cos c : ℝ) : ℂ) * Complex.I := by
  rw [h0, h1, h2, h3, tetSymbol_trig_aux]

/-- Trigonometric factorization of $D_1(\underline{q})$. -/
theorem tetSymbol_eq_trig_zero (q : Fin 3 → ℝ) :
    tetSymbol q 0 =
      ((-2 * Real.cos (q 0 / 2) * Real.sin (q 1 / 2) * Real.sin (q 2 / 2) : ℝ) : ℂ) +
        ((2 * Real.sin (q 0 / 2) * Real.cos (q 1 / 2) * Real.cos (q 2 / 2) : ℝ) : ℂ) *
          Complex.I := by
  rcases tetExp_eq q with ⟨e0, e1, e2, e3⟩; rcases tetSign_eval.1 with ⟨s0, s1, s2, s3⟩
  rw [tetSymbol_def, Fin.sum_univ_four, e0, e1, e2, e3, s0, s1, s2, s3]
  simp only [Complex.ofReal_one, Complex.ofReal_neg]
  rw [show ∀ w x y z : ℂ, (1 / 2 : ℂ) * (1 * w + 1 * x + -1 * y + -1 * z) =
    (1 / 2 : ℂ) * (w + x - y - z) from fun _ _ _ _ ↦ by ring, tetSymbol_trig_aux]

/-- Trigonometric factorization of $D_2(\underline{q})$. -/
theorem tetSymbol_eq_trig_one (q : Fin 3 → ℝ) :
    tetSymbol q 1 =
      ((-2 * Real.sin (q 0 / 2) * Real.cos (q 1 / 2) * Real.sin (q 2 / 2) : ℝ) : ℂ) +
        ((2 * Real.cos (q 0 / 2) * Real.sin (q 1 / 2) * Real.cos (q 2 / 2) : ℝ) : ℂ) *
          Complex.I := by
  rcases tetExp_eq q with ⟨e0, e1, e2, e3⟩; rcases tetSign_eval.2.1 with ⟨s0, s1, s2, s3⟩
  rw [tetSymbol_def, Fin.sum_univ_four, e0, e1, e2, e3, s0, s1, s2, s3]
  simp only [Complex.ofReal_one, Complex.ofReal_neg]
  rw [show ∀ w x y z : ℂ, (1 / 2 : ℂ) * (1 * w + -1 * x + 1 * y + -1 * z) =
    (1 / 2 : ℂ) * (w + y - z - x) from fun _ _ _ _ ↦ by ring,
    tetSymbol_perm (q 1 / 2) (q 2 / 2) (q 0 / 2)
      (by congr 2; ring) (by congr 2; ring) (by congr 2; ring) (by congr 2; ring)]
  congr 1 <;> [congr 1; congr 2] <;> ring

/-- Trigonometric factorization of $D_3(\underline{q})$. -/
theorem tetSymbol_eq_trig_two (q : Fin 3 → ℝ) :
    tetSymbol q 2 =
      ((-2 * Real.sin (q 0 / 2) * Real.sin (q 1 / 2) * Real.cos (q 2 / 2) : ℝ) : ℂ) +
        ((2 * Real.cos (q 0 / 2) * Real.cos (q 1 / 2) * Real.sin (q 2 / 2) : ℝ) : ℂ) *
          Complex.I := by
  rcases tetExp_eq q with ⟨e0, e1, e2, e3⟩; rcases tetSign_eval.2.2 with ⟨s0, s1, s2, s3⟩
  rw [tetSymbol_def, Fin.sum_univ_four, e0, e1, e2, e3, s0, s1, s2, s3]
  simp only [Complex.ofReal_one, Complex.ofReal_neg]
  rw [show ∀ w x y z : ℂ, (1 / 2 : ℂ) * (1 * w + -1 * x + -1 * y + 1 * z) =
    (1 / 2 : ℂ) * (w + z - x - y) from fun _ _ _ _ ↦ by ring,
    tetSymbol_perm (q 2 / 2) (q 0 / 2) (q 1 / 2)
      (by congr 2; ring) (by congr 2; ring) (by congr 2; ring) (by congr 2; ring)]
  congr 1 <;> [congr 1; congr 2] <;> ring

private lemma ofReal_I_re (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
private lemma ofReal_I_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]

theorem tetSymbol_re_zero (q : Fin 3 → ℝ) :
    (tetSymbol q 0).re = -2 * Real.cos (q 0 / 2) * Real.sin (q 1 / 2) * Real.sin (q 2 / 2) := by
  rw [tetSymbol_eq_trig_zero, ofReal_I_re]
theorem tetSymbol_im_zero (q : Fin 3 → ℝ) :
    (tetSymbol q 0).im = 2 * Real.sin (q 0 / 2) * Real.cos (q 1 / 2) * Real.cos (q 2 / 2) := by
  rw [tetSymbol_eq_trig_zero, ofReal_I_im]
theorem tetSymbol_re_one (q : Fin 3 → ℝ) :
    (tetSymbol q 1).re = -2 * Real.sin (q 0 / 2) * Real.cos (q 1 / 2) * Real.sin (q 2 / 2) := by
  rw [tetSymbol_eq_trig_one, ofReal_I_re]
theorem tetSymbol_im_one (q : Fin 3 → ℝ) :
    (tetSymbol q 1).im = 2 * Real.cos (q 0 / 2) * Real.sin (q 1 / 2) * Real.cos (q 2 / 2) := by
  rw [tetSymbol_eq_trig_one, ofReal_I_im]
theorem tetSymbol_re_two (q : Fin 3 → ℝ) :
    (tetSymbol q 2).re = -2 * Real.sin (q 0 / 2) * Real.sin (q 1 / 2) * Real.cos (q 2 / 2) := by
  rw [tetSymbol_eq_trig_two, ofReal_I_re]
theorem tetSymbol_im_two (q : Fin 3 → ℝ) :
    (tetSymbol q 2).im = 2 * Real.cos (q 0 / 2) * Real.cos (q 1 / 2) * Real.sin (q 2 / 2) := by
  rw [tetSymbol_eq_trig_two, ofReal_I_im]

private lemma sin_or_cos_ne_zero (x : ℝ) : Real.sin x ≠ 0 ∨ Real.cos x ≠ 0 := by
  by_contra h; push Not at h
  have h1 := Real.sin_sq_add_cos_sq x; rw [h.1, h.2] at h1; norm_num at h1

/-- Exact continuous zero locus of $\underline{D}(\underline{q})$: it vanishes iff all
$\sin(q_i / 2) = 0$ or all $\cos(q_i / 2) = 0$. -/
theorem tetSymbol_eq_zero_iff (q : Fin 3 → ℝ) :
    tetSymbol q = 0 ↔
      (∀ i : Fin 3, Real.sin (q i / 2) = 0) ∨ (∀ i : Fin 3, Real.cos (q i / 2) = 0) := by
  constructor
  · intro h0
    let s : Fin 3 → ℝ := fun i ↦ Real.sin (q i / 2)
    let c : Fin 3 → ℝ := fun i ↦ Real.cos (q i / 2)
    have hre : ∀ i, (tetSymbol q i).re = 0 := fun i ↦ by rw [h0, Pi.zero_apply, Complex.zero_re]
    have him : ∀ i, (tetSymbol q i).im = 0 := fun i ↦ by rw [h0, Pi.zero_apply, Complex.zero_im]
    have hr0 : c 0 * (s 1 * s 2) = 0 := by linarith [hre 0, tetSymbol_re_zero q]
    have hi0 : s 0 * (c 1 * c 2) = 0 := by linarith [him 0, tetSymbol_im_zero q]
    have hr1 : s 0 * (c 1 * s 2) = 0 := by linarith [hre 1, tetSymbol_re_one q]
    have hi1 : c 0 * (s 1 * c 2) = 0 := by linarith [him 1, tetSymbol_im_one q]
    have hr2 : s 0 * (s 1 * c 2) = 0 := by linarith [hre 2, tetSymbol_re_two q]
    have hi2 : c 0 * (c 1 * s 2) = 0 := by linarith [him 2, tetSymbol_im_two q]
    by_cases hs0 : s 0 = 0
    · left
      have hc0 := (sin_or_cos_ne_zero (q 0 / 2)).resolve_left (not_not.mpr hs0)
      have hs1 : s 1 = 0 := by
        by_contra hne; exact (sin_or_cos_ne_zero (q 2 / 2)).elim
          (· (((mul_eq_zero.mp hr0).resolve_left hc0 |> mul_eq_zero.mp).resolve_left hne))
          (· (((mul_eq_zero.mp hi1).resolve_left hc0 |> mul_eq_zero.mp).resolve_left hne))
      have hc1 := (sin_or_cos_ne_zero (q 1 / 2)).resolve_left (not_not.mpr hs1)
      have hs2 : s 2 = 0 :=
        ((mul_eq_zero.mp hi2).resolve_left hc0 |> mul_eq_zero.mp).resolve_left hc1
      intro i; fin_cases i <;> assumption
    · right
      have hc1 : c 1 = 0 := by
        by_contra hne; exact (sin_or_cos_ne_zero (q 2 / 2)).elim
          (· (((mul_eq_zero.mp hr1).resolve_left hs0 |> mul_eq_zero.mp).resolve_left hne))
          (· (((mul_eq_zero.mp hi0).resolve_left hs0 |> mul_eq_zero.mp).resolve_left hne))
      have hs1 := (sin_or_cos_ne_zero (q 1 / 2)).resolve_right (not_not.mpr hc1)
      have hc2 : c 2 = 0 :=
        ((mul_eq_zero.mp hr2).resolve_left hs0 |> mul_eq_zero.mp).resolve_left hs1
      have hs2 := (sin_or_cos_ne_zero (q 2 / 2)).resolve_right (not_not.mpr hc2)
      have hc0 : c 0 = 0 := (mul_eq_zero.mp hr0).resolve_right (mul_ne_zero hs1 hs2)
      intro i; fin_cases i <;> assumption
  · rintro (h | h) <;> ext i <;> fin_cases i <;>
      first
      | (change tetSymbol q 0 = 0; rw [tetSymbol_eq_trig_zero, h 0, h 1, h 2]; simp)
      | (change tetSymbol q 1 = 0; rw [tetSymbol_eq_trig_one, h 0, h 1, h 2]; simp)
      | (change tetSymbol q 2 = 0; rw [tetSymbol_eq_trig_two, h 0, h 1, h 2]; simp)

theorem tetSymbol_piMode (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) :
    tetSymbol (qVec N (piMode N)) = 0 := by
  rw [tetSymbol_eq_zero_iff]; right; intro i; rw [qVec_piMode N hN, Real.cos_pi_div_two]

/-- Exact discrete zero locus of $\underline{D}(\underline{q})$ (Section `subsec:FT`,
lines 526–529): $\underline{D}(\underline{q}(h)) = 0 \iff h = 0 \lor h = \underline{\pi}$. -/
theorem tetSymbol_qVec_eq_zero_iff (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (h : Cell N) : tetSymbol (qVec N h) = 0 ↔ h = 0 ∨ h = piMode N := by
  rw [tetSymbol_eq_zero_iff]; constructor
  · rintro (hsin | hcos)
    · left; apply qVec_injective N; ext i; rw [qVec_zero, Pi.zero_apply]; by_contra hne
      exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (by linarith [qVec_nonneg N h i])
        fun he ↦ hne (by linarith)) (by linarith [qVec_lt_two_pi N h i])).ne' (hsin i)
    · right; apply qVec_injective N; ext i; rw [qVec_piMode N hN]
      rcases lt_trichotomy (qVec N h i / 2) (Real.pi / 2) with h1 | h1 | h1
      · exact absurd (hcos i) (Real.cos_pos_of_mem_Ioo ⟨by linarith [qVec_nonneg N h i,
          Real.pi_pos], h1⟩).ne'
      · linarith
      · linarith [Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith [qVec_lt_two_pi N h i,
          Real.pi_pos]), hcos i]
  · rintro (rfl | rfl)
    · left; intro i; simp
    · right; intro i; rw [qVec_piMode N hN, Real.cos_pi_div_two]

/-- Exact discrete zero locus of every subgrid stencil symbol
$\underline{D}^{(Kk)}(\underline{q})$. -/
theorem tetSubSymbol_qVec_eq_zero_iff (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) (k : DispSubgrid) (h : Cell N) :
    tetSubSymbol K k (qVec N h) = 0 ↔ h = 0 ∨ h = piMode N := by
  have hns : (fun i ↦ -star (tetSymbol (qVec N h) i)) = 0 ↔ tetSymbol (qVec N h) = 0 :=
    ⟨fun h0 ↦ funext fun i ↦ by simpa using congrFun h0 i, fun h0 ↦ funext fun i ↦ by simp [h0]⟩
  cases K <;> cases k <;> simp only [tetSubSymbol_A_one, tetSubSymbol_A_two,
    tetSubSymbol_B_one, tetSubSymbol_B_two, hns] <;> exact tetSymbol_qVec_eq_zero_iff N hN h

end TetSymbolProperties

/-! ### 5. Reality and Conjugation Symmetries for Real Fields -/

section RealityConjugation

/-- Half-voxel conjugation sign $\prod_{i=1}^3 (-1)^{\mathbf{1}_{h_i \ne 0}} \in \{+1, -1\}$
relating $\overline{\underline{u}(\underline{q}(h))}$ and $\underline{u}(\underline{q}(-h))$
for real displacement fields on the corner grid. -/
def conjSign (N : Fin 3 → ℕ) (h : Cell N) : ℂ :=
  ∏ i : Fin 3, if h i = 0 then (1 : ℂ) else -1

theorem conjSign_def (N : Fin 3 → ℕ) (h : Cell N) :
    conjSign N h = ∏ i : Fin 3, if h i = 0 then (1 : ℂ) else -1 := by rfl
@[simp, grind =] theorem conjSign_apply (N : Fin 3 → ℕ) (h : Cell N) :
    conjSign N h = ∏ i : Fin 3, if h i = 0 then (1 : ℂ) else -1 := by rfl

theorem conjSign_sq (N : Fin 3 → ℕ) (h : Cell N) : conjSign N h * conjSign N h = 1 := by
  rw [conjSign_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ by split_ifs <;> norm_num

theorem conjSign_zero (N : Fin 3 → ℕ) : conjSign N 0 = 1 := by simp [conjSign_apply]
theorem conjSign_neg (N : Fin 3 → ℕ) (h : Cell N) : conjSign N (-h) = conjSign N h := by
  simp [conjSign_apply]
theorem star_conjSign (N : Fin 3 → ℕ) (h : Cell N) :
    star (conjSign N h) = conjSign N h := by
  rw [conjSign_apply, star_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

theorem conjSign_piMode (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i)) :
    conjSign N (piMode N) = -1 := by
  rw [conjSign_apply]
  have hne : ∀ i : Fin 3, piMode N i ≠ 0 := fun i h0 ↦ by
    have hv := congrArg ZMod.val h0; rw [piMode_val, ZMod.val_zero] at hv
    rcases hN i with ⟨m, hm⟩; have := NeZero.pos (N i); omega
  simp only [hne, ↓reduceIte, Fin.prod_univ_three]; norm_num

theorem qVec_neg (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h : Cell N) (i : Fin 3) :
    qVec N (-h) i = if h i = 0 then 0 else 2 * Real.pi - qVec N h i := by
  simp only [qVec_def, Pi.neg_apply]; split_ifs with hi
  · rw [hi, neg_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div]
  · have hval_lt : (h i).val < N i := ZMod.val_lt (h i)
    have hneg_val : (-h i).val = N i - (h i).val := by rw [ZMod.neg_val, ite_eq_right hi]
    have hNne : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N i))
    rw [hneg_val, Nat.cast_sub hval_lt.le]; field_simp [hNne]

theorem halfShiftPhase_mul_neg (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h : Cell N) :
    halfShiftPhase N h * halfShiftPhase N (-h) = conjSign N h := by
  rw [halfShiftPhase_eq, halfShiftPhase_eq, ← Complex.exp_add, conjSign_apply]
  have harg : Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) / 2 +
      Complex.I * ∑ i : Fin 3, (qVec N (-h) i : ℂ) / 2 =
      ∑ i : Fin 3, Complex.I * (((qVec N h i + qVec N (-h) i : ℝ) : ℂ) / 2) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [harg, Complex.exp_sum]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [qVec_neg N h i]; split_ifs with hi
  · simp [qVec_def, hi]
  · rw [show Complex.I * (((qVec N h i + (2 * Real.pi - qVec N h i) : ℝ) : ℂ) / 2) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

/-- Reality conjugation identity for `scDFT` of a real scalar field. -/
theorem star_scDFT_ofReal {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (f : Cell N → ℝ) (h : Cell N) :
    star (scDFT (fun r ↦ (f r : ℂ)) h) = scDFT (fun r ↦ (f r : ℂ)) (-h) := by
  rw [scDFT_apply, scDFT_apply, smul_eq_mul, smul_eq_mul, Complex.star_def, map_mul, map_sum,
    show starRingEnd ℂ ((cellCard N : ℂ)⁻¹) = (cellCard N : ℂ)⁻¹ by simp]
  refine congrArg ((cellCard N : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
  have hch : star (cellAddChar N h (-r)) = cellAddChar N (-h) (-r) := by
    rw [star_cellAddChar, cellAddChar_neg_left, AddChar.neg_apply, neg_neg]
  rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.star_def, hch]

/-- Reality conjugation identity for `strainSubgridDFT` of a real scalar field. -/
theorem star_strainSubgridDFT_ofReal {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) (f : Cell N → ℝ) (h : Cell N) :
    star (strainSubgridDFT hN K (fun r ↦ (f r : ℂ)) h) =
      strainSubgridDFT hN K (fun r ↦ (f r : ℂ)) (-h) := by
  have h1 : restrictStrain hN K (fun r ↦ (f r : ℂ)) =
      fun r ↦ ((restrictStrain hN K f r : ℝ) : ℂ) := by
    ext r; simp only [restrictStrain_apply]; split_ifs <;> simp
  rw [strainSubgridDFT_def, h1, star_scDFT_ofReal]

/-- Entrywise reality conjugation identity for `strainSubgridDFT` of a real matrix field. -/
theorem star_strainSubgridDFT_ofReal_matrix {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (hN : ∀ i, Even (N i)) (K : StrainSubgrid)
    (A : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (h : Cell N) (i j : Fin 3) :
    star (strainSubgridDFT hN K (fun r ↦ (A r).map Complex.ofReal) h i j) =
      strainSubgridDFT hN K (fun r ↦ (A r).map Complex.ofReal) (-h) i j := by
  rw [strainSubgridDFT_matrix_apply, strainSubgridDFT_matrix_apply]
  simpa only [Matrix.map_apply] using star_strainSubgridDFT_ofReal hN K (fun r ↦ A r i j) h

/-- Reality conjugation identity for `dispDFT` of a real scalar field, carrying `conjSign N h`. -/
theorem star_dispDFT_ofReal {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    (u : Cell N → ℝ) (h : Cell N) :
    star (dispDFT (fun r ↦ (u r : ℂ)) h) = conjSign N h * dispDFT (fun r ↦ (u r : ℂ)) (-h) := by
  rw [dispDFT_apply, dispDFT_apply, smul_eq_mul, smul_eq_mul, star_mul', star_star,
    star_scDFT_ofReal, ← halfShiftPhase_mul_neg N h, mul_assoc (halfShiftPhase N h),
    ← mul_assoc (halfShiftPhase N (-h)), halfShiftPhase_mul_star N (-h), one_mul]

/-- Reality conjugation identity for `dispSubgridDFT` of a real scalar field. -/
theorem star_dispSubgridDFT_ofReal {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) (u : Cell N → ℝ) (h : Cell N) :
    star (dispSubgridDFT hN k (fun r ↦ (u r : ℂ)) h) =
      conjSign N h * dispSubgridDFT hN k (fun r ↦ (u r : ℂ)) (-h) := by
  have h1 : restrictDisp hN k (fun r ↦ (u r : ℂ)) =
      fun r ↦ ((restrictDisp hN k u r : ℝ) : ℂ) := by
    ext r; simp only [restrictDisp_apply]; split_ifs <;> simp
  rw [dispSubgridDFT_def, h1, star_dispDFT_ofReal]

/-- Componentwise reality conjugation identity for `dispSubgridDFT` of a real vector field. -/
theorem star_dispSubgridDFT_ofReal_vec {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) (h : Cell N) (i : Fin 3) :
    star (dispSubgridDFT hN k (fun r j ↦ (u r j : ℂ)) h i) =
      conjSign N h * dispSubgridDFT hN k (fun r j ↦ (u r j : ℂ)) (-h) i := by
  rw [dispSubgridDFT_pi_apply, dispSubgridDFT_pi_apply]
  exact star_dispSubgridDFT_ofReal hN k (fun r ↦ u r i) h

/-- Conjugation symmetry of `tetSymbol` under `h ↦ -h`, carrying `conjSign N h`. -/
theorem tetSymbol_qVec_neg (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h : Cell N) (i : Fin 3) :
    tetSymbol (qVec N (-h)) i = conjSign N h * star (tetSymbol (qVec N h) i) := by
  rw [tetSymbol_def, star_tetSymbol_eq, mul_left_comm (conjSign N h) (1 / 2 : ℂ)]
  refine congrArg ((1 / 2 : ℂ) * ·) ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : Complex.exp (Complex.I * ∑ j : Fin 3, (qVec N (-h) j : ℂ) *
      (cornerHalfCoord a j : ℂ)) = conjSign N h * star (Complex.exp (Complex.I *
        ∑ j : Fin 3, (qVec N h j : ℂ) * (cornerHalfCoord a j : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal]
    rw [Finset.mul_sum, show (-Complex.I * ∑ j : Fin 3, (qVec N h j : ℂ) *
        (cornerHalfCoord a j : ℂ)) = ∑ j : Fin 3, (-Complex.I *
          ((qVec N h j : ℂ) * (cornerHalfCoord a j : ℂ))) by rw [← Finset.mul_sum],
      Complex.exp_sum, Complex.exp_sum, conjSign_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [qVec_neg N h j]; split_ifs with hj
    · simp [qVec_def, hj]
    · rw [← Complex.exp_pi_mul_I, ← Complex.exp_add,
        show Complex.I * (((2 * Real.pi - qVec N h j : ℝ) : ℂ) * (cornerHalfCoord a j : ℂ)) =
          (cornerOffset a j : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi * Complex.I +
            -Complex.I * ((qVec N h j : ℂ) * (cornerHalfCoord a j : ℂ))) by
          simp only [cornerHalfCoord_eq, Complex.ofReal_sub, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_intCast,
            Complex.ofReal_div, Complex.ofReal_one]
          ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hterm]; ring

/-- Conjugation symmetry of `tetSubSymbol K k` under `h ↦ -h`, carrying `conjSign N h`. -/
theorem tetSubSymbol_qVec_neg (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (K : StrainSubgrid) (k : DispSubgrid) (h : Cell N) (i : Fin 3) :
    tetSubSymbol K k (qVec N (-h)) i =
      conjSign N h * star (tetSubSymbol K k (qVec N h) i) := by
  cases K <;> cases k
  · simp only [tetSubSymbol_A_one, tetSymbol_qVec_neg]
  · simp only [tetSubSymbol_A_two, star_neg, star_star, mul_neg]
    rw [tetSymbol_qVec_neg, star_mul', star_conjSign, star_star, mul_comm]
  · simp only [tetSubSymbol_B_one, star_neg, star_star, mul_neg]
    rw [tetSymbol_qVec_neg, star_mul', star_conjSign, star_star, mul_comm]
  · simp only [tetSubSymbol_B_two, tetSymbol_qVec_neg]

end RealityConjugation

end Papers.arxiv_2405_11168
