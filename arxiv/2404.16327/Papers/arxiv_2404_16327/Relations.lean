module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Du, Yi Jiang, "Generalized Step-Chirp
   Sequences With Flexible Bandwidth", arXiv:2404.16327 (v1), https://arxiv.org/abs/2404.16327v1,
   DOI: https://doi.org/10.1109/ISIT57864.2024.10619148. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16327.ContinuousChirp

/-!
# Relations Between GSC Sequences, the DFT Codebook, and Generalized Chirp Sequences

This module formalizes Sections III-B.1 and III-B.2 of Cheng Du and Yi Jiang,
*Generalized Step-Chirp Sequences With Flexible Bandwidth* (`arXiv:2404.16327v1`, lines 325–344),
under standard Lean axioms:

1. **GSC Sequence and DFT Codebook (Section III-B.1)**: setting $m = N$ and $\gamma = 1 / N$
   reduces the GSC sequence to the DFT codeword $\mathbf{d}(u_0)$ with entries
   $\frac{1}{\sqrt{N}} e^{j \frac{2\pi}{N} b n}$, digital passband
   $[\frac{2\pi}{N}(b - 1/2), \frac{2\pi}{N}(b + 1/2)]$, and beam-pointing direction
   $u_0 = \frac{2b}{N} \bmod [-1, 1)$. Every vector in the standard $N$-element DFT codebook
   $\mathcal{T}$ is realized as a valid GSC sequence.
2. **GSC Sequence and Generalized Chirp (GC) Sequence (Section III-B.2)**: setting $m = 1$
   recovers the generalized chirp (GC) sequence
   $\frac{1}{\sqrt{N}} \omega_N^{\gamma n(n + 2b - 1) / 2}$. For integer $b \in \mathbb{Z}$ and
   rational $\gamma = p / q$, every GSC sample phase lies on the $P$-point unit-circle
   constellation $\{\frac{2\pi r}{P} \mid r \in \mathbb{Z}_P\}$ with
   $P = N q / \gcd(N q, m p)$ and phase resolution $R_{\mathrm{gsc}} = 2\pi / P$, satisfying
   $R_{\mathrm{gc}} \le R_{\mathrm{gsc}} \le m R_{\mathrm{gc}}$, with equality
   $R_{\mathrm{gsc}} = m R_{\mathrm{gc}}$ when $p = 1$ and $m \mid N$.

## Main declarations

* `Papers.arxiv_2404_16327.gscSeq_dft_eq_exp`, `Papers.arxiv_2404_16327.gscPassband_dft`,
  `Papers.arxiv_2404_16327.gscBeamDir_dft`, `Papers.arxiv_2404_16327.gscSeq_dft_eq_dftCodeword`,
  `Papers.arxiv_2404_16327.exists_gsc_eq_dftCodeword`: Section III-B.1 DFT reduction.
* `Papers.arxiv_2404_16327.gscSeq_one_eq_gcSeq`,
  `Papers.arxiv_2404_16327.exists_int_mul_gscPhaseRes`,
  `Papers.arxiv_2404_16327.gscSeq_mem_phaseConstellation`,
  `Papers.arxiv_2404_16327.gcPhaseRes_le_gscPhaseRes`,
  `Papers.arxiv_2404_16327.gscPhaseRes_le_mul_gcPhaseRes`,
  `Papers.arxiv_2404_16327.gscPhaseRes_p_eq_one`: Section III-B.2 GC reduction and phase
  resolution bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_16327

open PaperLib.InformationTheory

/-! ### Section III-B.1: GSC Sequence and DFT Codebook -/

/-- When $m = N$ and $\gamma = 1 / N$, every sample index $n < N$ has
$k = \lfloor n / N \rfloor = 0$ and $l = n \bmod N = n$, so $\zeta_n = \frac{1}{N} b n$. -/
theorem gscZeta_dft {N : ℕ} (b : ℝ) {n : ℕ} (hn : n < N) :
    gscZeta (1 / (N : ℝ)) b N n = (1 / (N : ℝ)) * b * (n : ℝ) := by
  rw [gscZeta_def, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
  push_cast
  ring

/-- When $m = N > 0$ and $\gamma = 1 / N$, the scaled phase exponent $N \zeta_n$ equals $b n$ for
every $n < N$. -/
theorem mul_gscZeta_dft {N : ℕ} (hN : 0 < N) (b : ℝ) {n : ℕ} (hn : n < N) :
    (N : ℝ) * gscZeta (1 / (N : ℝ)) b N n = b * (n : ℝ) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [gscZeta_dft b hn]
  field_simp [hNR]

/-- For $m = N$ and $\gamma = 1 / N$, the $n$-th entry of the GSC sequence is
$\frac{1}{\sqrt{N}} \omega_N^{b n}$. -/
theorem gscSeq_dft {N : ℕ} (hN : 0 < N) (b : ℝ) (n : Fin N) :
    gscSeq N N (1 / (N : ℝ)) b n =
      (1 / Real.sqrt (N : ℝ) : ℝ) * omegaNExp N (b * (n.1 : ℝ)) := by
  rw [gscSeq_def, mul_gscZeta_dft hN b n.2]

/-- Exponential form of the degenerated GSC sequence with $m = N$ and $\gamma = 1 / N$ (Eq. (21)):
$g_n = \frac{1}{\sqrt{N}} \exp\left(j \frac{2\pi b n}{N}\right)$. -/
theorem gscSeq_dft_eq_exp {N : ℕ} (hN : 0 < N) (b : ℝ) (n : Fin N) :
    gscSeq N N (1 / (N : ℝ)) b n =
      (1 / Real.sqrt (N : ℝ) : ℝ) *
        Complex.exp (Complex.I * (2 * Real.pi * b * (n.1 : ℝ) / (N : ℝ))) := by
  rw [gscSeq_dft hN b n, omegaNExp_def]
  congr 2; push_cast; ring

/-- For $m = N$ and $\gamma = 1 / N$, the lower digital passband edge is
$\omega_0 = \frac{2\pi}{N}(b - 1/2)$. -/
theorem gscOmega0_dft {N : ℕ} (hN : 0 < N) (b : ℝ) :
    gscOmega0 N N (1 / (N : ℝ)) b = (2 * Real.pi / (N : ℝ)) * (b - 1 / 2) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [gscOmega0_def]
  field_simp [hNR]

/-- For $m = N$ and $\gamma = 1 / N$, the digital passband of the GSC sequence is
$\left[\frac{2\pi}{N}(b - 1/2), \frac{2\pi}{N}(b + 1/2)\right]$ (Eq. (22)). -/
theorem gscPassband_dft {N : ℕ} (hN : 0 < N) (b : ℝ) :
    gscPassband N N (1 / (N : ℝ)) b =
      Set.Icc ((2 * Real.pi / (N : ℝ)) * (b - 1 / 2))
        ((2 * Real.pi / (N : ℝ)) * (b + 1 / 2)) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [gscPassband_def, gscOmega0_dft hN b]
  congr 1
  field_simp [hNR]
  ring

/-- For $m = N$ and $\gamma = 1 / N$, the beam-pointing direction is
$u_0 = \frac{2b}{N} \bmod [-1, 1)$. -/
theorem gscBeamDir_dft {N : ℕ} (hN : 0 < N) (b : ℝ) :
    gscBeamDir N N (1 / (N : ℝ)) b = modIco (-1) 1 (2 * b / (N : ℝ)) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [gscBeamDir_def]
  congr 1
  field_simp [hNR]
  ring

/-- The degenerated GSC sequence with $m = N$ and $\gamma = 1 / N$ coincides with the DFT codeword
$\mathbf{d}(u_0)$ pointing at $u_0 = \frac{2b}{N} \bmod [-1, 1)$. -/
theorem gscSeq_dft_eq_dftCodeword {N : ℕ} (hN : 0 < N) (b : ℝ) :
    gscSeq N N (1 / (N : ℝ)) b = dftCodeword N (gscBeamDir N N (1 / (N : ℝ)) b) := by
  ext n
  rw [gscSeq_dft_eq_exp hN b n, dftCodeword_def, gscBeamDir_dft hN b]
  congr 1
  set u₀ : ℝ := modIco (-1) 1 (2 * b / (N : ℝ))
  rcases ((isModIco_def (-1) 1 _ _).mp
    (isModIco_modIco (by norm_num : (-1 : ℝ) < 1) (2 * b / (N : ℝ)))).2 with ⟨z, hz⟩
  have habs : |(-1 : ℝ) - 1| = 2 := by norm_num
  rw [habs] at hz
  have h2b : 2 * b / (N : ℝ) = u₀ + 2 * (z : ℝ) := by linarith
  have hreal :
      2 * Real.pi * b * (n.1 : ℝ) / (N : ℝ) =
        Real.pi * (n.1 : ℝ) * u₀ + ((n.1 : ℝ) * (z : ℝ)) * (2 * Real.pi) := by
    calc
      2 * Real.pi * b * (n.1 : ℝ) / (N : ℝ) =
          Real.pi * (n.1 : ℝ) * (2 * b / (N : ℝ)) := by ring
      _ = Real.pi * (n.1 : ℝ) * (u₀ + 2 * (z : ℝ)) := by rw [h2b]
      _ = Real.pi * (n.1 : ℝ) * u₀ + ((n.1 : ℝ) * (z : ℝ)) * (2 * Real.pi) := by ring
  have harg :
      Complex.I * (2 * (Real.pi : ℂ) * (b : ℂ) * ((n.1 : ℝ) : ℂ) / ((N : ℝ) : ℂ)) =
        Complex.I * (Real.pi : ℂ) * ((n.1 : ℝ) : ℂ) * (u₀ : ℂ) +
          (((n.1 : ℤ) * z : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hcast :
        (2 * (Real.pi : ℂ) * (b : ℂ) * ((n.1 : ℝ) : ℂ) / ((N : ℝ) : ℂ)) =
          ((2 * Real.pi * b * (n.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, hreal]
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Frequency offset $b_i = i + \frac{1 - N}{2}$ that steers the $m = N, \gamma = 1 / N$ GSC
sequence to the $i$-th standard DFT codebook direction $u_0 = \frac{2i + 1}{N} - 1 \in \mathcal{T}$.
-/
def dftCodebookOffset (N : ℕ) (i : Fin N) : ℝ :=
  (i.1 : ℝ) + (1 - (N : ℝ)) / 2

/-- Unfolding equation for `dftCodebookOffset`. -/
theorem dftCodebookOffset_def (N : ℕ) (i : Fin N) :
    dftCodebookOffset N i = (i.1 : ℝ) + (1 - (N : ℝ)) / 2 := by
  rfl

/-- With $b = \mathrm{dftCodebookOffset}\ N\ i$, the GSC beam direction equals the $i$-th standard
DFT codebook direction `dftDirection N i`. -/
theorem gscBeamDir_dft_dftCodebookOffset {N : ℕ} (hN : 0 < N) (i : Fin N) :
    gscBeamDir N N (1 / (N : ℝ)) (dftCodebookOffset N i) = dftDirection N i := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [gscBeamDir_dft hN]
  have h2b : 2 * dftCodebookOffset N i / (N : ℝ) = dftDirection N i := by
    rw [dftCodebookOffset_def, dftDirection_def]
    field_simp [hNR]
    ring
  rw [h2b]
  have hmem := dftDirection_mem_Ioo N i
  exact modIco_eq_self ⟨hmem.1.le, hmem.2⟩

/-- With $b = \mathrm{dftCodebookOffset}\ N\ i$, the degenerated GSC sequence equals the $i$-th
standard DFT codebook vector $\mathbf{d}(\mathrm{dftDirection}\ N\ i)$. -/
theorem gscSeq_dft_dftCodebookOffset {N : ℕ} (hN : 0 < N) (i : Fin N) :
    gscSeq N N (1 / (N : ℝ)) (dftCodebookOffset N i) =
      dftCodeword N (dftDirection N i) := by
  rw [gscSeq_dft_eq_dftCodeword hN, gscBeamDir_dft_dftCodebookOffset hN i]

/-- Every codeword in the standard $N$-element DFT codebook $\mathcal{T}$ is realized as a valid
Theorem-1 GSC sequence with $m = N$ and $\gamma = 1 / N$. -/
theorem exists_gsc_eq_dftCodeword {N : ℕ} (hN : 0 < N) (i : Fin N) :
    ∃ (m : ℕ) (γ b : ℝ), m ∣ N ∧ 1 / (N : ℝ) ≤ γ ∧ γ ≤ 1 ∧
      gscSeq N m γ b = dftCodeword N (dftDirection N i) ∧
      gscBeamDir N m γ b = dftDirection N i :=
  ⟨N, 1 / (N : ℝ), dftCodebookOffset N i, dvd_refl N, le_rfl,
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.one_le_cast.mpr hN),
    gscSeq_dft_dftCodebookOffset hN i,
    gscBeamDir_dft_dftCodebookOffset hN i⟩

/-! ### Section III-B.2: GSC Sequence, GC Sequence, and Phase Resolution -/

/-- When $m = 1$, $k = \lfloor n / 1 \rfloor = n$ and $l = n \bmod 1 = 0$, so
$\zeta_n = \gamma \frac{n(n + 2b - 1)}{2}$. -/
theorem gscZeta_one (γ b : ℝ) (n : ℕ) :
    gscZeta γ b 1 n = γ * ((n : ℝ) * ((n : ℝ) + 2 * b - 1) / 2) := by
  rw [gscZeta_def, Nat.div_one, Nat.mod_one]
  push_cast
  ring

theorem isConstantModulus_gcSeq (N : ℕ) (γ b : ℝ) :
    IsConstantModulus (gcSeq N γ b) := by
  rw [isConstantModulus_def]
  intro n
  rw [gcSeq_def, norm_mul, norm_omegaNExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]

@[simp, grind =]
theorem sequenceEnergy_gcSeq {N : ℕ} (hN : 0 < N) (γ b : ℝ) :
    sequenceEnergy (gcSeq N γ b) = 1 :=
  (isConstantModulus_gcSeq N γ b).sequenceEnergy_eq_one hN

/-- Setting $m = 1$ in the GSC sequence family recovers the generalized chirp (GC) sequence. -/
theorem gscSeq_one_eq_gcSeq (N : ℕ) (γ b : ℝ) :
    gscSeq N 1 γ b = gcSeq N γ b := by
  ext n
  rw [gscSeq_def, Nat.cast_one, one_mul, gscZeta_one, gcSeq_def]

/-- At $m = 1$, the GSC phase resolution coincides with the GC phase resolution. -/
@[simp, grind =]
theorem gscPhaseRes_one (N p q : ℕ) : gscPhaseRes N 1 p q = gcPhaseRes N p q := by
  simp [gscPhaseRes_def, gcPhaseRes_def]

private theorem exists_int_half_mul_sub_one (k : ℕ) :
    ∃ t : ℤ, (k : ℝ) * ((k : ℝ) - 1) / 2 = (t : ℝ) := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨t + (k : ℤ), ?_⟩
    push_cast
    linarith

/-- Helper reducing any integer multiple $r \cdot \frac{2\pi}{P}$ of a $P$-point phase lattice
into a canonical constellation point $\frac{2\pi r'}{P}$ with $r' \in \mathbb{Z}_P$. -/
theorem exp_int_mul_two_pi_div_eq_fin {P : ℕ} (hP : 0 < P) (r : ℤ) :
    ∃ r' : Fin P,
      Complex.exp (Complex.I * ((r : ℝ) * (2 * Real.pi / (P : ℝ)) : ℝ)) =
        Complex.exp (Complex.I * (2 * Real.pi * (r'.1 : ℝ) / (P : ℝ))) := by
  have hPZ : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP
  have hmod_nonneg : 0 ≤ r % (P : ℤ) := Int.emod_nonneg r hPZ.ne'
  have hmod_lt : r % (P : ℤ) < (P : ℤ) := Int.emod_lt_of_pos r hPZ
  refine ⟨⟨(r % (P : ℤ)).toNat, by omega⟩, ?_⟩
  have hcast : (((r % (P : ℤ)).toNat : ℕ) : ℤ) = r % (P : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hdiv : (r : ℝ) = ((r / (P : ℤ) : ℤ) : ℝ) * (P : ℝ) + ((r % (P : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.ediv_mul_add_emod r (P : ℤ)).symm
  have hPC : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have harg :
      Complex.I * (((r : ℝ) * (2 * Real.pi / (P : ℝ)) : ℝ) : ℂ) =
        Complex.I * (2 * (Real.pi : ℂ) * ((((r % (P : ℤ)).toNat : ℕ) : ℝ) : ℂ) / ((P : ℝ) : ℂ)) +
          ((r / (P : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hr' : ((((r % (P : ℤ)).toNat : ℕ) : ℝ)) = ((r % (P : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hcast
    rw [hr', hdiv]
    push_cast
    field_simp [hPC]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- For integer offset $b \in \mathbb{Z}$ and rational bandwidth $\gamma = p / q$ ($0 < N, m, q$),
every GSC sample phase $\phi_n = \frac{2\pi}{N} m \zeta_n$ is an integer multiple of
`gscPhaseRes N m p q` $= \frac{2\pi}{N q / \gcd(N q, m p)}$. -/
theorem exists_int_mul_gscPhaseRes {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (p : ℕ) {q : ℕ}
    (hq : 0 < q) (b : ℤ) (n : ℕ) :
    ∃ r : ℤ,
      (2 * Real.pi / (N : ℝ)) * (m : ℝ) * gscZeta ((p : ℝ) / (q : ℝ)) (b : ℝ) m n =
        (r : ℝ) * gscPhaseRes N m p q := by
  set k : ℕ := n / m
  set l : ℕ := n % m
  rcases exists_int_half_mul_sub_one k with ⟨t, ht⟩
  set z : ℤ := t * (m : ℤ) + (k : ℤ) * (l : ℤ) + b * (n : ℤ)
  have hz :
      ((k : ℝ) * ((k : ℝ) - 1) / 2) * (m : ℝ) + (k : ℝ) * (l : ℝ) + (b : ℝ) * (n : ℝ) =
        (z : ℝ) := by
    rw [ht]; dsimp [z]; push_cast; ring
  set g : ℕ := Nat.gcd (N * q) (m * p)
  set P₀ : ℕ := (N * q) / g
  set M₀ : ℕ := (m * p) / g
  have hNq_pos : 0 < N * q := Nat.mul_pos hN hq
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (m * p) hNq_pos
  have hg_dvd_Nq : g ∣ N * q := Nat.gcd_dvd_left (N * q) (m * p)
  have hg_dvd_mp : g ∣ m * p := Nat.gcd_dvd_right (N * q) (m * p)
  have hP₀_mul : P₀ * g = N * q := Nat.div_mul_cancel hg_dvd_Nq
  have hM₀_mul : M₀ * g = m * p := Nat.div_mul_cancel hg_dvd_mp
  have hP₀_pos : 0 < P₀ := Nat.div_pos (Nat.le_of_dvd hNq_pos hg_dvd_Nq) hg_pos
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hP₀R : (P₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP₀_pos.ne'
  have hP₀_cast : (P₀ : ℝ) * (g : ℝ) = (N : ℝ) * (q : ℝ) := by exact_mod_cast hP₀_mul
  have hM₀_cast : (M₀ : ℝ) * (g : ℝ) = (m : ℝ) * (p : ℝ) := by exact_mod_cast hM₀_mul
  have hp_eq : (p : ℝ) = (M₀ : ℝ) * (g : ℝ) / (m : ℝ) := by
    rw [hM₀_cast, mul_div_cancel_left₀ _ hmR]
  refine ⟨(M₀ : ℤ) * z, ?_⟩
  rw [gscZeta_def]
  change (2 * Real.pi / (N : ℝ)) * (m : ℝ) *
      (((p : ℝ) / (q : ℝ)) *
        (((k : ℝ) * ((k : ℝ) - 1) / 2) * (m : ℝ) + (k : ℝ) * (l : ℝ) + (b : ℝ) * (n : ℝ))) =
    (((M₀ : ℤ) * z : ℤ) : ℝ) * gscPhaseRes N m p q
  rw [hz, gscPhaseRes_def]
  change (2 * Real.pi / (N : ℝ)) * (m : ℝ) * ((p : ℝ) / (q : ℝ) * (z : ℝ)) =
    (((M₀ : ℤ) * z : ℤ) : ℝ) * (2 * Real.pi / (P₀ : ℝ))
  push_cast
  rw [hp_eq, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hP₀R]
  have h1 :
      2 * Real.pi * (m : ℝ) / (N : ℝ) *
          ((M₀ : ℝ) * (g : ℝ) / (m : ℝ) / (q : ℝ) * (z : ℝ)) * (P₀ : ℝ) =
        2 * Real.pi * ((M₀ : ℝ) * (g : ℝ)) * (z : ℝ) * (P₀ : ℝ) / ((N : ℝ) * (q : ℝ)) := by
    field_simp [hNR, hmR, hqR]
  rw [h1, ← hP₀_cast]
  field_simp [hP₀R, hgR]

/-- Every entry of the GSC sequence with $b \in \mathbb{Z}$ and $\gamma = p / q$ has phase in the
$P$-point constellation $\{\frac{2\pi r}{P} \mid r \in \mathbb{Z}_P\}$, where
$P = N q / \gcd(N q, m p)$ (Section III-B.2, Eq. (23)). -/
theorem gscSeq_mem_phaseConstellation {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (p : ℕ) {q : ℕ}
    (hq : 0 < q) (b : ℤ) (n : Fin N) :
    let P : ℕ := (N * q) / Nat.gcd (N * q) (m * p)
    ∃ r : Fin P,
      gscSeq N m ((p : ℝ) / (q : ℝ)) (b : ℝ) n =
        (1 / Real.sqrt (N : ℝ) : ℝ) *
          Complex.exp (Complex.I * (2 * Real.pi * (r.1 : ℝ) / (P : ℝ))) := by
  intro P
  have hNq_pos : 0 < N * q := Nat.mul_pos hN hq
  have hg_pos : 0 < Nat.gcd (N * q) (m * p) := Nat.gcd_pos_of_pos_left (m * p) hNq_pos
  have hP_pos : 0 < P :=
    Nat.div_pos (Nat.le_of_dvd hNq_pos (Nat.gcd_dvd_left (N * q) (m * p))) hg_pos
  rcases exists_int_mul_gscPhaseRes hN hm p hq b n.1 with ⟨r, hr⟩
  rcases exp_int_mul_two_pi_div_eq_fin hP_pos r with ⟨r', hr'⟩
  refine ⟨r', ?_⟩
  rw [gscSeq_def, omegaNExp_def]
  congr 1
  have hphase :
      2 * Real.pi * ((m : ℝ) * gscZeta ((p : ℝ) / (q : ℝ)) (b : ℝ) m n.1) / (N : ℝ) =
        (r : ℝ) * (2 * Real.pi / (P : ℝ)) := by
    rw [← gscPhaseRes_def N m p q, ← hr]
    ring
  have hcast :
      Complex.I * (2 * (Real.pi : ℂ) * ((m : ℝ) * gscZeta ((p : ℝ) / (q : ℝ)) (b : ℝ) m n.1 : ℝ) /
          ((N : ℝ) : ℂ)) =
        Complex.I * (((r : ℝ) * (2 * Real.pi / (P : ℝ)) : ℝ) : ℂ) := by
    rw [← hphase]
    push_cast
    ring
  rw [hcast, hr']

/-- Specialization of `exists_int_mul_gscPhaseRes` to $m = 1$ for the GC sequence. -/
theorem exists_int_mul_gcPhaseRes {N : ℕ} (hN : 0 < N) (p : ℕ) {q : ℕ}
    (hq : 0 < q) (b : ℤ) (n : ℕ) :
    ∃ r : ℤ,
      (2 * Real.pi / (N : ℝ)) * (((p : ℝ) / (q : ℝ)) *
          ((n : ℝ) * ((n : ℝ) + 2 * (b : ℝ) - 1) / 2)) =
        (r : ℝ) * gcPhaseRes N p q := by
  simpa [gscZeta_one, gscPhaseRes_one] using
    exists_int_mul_gscPhaseRes hN (by decide : 0 < 1) p hq b n

/-- The GSC phase resolution is at least as coarse as the GC phase resolution:
$R_{\mathrm{gc}} \le R_{\mathrm{gsc}}$. -/
theorem gcPhaseRes_le_gscPhaseRes {N m p q : ℕ} (hN : 0 < N) (hm : 0 < m) (hp : 0 < p)
    (hq : 0 < q) :
    gcPhaseRes N p q ≤ gscPhaseRes N m p q := by
  set g₁ : ℕ := Nat.gcd (N * q) p
  set g₂ : ℕ := Nat.gcd (N * q) (m * p)
  set P₁ : ℕ := (N * q) / g₁
  set P₂ : ℕ := (N * q) / g₂
  have hNq_pos : 0 < N * q := Nat.mul_pos hN hq
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_right (N * q) hp
  have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_right (N * q) (Nat.mul_pos hm hp)
  have hg₁_dvd_Nq : g₁ ∣ N * q := Nat.gcd_dvd_left (N * q) p
  have hg₂_dvd_Nq : g₂ ∣ N * q := Nat.gcd_dvd_left (N * q) (m * p)
  have hP₁_mul : P₁ * g₁ = N * q := Nat.div_mul_cancel hg₁_dvd_Nq
  have hP₂_mul : P₂ * g₂ = N * q := Nat.div_mul_cancel hg₂_dvd_Nq
  have hP₂_pos : 0 < P₂ := Nat.div_pos (Nat.le_of_dvd hNq_pos hg₂_dvd_Nq) hg₂_pos
  have hg₁_dvd_g₂ : g₁ ∣ g₂ :=
    Nat.dvd_gcd hg₁_dvd_Nq (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (N * q) p) m)
  have hg₁_le_g₂ : g₁ ≤ g₂ := Nat.le_of_dvd hg₂_pos hg₁_dvd_g₂
  have hP₂_le_P₁ : P₂ ≤ P₁ := by
    have hmul : P₂ * g₁ ≤ P₁ * g₁ := by
      calc
        P₂ * g₁ ≤ P₂ * g₂ := Nat.mul_le_mul_left P₂ hg₁_le_g₂
        _ = N * q := hP₂_mul
        _ = P₁ * g₁ := hP₁_mul.symm
    exact Nat.le_of_mul_le_mul_right hmul hg₁_pos
  rw [gcPhaseRes_def, gscPhaseRes_def]
  exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hP₂_pos)
    (Nat.cast_le.mpr hP₂_le_P₁)

/-- The GSC phase resolution is bounded above by $m$ times the GC phase resolution:
$R_{\mathrm{gsc}} \le m R_{\mathrm{gc}}$. -/
theorem gscPhaseRes_le_mul_gcPhaseRes {N m p q : ℕ} (hN : 0 < N) (hm : 0 < m) (hp : 0 < p)
    (hq : 0 < q) :
    gscPhaseRes N m p q ≤ (m : ℝ) * gcPhaseRes N p q := by
  set g₁ : ℕ := Nat.gcd (N * q) p
  set g₂ : ℕ := Nat.gcd (N * q) (m * p)
  set P₁ : ℕ := (N * q) / g₁
  set P₂ : ℕ := (N * q) / g₂
  have hNq_pos : 0 < N * q := Nat.mul_pos hN hq
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_right (N * q) hp
  have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_right (N * q) (Nat.mul_pos hm hp)
  have hg₁_dvd_Nq : g₁ ∣ N * q := Nat.gcd_dvd_left (N * q) p
  have hg₂_dvd_Nq : g₂ ∣ N * q := Nat.gcd_dvd_left (N * q) (m * p)
  have hP₁_mul : P₁ * g₁ = N * q := Nat.div_mul_cancel hg₁_dvd_Nq
  have hP₂_mul : P₂ * g₂ = N * q := Nat.div_mul_cancel hg₂_dvd_Nq
  have hP₁_pos : 0 < P₁ := Nat.div_pos (Nat.le_of_dvd hNq_pos hg₁_dvd_Nq) hg₁_pos
  have hP₂_pos : 0 < P₂ := Nat.div_pos (Nat.le_of_dvd hNq_pos hg₂_dvd_Nq) hg₂_pos
  have hg₂_dvd_mg₁ : g₂ ∣ m * g₁ := by
    have hdvd : g₂ ∣ Nat.gcd (m * (N * q)) (m * p) :=
      Nat.dvd_gcd (dvd_mul_of_dvd_right hg₂_dvd_Nq m) (Nat.gcd_dvd_right (N * q) (m * p))
    rwa [Nat.gcd_mul_left m (N * q) p] at hdvd
  have hg₂_le_mg₁ : g₂ ≤ m * g₁ := Nat.le_of_dvd (Nat.mul_pos hm hg₁_pos) hg₂_dvd_mg₁
  have hP₁_le_mP₂ : P₁ ≤ m * P₂ := by
    have hmul : P₁ * g₂ ≤ (m * P₂) * g₂ := by
      calc
        P₁ * g₂ ≤ P₁ * (m * g₁) := Nat.mul_le_mul_left P₁ hg₂_le_mg₁
        _ = m * (P₁ * g₁) := by ring
        _ = m * (N * q) := by rw [hP₁_mul]
        _ = m * (P₂ * g₂) := by rw [hP₂_mul]
        _ = (m * P₂) * g₂ := by ring
    exact Nat.le_of_mul_le_mul_right hmul hg₂_pos
  have hP₁R_pos : (0 : ℝ) < (P₁ : ℝ) := Nat.cast_pos.mpr hP₁_pos
  have hP₂R_pos : (0 : ℝ) < (P₂ : ℝ) := Nat.cast_pos.mpr hP₂_pos
  have hcast : (P₁ : ℝ) ≤ (m : ℝ) * (P₂ : ℝ) := by exact_mod_cast hP₁_le_mP₂
  rw [gscPhaseRes_def, gcPhaseRes_def]
  change 2 * Real.pi / (P₂ : ℝ) ≤ (m : ℝ) * (2 * Real.pi / (P₁ : ℝ))
  rw [mul_div_assoc', div_le_div_iff₀ hP₂R_pos hP₁R_pos]
  nlinarith [Real.pi_pos]

/-- When $p = 1$ (so $\gamma = 1 / q$) and $m \mid N$, the GSC phase resolution is exactly $m$
times the GC phase resolution: $R_{\mathrm{gsc}} = m R_{\mathrm{gc}}$. -/
theorem gscPhaseRes_p_eq_one {N m q : ℕ} (hN : 0 < N) (hq : 0 < q) (hm : m ∣ N) :
    gscPhaseRes N m 1 q = (m : ℝ) * gcPhaseRes N 1 q := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm hN
  have hNq_pos : 0 < N * q := Nat.mul_pos hN hq
  have hm_dvd_Nq : m ∣ N * q := dvd_mul_of_dvd_left hm q
  have hgcd_gsc : Nat.gcd (N * q) (m * 1) = m := by
    rw [mul_one]
    exact Nat.gcd_eq_right hm_dvd_Nq
  have hgcd_gc : Nat.gcd (N * q) 1 = 1 := Nat.gcd_one_right (N * q)
  rw [gscPhaseRes_def, gcPhaseRes_def, hgcd_gsc, hgcd_gc, Nat.div_one]
  set P₂ : ℕ := (N * q) / m
  have hP₂_mul : P₂ * m = N * q := Nat.div_mul_cancel hm_dvd_Nq
  have hP₂_pos : 0 < P₂ := Nat.div_pos (Nat.le_of_dvd hNq_pos hm_dvd_Nq) hm_pos
  have hP₂R : (P₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP₂_pos.ne'
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hNq_cast : ((N * q : ℕ) : ℝ) = (P₂ : ℝ) * (m : ℝ) := by exact_mod_cast hP₂_mul.symm
  rw [hNq_cast]
  field_simp [hP₂R, hmR]

end Papers.arxiv_2404_16327
