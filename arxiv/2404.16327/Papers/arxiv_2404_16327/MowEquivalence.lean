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

public import Papers.arxiv_2404_16327.Autocorrelation
public import Papers.arxiv_2404_16327.Relations

/-!
# Nyquist-Sampled GSC Sequences, Proposition 1 (Mow Equivalence), and Phase Resolution

This module formalizes Section III-B.3 of Cheng Du and Yi Jiang,
*Generalized Step-Chirp Sequences With Flexible Bandwidth* (`arXiv:2404.16327v1`, lines 345–392),
under standard Lean axioms:

1. **Nyquist-Sampled ($\gamma = 1$) GSC Sequences (Eq. (24))**: explicit phase exponent
   $\zeta_n = \frac{k(k-1)}{2} m + k l + b n$ and block-subindex form
   $\zeta_{km+l} = \frac{k(k+2b-1)}{2} m + kl + bl$.
2. **Proposition 1**: when $N = s m^2$ ($s$ square-free, $m > 0$) and
   either ($s$ even and $2b$ odd) or ($s$ odd and $b \in \mathbb{Z}$), the Nyquist-sampled GSC
   sequence `gscSeq (s * m ^ 2) m 1 b` is a special case of Mow's sequence construction
   (`MowSequence s m`).
3. **Phase Resolution Comparison (Eq. (28) & line 391)**: quantization lattice membership for
   Mow sequences with $f_l(0) \in \mathbb{Z}$ (`mowPhaseRes`), Nyquist GSC sequences with
   $b \in \mathbb{Z}$ (`nyquistGscPhaseRes`), and Nyquist GSC sequences with half-integer
   $b = (2r+1)/2$ (`nyquistGscHalfIntPhaseRes`, proving both membership on the
   $\frac{\pi}{N/m}$-lattice and non-membership on the coarser $\frac{2\pi}{N/m}$-lattice at
   $n = 1$), together with strict coarsening when $m_{\mathrm{gsc}} > m_{\mathrm{mow}}$.

## Main declarations

* `Papers.arxiv_2404_16327.gscZeta_nyquist_mul_add`,
  `Papers.arxiv_2404_16327.realModEq_odd_mul_quadratic`,
  `Papers.arxiv_2404_16327.realModEq_gscZeta_nyquist_odd`: intermediate identities for the proof
  of Proposition 1 (Eqs. (25)–(27)).
* `Papers.arxiv_2404_16327.modSmBeta`, `Papers.arxiv_2404_16327.mowSequenceOfEvenS`,
  `Papers.arxiv_2404_16327.mowSequenceOfOddS`,
  `Papers.arxiv_2404_16327.gscSeq_nyquist_eq_mowSeq_of_constraints`: proof of Proposition 1.
* `Papers.arxiv_2404_16327.exists_int_mul_mowPhaseRes`,
  `Papers.arxiv_2404_16327.exists_int_mul_nyquistGscPhaseRes`,
  `Papers.arxiv_2404_16327.exists_int_mul_nyquistGscHalfIntPhaseRes`,
  `Papers.arxiv_2404_16327.mowPhaseRes_lt_nyquistGscPhaseRes`,
  `Papers.arxiv_2404_16327.mowPhaseRes_lt_nyquistGscHalfIntPhaseRes`: phase resolution
  membership and strict coarsening theorems.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_16327

/-! ### Nyquist-Sampled ($\gamma = 1$) Degenerated GSC Sequence -/

/-- At $\gamma = 1$, the GSC phase exponent simplifies to
$\zeta_n = \frac{k(k - 1)}{2} m + k l + b n$ (Eq. (24)). -/
theorem gscZeta_nyquist_eq (b : ℝ) (m n : ℕ) :
    gscZeta 1 b m n =
      ((((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) - 1) / 2) * (m : ℝ) +
        ((n / m : ℕ) : ℝ) * ((n % m : ℕ) : ℝ) + b * (n : ℝ)) := by
  rw [gscZeta_def, one_mul]

/-- When $m = 1$ and $\gamma = 1$, the GSC phase exponent equals $\frac{n(n + 2b - 1)}{2}$. -/
theorem gscZeta_nyquist_one_left (b : ℝ) (n : ℕ) :
    gscZeta 1 b 1 n = (n : ℝ) * ((n : ℝ) + 2 * b - 1) / 2 := by
  rw [gscZeta_one, one_mul]

/-- When $m = 1$ and $\gamma = 1$, each GSC entry equals
$\frac{1}{\sqrt{N}} \omega_N^{n(n + 2b - 1) / 2}$. -/
theorem gscSeq_nyquist_one_apply (N : ℕ) (b : ℝ) (n : Fin N) :
    gscSeq N 1 1 b n =
      (1 / Real.sqrt (N : ℝ) : ℝ) *
        omegaNExp N ((n.1 : ℝ) * ((n.1 : ℝ) + 2 * b - 1) / 2) := by
  rw [gscSeq_def, Nat.cast_one, one_mul, gscZeta_nyquist_one_left]

/-! ### Intermediate Identities and Modular Congruences for Proposition 1 -/

/-- Block-subindex expansion of the Nyquist GSC phase exponent (Eq. (26)): for $0 < m$,
$k \in \mathbb{N}$, and $l < m$,
$\zeta_{k m + l} = \frac{k(k + 2b - 1)}{2} m + k l + b l$. -/
theorem gscZeta_nyquist_mul_add (b : ℝ) {m : ℕ} (hm : 0 < m) (k : ℕ) {l : ℕ} (hl : l < m) :
    gscZeta 1 b m (k * m + l) =
      ((k : ℝ) * ((k : ℝ) + 2 * b - 1) / 2) * (m : ℝ) + (k : ℝ) * (l : ℝ) + b * (l : ℝ) := by
  have hdiv : (k * m + l) / m = k := by
    rw [mul_comm k m, Nat.mul_add_div hm, Nat.div_eq_of_lt hl, add_zero]
  have hmod : (k * m + l) % m = l := by
    rw [mul_comm k m, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  rw [gscZeta_nyquist_eq, hdiv, hmod]
  push_cast
  ring

/-- For every natural number $k \in \mathbb{N}$ and integer $b \in \mathbb{Z}$, the integer
$k(k + 2b - 1)$ is even. -/
theorem even_mul_add_two_mul_sub_one (k : ℕ) (b : ℤ) :
    Even ((k : ℤ) * ((k : ℤ) + 2 * b - 1)) := by
  rcases Int.even_or_odd (k : ℤ) with hk | hk
  · exact hk.mul_right ((k : ℤ) + 2 * b - 1)
  · rcases hk with ⟨r, hr⟩
    have hfactor : (k : ℤ) + 2 * b - 1 = (r + b) + (r + b) := by omega
    have heven : Even ((k : ℤ) + 2 * b - 1) := ⟨r + b, hfactor⟩
    exact heven.mul_left (k : ℤ)

/-- For an odd positive integer $s = 2d - 1$ ($d > 0$), block index $k \in \mathbb{N}$, and
$b \in \mathbb{Z}$, $d k(k + 2b - 1) = \frac{k(k + 2b - 1)}{2} (s + 1)$. -/
theorem odd_mul_quadratic_eq {s d : ℕ} (hd : 0 < d) (hs : s = 2 * d - 1) (k : ℕ) (b : ℤ) :
    (d : ℝ) * (k : ℝ) * ((k : ℝ) + 2 * (b : ℝ) - 1) =
      (((k : ℝ) * ((k : ℝ) + 2 * (b : ℝ) - 1)) / 2) * ((s : ℝ) + 1) := by
  have h2d : 1 ≤ 2 * d := by omega
  have hs_cast : (s : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [hs, Nat.cast_sub h2d]; push_cast; ring
  rw [hs_cast]
  ring

/-- Eq. (25): for odd $s = 2d - 1$ ($d > 0$), $k \in \mathbb{N}$, and $b \in \mathbb{Z}$,
$d k(k + 2b - 1) \equiv \frac{k(k + 2b - 1)}{2} \pmod s$. -/
theorem realModEq_odd_mul_quadratic {s d : ℕ} (hd : 0 < d) (hs : s = 2 * d - 1)
    (k : ℕ) (b : ℤ) :
    RealModEq (s : ℝ)
      ((d : ℝ) * (k : ℝ) * ((k : ℝ) + 2 * (b : ℝ) - 1))
      (((k : ℝ) * ((k : ℝ) + 2 * (b : ℝ) - 1)) / 2) := by
  rcases even_mul_add_two_mul_sub_one k b with ⟨z, hz⟩
  have hz_cast : (k : ℝ) * ((k : ℝ) + 2 * (b : ℝ) - 1) = 2 * (z : ℝ) := by
    have h1 : ((k : ℤ) * ((k : ℤ) + 2 * b - 1) : ℤ) = 2 * z := by omega
    exact_mod_cast h1
  rw [realModEq_def]
  refine ⟨z, ?_⟩
  rw [odd_mul_quadratic_eq hd hs k b, hz_cast]
  ring

/-- For every positive integer $d > 0$, $\gcd(d, 2d - 1) = 1$. -/
theorem coprime_self_two_mul_sub_one {d : ℕ} (hd : 0 < d) :
    Nat.Coprime d (2 * d - 1) := by
  rw [Nat.Coprime]
  apply Nat.dvd_one.mp
  have hdvd1 : d.gcd (2 * d - 1) ∣ 2 * d - 1 := Nat.gcd_dvd_right d (2 * d - 1)
  have hdvd2 : d.gcd (2 * d - 1) ∣ 2 * d :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left d (2 * d - 1)) 2
  have hsum : (2 * d - 1) + 1 = 2 * d := by omega
  rw [← hsum] at hdvd2
  exact (Nat.dvd_add_right hdvd1).mp hdvd2

/-- Eq. (27): for odd $s = 2d - 1$ ($d > 0$), $m > 0$, $k \in \mathbb{N}$, $l < m$, and
$b \in \mathbb{Z}$, $\zeta_{k m + l} \equiv d k(k + 2b - 1) m + k l + b l \pmod{s m}$. -/
theorem realModEq_gscZeta_nyquist_odd {s d m : ℕ} (hd : 0 < d) (hs : s = 2 * d - 1)
    (hm : 0 < m) (k : ℕ) {l : ℕ} (hl : l < m) (b : ℤ) :
    RealModEq ((s * m : ℕ) : ℝ)
      (gscZeta 1 (b : ℝ) m (k * m + l))
      ((d : ℝ) * (k : ℝ) * ((k : ℝ) + 2 * (b : ℝ) - 1) * (m : ℝ) +
        (k : ℝ) * (l : ℝ) + (b : ℝ) * (l : ℝ)) := by
  rw [gscZeta_nyquist_mul_add (b : ℝ) hm k hl]
  have hquad :
      RealModEq ((s * m : ℕ) : ℝ)
        ((((k : ℝ) * ((k : ℝ) + 2 * (b : ℝ) - 1)) / 2) * (m : ℝ))
        ((d : ℝ) * (k : ℝ) * ((k : ℝ) + 2 * (b : ℝ) - 1) * (m : ℝ)) := by
    have h1 := (realModEq_odd_mul_quadratic hd hs k b).symm.mul_right (m : ℝ)
    rwa [← Nat.cast_mul] at h1
  have hlin :
      RealModEq ((s * m : ℕ) : ℝ)
        ((k : ℝ) * (l : ℝ) + (b : ℝ) * (l : ℝ))
        ((k : ℝ) * (l : ℝ) + (b : ℝ) * (l : ℝ)) :=
    RealModEq.refl _ _
  simpa only [add_assoc] using hquad.add hlin

/-! ### Canonical Linear Coefficient Reduction Modulo $s m$ and Proof of Proposition 1 -/

private theorem realModEq_mul_nat_right {s x y : ℝ} (h : RealModEq s x y) (k : ℕ) :
    RealModEq s (x * (k : ℝ)) (y * (k : ℝ)) := by
  rcases (realModEq_def s x y).mp h with ⟨z, hz⟩
  rw [realModEq_def]
  refine ⟨z * (k : ℤ), ?_⟩
  push_cast
  calc
    x * (k : ℝ) - y * (k : ℝ) = (x - y) * (k : ℝ) := by ring
    _ = (z : ℝ) * s * (k : ℝ) := by rw [hz]
    _ = (z : ℝ) * (k : ℝ) * s := by ring

/-- Canonical reduction of the integer linear coefficient $M m + l$ modulo $s m$ into
$\mathbb{Z}_{s m} = \{0, \dots, s m - 1\}$ for $M \in \mathbb{Z}$ and $l \in \mathbb{Z}_m$. -/
def modSmBeta (s m : ℕ) (M : ℤ) (l : Fin m) : ℕ :=
  ((M * (m : ℤ) + (l.1 : ℤ)) % ((s * m : ℕ) : ℤ)).toNat

/-- Unfolding equation for `modSmBeta`. -/
theorem modSmBeta_def (s m : ℕ) (M : ℤ) (l : Fin m) :
    modSmBeta s m M l = ((M * (m : ℤ) + (l.1 : ℤ)) % ((s * m : ℕ) : ℤ)).toNat := by
  rfl

private theorem modSmBeta_coe_int {s m : ℕ} (hs : 0 < s) (hm : 0 < m) (M : ℤ) (l : Fin m) :
    ((modSmBeta s m M l : ℕ) : ℤ) =
      (M * (m : ℤ) + (l.1 : ℤ)) % ((s * m : ℕ) : ℤ) := by
  have hsm : (0 : ℤ) < ((s * m : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hs hm
  rw [modSmBeta_def, Int.toNat_of_nonneg (Int.emod_nonneg _ hsm.ne')]

theorem modSmBeta_lt {s m : ℕ} (hs : 0 < s) (hm : 0 < m) (M : ℤ) (l : Fin m) :
    modSmBeta s m M l < s * m := by
  have hsm : (0 : ℤ) < ((s * m : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hs hm
  have hlt : ((modSmBeta s m M l : ℕ) : ℤ) < ((s * m : ℕ) : ℤ) := by
    rw [modSmBeta_coe_int hs hm M l]
    exact Int.emod_lt_of_pos _ hsm
  exact_mod_cast hlt

@[simp, grind =]
theorem modSmBeta_mod_m {s m : ℕ} (hs : 0 < s) (hm : 0 < m) (M : ℤ) (l : Fin m) :
    modSmBeta s m M l % m = l.1 := by
  have h1 : ((modSmBeta s m M l % m : ℕ) : ℤ) = (l.1 : ℤ) := by
    rw [Int.natCast_emod, modSmBeta_coe_int hs hm M l]
    have hdvd : (m : ℤ) ∣ ((s * m : ℕ) : ℤ) := by
      rw [Nat.cast_mul]; exact dvd_mul_left (m : ℤ) (s : ℤ)
    rw [Int.emod_emod_of_dvd _ hdvd, Int.mul_add_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg l.1) (by exact_mod_cast l.2)]
  exact_mod_cast h1

theorem bijective_modSmBeta_mod_m {s m : ℕ} (hs : 0 < s) (hm : 0 < m) (M : ℤ) :
    Function.Bijective (fun l : Fin m ↦ (⟨modSmBeta s m M l % m, Nat.mod_lt _ hm⟩ : Fin m)) := by
  have hfun : (fun l : Fin m ↦ (⟨modSmBeta s m M l % m, Nat.mod_lt _ hm⟩ : Fin m)) = id := by
    ext l
    exact modSmBeta_mod_m hs hm M l
  rw [hfun]
  exact Function.bijective_id

theorem realModEq_modSmBeta {s m : ℕ} (hs : 0 < s) (hm : 0 < m) (M : ℤ) (l : Fin m) :
    RealModEq ((s * m : ℕ) : ℝ) (modSmBeta s m M l : ℝ) ((M : ℝ) * (m : ℝ) + (l.1 : ℝ)) := by
  set A : ℤ := M * (m : ℤ) + (l.1 : ℤ)
  set Nsm : ℤ := ((s * m : ℕ) : ℤ)
  rw [realModEq_def]
  refine ⟨-(A / Nsm), ?_⟩
  have hcast : ((modSmBeta s m M l : ℕ) : ℝ) = ((A % Nsm : ℤ) : ℝ) := by
    exact_mod_cast modSmBeta_coe_int hs hm M l
  have hdiv : A % Nsm - A = -(A / Nsm) * Nsm := by
    have h1 : A / Nsm * Nsm + A % Nsm = A := Int.ediv_mul_add_emod A Nsm
    linarith
  have h2 : ((A % Nsm : ℤ) : ℝ) - (A : ℝ) = ((-(A / Nsm) : ℤ) : ℝ) * (Nsm : ℝ) := by
    exact_mod_cast hdiv
  rw [hcast]
  have hA : (A : ℝ) = (M : ℝ) * (m : ℝ) + (l.1 : ℝ) := by dsimp [A]; push_cast; ring
  have hNsm : (Nsm : ℝ) = ((s * m : ℕ) : ℝ) := by dsimp [Nsm]; push_cast; rfl
  rw [← hA, ← hNsm]
  exact h2

/-- Mow sequence corresponding to a Nyquist-sampled GSC sequence of length $N = s m^2$ when $s$
is even and $2b = 2r + 1$ is odd ($r = \frac{2b - 1}{2} \in \mathbb{Z}$), with $\alpha(l) = 1$,
$\beta(l) = (r m + l) \bmod (s m)$, and $f_0(l) = \frac{2r + 1}{2} l$. -/
def mowSequenceOfEvenS (s m : ℕ) (hs : Squarefree s) (hm : 0 < m) (r : ℤ) : MowSequence s m where
  hs_squarefree := hs
  hm_pos := hm
  α := fun _ ↦ 1
  hα_pos := fun _ ↦ le_rfl
  hα_le := fun _ ↦ Nat.pos_of_ne_zero hs.ne_zero
  hα_coprime := fun _ ↦ Nat.coprime_one_left s
  β := modSmBeta s m r
  hβ_lt := modSmBeta_lt (Nat.pos_of_ne_zero hs.ne_zero) hm r
  hβ_perm := bijective_modSmBeta_mod_m (Nat.pos_of_ne_zero hs.ne_zero) hm r
  f₀ := fun l ↦ ((2 * (r : ℚ) + 1) / 2) * (l.1 : ℚ)

/-- Even-$s$ case of Proposition 1: when $s$ is square-free and even,
$m > 0$, and $b = (2r + 1) / 2$, `gscSeq (s * m ^ 2) m 1 b = mowSeq (mowSequenceOfEvenS ...)`. -/
theorem gscSeq_nyquist_eq_mowSeq_of_even (s m : ℕ) (hs : Squarefree s) (heven : Even s)
    (hm : 0 < m) (r : ℤ) :
    gscSeq (s * m ^ 2) m 1 ((2 * (r : ℝ) + 1) / 2) =
      mowSeq (mowSequenceOfEvenS s m hs hm r) := by
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs.ne_zero
  have hN_pos : 0 < s * m ^ 2 := Nat.mul_pos hs_pos (pow_pos hm 2)
  ext n
  rw [gscSeq_def, mowSeq_def]
  congr 1
  apply omegaNExp_eq_of_realModEq hN_pos
  set k : ℕ := n.1 / m
  set l : Fin m := ⟨n.1 % m, Nat.mod_lt _ hm⟩
  have hn_eq : n.1 = k * m + l.1 := by rw [mul_comm k m]; exact (Nat.div_add_mod n.1 m).symm
  have hzeta :
      gscZeta 1 ((2 * (r : ℝ) + 1) / 2) m n.1 =
        (m : ℝ) * (1 / 2) * 1 * (k : ℝ) ^ 2 +
          ((r : ℝ) * (m : ℝ) + (l.1 : ℝ)) * (k : ℝ) +
          ((2 * (r : ℝ) + 1) / 2) * (l.1 : ℝ) := by
    rw [hn_eq, gscZeta_nyquist_mul_add ((2 * (r : ℝ) + 1) / 2) hm k l.2]
    ring
  have hxi :
      mowXi (mowSequenceOfEvenS s m hs hm r) k l =
        (m : ℝ) * (1 / 2) * 1 * (k : ℝ) ^ 2 +
          (modSmBeta s m r l : ℝ) * (k : ℝ) +
          ((2 * (r : ℝ) + 1) / 2) * (l.1 : ℝ) := by
    rw [mowXi_def, mowC_of_even heven]
    dsimp [mowSequenceOfEvenS]
    push_cast
    ring
  have hmod_sm :
      RealModEq ((s * m : ℕ) : ℝ)
        (gscZeta 1 ((2 * (r : ℝ) + 1) / 2) m n.1)
        (mowXi (mowSequenceOfEvenS s m hs hm r) k l) := by
    rw [hzeta, hxi]
    have hlin :
        RealModEq ((s * m : ℕ) : ℝ)
          (((r : ℝ) * (m : ℝ) + (l.1 : ℝ)) * (k : ℝ))
          ((modSmBeta s m r l : ℝ) * (k : ℝ)) :=
      realModEq_mul_nat_right (realModEq_modSmBeta hs_pos hm r l).symm k
    exact ((RealModEq.refl _ _).add hlin).add (RealModEq.refl _ _)
  have hmul := hmod_sm.mul_left (m : ℝ)
  have hsm2 : (m : ℝ) * ((s * m : ℕ) : ℝ) = ((s * m ^ 2 : ℕ) : ℝ) := by push_cast; ring
  rwa [hsm2] at hmul

private theorem div_two_pos_of_odd {s : ℕ} (hod : Odd s) : 0 < (s + 1) / 2 := by
  rcases hod with ⟨r, rfl⟩; omega

private theorem div_two_le_self_of_odd {s : ℕ} (hod : Odd s) : (s + 1) / 2 ≤ s := by
  rcases hod with ⟨r, rfl⟩; omega

private theorem two_mul_div_two_sub_one_of_odd {s : ℕ} (hod : Odd s) :
    s = 2 * ((s + 1) / 2) - 1 := by
  rcases hod with ⟨r, rfl⟩; omega

private theorem coprime_div_two_of_odd {s : ℕ} (hod : Odd s) :
    Nat.Coprime ((s + 1) / 2) s := by
  have hcop := coprime_self_two_mul_sub_one (div_two_pos_of_odd hod)
  rwa [← two_mul_div_two_sub_one_of_odd hod] at hcop

/-- Mow sequence corresponding to a Nyquist-sampled GSC sequence of length $N = s m^2$ when $s$
is odd ($d = (s + 1) / 2$) and $b \in \mathbb{Z}$, with $\alpha(l) = d$,
$\beta(l) = ((2b - 1) d m + l) \bmod (s m)$, and $f_0(l) = b l$. -/
def mowSequenceOfOddS (s m : ℕ) (hs : Squarefree s) (hod : Odd s) (hm : 0 < m) (b : ℤ) :
    MowSequence s m where
  hs_squarefree := hs
  hm_pos := hm
  α := fun _ ↦ (s + 1) / 2
  hα_pos := fun _ ↦ div_two_pos_of_odd hod
  hα_le := fun _ ↦ div_two_le_self_of_odd hod
  hα_coprime := fun _ ↦ coprime_div_two_of_odd hod
  β := modSmBeta s m ((2 * b - 1) * (((s + 1) / 2 : ℕ) : ℤ))
  hβ_lt := modSmBeta_lt (Nat.pos_of_ne_zero hs.ne_zero) hm _
  hβ_perm := bijective_modSmBeta_mod_m (Nat.pos_of_ne_zero hs.ne_zero) hm _
  f₀ := fun l ↦ (b : ℚ) * (l.1 : ℚ)

/-- Odd-$s$ case of Proposition 1: when $s$ is square-free and odd,
$m > 0$, and $b \in \mathbb{Z}$, `gscSeq (s * m ^ 2) m 1 b = mowSeq (mowSequenceOfOddS ...)`. -/
theorem gscSeq_nyquist_eq_mowSeq_of_odd (s m : ℕ) (hs : Squarefree s) (hod : Odd s)
    (hm : 0 < m) (b : ℤ) :
    gscSeq (s * m ^ 2) m 1 (b : ℝ) = mowSeq (mowSequenceOfOddS s m hs hod hm b) := by
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs.ne_zero
  have hN_pos : 0 < s * m ^ 2 := Nat.mul_pos hs_pos (pow_pos hm 2)
  set d : ℕ := (s + 1) / 2
  have hd_pos : 0 < d := div_two_pos_of_odd hod
  have hs_eq : s = 2 * d - 1 := two_mul_div_two_sub_one_of_odd hod
  ext n
  rw [gscSeq_def, mowSeq_def]
  congr 1
  apply omegaNExp_eq_of_realModEq hN_pos
  set k : ℕ := n.1 / m
  set l : Fin m := ⟨n.1 % m, Nat.mod_lt _ hm⟩
  have hn_eq : n.1 = k * m + l.1 := by rw [mul_comm k m]; exact (Nat.div_add_mod n.1 m).symm
  have hzeta_mod :
      RealModEq ((s * m : ℕ) : ℝ)
        (gscZeta 1 (b : ℝ) m n.1)
        ((m : ℝ) * 1 * (d : ℝ) * (k : ℝ) ^ 2 +
          ((((2 * b - 1) * (d : ℤ) : ℤ) : ℝ) * (m : ℝ) + (l.1 : ℝ)) * (k : ℝ) +
          (b : ℝ) * (l.1 : ℝ)) := by
    have h1 : gscZeta 1 (b : ℝ) m n.1 = gscZeta 1 (b : ℝ) m (k * m + l.1) := by rw [← hn_eq]
    rw [h1]
    have h2 := realModEq_gscZeta_nyquist_odd hd_pos hs_eq hm k l.2 b
    have hrhs :
        (d : ℝ) * (k : ℝ) * ((k : ℝ) + 2 * (b : ℝ) - 1) * (m : ℝ) +
            (k : ℝ) * (l.1 : ℝ) + (b : ℝ) * (l.1 : ℝ) =
          (m : ℝ) * 1 * (d : ℝ) * (k : ℝ) ^ 2 +
            ((((2 * b - 1) * (d : ℤ) : ℤ) : ℝ) * (m : ℝ) + (l.1 : ℝ)) * (k : ℝ) +
            (b : ℝ) * (l.1 : ℝ) := by
      push_cast; ring
    rwa [hrhs] at h2
  have hxi :
      mowXi (mowSequenceOfOddS s m hs hod hm b) k l =
        (m : ℝ) * 1 * (d : ℝ) * (k : ℝ) ^ 2 +
          (modSmBeta s m ((2 * b - 1) * (d : ℤ)) l : ℝ) * (k : ℝ) +
          (b : ℝ) * (l.1 : ℝ) := by
    rw [mowXi_def, mowC_of_odd hod]
    dsimp [mowSequenceOfOddS, d]
    push_cast
    ring
  have hxi_mod :
      RealModEq ((s * m : ℕ) : ℝ)
        ((m : ℝ) * 1 * (d : ℝ) * (k : ℝ) ^ 2 +
          ((((2 * b - 1) * (d : ℤ) : ℤ) : ℝ) * (m : ℝ) + (l.1 : ℝ)) * (k : ℝ) +
          (b : ℝ) * (l.1 : ℝ))
        (mowXi (mowSequenceOfOddS s m hs hod hm b) k l) := by
    rw [hxi]
    have hlin :
        RealModEq ((s * m : ℕ) : ℝ)
          (((((2 * b - 1) * (d : ℤ) : ℤ) : ℝ) * (m : ℝ) + (l.1 : ℝ)) * (k : ℝ))
          ((modSmBeta s m ((2 * b - 1) * (d : ℤ)) l : ℝ) * (k : ℝ)) :=
      realModEq_mul_nat_right (realModEq_modSmBeta hs_pos hm ((2 * b - 1) * (d : ℤ)) l).symm k
    exact ((RealModEq.refl _ _).add hlin).add (RealModEq.refl _ _)
  have hmod_sm := hzeta_mod.trans hxi_mod
  have hmul := hmod_sm.mul_left (m : ℝ)
  have hsm2 : (m : ℝ) * ((s * m : ℕ) : ℝ) = ((s * m ^ 2 : ℕ) : ℝ) := by push_cast; ring
  rwa [hsm2] at hmul

/-- Proposition 1: when $m$ is the square part of $N$ (i.e., $N = s m^2$
with $s$ square-free and $m > 0$) and either ($s$ is even and $2b$ is an odd integer) or ($s$ is
odd and $b$ is an integer), the Nyquist-sampled ($\gamma = 1$) GSC sequence is a special case of
the Mow sequence construction. -/
theorem gscSeq_nyquist_eq_mowSeq_of_constraints {s m : ℕ} (hs : Squarefree s) (hm : 0 < m)
    {b : ℝ} (hb : (Even s ∧ ∃ r : ℤ, 2 * b = 2 * (r : ℝ) + 1) ∨
      (Odd s ∧ ∃ z : ℤ, b = (z : ℝ))) :
    ∃ M : MowSequence s m, gscSeq (s * m ^ 2) m 1 b = mowSeq M := by
  rcases hb with ⟨heven, r, hr⟩ | ⟨hod, z, rfl⟩
  · have hb_eq : b = (2 * (r : ℝ) + 1) / 2 := by linarith
    subst hb_eq
    exact ⟨mowSequenceOfEvenS s m hs hm r, gscSeq_nyquist_eq_mowSeq_of_even s m hs heven hm r⟩
  · exact ⟨mowSequenceOfOddS s m hs hod hm z, gscSeq_nyquist_eq_mowSeq_of_odd s m hs hod hm z⟩

/-! ### Phase Resolution Comparison Between Mow Sequences and Nyquist GSC Sequences -/

/-- Since $(s m^2) / m = s m$ for $m > 0$, `mowPhaseRes s m` matches Eq. (28) in terms of $N / m$
with $N = s m^2$. -/
theorem mowPhaseRes_eq_div_quot {s m : ℕ} (hm : 0 < m) :
    mowPhaseRes s m =
      if Even s ∧ Odd m then
        Real.pi / (((s * m ^ 2) / m : ℕ) : ℝ)
      else
        2 * Real.pi / (((s * m ^ 2) / m : ℕ) : ℝ) := by
  have hquot : (s * m ^ 2) / m = s * m := by
    have h1 : s * m ^ 2 = (s * m) * m := by ring
    rw [h1, Nat.mul_div_cancel _ hm]
  rw [mowPhaseRes_def, hquot]

/-- For any Mow sequence of length $N = s m^2$ with integer initial phases
($\forall l \in \mathbb{Z}_m,\; f_l(0) \in \mathbb{Z}$), every sample phase
$\frac{2\pi}{s m^2} m \xi_{k m + l}$ is an integer multiple of `mowPhaseRes s m` (Eq. (28)). -/
theorem exists_int_mul_mowPhaseRes {s m : ℕ} (M : MowSequence s m)
    (hf : ∀ l : Fin m, ∃ z : ℤ, M.f₀ l = (z : ℚ)) (k : ℕ) (l : Fin m) :
    ∃ r : ℤ,
      (2 * Real.pi / ((s * m ^ 2 : ℕ) : ℝ)) * (m : ℝ) * mowXi M k l =
        (r : ℝ) * mowPhaseRes s m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.hm_pos.ne'
  have hscale :
      (2 * Real.pi / ((s * m ^ 2 : ℕ) : ℝ)) * (m : ℝ) =
        2 * Real.pi / ((s * m : ℕ) : ℝ) := by
    have hsm2 : ((s * m ^ 2 : ℕ) : ℝ) = ((s * m : ℕ) : ℝ) * (m : ℝ) := by push_cast; ring
    rw [hsm2]
    field_simp [hm_ne]
  rcases hf l with ⟨z₀, hz₀⟩
  have hf_real : (M.f₀ l : ℝ) = (z₀ : ℝ) := by exact_mod_cast hz₀
  rw [hscale, mowPhaseRes_def]
  split_ifs with hpar
  · rcases hpar with ⟨heven, _hodd⟩
    refine ⟨(m : ℤ) * (M.α l : ℤ) * (k : ℤ) ^ 2 + 2 * (M.β l : ℤ) * (k : ℤ) + 2 * z₀, ?_⟩
    rw [mowXi_def, mowC_of_even heven, hf_real]
    push_cast; ring
  · by_cases heven : Even s
    · have hnot_odd : ¬Odd m := fun hodd ↦ hpar ⟨heven, hodd⟩
      rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨u, hu⟩
      have hm_cast : (m : ℝ) = 2 * (u : ℝ) := by rw [hu]; push_cast; ring
      refine ⟨(u : ℤ) * (M.α l : ℤ) * (k : ℤ) ^ 2 + (M.β l : ℤ) * (k : ℤ) + z₀, ?_⟩
      rw [mowXi_def, mowC_of_even heven, hf_real, hm_cast]
      push_cast; ring
    · have hodd_s : Odd s := Nat.not_even_iff_odd.mp heven
      refine ⟨(m : ℤ) * (M.α l : ℤ) * (k : ℤ) ^ 2 + (M.β l : ℤ) * (k : ℤ) + z₀, ?_⟩
      rw [mowXi_def, mowC_of_odd hodd_s, hf_real]
      push_cast; ring

/-- For any Nyquist-sampled ($\gamma = 1$) GSC sequence of length $N > 0$ with $m \mid N$ and
integer offset $b \in \mathbb{Z}$, every sample phase $\frac{2\pi}{N} m \zeta_n$ is an integer
multiple of `nyquistGscPhaseRes N m` $= \frac{2\pi}{N / m}$. -/
theorem exists_int_mul_nyquistGscPhaseRes {N m : ℕ} (hN : 0 < N) (hm : m ∣ N)
    (b : ℤ) (n : ℕ) :
    ∃ r : ℤ,
      (2 * Real.pi / (N : ℝ)) * (m : ℝ) * gscZeta 1 (b : ℝ) m n =
        (r : ℝ) * nyquistGscPhaseRes N m := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm hN
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hN_eq : (N : ℝ) = ((N / m : ℕ) : ℝ) * (m : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hm).symm
  have hscale : (2 * Real.pi / (N : ℝ)) * (m : ℝ) = nyquistGscPhaseRes N m := by
    rw [nyquistGscPhaseRes_def, hN_eq]
    field_simp [hm_ne]
  set k : ℕ := n / m
  set l : ℕ := n % m
  rcases even_mul_add_two_mul_sub_one k 0 with ⟨w, hw⟩
  have hw_cast : (k : ℝ) * ((k : ℝ) - 1) / 2 = (w : ℝ) := by
    have h1 : ((k : ℤ) * ((k : ℤ) - 1) : ℤ) = 2 * w := by linarith
    have h2 : (((k : ℤ) * ((k : ℤ) - 1) : ℤ) : ℝ) = ((2 * w : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  refine ⟨w * (m : ℤ) + (k : ℤ) * (l : ℤ) + b * (n : ℤ), ?_⟩
  rw [hscale, gscZeta_nyquist_eq]
  change nyquistGscPhaseRes N m * (((k : ℝ) * ((k : ℝ) - 1) / 2) * (m : ℝ) +
      (k : ℝ) * (l : ℝ) + (b : ℝ) * (n : ℝ)) =
    ((w * (m : ℤ) + (k : ℤ) * (l : ℤ) + b * (n : ℤ) : ℤ) : ℝ) * nyquistGscPhaseRes N m
  rw [hw_cast]; push_cast; ring

/-- For any Nyquist-sampled ($\gamma = 1$) GSC sequence of length $N > 0$ with $m \mid N$ and
half-integer offset $b = (2r_0 + 1) / 2$ (as in Section IV-B.2 with $b = 1 / 2$), every sample
phase $\frac{2\pi}{N} m \zeta_n$ is an integer multiple of
`nyquistGscHalfIntPhaseRes N m` $= \frac{\pi}{N / m}$. -/
theorem exists_int_mul_nyquistGscHalfIntPhaseRes {N m : ℕ} (hN : 0 < N) (hm : m ∣ N)
    (r₀ : ℤ) (n : ℕ) :
    ∃ r : ℤ,
      (2 * Real.pi / (N : ℝ)) * (m : ℝ) * gscZeta 1 ((2 * (r₀ : ℝ) + 1) / 2) m n =
        (r : ℝ) * nyquistGscHalfIntPhaseRes N m := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm hN
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hN_eq : (N : ℝ) = ((N / m : ℕ) : ℝ) * (m : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hm).symm
  have hscale : (2 * Real.pi / (N : ℝ)) * (m : ℝ) = 2 * nyquistGscHalfIntPhaseRes N m := by
    rw [nyquistGscHalfIntPhaseRes_def, hN_eq]
    field_simp [hm_ne]
  set k : ℕ := n / m
  set l : ℕ := n % m
  rcases even_mul_add_two_mul_sub_one k 0 with ⟨w, hw⟩
  have hw_cast : (k : ℝ) * ((k : ℝ) - 1) / 2 = (w : ℝ) := by
    have h1 : ((k : ℤ) * ((k : ℤ) - 1) : ℤ) = 2 * w := by linarith
    have h2 : (((k : ℤ) * ((k : ℤ) - 1) : ℤ) : ℝ) = ((2 * w : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  refine ⟨2 * (w * (m : ℤ) + (k : ℤ) * (l : ℤ)) + (2 * r₀ + 1) * (n : ℤ), ?_⟩
  rw [hscale, gscZeta_nyquist_eq]
  change (2 * nyquistGscHalfIntPhaseRes N m) * (((k : ℝ) * ((k : ℝ) - 1) / 2) * (m : ℝ) +
      (k : ℝ) * (l : ℝ) + ((2 * (r₀ : ℝ) + 1) / 2) * (n : ℝ)) =
    ((2 * (w * (m : ℤ) + (k : ℤ) * (l : ℤ)) + (2 * r₀ + 1) * (n : ℤ) : ℤ) : ℝ) *
      nyquistGscHalfIntPhaseRes N m
  rw [hw_cast]; push_cast; ring

/-- Every entry of a half-integer-$b$ Nyquist GSC sequence has phase in the $2(N/m)$-point
constellation $\{\frac{2\pi r}{2(N/m)} \mid r \in \mathbb{Z}_{2(N/m)}\}$ (phase resolution
$\frac{\pi}{N/m}$). -/
theorem nyquistGscSeq_halfInt_mem_phaseConstellation {N m : ℕ} (hN : 0 < N) (hm : m ∣ N)
    (r₀ : ℤ) (n : Fin N) :
    let P : ℕ := 2 * (N / m)
    ∃ r : Fin P,
      gscSeq N m 1 ((2 * (r₀ : ℝ) + 1) / 2) n =
        (1 / Real.sqrt (N : ℝ) : ℝ) *
          Complex.exp (Complex.I * (2 * Real.pi * (r.1 : ℝ) / (P : ℝ))) := by
  intro P
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm hN
  have hq_pos : 0 < N / m := Nat.div_pos (Nat.le_of_dvd hN hm) hm_pos
  have hP_pos : 0 < P := Nat.mul_pos (by decide) hq_pos
  rcases exists_int_mul_nyquistGscHalfIntPhaseRes hN hm r₀ n.1 with ⟨r, hr⟩
  rcases exp_int_mul_two_pi_div_eq_fin hP_pos r with ⟨r', hr'⟩
  refine ⟨r', ?_⟩
  rw [gscSeq_def, omegaNExp_def]
  congr 1
  have hres : nyquistGscHalfIntPhaseRes N m = 2 * Real.pi / (P : ℝ) := by
    rw [nyquistGscHalfIntPhaseRes_def]
    dsimp [P]
    push_cast
    ring
  have hphase :
      2 * Real.pi * ((m : ℝ) * gscZeta 1 ((2 * (r₀ : ℝ) + 1) / 2) m n.1) / (N : ℝ) =
        (r : ℝ) * (2 * Real.pi / (P : ℝ)) := by
    rw [← hres, ← hr]
    ring
  have hcast :
      Complex.I * (2 * (Real.pi : ℂ) *
          ((m : ℝ) * gscZeta 1 ((2 * (r₀ : ℝ) + 1) / 2) m n.1 : ℝ) / ((N : ℝ) : ℂ)) =
        Complex.I * (((r : ℝ) * (2 * Real.pi / (P : ℝ)) : ℝ) : ℂ) := by
    rw [← hphase]; push_cast; ring
  rw [hcast, hr']

/-- Sharpness of `nyquistGscHalfIntPhaseRes`: for half-integer $b = (2r_0 + 1) / 2$ and $m \mid N$,
the sample phase at $n = 1$ is an odd multiple of $\frac{\pi}{N / m}$, hence NOT an integer
multiple of the coarser integer-$b$ step size `nyquistGscPhaseRes N m` $= \frac{2\pi}{N / m}$. -/
theorem nyquistGscHalfInt_phase_one_not_int_mul_nyquistGscPhaseRes {N m : ℕ} (hN : 0 < N)
    (hm : m ∣ N) (r₀ : ℤ) :
    ¬∃ r : ℤ,
      (2 * Real.pi / (N : ℝ)) * (m : ℝ) * gscZeta 1 ((2 * (r₀ : ℝ) + 1) / 2) m 1 =
        (r : ℝ) * nyquistGscPhaseRes N m := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm hN
  have hq_pos : 0 < N / m := Nat.div_pos (Nat.le_of_dvd hN hm) hm_pos
  have hqR_pos : (0 : ℝ) < ((N / m : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hN_eq : (N : ℝ) = ((N / m : ℕ) : ℝ) * (m : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hm).symm
  have hscale : (2 * Real.pi / (N : ℝ)) * (m : ℝ) = nyquistGscPhaseRes N m := by
    rw [nyquistGscPhaseRes_def, hN_eq]
    field_simp [hm_ne]
  have hzeta1 : gscZeta 1 ((2 * (r₀ : ℝ) + 1) / 2) m 1 = (2 * (r₀ : ℝ) + 1) / 2 := by
    rw [gscZeta_nyquist_eq]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with rfl | hm2
    · simp
    · rw [Nat.div_eq_of_lt hm2, Nat.mod_eq_of_lt hm2]
      push_cast; ring
  have hres_pos : 0 < nyquistGscPhaseRes N m := by
    rw [nyquistGscPhaseRes_def]
    positivity
  rintro ⟨r, hr⟩
  rw [hscale, hzeta1] at hr
  have heq : (2 * (r₀ : ℝ) + 1) / 2 = (r : ℝ) := by
    have hmul : nyquistGscPhaseRes N m * ((2 * (r₀ : ℝ) + 1) / 2) =
        nyquistGscPhaseRes N m * (r : ℝ) := by linarith
    exact mul_left_cancel₀ hres_pos.ne' hmul
  have hint : (2 * r₀ + 1 : ℤ) = 2 * r := by
    have hR : ((2 * r₀ + 1 : ℤ) : ℝ) = ((2 * r : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  omega

/-- When $N = s m_{\mathrm{mow}}^2$ ($s > 0$, $m_{\mathrm{mow}} > 0$) and a Nyquist GSC divisor
$m_{\mathrm{gsc}} \mid N$ satisfies $m_{\mathrm{mow}} < m_{\mathrm{gsc}}$, the integer-$b$
Nyquist GSC phase resolution is strictly coarser than the Mow phase resolution. -/
theorem mowPhaseRes_lt_nyquistGscPhaseRes {s m_mow m_gsc : ℕ} (hs : 0 < s)
    (hm_mow : 0 < m_mow) (hdvd : m_gsc ∣ s * m_mow ^ 2) (hlt : m_mow < m_gsc) :
    mowPhaseRes s m_mow < nyquistGscPhaseRes (s * m_mow ^ 2) m_gsc := by
  have hsm_pos : 0 < s * m_mow := Nat.mul_pos hs hm_mow
  have hmul_eq : ((s * m_mow ^ 2) / m_gsc) * m_gsc = (s * m_mow) * m_mow := by
    rw [Nat.div_mul_cancel hdvd]; ring
  have hquot_pos : 0 < (s * m_mow ^ 2) / m_gsc := by
    by_contra h0
    have hzero : (s * m_mow ^ 2) / m_gsc = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, zero_mul] at hmul_eq
    exact (Nat.mul_pos hsm_pos hm_mow).ne' hmul_eq.symm
  have hquot_lt : (s * m_mow ^ 2) / m_gsc < s * m_mow := by
    by_contra hge
    have hle : s * m_mow ≤ (s * m_mow ^ 2) / m_gsc := Nat.le_of_not_lt hge
    have hlt_mul : (s * m_mow) * m_mow < ((s * m_mow ^ 2) / m_gsc) * m_gsc :=
      calc
        (s * m_mow) * m_mow < (s * m_mow) * m_gsc := Nat.mul_lt_mul_of_pos_left hlt hsm_pos
        _ ≤ ((s * m_mow ^ 2) / m_gsc) * m_gsc := Nat.mul_le_mul_right m_gsc hle
    exact hlt_mul.ne hmul_eq.symm
  have hsm_real_pos : (0 : ℝ) < ((s * m_mow : ℕ) : ℝ) := Nat.cast_pos.mpr hsm_pos
  have hquot_real_pos : (0 : ℝ) < (((s * m_mow ^ 2) / m_gsc : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hquot_pos
  have hquot_real_lt : (((s * m_mow ^ 2) / m_gsc : ℕ) : ℝ) < ((s * m_mow : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hquot_lt
  have hmow_le : mowPhaseRes s m_mow ≤ 2 * Real.pi / ((s * m_mow : ℕ) : ℝ) := by
    rw [mowPhaseRes_def]
    split_ifs
    · apply div_le_div_of_nonneg_right _ hsm_real_pos.le
      linarith [Real.pi_pos]
    · exact le_rfl
  have hstrict :
      2 * Real.pi / ((s * m_mow : ℕ) : ℝ) < nyquistGscPhaseRes (s * m_mow ^ 2) m_gsc := by
    rw [nyquistGscPhaseRes_def]
    exact div_lt_div_of_pos_left (by positivity) hquot_real_pos hquot_real_lt
  exact lt_of_le_of_lt hmow_le hstrict

/-- When $s$ is even, $m_{\mathrm{mow}}$ is odd, and $m_{\mathrm{gsc}} \mid s m_{\mathrm{mow}}^2$
satisfies $m_{\mathrm{mow}} < m_{\mathrm{gsc}}$, even the half-integer-$b$ Nyquist GSC phase
resolution $\frac{\pi}{N / m_{\mathrm{gsc}}}$ is strictly coarser than the Mow phase resolution
$\frac{\pi}{s m_{\mathrm{mow}}}$. -/
theorem mowPhaseRes_lt_nyquistGscHalfIntPhaseRes {s m_mow m_gsc : ℕ} (hs : 0 < s)
    (heven : Even s) (hodd : Odd m_mow) (hdvd : m_gsc ∣ s * m_mow ^ 2) (hlt : m_mow < m_gsc) :
    mowPhaseRes s m_mow < nyquistGscHalfIntPhaseRes (s * m_mow ^ 2) m_gsc := by
  have hm_mow : 0 < m_mow := by rcases hodd with ⟨r, rfl⟩; omega
  have hsm_pos : 0 < s * m_mow := Nat.mul_pos hs hm_mow
  have hmul_eq : ((s * m_mow ^ 2) / m_gsc) * m_gsc = (s * m_mow) * m_mow := by
    rw [Nat.div_mul_cancel hdvd]; ring
  have hquot_pos : 0 < (s * m_mow ^ 2) / m_gsc := by
    by_contra h0
    have hzero : (s * m_mow ^ 2) / m_gsc = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, zero_mul] at hmul_eq
    exact (Nat.mul_pos hsm_pos hm_mow).ne' hmul_eq.symm
  have hquot_lt : (s * m_mow ^ 2) / m_gsc < s * m_mow := by
    by_contra hge
    have hle : s * m_mow ≤ (s * m_mow ^ 2) / m_gsc := Nat.le_of_not_lt hge
    have hlt_mul : (s * m_mow) * m_mow < ((s * m_mow ^ 2) / m_gsc) * m_gsc :=
      calc
        (s * m_mow) * m_mow < (s * m_mow) * m_gsc := Nat.mul_lt_mul_of_pos_left hlt hsm_pos
        _ ≤ ((s * m_mow ^ 2) / m_gsc) * m_gsc := Nat.mul_le_mul_right m_gsc hle
    exact hlt_mul.ne hmul_eq.symm
  rw [mowPhaseRes_def, ite_eq_left ⟨heven, hodd⟩, nyquistGscHalfIntPhaseRes_def]
  exact div_lt_div_of_pos_left Real.pi_pos (Nat.cast_pos.mpr hquot_pos)
    (Nat.cast_lt.mpr hquot_lt)

end Papers.arxiv_2404_16327
