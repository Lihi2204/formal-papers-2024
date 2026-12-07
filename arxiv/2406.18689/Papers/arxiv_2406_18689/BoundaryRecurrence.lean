module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlene Kalle, Fanni M. Sélley, Jörg M.
   Thuswaldner, "A finiteness condition for complex continued fraction algorithms",
   arXiv:2406.18689v2, https://arxiv.org/abs/2406.18689, DOI: https://doi.org/10.1090/proc/17380.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18689.Basic

/-!
# Boundary Orbit, Integer Recurrence, and Radius Formula

Formalization of the first half of Section 4 of C. Kalle, F. M. Sélley, and
J. M. Thuswaldner, *A finiteness condition for complex continued fraction algorithms*
(`arXiv:2406.18689v2`):

1. **Initial boundary line collection $\mathcal{G}_0$ (Section 4)**:
   `initialBoundaryCircles p q r s` consisting of the four lines
   $M(0, si, 2(r - s))$, $M(0, si, 2r)$, $M(0, q, 2(p - q))$, and $M(0, q, 2p)$, covering
   $\partial U_{\boldsymbol{\alpha}}$ for $\boldsymbol{\alpha} = (p/q, r/s)$ (repairing the sign
   typo $-si \mapsto si$ in the horizontal lines).
2. **Boundary orbit finiteness criterion (Lemma 4.1)**:
   `exists_isFinitePartition_of_orbit_subset`.
3. **Orbit generalized circle chains $\mathcal{U}$ (Equation (10))**:
   `orbitSetSeq`, `IsValidOrbitChain`, `IsOrbitGenCircle`, and the orbit inclusion
   `orbitFrontier_subset_iUnion_isOrbitGenCircle`.
4. **Integer recurrence (Equation (11)) and radius formula (Equations (12)–(13))**:
   `orbitRecStep`, `orbitCoeffPrevA`, `orbitCoeffA`, `orbitCoeffB`,
   `orbitSetSeq_subset_genCircleM`, `orbitCoeff_discriminant`, and `orbitRadius_sq_eq`.

## Main declarations

- `Papers.arxiv_2406_18689.initialBoundaryCircles`,
  `Papers.arxiv_2406_18689.frontier_alphaSquare_subset_initialBoundaryCircles`.
- `Papers.arxiv_2406_18689.exists_isFinitePartition_of_orbit_subset`.
- `Papers.arxiv_2406_18689.orbitSetSeq`, `Papers.arxiv_2406_18689.IsValidOrbitChain`,
  `Papers.arxiv_2406_18689.IsOrbitGenCircle`,
  `Papers.arxiv_2406_18689.orbitFrontier_subset_iUnion_isOrbitGenCircle`.
- `Papers.arxiv_2406_18689.orbitRecStep`, `Papers.arxiv_2406_18689.orbitCoeffPrevA`,
  `Papers.arxiv_2406_18689.orbitCoeffA`, `Papers.arxiv_2406_18689.orbitCoeffB`,
  `Papers.arxiv_2406_18689.orbitSetSeq_subset_genCircleM`,
  `Papers.arxiv_2406_18689.orbitCoeff_discriminant`,
  `Papers.arxiv_2406_18689.orbitRadius_sq_eq`.

## Source correspondence

- `alphahurwitz_markov_arxiv_20241210.tex` (`arXiv:2406.18689v2`), Section 4:
  - Definition of $\mathcal{G}_0$: `initialBoundaryCircles`,
    `frontier_alphaSquare_subset_initialBoundaryCircles`.
  - Lemma 4.1: `exists_isFinitePartition_of_orbit_subset`.
  - Equation (10): `orbitSetSeq`, `IsValidOrbitChain`, `IsOrbitGenCircle`,
    `orbitFrontier_subset_iUnion_isOrbitGenCircle`.
  - Equation (11), Lemma 4.2: `orbitRecStep`, `orbitSetSeq_subset_genCircleM`.
  - Equations (12)–(13), Lemma 4.3: `orbitCoeff_discriminant`, `orbitRadius_sq_eq`.

## Formalization Notes

- `initialBoundaryCircles` uses `b = si` (matching $\mathrm{Im}\, z = r/s - 1$ and
  $\mathrm{Im}\, z = r/s$) rather than the sign typo `-si` in Section 4 of the preprint.
- `orbitSetSeq_subset_genCircleM` states inclusion `⊆` (with finite complement due to removing `0`
  before complex inversion). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_18689

open AlphaHurwitzContFract Complex MeasureTheory Set

/-! ### Initial boundary line collection $\mathcal{G}_0$ (Section 4) -/

/-- The four initial lines $\mathcal{G}_0 = \{M(0, si, 2(r-s)), M(0, si, 2r),
M(0, q, 2(p-q)), M(0, q, 2p)\}$ carrying $\partial U_{(p/q, r/s)}$ (Section 4, with sign
typo `-si` corrected to `si`). -/
@[expose] noncomputable def initialBoundaryCircles (p q r s : ℕ) : Finset (Set ℂ) :=
  {genCircleM 0 ((s : ℂ) * Complex.I) (2 * ((r : ℝ) - s)),
   genCircleM 0 ((s : ℂ) * Complex.I) (2 * (r : ℝ)),
   genCircleM 0 (q : ℂ) (2 * ((p : ℝ) - q)),
   genCircleM 0 (q : ℂ) (2 * (p : ℝ))}

theorem initialBoundaryCircles_def (p q r s : ℕ) :
    initialBoundaryCircles p q r s =
      {genCircleM 0 ((s : ℂ) * Complex.I) (2 * ((r : ℝ) - s)),
       genCircleM 0 ((s : ℂ) * Complex.I) (2 * (r : ℝ)),
       genCircleM 0 (q : ℂ) (2 * ((p : ℝ) - q)),
       genCircleM 0 (q : ℂ) (2 * (p : ℝ))} := rfl

/-- Every element of `initialBoundaryCircles p q r s` is a generalized circle when `q ≠ 0` and
`s ≠ 0`. -/
theorem isGeneralizedCircle_of_mem_initialBoundaryCircles {p q r s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0)
    {G : Set ℂ} (hG : G ∈ initialBoundaryCircles p q r s) :
    Complex.IsGeneralizedCircle G := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  simp only [initialBoundaryCircles, Finset.mem_insert, Finset.mem_singleton] at hG
  rcases hG with rfl | rfl | rfl | rfl
  · refine Complex.isGeneralizedCircle_genCircle ?_
    simp only [zero_mul, Complex.norm_mul, RCLike.norm_natCast, Complex.norm_I, mul_one]
    exact sq_pos_of_pos hs_pos
  · refine Complex.isGeneralizedCircle_genCircle ?_
    simp only [zero_mul, Complex.norm_mul, RCLike.norm_natCast, Complex.norm_I, mul_one]
    exact sq_pos_of_pos hs_pos
  · refine Complex.isGeneralizedCircle_genCircle ?_
    simp only [zero_mul, RCLike.norm_natCast]
    exact sq_pos_of_pos hq_pos
  · refine Complex.isGeneralizedCircle_genCircle ?_
    simp only [zero_mul, RCLike.norm_natCast]
    exact sq_pos_of_pos hq_pos

/-- The boundary $\partial U_{(p/q, r/s)}$ is contained in the union of the four initial lines
$\mathcal{G}_0$ (Section 4). -/
theorem frontier_alphaSquare_subset_initialBoundaryCircles {p q r s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0) :
    frontier (alphaSquare ((p : ℝ) / q, (r : ℝ) / s)) ⊆
      ⋃ G ∈ initialBoundaryCircles p q r s, G := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  intro z hz
  rw [alphaSquare_def, frontier_square, Set.mem_union] at hz
  simp only [initialBoundaryCircles, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton,
    exists_prop]
  rcases hz with ⟨_, him⟩ | ⟨hre, _⟩
  · rcases him with him1 | him2
    · refine ⟨genCircleM 0 ((s : ℂ) * Complex.I) (2 * ((r : ℝ) - s)), Or.inl rfl, ?_⟩
      rw [genCircleM_def, Complex.mem_genCircle_zero_iff]
      simp [him1]
      field_simp [hsR]
    · simp only [Set.mem_singleton_iff] at him2
      refine ⟨genCircleM 0 ((s : ℂ) * Complex.I) (2 * (r : ℝ)), Or.inr (Or.inl rfl), ?_⟩
      rw [genCircleM_def, Complex.mem_genCircle_zero_iff]
      simp [him2]
      field_simp [hsR]
  · rcases hre with hre1 | hre2
    · refine ⟨genCircleM 0 (q : ℂ) (2 * ((p : ℝ) - q)), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [genCircleM_def, Complex.mem_genCircle_zero_iff]
      simp [hre1]
      field_simp [hqR]
    · simp only [Set.mem_singleton_iff] at hre2
      refine ⟨genCircleM 0 (q : ℂ) (2 * (p : ℝ)), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      rw [genCircleM_def, Complex.mem_genCircle_zero_iff]
      simp [hre2]
      field_simp [hqR]

/-! ### Generalized-circle boundary finiteness criterion -/

/-- **Lemma 4.1**: if the forward orbit
$S = \bigcup_{j=0}^\infty T_{\boldsymbol{\alpha}}^j(\partial U_{\boldsymbol{\alpha}})$ is
contained in a finite union of generalized circles, then $T_{\boldsymbol{\alpha}}$ admits a finite
partition. -/
theorem exists_isFinitePartition_of_orbit_subset {α : ℝ × ℝ} {ℱ : Finset (Set ℂ)}
    (hℱ : ∀ G ∈ ℱ, Complex.IsGeneralizedCircle G)
    (hsub : (⋃ j : ℕ, (alphaGaussMap α)^[j] '' frontier (alphaSquare α)) ⊆ ⋃ G ∈ ℱ, G) :
    ∃ Ps : Finset (Set ℂ), AlphaHurwitzContFract.IsFinitePartition α Ps := by
  obtain ⟨Ps, hPs, _⟩ :=
    AlphaHurwitzContFract.exists_isFinitePartition_of_orbit_frontier_subset hℱ hsub
  exact ⟨Ps, hPs⟩

/-! ### Integer recurrence (Equation (11)) and radius -/

/-- The integer/Gaussian-integer recurrence (Equation (11)) returning the triple
$(A_{n-1}, A_n, B_n) \in \mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}[i]$ from initial data
$A_{-1} = 0$, $A_0 \in \mathbb{Z}$, $B_0 \in \mathbb{Z}[i]$, and digits $(z_n)_{n \ge 0}$. -/
@[expose] def orbitRecStep (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) :
    ℕ → ℤ × ℤ × GaussianInt
  | 0 => (0, A₀, B₀)
  | n + 1 =>
    let st := orbitRecStep A₀ B₀ zs n
    let z := zs n
    (st.2.1, st.2.1 * (z.norm : ℤ) - (st.2.2 * z).re + st.1,
      star st.2.2 - (2 * st.2.1 : GaussianInt) * z)

theorem orbitRecStep_succ (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) (n : ℕ) :
    orbitRecStep A₀ B₀ zs (n + 1) =
      let st := orbitRecStep A₀ B₀ zs n
      let z := zs n
      (st.2.1, st.2.1 * (z.norm : ℤ) - (st.2.2 * z).re + st.1,
        star st.2.2 - (2 * st.2.1 : GaussianInt) * z) := rfl

/-- The previous integer coefficient $A_{n-1}$ in the recurrence (Equation (11)). -/
@[expose] def orbitCoeffPrevA (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) (n : ℕ) : ℤ :=
  (orbitRecStep A₀ B₀ zs n).1

/-- The current integer coefficient $A_n$ in the recurrence (Equation (11)). -/
@[expose] def orbitCoeffA (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) (n : ℕ) : ℤ :=
  (orbitRecStep A₀ B₀ zs n).2.1

theorem orbitCoeffA_def (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) (n : ℕ) :
    orbitCoeffA A₀ B₀ zs n = (orbitRecStep A₀ B₀ zs n).2.1 := rfl

/-- The current Gaussian integer coefficient $B_n$ in the recurrence (Equation (11)). -/
@[expose] def orbitCoeffB (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) (n : ℕ) :
    GaussianInt :=
  (orbitRecStep A₀ B₀ zs n).2.2

@[simp]
theorem orbitCoeffPrevA_zero (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) :
    orbitCoeffPrevA A₀ B₀ zs 0 = 0 := rfl

@[simp]
theorem orbitCoeffA_zero (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) :
    orbitCoeffA A₀ B₀ zs 0 = A₀ := rfl

@[simp]
theorem orbitCoeffB_zero (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) :
    orbitCoeffB A₀ B₀ zs 0 = B₀ := rfl

@[simp]
theorem orbitCoeffPrevA_succ (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) (n : ℕ) :
    orbitCoeffPrevA A₀ B₀ zs (n + 1) = orbitCoeffA A₀ B₀ zs n := rfl

@[simp]
theorem orbitCoeffA_succ (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) (n : ℕ) :
    orbitCoeffA A₀ B₀ zs (n + 1) =
      orbitCoeffA A₀ B₀ zs n * ((zs n).norm : ℤ) -
        (orbitCoeffB A₀ B₀ zs n * zs n).re + orbitCoeffPrevA A₀ B₀ zs n := rfl

@[simp]
theorem orbitCoeffB_succ (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) (n : ℕ) :
    orbitCoeffB A₀ B₀ zs (n + 1) =
      star (orbitCoeffB A₀ B₀ zs n) - (2 * orbitCoeffA A₀ B₀ zs n : GaussianInt) * zs n := rfl

/-- **Discriminant invariant (Equation (12), Lemma 4.3)**:
for every $n \in \mathbb{N}$, $B_n \overline{B_n} - 4 A_{n-1} A_n = |B_0|^2$. -/
theorem orbitCoeff_discriminant (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) (n : ℕ) :
    (orbitCoeffB A₀ B₀ zs n).norm -
        4 * orbitCoeffPrevA A₀ B₀ zs n * orbitCoeffA A₀ B₀ zs n =
      B₀.norm := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbitCoeffB_succ, orbitCoeffPrevA_succ, orbitCoeffA_succ, ← ih]
    simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub]
    ring

/-- Real-valued discriminant invariant $‖B_n‖^2 - (2 A_{n-1})(2 A_n) = ‖B_0‖^2$. -/
theorem orbitCoeff_real_discriminant (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) (n : ℕ) :
    ‖((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ)‖ ^ 2 -
        (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ)) * (2 * (orbitCoeffA A₀ B₀ zs n : ℝ)) =
      ‖(B₀ : ℂ)‖ ^ 2 := by
  have h := orbitCoeff_discriminant A₀ B₀ zs n
  have hR : ((orbitCoeffB A₀ B₀ zs n).norm : ℝ) -
      4 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ) * (orbitCoeffA A₀ B₀ zs n : ℝ) =
      (B₀.norm : ℝ) := by exact_mod_cast h
  rw [HurwitzContFract.norm_toComplex_sq_eq_norm, HurwitzContFract.norm_toComplex_sq_eq_norm]
  linarith

/-- **Radius formula (Equation (13), Lemma 4.3)**: whenever $A_{n-1} \neq 0$,
the Euclidean circle $M(2A_{n-1}, B_n, 2A_n)$ has squared radius
$\rho_n^2 = |B_0|^2 / (4 A_{n-1}^2)$ and radius $\rho_n = |B_0| / (2 |A_{n-1}|)$. -/
theorem orbitRadius_sq_eq {A₀ : ℤ} {B₀ : GaussianInt} {zs : ℕ → GaussianInt} {n : ℕ}
    (hprev : orbitCoeffPrevA A₀ B₀ zs n ≠ 0) :
    Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ))
        ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ) (2 * (orbitCoeffA A₀ B₀ zs n : ℝ)) ^ 2 =
      ‖(B₀ : ℂ)‖ ^ 2 / (4 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ) ^ 2) := by
  have ha : (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hprev)
  rw [Complex.genCircleRadius_def, div_pow, Real.sq_sqrt, sq_abs]
  · rw [orbitCoeff_real_discriminant]
    ring
  · rw [orbitCoeff_real_discriminant]
    exact sq_nonneg _

/-! ### Orbit generalized-circle sequences $\mathcal{U}$ (Equation (10)) -/

/-- Recursive sequence of sets $G_0, G_1, G_2, \dots$ defined by
$G_{n+1} = (G_n \setminus \{0\})^{-1} - z_n$ (Equation (10)). -/
@[expose] noncomputable def orbitSetSeq (G₀ : Set ℂ) (zs : ℕ → GaussianInt) : ℕ → Set ℂ
  | 0 => G₀
  | n + 1 =>
    (fun w : ℂ ↦ w - (zs n : ℂ)) '' ((fun w : ℂ ↦ w⁻¹) '' (orbitSetSeq G₀ zs n \ {0}))

@[simp]
theorem orbitSetSeq_zero (G₀ : Set ℂ) (zs : ℕ → GaussianInt) :
    orbitSetSeq G₀ zs 0 = G₀ := rfl

@[simp]
theorem orbitSetSeq_succ (G₀ : Set ℂ) (zs : ℕ → GaussianInt) (n : ℕ) :
    orbitSetSeq G₀ zs (n + 1) =
      (fun w : ℂ ↦ w - (zs n : ℂ)) '' ((fun w : ℂ ↦ w⁻¹) '' (orbitSetSeq G₀ zs n \ {0})) := rfl

private lemma re_star_mul_toComplex (b z : GaussianInt) :
    (star (b : ℂ)).re * (z : ℂ).re + (star (b : ℂ)).im * (z : ℂ).im = ((b * z).re : ℝ) := by
  rw [GaussianInt.toComplex_def, GaussianInt.toComplex_def, Complex.star_def]
  simp [Zsqrtd.re_mul]

/-- **Recursive parametrization (Lemma 4.2)**: starting from
$G_0 = M(0, B_0, 2 A_0)$, every iterate $G_n$ satisfies
$G_n \subseteq M(2 A_{n-1}, B_n, 2 A_n)$, with finite complement due to removing `0` prior to
complex inversion (see `finite_genCircleM_sdiff_orbitSetSeq`). -/
theorem orbitSetSeq_subset_genCircleM (A₀ : ℤ) (B₀ : GaussianInt) (zs : ℕ → GaussianInt) (n : ℕ) :
    orbitSetSeq (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs n ⊆
      genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ))
        ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ)
        (2 * (orbitCoeffA A₀ B₀ zs n : ℝ)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [orbitSetSeq_succ, orbitCoeffPrevA_succ, orbitCoeffA_succ, orbitCoeffB_succ]
    refine (Set.image_mono (Set.image_mono (Set.sdiff_subset_sdiff_left ih))).trans ?_
    rw [image_inv_sdiff_zero_genCircleM]
    refine (Set.image_mono Set.sdiff_subset).trans ?_
    rw [image_sub_genCircleM]
    have hB : ((star (orbitCoeffB A₀ B₀ zs n) -
        (2 * orbitCoeffA A₀ B₀ zs n : GaussianInt) * zs n : GaussianInt) : ℂ) =
        star ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ) -
          ((2 * (orbitCoeffA A₀ B₀ zs n : ℝ) : ℝ) : ℂ) * ((zs n : GaussianInt) : ℂ) := by
      rw [GaussianInt.toComplex_sub, GaussianInt.toComplex_star, GaussianInt.toComplex_mul]
      simp [GaussianInt.toComplex_def]
    have hC : Complex.genCircleQuad (2 * (orbitCoeffA A₀ B₀ zs n : ℝ))
        (star ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ))
        (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ)) ((zs n : GaussianInt) : ℂ) =
        2 * ((orbitCoeffA A₀ B₀ zs n * ((zs n).norm : ℤ) -
          (orbitCoeffB A₀ B₀ zs n * zs n).re + orbitCoeffPrevA A₀ B₀ zs n : ℤ) : ℝ) := by
      rw [Complex.genCircleQuad_apply, re_star_mul_toComplex]
      push_cast
      rw [← HurwitzContFract.norm_toComplex_sq_eq_norm, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hB, hC]

/-- Admissibility condition for a chain $(G_0, \dots, G_N)$ with $N \ge 1$, $G_0 \in \mathcal{G}_0$,
and $G_n \cap U_{\boldsymbol{\alpha}} \neq \emptyset$ for all $1 \le n \le N$ (Equation (10)). -/
@[expose] def IsValidOrbitChain (α : ℝ × ℝ) (p q r s : ℕ) (G₀ : Set ℂ)
    (zs : ℕ → GaussianInt) (N : ℕ) : Prop :=
  1 ≤ N ∧ G₀ ∈ initialBoundaryCircles p q r s ∧
    ∀ n ∈ Finset.Icc 1 N, (orbitSetSeq G₀ zs n ∩ alphaSquare α).Nonempty

/-- The collection $\mathcal{U}$ (Equation (10)) of generalized circles $G = G_{N-1}$ arising
from valid chains $(G_0, \dots, G_N)$. -/
@[expose] def IsOrbitGenCircle (α : ℝ × ℝ) (p q r s : ℕ) (G : Set ℂ) : Prop :=
  ∃ (G₀ : Set ℂ) (zs : ℕ → GaussianInt) (N : ℕ),
    IsValidOrbitChain α p q r s G₀ zs N ∧ G = orbitSetSeq G₀ zs (N - 1)

/-- Initial $(A_0, B_0)$ parameters corresponding to each member $G_0 \in \mathcal{G}_0$. -/
theorem exists_initial_params_of_mem_initialBoundaryCircles {p q r s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0)
    {G₀ : Set ℂ} (hG₀ : G₀ ∈ initialBoundaryCircles p q r s) :
    ∃ (A₀ : ℤ) (B₀ : GaussianInt), B₀ ≠ 0 ∧ G₀ = genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ)) := by
  simp only [initialBoundaryCircles, Finset.mem_insert, Finset.mem_singleton] at hG₀
  rcases hG₀ with rfl | rfl | rfl | rfl
  · refine ⟨(r : ℤ) - s, ⟨0, (s : ℤ)⟩, ?_, ?_⟩
    · intro h0; exact hs (by have := congrArg Zsqrtd.im h0; simp at this; omega)
    · congr 1
      · simp [GaussianInt.toComplex_def]
      · push_cast; ring
  · refine ⟨(r : ℤ), ⟨0, (s : ℤ)⟩, ?_, ?_⟩
    · intro h0; exact hs (by have := congrArg Zsqrtd.im h0; simp at this; omega)
    · congr 1
      simp [GaussianInt.toComplex_def]
  · refine ⟨(p : ℤ) - q, ⟨(q : ℤ), 0⟩, ?_, ?_⟩
    · intro h0; exact hq (by have := congrArg Zsqrtd.re h0; simp at this; omega)
    · congr 1
      · simp [GaussianInt.toComplex_def]
      · push_cast; ring
  · refine ⟨(p : ℤ), ⟨(q : ℤ), 0⟩, ?_, ?_⟩
    · intro h0; exact hq (by have := congrArg Zsqrtd.re h0; simp at this; omega)
    · congr 1
      simp [GaussianInt.toComplex_def]

private lemma infinite_genCircle {a : ℝ} {b : ℂ} {c : ℝ} (hdisc : a * c < ‖b‖ ^ 2) :
    (genCircleM a b c).Infinite := by
  by_cases ha : a = 0
  · subst ha
    intro hfin
    exact Complex.not_isBounded_genCircle_zero (by simpa using hdisc) c hfin.isBounded
  · rw [genCircleM_eq_sphere ha hdisc]
    have hr : 0 < Real.sqrt (‖b‖ ^ 2 - a * c) / |a| :=
      Complex.genCircleRadius_pos ha hdisc
    have hinj : Set.InjOn (fun t : ℝ ↦ b / (a : ℂ) +
        ((Real.sqrt (‖b‖ ^ 2 - a * c) / |a| : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        (Set.Ioo 0 1) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 := add_left_cancel heq
      have hrC : ((Real.sqrt (‖b‖ ^ 2 - a * c) / |a| : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hr.ne'
      have h2 := mul_left_cancel₀ hrC h1
      rw [Complex.exp_eq_exp_iff_exists_int] at h2
      obtain ⟨n, hn⟩ := h2
      have hre : t₁ = t₂ + (n : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hn
        simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.intCast_re, Complex.intCast_im] using him
      have h2pi : (2 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
      have hn0 : n = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [ht₁.1, ht₂.2]
        · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          nlinarith [ht₁.2, ht₂.1]
      subst hn0
      simp only [Int.cast_zero, zero_mul, add_zero] at hre
      linarith
    refine (Set.Ioo_infinite (zero_lt_one (α := ℝ))).image hinj |>.mono ?_
    rintro _ ⟨t, _, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The complement of `orbitSetSeq (M(0, B₀, 2A₀)) zs n` inside `M(2A_{n-1}, B_n, 2A_n)`
is finite (at most the finitely many preimages of `0` removed prior to inversion). -/
theorem finite_genCircleM_sdiff_orbitSetSeq (A₀ : ℤ) (B₀ : GaussianInt)
    (zs : ℕ → GaussianInt) (n : ℕ) :
    (genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ))
      ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs n : ℝ)) \
      orbitSetSeq (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs n).Finite := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hsub : genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs (n + 1) : ℝ))
        ((orbitCoeffB A₀ B₀ zs (n + 1) : GaussianInt) : ℂ)
        (2 * (orbitCoeffA A₀ B₀ zs (n + 1) : ℝ)) \
        orbitSetSeq (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs (n + 1) ⊆
        {-((zs n : GaussianInt) : ℂ)} ∪
          ((fun w : ℂ ↦ w - ((zs n : GaussianInt) : ℂ)) ''
            ((fun w : ℂ ↦ w⁻¹) ''
              (genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ))
                ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ)
                (2 * (orbitCoeffA A₀ B₀ zs n : ℝ)) \
                orbitSetSeq (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs n))) := by
      intro w ⟨hwG, hw_not⟩
      by_cases hwz : w = -((zs n : GaussianInt) : ℂ)
      · exact Or.inl hwz
      · refine Or.inr ?_
        have hwb : w + ((zs n : GaussianInt) : ℂ) ≠ 0 := by
          intro h0; exact hwz (eq_neg_of_add_eq_zero_left h0)
        have hB_eq : star ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ) -
            ((2 * (orbitCoeffA A₀ B₀ zs n : ℝ) : ℝ) : ℂ) * ((zs n : GaussianInt) : ℂ) =
            ((orbitCoeffB A₀ B₀ zs (n + 1) : GaussianInt) : ℂ) := by
          rw [orbitCoeffB_succ, GaussianInt.toComplex_sub, GaussianInt.toComplex_star,
            GaussianInt.toComplex_mul]
          simp [GaussianInt.toComplex_def]
        have hC_eq : Complex.genCircleQuad (2 * (orbitCoeffA A₀ B₀ zs n : ℝ))
            (star ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ))
            (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ)) ((zs n : GaussianInt) : ℂ) =
            2 * (orbitCoeffA A₀ B₀ zs (n + 1) : ℝ) := by
          rw [orbitCoeffA_succ, Complex.genCircleQuad_apply, re_star_mul_toComplex]
          push_cast
          rw [← HurwitzContFract.norm_toComplex_sq_eq_norm, Complex.sq_norm, Complex.normSq_apply]
          ring
        rw [orbitCoeffPrevA_succ, ← hB_eq, ← hC_eq, ← image_sub_genCircleM] at hwG
        obtain ⟨x, hxG, hxw⟩ := hwG
        have hx0 : x ≠ 0 := by rintro rfl; exact hwb (by simp [← hxw])
        have hx_inv : x ∈ (fun u : ℂ ↦ u⁻¹) ''
            (genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ))
              ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ)
              (2 * (orbitCoeffA A₀ B₀ zs n : ℝ)) \ {0}) := by
          rw [image_inv_sdiff_zero_genCircleM]; exact ⟨hxG, hx0⟩
        obtain ⟨y, ⟨hyG, hy0⟩, hyx⟩ := hx_inv
        refine ⟨x, ⟨y, ⟨hyG, fun hy_orb ↦ hw_not ?_⟩, hyx⟩, hxw⟩
        rw [orbitSetSeq_succ]
        exact ⟨x, ⟨y, ⟨hy_orb, hy0⟩, hyx⟩, hxw⟩
    exact ((Set.finite_singleton _).union ((ih.image _).image _)).subset hsub

private lemma orbitSetSeq_sdiff_zero_nonempty {A₀ : ℤ} {B₀ : GaussianInt} (hB₀ : B₀ ≠ 0)
    (zs : ℕ → GaussianInt) (n : ℕ) :
    (orbitSetSeq (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs n \ {0}).Nonempty := by
  have hdisc : (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ)) * (2 * (orbitCoeffA A₀ B₀ zs n : ℝ)) <
      ‖((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ)‖ ^ 2 := by
    have hd := orbitCoeff_real_discriminant A₀ B₀ zs n
    have hB0_ne : (B₀ : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hB₀
    have hpos : 0 < ‖(B₀ : ℂ)‖ ^ 2 := pow_pos (norm_pos_iff.mpr hB0_ne) 2
    linarith
  have hinf := infinite_genCircle hdisc
  have hfin := (finite_genCircleM_sdiff_orbitSetSeq A₀ B₀ zs n).union (Set.finite_singleton 0)
  obtain ⟨w, hwG, hwnot⟩ := (hinf.sdiff hfin).nonempty
  simp only [Set.mem_union, Set.mem_sdiff, not_or, not_and, not_not] at hwnot
  refine ⟨w, ?_, hwnot.2⟩
  by_contra hnot_orb
  exact hnot_orb (hwnot.1 hwG)

private lemma orbitSetSeq_update_eq_of_le (G₀ : Set ℂ) (zs : ℕ → GaussianInt) (z : GaussianInt) :
    ∀ (m k : ℕ), m ≤ k → orbitSetSeq G₀ (Function.update zs k z) m = orbitSetSeq G₀ zs m
  | 0, _, _ => rfl
  | m + 1, k, hk => by
    simp only [orbitSetSeq_succ, Function.update_of_ne (by omega : m ≠ k)]
    rw [orbitSetSeq_update_eq_of_le G₀ zs z m k (by omega)]

private lemma exists_one_step_extension_orbit {α : ℝ × ℝ} {A₀ : ℤ} {B₀ : GaussianInt}
    (hB₀ : B₀ ≠ 0) (zs : ℕ → GaussianInt) (k : ℕ) :
    ∃ z : GaussianInt,
      (orbitSetSeq (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ)))
        (Function.update zs k z) (k + 1) ∩ alphaSquare α).Nonempty := by
  obtain ⟨u, huG, hu0⟩ := orbitSetSeq_sdiff_zero_nonempty (A₀ := A₀) hB₀ zs k
  refine ⟨round α u⁻¹, ?_⟩
  rw [orbitSetSeq_succ, orbitSetSeq_update_eq_of_le _ zs _ k k le_rfl, Function.update_self]
  exact ⟨u⁻¹ - (round α u⁻¹ : ℂ), ⟨u⁻¹, ⟨u, ⟨huG, hu0⟩, rfl⟩, rfl⟩, sub_round_mem_square α u⁻¹⟩

/-- Forward boundary orbit inclusion $S \subseteq \bigcup_{G \in \mathcal{U}} G$ (Equation (10)). -/
theorem orbitFrontier_subset_iUnion_isOrbitGenCircle {p q r s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0)
    (hα : ((p : ℝ) / q, (r : ℝ) / s) ∈ admissibleDomain) :
    let α : ℝ × ℝ := ((p : ℝ) / q, (r : ℝ) / s)
    (⋃ j : ℕ, (alphaGaussMap α)^[j] '' frontier (alphaSquare α)) ⊆
      ⋃ G ∈ {G : Set ℂ | IsOrbitGenCircle α p q r s G}, G := by
  classical
  intro α w hw
  obtain ⟨j, w₀, hw₀_front, rfl⟩ := Set.mem_iUnion.mp hw
  obtain ⟨G₀, hG₀_mem, hw₀_G₀⟩ :=
    Set.mem_iUnion₂.mp (frontier_alphaSquare_subset_initialBoundaryCircles hq hs hw₀_front)
  obtain ⟨A₀, B₀, hB₀, hG₀_eq⟩ :=
    exists_initial_params_of_mem_initialBoundaryCircles hq hs hG₀_mem
  let zs₀ : ℕ → GaussianInt := fun k ↦
    if ((alphaGaussMap α)^[k] w₀) = 0 then 0 else round α ((alphaGaussMap α)^[k] w₀)⁻¹
  have htraj : ∀ k : ℕ, (∀ m < k, (alphaGaussMap α)^[m] w₀ ≠ 0) →
      (alphaGaussMap α)^[k] w₀ ∈ orbitSetSeq G₀ zs₀ k := by
    intro k
    induction k with
    | zero => intro _; simpa using hw₀_G₀
    | succ k ih =>
      intro hne
      have hk_ne : (alphaGaussMap α)^[k] w₀ ≠ 0 := hne k (Nat.lt_succ_self k)
      have hk_mem := ih fun m hm ↦ hne m (Nat.lt_succ_of_lt hm)
      rw [Function.iterate_succ_apply', orbitSetSeq_succ]
      refine ⟨((alphaGaussMap α)^[k] w₀)⁻¹, ⟨(alphaGaussMap α)^[k] w₀, ⟨hk_mem, hk_ne⟩, rfl⟩, ?_⟩
      change (gaussMap α)^[k] w₀ ≠ 0 at hk_ne
      rw [alphaGaussMap_def, gaussMap_of_ne_zero α hk_ne]
      simp only [zs₀, alphaGaussMap_def, hk_ne, ↓reduceIte]
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    subst h0
    have h0_int : (0 : ℂ) ∈ interior (alphaSquare α) := by
      rw [alphaSquare_def, AlphaHurwitzContFract.interior_square, Complex.mem_reProdIm,
        Set.mem_Ioo, Set.mem_Ioo]
      simp only [Complex.zero_re, Complex.zero_im]
      refine ⟨⟨?_, AlphaHurwitzContFract.pos_fst_of_mem_admissibleSet hα⟩,
        ⟨?_, AlphaHurwitzContFract.pos_snd_of_mem_admissibleSet hα⟩⟩ <;>
        linarith [AlphaHurwitzContFract.fst_lt_one_of_mem_admissibleSet hα,
          AlphaHurwitzContFract.snd_lt_one_of_mem_admissibleSet hα]
    exact hw₀_front.2 h0_int
  by_cases hall_ne : ∀ m < j, (alphaGaussMap α)^[m] w₀ ≠ 0
  · have hw_orb : (alphaGaussMap α)^[j] w₀ ∈ orbitSetSeq G₀ zs₀ j := htraj j hall_ne
    have hchain_j : ∀ n ∈ Finset.Icc 1 j, (orbitSetSeq G₀ zs₀ n ∩ alphaSquare α).Nonempty := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn.1
      have hm_lt : m < j := by omega
      have hm_ne : (alphaGaussMap α)^[m] w₀ ≠ 0 := hall_ne m hm_lt
      refine ⟨(alphaGaussMap α)^[m + 1] w₀,
        htraj (m + 1) fun r hr ↦ hall_ne r (by omega), ?_⟩
      rw [Function.iterate_succ_apply', alphaGaussMap_def]
      exact gaussMap_mem_square_of_ne_zero hm_ne
    obtain ⟨z_ext, hz_ext⟩ :=
      exists_one_step_extension_orbit (α := α) (A₀ := A₀) hB₀ zs₀ j
    let zs' := Function.update zs₀ j z_ext
    refine Set.mem_iUnion₂.mpr ⟨orbitSetSeq G₀ zs₀ j,
      ⟨G₀, zs', j + 1, ⟨by omega, hG₀_mem, fun n hn ↦ ?_⟩, ?_⟩, hw_orb⟩
    · simp only [Finset.mem_Icc] at hn
      by_cases hnj : n ≤ j
      · rw [orbitSetSeq_update_eq_of_le G₀ zs₀ z_ext n j hnj]
        exact hchain_j n (Finset.mem_Icc.mpr ⟨hn.1, hnj⟩)
      · have hne_eq : n = j + 1 := by omega
        subst hne_eq
        rw [hG₀_eq]; exact hz_ext
    · simp only [Nat.add_sub_cancel]
      exact (orbitSetSeq_update_eq_of_le G₀ zs₀ z_ext j j le_rfl).symm
  · push Not at hall_ne
    let m₀ : ℕ := Nat.find hall_ne
    have hm₀_lt : m₀ < j := (Nat.find_spec hall_ne).1
    have hm₀_zero : (alphaGaussMap α)^[m₀] w₀ = 0 := (Nat.find_spec hall_ne).2
    have hm₀_min : ∀ r < m₀, (alphaGaussMap α)^[r] w₀ ≠ 0 := by
      intro r hr h0
      exact Nat.find_min hall_ne hr ⟨lt_trans hr hm₀_lt, h0⟩
    have hw_zero : (alphaGaussMap α)^[j] w₀ = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm₀_lt.le
      rw [hd, add_comm, Function.iterate_add_apply, hm₀_zero]
      clear hd
      induction d with
      | zero => rfl
      | succ d ih => rw [Function.iterate_succ_apply', ih, alphaGaussMap_def, gaussMap_zero]
    rw [hw_zero]
    have hm₀_pos : 1 ≤ m₀ := by
      by_contra h0
      have hm₀0 : m₀ = 0 := by omega
      rw [hm₀0, Function.iterate_zero_apply] at hm₀_zero
      exact hw₀_ne hm₀_zero
    have h0_mem_m₀ : (0 : ℂ) ∈ orbitSetSeq G₀ zs₀ m₀ := by
      rw [← hm₀_zero]; exact htraj m₀ hm₀_min
    have hchain_m₀ : ∀ n ∈ Finset.Icc 1 m₀, (orbitSetSeq G₀ zs₀ n ∩ alphaSquare α).Nonempty := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn.1
      have hm_lt : m < m₀ := by omega
      refine ⟨(alphaGaussMap α)^[m + 1] w₀,
        htraj (m + 1) fun r hr ↦ hm₀_min r (by omega), ?_⟩
      rw [Function.iterate_succ_apply', alphaGaussMap_def]
      exact gaussMap_mem_square_of_ne_zero (hm₀_min m hm_lt)
    obtain ⟨z_ext, hz_ext⟩ :=
      exists_one_step_extension_orbit (α := α) (A₀ := A₀) hB₀ zs₀ m₀
    let zs' := Function.update zs₀ m₀ z_ext
    refine Set.mem_iUnion₂.mpr ⟨orbitSetSeq G₀ zs₀ m₀,
      ⟨G₀, zs', m₀ + 1, ⟨by omega, hG₀_mem, fun n hn ↦ ?_⟩, ?_⟩, h0_mem_m₀⟩
    · simp only [Finset.mem_Icc] at hn
      by_cases hnm : n ≤ m₀
      · rw [orbitSetSeq_update_eq_of_le G₀ zs₀ z_ext n m₀ hnm]
        exact hchain_m₀ n (Finset.mem_Icc.mpr ⟨hn.1, hnm⟩)
      · have hne_eq : n = m₀ + 1 := by omega
        subst hne_eq
        rw [hG₀_eq]; exact hz_ext
    · simp only [Nat.add_sub_cancel]
      exact (orbitSetSeq_update_eq_of_le G₀ zs₀ z_ext m₀ m₀ le_rfl).symm

end Papers.arxiv_2406_18689
