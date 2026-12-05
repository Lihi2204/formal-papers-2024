module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Nazar Korniichuk,
   Kostiantyn Molokanov, Severyn Khomych, "The diagonal derivative of a skew Schur polynomial",
   arXiv:2402.14217, https://arxiv.org/abs/2402.14217v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14217.Determinants

/-!
# Diagonal Derivative of a Skew Schur Polynomial and Its Consequences

Formalization of Sections 2, 6, and 7 (Final Remark 1) of Grinberg, Korniichuk, Molokanov, and
Khomych (`arXiv:2402.14217v1`):

1. **Main theorem (`thm.1`) and commutative-ring generalization (Final Remark 1)**: for every
   commutative ring `R`, alphabet size `N`, scalars `a, b : R` with `a + b = (N : R) - 1`, and
   bounded partition tuples $\lambda, \mu \in \mathcal{P}_N$,
   $$\nabla(s_{\lambda/\mu})
     = \sum_{\lambda - e_i \in \mathcal{P}_N} (\ell_i + a) s_{(\lambda - e_i)/\mu}
     + \sum_{\mu + e_i \in \mathcal{P}_N} (b - m_i) s_{\lambda/(\mu + e_i)},$$
   together with its integer specialization over $\mathbb{Z}$.
2. **Combinatorial corner/addable interpretations (Remarks 2.3 and 2.4)**: containment-filtered
   sums over outer and inner corners, the Young-diagram corner/addable formulation for
   `TauCeti.skewSchurPoly`, and the specialization $\mu = 0, a = N, b = -1$ recovering Weigandt's
   Symmetric Derivative Rule for straight Schur polynomials.
3. **Skew Schur box-shift symmetry (`cor.2`) and split independence (Final Remark 1)**: subtracting
   the main theorem at $(a, b) = (N, -1)$ from $(N - 1, 0)$ yields
   $\sum_{\lambda - e_i \in \mathcal{P}_N} s_{(\lambda - e_i)/\mu}
    = \sum_{\mu + e_i \in \mathcal{P}_N} s_{\lambda/(\mu + e_i)}$
   and explains why the main theorem's right-hand side is independent of the splitting
   $a + b = N - 1$.
4. **Example 2.2 and discrepancy note**: exact verification of the $N = 3$,
   $\lambda = (3, 2, 1)$, $\mu = (1, 1, 0)$ example with corrected first term
   $(2 + a) s_{(2, 2, 1)/(1, 1, 0)}$, together with a disproof of the printed $(2, 1, 1)$ typo at
   $(a, b) = (0, 2)$.

## Main declarations

- `Papers.arxiv_2402_14217.diagDeriv_tupleSkewSchurPoly`,
  `Papers.arxiv_2402_14217.diagDeriv_tupleSkewSchurPoly_int`: Theorem 2.1 over any commutative
  ring `R` and over `ℤ`.
- `Papers.arxiv_2402_14217.diagDeriv_tupleSkewSchurPoly_filter_le`,
  `Papers.arxiv_2402_14217.diagDeriv_skewSchurPoly`: containment-filtered and Young-diagram
  corner/addable forms (Remark 2.3).
- `Papers.arxiv_2402_14217.diagDeriv_tupleSkewSchurPoly_zero_right`,
  `Papers.arxiv_2402_14217.diagDeriv_diagramSchurPoly_of_colLen_le`: Weigandt's Symmetric
  Derivative Rule for straight Schur polynomials (Remark 2.4).
- `Papers.arxiv_2402_14217.sum_tupleSkewSchurPoly_sub_single_eq_add_single`,
  `Papers.arxiv_2402_14217.sum_tupleSkewSchurPoly_sub_single_eq_add_single_int`,
  `Papers.arxiv_2402_14217.diagDeriv_tupleSkewSchurPoly_rhs_eq`: Corollary 2.5 and
  independence of the splitting `a + b = N - 1` (Final Remark 1).
- `Papers.arxiv_2402_14217.example_two_two_corrected`,
  `Papers.arxiv_2402_14217.example_two_two_printed_false`: corrected Example 2.2 and disproof
  of the printed $(2, 1, 1)$ typo.

## Source correspondence

Source file: `main.tex` (`arXiv:2402.14217v1`)

- `\label{thm.1}` (Section 2, lines 244–261; Section 6, lines 817–909; Section 7, Final Remark 1,
  lines 950–955): `diagDeriv_tupleSkewSchurPoly`, `diagDeriv_tupleSkewSchurPoly_int`.
- Example 2.2 (Section 2, lines 263–283): `example_two_two_corrected`,
  `example_two_two_printed_false`.
- Remark 2.3 (Section 2, lines 285–315): `diagDeriv_tupleSkewSchurPoly_filter_le`,
  `diagDeriv_skewSchurPoly`.
- Remark 2.4 (Section 2, lines 317–333): `diagDeriv_tupleSkewSchurPoly_zero_right`,
  `diagDeriv_diagramSchurPoly_of_colLen_le`.
- `\label{cor.2}` (Section 2, lines 337–346; Section 6, lines 911–946; Section 7, Final Remark 1,
  lines 953–955): `sum_tupleSkewSchurPoly_sub_single_eq_add_single`,
  `sum_tupleSkewSchurPoly_sub_single_eq_add_single_int`, `diagDeriv_tupleSkewSchurPoly_rhs_eq`.

## Formalization Notes

In Example 2.2 (`main.tex`, line 274), the first addend for $\lambda = (3, 2, 1)$ and $i = 1$
prints $(2 + a) s_{(2, 1, 1)/(1, 1, 0)}$ instead of $(2 + a) s_{(2, 2, 1)/(1, 1, 0)}$; see
`example_two_two_printed_false`, `example_two_two_corrected`, and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_14217

open Finset MvPolynomial TauCeti

/-! ### Main Theorem (`thm.1`) and Commutative-Ring Generalization -/

section MainTheorem

/-- **Diagonal derivative of a skew Schur polynomial (over any commutative ring `R`)**: for any
`a, b : R` with `a + b = (N : R) - 1` and bounded partition tuples
$\lambda, \mu \in \mathcal{P}_N$,
$$\nabla(s_{\lambda/\mu})
  = \sum_{\lambda - e_i \in \mathcal{P}_N} (\ell_i + a) s_{(\lambda - e_i)/\mu}
  + \sum_{\mu + e_i \in \mathcal{P}_N} (b - m_i) s_{\lambda/(\mu + e_i)},$$
where $\ell_i = \lambda_i - (i + 1)$ and $m_i = \mu_i - (i + 1)$. -/
theorem diagDeriv_tupleSkewSchurPoly {N : ℕ} (R : Type*) [CommRing R] {a b : R}
    (hab : a + b = (N : R) - 1) {lam mu : Fin N → ℤ}
    (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu) :
    diagDeriv (Fin N) R (tupleSkewSchurPoly R lam mu) =
      (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
        ((shiftedPartTuple lam i : R) + a) •
          tupleSkewSchurPoly R (lam - Pi.single i 1) mu) +
      (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
        (b - (shiftedPartTuple mu i : R)) •
          tupleSkewSchurPoly R lam (mu + Pi.single i 1)) := by
  rw [← det_hsymmInt_shiftedPartTuple_eq_tupleSkewSchurPoly R hlam hmu,
    derivation_det_seq (diagDeriv (Fin N) R) (H := hsymmInt (Fin N) R) (q := (N : R))
      (fun _ hn ↦ hsymmInt_of_neg hn) (diagDeriv_hsymmInt N R) hab hlam hmu]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hk : IsBoundedPartTuple (lam - Pi.single i 1) := (Finset.mem_filter.mp hi).2
    rw [det_hsymmInt_shiftedPartTuple_eq_tupleSkewSchurPoly R hk hmu]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hk : IsBoundedPartTuple (mu + Pi.single i 1) := (Finset.mem_filter.mp hi).2
    rw [det_hsymmInt_shiftedPartTuple_eq_tupleSkewSchurPoly R hlam hk]

/-- **Diagonal derivative of a skew Schur polynomial (over $\mathbb{Z}$)**: for integers `a, b : ℤ`
with `a + b = (N : ℤ) - 1` and $\lambda, \mu \in \mathcal{P}_N$,
$$\nabla(s_{\lambda/\mu})
  = \sum_{\lambda - e_i \in \mathcal{P}_N} (\ell_i + a) s_{(\lambda - e_i)/\mu}
  + \sum_{\mu + e_i \in \mathcal{P}_N} (b - m_i) s_{\lambda/(\mu + e_i)}.$$ -/
theorem diagDeriv_tupleSkewSchurPoly_int {N : ℕ} {a b : ℤ} (hab : a + b = (N : ℤ) - 1)
    {lam mu : Fin N → ℤ} (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu) :
    diagDeriv (Fin N) ℤ (tupleSkewSchurPoly ℤ lam mu) =
      (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
        (shiftedPartTuple lam i + a) •
          tupleSkewSchurPoly ℤ (lam - Pi.single i 1) mu) +
      (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
        (b - shiftedPartTuple mu i) •
          tupleSkewSchurPoly ℤ lam (mu + Pi.single i 1)) := by
  simpa only [Int.cast_id] using diagDeriv_tupleSkewSchurPoly ℤ hab hlam hmu

end MainTheorem

/-! ### Combinatorial Corner/Addable Formulations (Remarks 2.3 and 2.4) -/

section CombinatorialRemarks

/-- **Containment-filtered form of the diagonal derivative**: terms violating
$\mu \le \lambda - e_i$ or $\mu + e_i \le \lambda$ vanish, so both sums restrict to outer and
inner corners of the skew diagram $\lambda / \mu$. -/
theorem diagDeriv_tupleSkewSchurPoly_filter_le {N : ℕ} (R : Type*) [CommRing R] {a b : R}
    (hab : a + b = (N : R) - 1) {lam mu : Fin N → ℤ}
    (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu) :
    diagDeriv (Fin N) R (tupleSkewSchurPoly R lam mu) =
      (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1) ∧ mu ≤ lam - Pi.single i 1,
        ((shiftedPartTuple lam i : R) + a) •
          tupleSkewSchurPoly R (lam - Pi.single i 1) mu) +
      (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1) ∧ mu + Pi.single i 1 ≤ lam,
        (b - (shiftedPartTuple mu i : R)) •
          tupleSkewSchurPoly R lam (mu + Pi.single i 1)) := by
  rw [diagDeriv_tupleSkewSchurPoly R hab hlam hmu]
  congr 1
  · rw [← Finset.filter_filter]
    refine (Finset.sum_filter_of_ne fun i _ hne ↦ ?_).symm
    by_contra hnot
    exact hne (by rw [tupleSkewSchurPoly_eq_zero_of_not_le R hnot, smul_zero])
  · rw [← Finset.filter_filter]
    refine (Finset.sum_filter_of_ne fun i _ hne ↦ ?_).symm
    by_contra hnot
    exact hne (by rw [tupleSkewSchurPoly_eq_zero_of_not_le R hnot, smul_zero])

/-- **Young-diagram corner/addable form of the diagonal derivative**: for Young diagrams
`inner, outer` with at most `N` rows and scalars `a + b = (N : R) - 1`,
$$\nabla(s_{\mathrm{outer}/\mathrm{inner}})
  = \sum_{c \in \mathrm{corners}(\mathrm{outer})} (\mathrm{content}(c) + a)\,
      s_{(\mathrm{outer} \setminus c)/\mathrm{inner}}
  + \sum_{\substack{c \in \mathrm{addables}(\mathrm{inner})\\ c_1 < N}}
      (b + 1 - \mathrm{content}(c))\, s_{\mathrm{outer}/(\mathrm{inner} \cup \{c\})}.$$ -/
theorem diagDeriv_skewSchurPoly {N : ℕ} (R : Type*) [CommRing R] {a b : R}
    (hab : a + b = (N : R) - 1) {inner outer : YoungDiagram}
    (hinner : inner.colLen 0 ≤ N) (houter : outer.colLen 0 ≤ N) :
    diagDeriv (Fin N) R (skewSchurPoly N R inner outer) =
      (∑ c ∈ outer.corners,
        ((YoungDiagram.cellContent c : R) + a) •
          skewSchurPoly N R inner (outer.erase c)) +
      (∑ c ∈ inner.addables with c.1 < N,
        (b + 1 - (YoungDiagram.cellContent c : R)) •
          skewSchurPoly N R (inner.addCell c) outer) := by
  let lam : Fin N → ℤ := fun i ↦ (outer.rowLen i : ℤ)
  let mu : Fin N → ℤ := fun i ↦ (inner.rowLen i : ℤ)
  have hlam : IsBoundedPartTuple lam :=
    isBoundedPartTuple_iff.mpr
      ⟨fun _ _ hij ↦ Nat.cast_le.mpr (outer.rowLen_anti _ _ hij), fun _ ↦ Nat.cast_nonneg _⟩
  have hmu : IsBoundedPartTuple mu :=
    isBoundedPartTuple_iff.mpr
      ⟨fun _ _ hij ↦ Nat.cast_le.mpr (inner.rowLen_anti _ _ hij), fun _ ↦ Nat.cast_nonneg _⟩
  have hlam_yd : hlam.toYoungDiagram = outer := by
    rw [toYoungDiagram_def]
    simpa [lam] using YoungDiagram.ofRowLensFin_rowLen outer houter
  have hmu_yd : hmu.toYoungDiagram = inner := by
    rw [toYoungDiagram_def]
    simpa [mu] using YoungDiagram.ofRowLensFin_rowLen inner hinner
  have hmain := diagDeriv_tupleSkewSchurPoly R hab hlam hmu
  rw [tupleSkewSchurPoly_of_isBoundedPartTuple R hlam hmu, hlam_yd, hmu_yd] at hmain
  rw [hmain]
  congr 1
  · refine Finset.sum_bij (fun i _ ↦ ((i : ℕ), (lam i).toNat - 1)) ?_ ?_ ?_ ?_
    · intro i hi
      have hbi : IsBoundedPartTuple (lam - Pi.single i 1) := (Finset.mem_filter.mp hi).2
      rw [← hlam_yd]
      exact ((isBoundedPartTuple_sub_single_iff_corner hlam i).mp hbi).2
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg Prod.fst heq)
    · intro c hc
      have hcor : outer.IsCorner c := YoungDiagram.mem_corners.mp hc
      have hc1 : c.1 < N := hcor.fst_lt_colLen_zero.trans_le houter
      let i : Fin N := ⟨c.1, hc1⟩
      have hrow : outer.rowLen c.1 = c.2 + 1 := hcor.rowLen_eq_snd_add_one
      have hpos : 0 < lam i := by simp [lam, i, hrow]
      have hcell : ((i : ℕ), (lam i).toNat - 1) = c := by
        ext
        · rfl
        · simp [lam, i, hrow]
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hcell⟩
      rw [isBoundedPartTuple_sub_single_iff_corner hlam i, hlam_yd, hcell]
      exact ⟨hpos, hc⟩
    · intro i hi
      have hbi : IsBoundedPartTuple (lam - Pi.single i 1) := (Finset.mem_filter.mp hi).2
      have hpos : 0 < lam i := ((isBoundedPartTuple_sub_single_iff_corner hlam i).mp hbi).1
      rw [tupleSkewSchurPoly_of_isBoundedPartTuple R hbi hmu, toYoungDiagram_sub_single hlam hbi,
        hlam_yd, hmu_yd]
      congr 1
      have hcont : YoungDiagram.cellContent ((i : ℕ), (lam i).toNat - 1) =
          shiftedPartTuple lam i := by
        rw [YoungDiagram.cellContent_def, shiftedPartTuple_apply]
        omega
      rw [hcont]
  · refine Finset.sum_bij (fun i _ ↦ ((i : ℕ), (mu i).toNat)) ?_ ?_ ?_ ?_
    · intro i hi
      have hbi : IsBoundedPartTuple (mu + Pi.single i 1) := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨?_, i.isLt⟩
      rw [← hmu_yd]
      exact (isBoundedPartTuple_add_single_iff_addable hmu i).mp hbi
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg Prod.fst heq)
    · intro c hc
      obtain ⟨hadd_mem, hc1⟩ := Finset.mem_filter.mp hc
      have hadd : inner.IsAddable c := YoungDiagram.mem_addables.mp hadd_mem
      let i : Fin N := ⟨c.1, hc1⟩
      have hcell : ((i : ℕ), (mu i).toNat) = c := by
        ext
        · rfl
        · simp [mu, i, hadd.snd_eq_rowLen]
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hcell⟩
      rw [isBoundedPartTuple_add_single_iff_addable hmu i, hmu_yd, hcell]
      exact hadd_mem
    · intro i hi
      have hbi : IsBoundedPartTuple (mu + Pi.single i 1) := (Finset.mem_filter.mp hi).2
      rw [tupleSkewSchurPoly_of_isBoundedPartTuple R hlam hbi, toYoungDiagram_add_single hmu hbi,
        hlam_yd, hmu_yd]
      congr 1
      have hcont : YoungDiagram.cellContent ((i : ℕ), (mu i).toNat) =
          shiftedPartTuple mu i + 1 := by
        rw [YoungDiagram.cellContent_def, shiftedPartTuple_apply]
        have hnn := hmu.nonneg i
        omega
      rw [hcont]
      push_cast
      ring

/-- **Weigandt's Symmetric Derivative Rule (tuple form)**: setting $\mu = 0$, $a = N$, and
$b = -1$ in `diagDeriv_tupleSkewSchurPoly` eliminates the second sum and gives
$\nabla(s_\lambda) = \sum_{\lambda - e_i \in \mathcal{P}_N} (\ell_i + N) s_{\lambda - e_i}$. -/
theorem diagDeriv_tupleSkewSchurPoly_zero_right {N : ℕ} (R : Type*) [CommRing R]
    {lam : Fin N → ℤ} (hlam : IsBoundedPartTuple lam) :
    diagDeriv (Fin N) R (tupleSkewSchurPoly R lam 0) =
      ∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
        ((shiftedPartTuple lam i : R) + (N : R)) •
          tupleSkewSchurPoly R (lam - Pi.single i 1) 0 := by
  have hab : (N : R) + (-1 : R) = (N : R) - 1 := by ring
  rw [diagDeriv_tupleSkewSchurPoly R hab hlam (isBoundedPartTuple_zero N)]
  have hzero :
      (∑ i : Fin N with IsBoundedPartTuple ((0 : Fin N → ℤ) + Pi.single i 1),
        ((-1 : R) - (shiftedPartTuple (0 : Fin N → ℤ) i : R)) •
          tupleSkewSchurPoly R lam ((0 : Fin N → ℤ) + Pi.single i 1)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi0 : (i : ℕ) = 0 :=
      (isBoundedPartTuple_zero_add_single_iff i).mp (Finset.mem_filter.mp hi).2
    have hm : shiftedPartTuple (0 : Fin N → ℤ) i = -1 := by
      simp [shiftedPartTuple_apply, hi0]
    rw [hm, Int.cast_neg, Int.cast_one, sub_self, zero_smul]
  rw [hzero, add_zero]

/-- **Weigandt's Symmetric Derivative Rule (Young-diagram form)**: for any Young diagram `lam`
with at most `N` rows,
$\nabla(s_\lambda) = \sum_{c \in \mathrm{corners}(\lambda)} (\mathrm{content}(c) + N)\,
s_{\lambda \setminus c}$. -/
theorem diagDeriv_diagramSchurPoly_of_colLen_le {N : ℕ} (R : Type*) [CommRing R]
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ N) :
    diagDeriv (Fin N) R (diagramSchurPoly N R lam) =
      ∑ c ∈ lam.corners,
        ((YoungDiagram.cellContent c : R) + (N : R)) • diagramSchurPoly N R (lam.erase c) := by
  have hab : (N : R) + (-1 : R) = (N : R) - 1 := by ring
  have hbot : (⊥ : YoungDiagram).colLen 0 ≤ N := by simp
  have h := diagDeriv_skewSchurPoly R hab hbot hlam
  simp only [skewSchurPoly_bot] at h
  rw [h]
  have hzero :
      (∑ c ∈ (⊥ : YoungDiagram).addables with c.1 < N,
        ((-1 : R) + 1 - (YoungDiagram.cellContent c : R)) •
          skewSchurPoly N R ((⊥ : YoungDiagram).addCell c) lam) = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hadd : (⊥ : YoungDiagram).IsAddable c :=
      YoungDiagram.mem_addables.mp (Finset.mem_filter.mp hc).1
    have hc0 : c = (0, 0) := by
      ext
      · exact hadd.fst_eq_colLen.trans (YoungDiagram.colLen_bot _)
      · exact hadd.snd_eq_rowLen.trans (YoungDiagram.rowLen_bot _)
    rw [hc0, YoungDiagram.cellContent_def]
    simp
  rw [hzero, add_zero]

end CombinatorialRemarks

/-! ### Corollary 2.5 (`cor.2`) and Split Independence (Final Remark 1) -/

section CorollaryTwo

/-- **Skew Schur box-shift symmetry (over any commutative ring `R`)**: for all
$\lambda, \mu \in \mathcal{P}_N$,
$$\sum_{\lambda - e_i \in \mathcal{P}_N} s_{(\lambda - e_i)/\mu}
  = \sum_{\mu + e_i \in \mathcal{P}_N} s_{\lambda/(\mu + e_i)}.$$ -/
theorem sum_tupleSkewSchurPoly_sub_single_eq_add_single {N : ℕ} (R : Type*) [CommRing R]
    {lam mu : Fin N → ℤ} (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu) :
    (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
        tupleSkewSchurPoly R (lam - Pi.single i 1) mu) =
      ∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
        tupleSkewSchurPoly R lam (mu + Pi.single i 1) := by
  have h1 := diagDeriv_tupleSkewSchurPoly R (a := (N : R) - 1) (b := 0) (add_zero _) hlam hmu
  have h2 := diagDeriv_tupleSkewSchurPoly R (a := (N : R)) (b := -1) (by ring) hlam hmu
  have hdiff :
      ((∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
          ((shiftedPartTuple lam i : R) + ((N : R) - 1)) •
            tupleSkewSchurPoly R (lam - Pi.single i 1) mu) +
        (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
          (0 - (shiftedPartTuple mu i : R)) •
            tupleSkewSchurPoly R lam (mu + Pi.single i 1))) -
      ((∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
          ((shiftedPartTuple lam i : R) + (N : R)) •
            tupleSkewSchurPoly R (lam - Pi.single i 1) mu) +
        (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
          ((-1 : R) - (shiftedPartTuple mu i : R)) •
            tupleSkewSchurPoly R lam (mu + Pi.single i 1))) = 0 := by
    rw [← h1, ← h2, sub_self]
  have hleft :
      (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
          ((shiftedPartTuple lam i : R) + ((N : R) - 1)) •
            tupleSkewSchurPoly R (lam - Pi.single i 1) mu) -
        (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
          ((shiftedPartTuple lam i : R) + (N : R)) •
            tupleSkewSchurPoly R (lam - Pi.single i 1) mu) =
      -(∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
          tupleSkewSchurPoly R (lam - Pi.single i 1) mu) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, show ((shiftedPartTuple lam i : R) + ((N : R) - 1)) -
        ((shiftedPartTuple lam i : R) + (N : R)) = -1 by ring, neg_one_smul]
  have hright :
      (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
          (0 - (shiftedPartTuple mu i : R)) •
            tupleSkewSchurPoly R lam (mu + Pi.single i 1)) -
        (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
          ((-1 : R) - (shiftedPartTuple mu i : R)) •
            tupleSkewSchurPoly R lam (mu + Pi.single i 1)) =
      ∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
          tupleSkewSchurPoly R lam (mu + Pi.single i 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, show (0 - (shiftedPartTuple mu i : R)) -
        ((-1 : R) - (shiftedPartTuple mu i : R)) = 1 by ring, one_smul]
  have hcombine :
      -(∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
          tupleSkewSchurPoly R (lam - Pi.single i 1) mu) +
        (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
          tupleSkewSchurPoly R lam (mu + Pi.single i 1)) = 0 := by
    rw [← hleft, ← hright]
    convert hdiff using 1
    abel
  exact (sub_eq_zero.mp (by rw [sub_eq_add_neg, add_comm]; exact hcombine)).symm

/-- **Skew Schur box-shift symmetry (over $\mathbb{Z}$)**:
$$\sum_{\lambda - e_i \in \mathcal{P}_N} s_{(\lambda - e_i)/\mu}
  = \sum_{\mu + e_i \in \mathcal{P}_N} s_{\lambda/(\mu + e_i)}.$$ -/
theorem sum_tupleSkewSchurPoly_sub_single_eq_add_single_int {N : ℕ}
    {lam mu : Fin N → ℤ} (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu) :
    (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
        tupleSkewSchurPoly ℤ (lam - Pi.single i 1) mu) =
      ∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
        tupleSkewSchurPoly ℤ lam (mu + Pi.single i 1) :=
  sum_tupleSkewSchurPoly_sub_single_eq_add_single ℤ hlam hmu

/-- **Split independence**: by `sum_tupleSkewSchurPoly_sub_single_eq_add_single`, any two
decompositions `a + b = a' + b'` in `R` yield the same linear combination in
`diagDeriv_tupleSkewSchurPoly`. -/
theorem diagDeriv_tupleSkewSchurPoly_rhs_eq {N : ℕ} (R : Type*) [CommRing R]
    {a b a' b' : R} (heq : a + b = a' + b') {lam mu : Fin N → ℤ}
    (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu) :
    (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
        ((shiftedPartTuple lam i : R) + a) •
          tupleSkewSchurPoly R (lam - Pi.single i 1) mu) +
      (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
        (b - (shiftedPartTuple mu i : R)) •
          tupleSkewSchurPoly R lam (mu + Pi.single i 1)) =
      (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
        ((shiftedPartTuple lam i : R) + a') •
          tupleSkewSchurPoly R (lam - Pi.single i 1) mu) +
      (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
        (b' - (shiftedPartTuple mu i : R)) •
          tupleSkewSchurPoly R lam (mu + Pi.single i 1)) := by
  have hcor := sum_tupleSkewSchurPoly_sub_single_eq_add_single R hlam hmu
  have hba : b - b' = a' - a := by linear_combination heq
  have h1 :
      (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
          ((shiftedPartTuple lam i : R) + a) •
            tupleSkewSchurPoly R (lam - Pi.single i 1) mu) -
        (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
          ((shiftedPartTuple lam i : R) + a') •
            tupleSkewSchurPoly R (lam - Pi.single i 1) mu) =
      (a - a') • ∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
          tupleSkewSchurPoly R (lam - Pi.single i 1) mu := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul]
    congr 1
    ring
  have h2 :
      (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
          (b - (shiftedPartTuple mu i : R)) •
            tupleSkewSchurPoly R lam (mu + Pi.single i 1)) -
        (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
          (b' - (shiftedPartTuple mu i : R)) •
            tupleSkewSchurPoly R lam (mu + Pi.single i 1)) =
      (a' - a) • ∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
          tupleSkewSchurPoly R lam (mu + Pi.single i 1) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, show (b - (shiftedPartTuple mu i : R)) -
        (b' - (shiftedPartTuple mu i : R)) = b - b' by ring, hba]
  apply sub_eq_zero.mp
  calc
    _ = ((∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
            ((shiftedPartTuple lam i : R) + a) •
              tupleSkewSchurPoly R (lam - Pi.single i 1) mu) -
          (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
            ((shiftedPartTuple lam i : R) + a') •
              tupleSkewSchurPoly R (lam - Pi.single i 1) mu)) +
        ((∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
            (b - (shiftedPartTuple mu i : R)) •
              tupleSkewSchurPoly R lam (mu + Pi.single i 1)) -
          (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
            (b' - (shiftedPartTuple mu i : R)) •
              tupleSkewSchurPoly R lam (mu + Pi.single i 1))) := by abel
    _ = (a - a') • (∑ i : Fin N with IsBoundedPartTuple (lam - Pi.single i 1),
            tupleSkewSchurPoly R (lam - Pi.single i 1) mu) +
        (a' - a) • (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
            tupleSkewSchurPoly R lam (mu + Pi.single i 1)) := by rw [h1, h2]
    _ = ((a - a') + (a' - a)) • (∑ i : Fin N with IsBoundedPartTuple (mu + Pi.single i 1),
            tupleSkewSchurPoly R lam (mu + Pi.single i 1)) := by rw [hcor, add_smul]
    _ = 0 := by rw [show (a - a') + (a' - a) = 0 by ring, zero_smul]

end CorollaryTwo

/-! ### Example 2.2: Corrected Expansion and Printed-Typo Disproof -/

section ExampleTwoTwo

/-- **Three-variable diagonal derivative expansion for $\lambda = (3, 2, 1)$ and
$\mu = (1, 1, 0)$**: for integers `a + b = 2`, we have $\ell = (2, 0, -2)$, $m = (0, -1, -3)$,
$\mu + e_2 \notin \mathcal{P}_3$, and
$$\nabla(s_{(3,2,1)/(1,1,0)}) =
  (2 + a) s_{(2,2,1)/(1,1,0)} + (0 + a) s_{(3,1,1)/(1,1,0)} + (-2 + a) s_{(3,2,0)/(1,1,0)}
  + (b - 0) s_{(3,2,1)/(2,1,0)} + (b - (-3)) s_{(3,2,1)/(1,1,1)}.$$ -/
theorem example_two_two_corrected {a b : ℤ} (hab : a + b = 2) :
    shiftedPartTuple ![3, 2, 1] = ![2, 0, -2] ∧
      shiftedPartTuple ![1, 1, 0] = ![0, -1, -3] ∧
      ¬ IsBoundedPartTuple (![1, 1, 0] + Pi.single (1 : Fin 3) 1) ∧
      diagDeriv (Fin 3) ℤ (tupleSkewSchurPoly ℤ ![3, 2, 1] ![1, 1, 0]) =
        (2 + a) • tupleSkewSchurPoly ℤ ![2, 2, 1] ![1, 1, 0] +
          (0 + a) • tupleSkewSchurPoly ℤ ![3, 1, 1] ![1, 1, 0] +
          (-2 + a) • tupleSkewSchurPoly ℤ ![3, 2, 0] ![1, 1, 0] +
          (b - 0) • tupleSkewSchurPoly ℤ ![3, 2, 1] ![2, 1, 0] +
          (b - (-3)) • tupleSkewSchurPoly ℤ ![3, 2, 1] ![1, 1, 1] := by
  let lam : Fin 3 → ℤ := ![3, 2, 1]
  let mu : Fin 3 → ℤ := ![1, 1, 0]
  change shiftedPartTuple lam = ![2, 0, -2] ∧
    shiftedPartTuple mu = ![0, -1, -3] ∧
    ¬ IsBoundedPartTuple (mu + Pi.single (1 : Fin 3) 1) ∧
    diagDeriv (Fin 3) ℤ (tupleSkewSchurPoly ℤ lam mu) =
      (2 + a) • tupleSkewSchurPoly ℤ ![2, 2, 1] mu +
        (0 + a) • tupleSkewSchurPoly ℤ ![3, 1, 1] mu +
        (-2 + a) • tupleSkewSchurPoly ℤ ![3, 2, 0] mu +
        (b - 0) • tupleSkewSchurPoly ℤ lam ![2, 1, 0] +
        (b - (-3)) • tupleSkewSchurPoly ℤ lam ![1, 1, 1]
  have hl : shiftedPartTuple lam = ![2, 0, -2] := by
    ext i; fin_cases i <;> simp [lam, shiftedPartTuple_apply]
  have hm : shiftedPartTuple mu = ![0, -1, -3] := by
    ext i; fin_cases i <;> simp [mu, shiftedPartTuple_apply]
  have hnot2 : ¬ IsBoundedPartTuple (mu + Pi.single (1 : Fin 3) 1) := by decide
  refine ⟨hl, hm, hnot2, ?_⟩
  have hlam : IsBoundedPartTuple lam := by decide
  have hmu : IsBoundedPartTuple mu := by decide
  have hmain := diagDeriv_tupleSkewSchurPoly_int (N := 3) (by omega : a + b = (3 : ℤ) - 1) hlam hmu
  have hf1 : (Finset.univ.filter fun i : Fin 3 ↦
      IsBoundedPartTuple (lam - Pi.single i 1)) = {0, 1, 2} := by decide
  have hf2 : (Finset.univ.filter fun i : Fin 3 ↦
      IsBoundedPartTuple (mu + Pi.single i 1)) = {0, 2} := by decide
  have hs0 : lam - Pi.single (0 : Fin 3) 1 = ![2, 2, 1] := by
    ext i; fin_cases i <;> decide
  have hs1 : lam - Pi.single (1 : Fin 3) 1 = ![3, 1, 1] := by
    ext i; fin_cases i <;> decide
  have hs2 : lam - Pi.single (2 : Fin 3) 1 = ![3, 2, 0] := by
    ext i; fin_cases i <;> decide
  have ha0 : mu + Pi.single (0 : Fin 3) 1 = ![2, 1, 0] := by
    ext i; fin_cases i <;> decide
  have ha2 : mu + Pi.single (2 : Fin 3) 1 = ![1, 1, 1] := by
    ext i; fin_cases i <;> decide
  rw [hmain, hf1, hf2,
    Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.sum_singleton, Finset.sum_singleton, hl, hm, hs0, hs1, hs2, ha0, ha2]
  have h0 : (![2, 0, -2] : Fin 3 → ℤ) 0 = 2 := rfl
  have h1 : (![2, 0, -2] : Fin 3 → ℤ) 1 = 0 := rfl
  have h2 : (![2, 0, -2] : Fin 3 → ℤ) 2 = -2 := rfl
  have m0 : (![0, -1, -3] : Fin 3 → ℤ) 0 = 0 := rfl
  have m2 : (![0, -1, -3] : Fin 3 → ℤ) 2 = -3 := rfl
  rw [h0, h1, h2, m0, m2]
  abel

/-- **Disproof of the $(2, 1, 1)$ variant of the three-variable expansion**: at $a = 0, b = 2$
(satisfying $a + b = 2$), replacing $s_{(2,2,1)/(1,1,0)}$ by $s_{(2,1,1)/(1,1,0)}$ makes the
identity false because $s_{(2,1,1)/(1,1,0)} = (x_0 + x_1 + x_2)^2$ has homogeneous degree $2$
whereas every other term has homogeneous degree $3$. -/
theorem example_two_two_printed_false :
    diagDeriv (Fin 3) ℤ (tupleSkewSchurPoly ℤ ![3, 2, 1] ![1, 1, 0]) ≠
      (2 + (0 : ℤ)) • tupleSkewSchurPoly ℤ ![2, 1, 1] ![1, 1, 0] +
        (0 + (0 : ℤ)) • tupleSkewSchurPoly ℤ ![3, 1, 1] ![1, 1, 0] +
        (-2 + (0 : ℤ)) • tupleSkewSchurPoly ℤ ![3, 2, 0] ![1, 1, 0] +
        ((2 : ℤ) - 0) • tupleSkewSchurPoly ℤ ![3, 2, 1] ![2, 1, 0] +
        ((2 : ℤ) - (-3)) • tupleSkewSchurPoly ℤ ![3, 2, 1] ![1, 1, 1] := by
  intro heq
  have hcorr := (example_two_two_corrected (a := 0) (b := 2) rfl).2.2.2
  have hdiff :
      (2 : ℤ) • tupleSkewSchurPoly ℤ ![2, 1, 1] ![1, 1, 0] =
        (2 : ℤ) • tupleSkewSchurPoly ℤ ![2, 2, 1] ![1, 1, 0] := by
    have h0 : diagDeriv (Fin 3) ℤ (tupleSkewSchurPoly ℤ ![3, 2, 1] ![1, 1, 0]) -
        diagDeriv (Fin 3) ℤ (tupleSkewSchurPoly ℤ ![3, 2, 1] ![1, 1, 0]) = 0 := sub_self _
    nth_rw 1 [heq] at h0
    rw [hcorr] at h0
    have hsub :
        (2 : ℤ) • tupleSkewSchurPoly ℤ ![2, 1, 1] ![1, 1, 0] -
          (2 : ℤ) • tupleSkewSchurPoly ℤ ![2, 2, 1] ![1, 1, 0] = 0 := by
      rw [show (2 : ℤ) = 2 + 0 by rfl]
      convert h0 using 1
      abel
    exact sub_eq_zero.mp hsub
  have h211 : IsBoundedPartTuple ![2, 1, 1] := by decide
  have h221 : IsBoundedPartTuple ![2, 2, 1] := by decide
  have h110 : IsBoundedPartTuple ![1, 1, 0] := by decide
  have hhom211 : (tupleSkewSchurPoly ℤ ![2, 1, 1] ![1, 1, 0]).IsHomogeneous 2 := by
    rw [tupleSkewSchurPoly_of_isBoundedPartTuple ℤ h211 h110]
    have hcard : h211.toYoungDiagram.card - h110.toYoungDiagram.card = 2 := by
      rw [card_toYoungDiagram, card_toYoungDiagram]
      decide
    exact hcard ▸ isHomogeneous_skewSchurPoly
  have hhom221 : (tupleSkewSchurPoly ℤ ![2, 2, 1] ![1, 1, 0]).IsHomogeneous 3 := by
    rw [tupleSkewSchurPoly_of_isBoundedPartTuple ℤ h221 h110]
    have hcard : h221.toYoungDiagram.card - h110.toYoungDiagram.card = 3 := by
      rw [card_toYoungDiagram, card_toYoungDiagram]
      decide
    exact hcard ▸ isHomogeneous_skewSchurPoly
  have hcomp := congrArg (MvPolynomial.homogeneousComponent 2) hdiff
  rw [map_zsmul, map_zsmul,
    MvPolynomial.homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hhom211),
    MvPolynomial.homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hhom221),
    ite_eq_left rfl, ite_eq_right (by decide : (2 : ℕ) ≠ 3), smul_zero] at hcomp
  have hdet : tupleSkewSchurPoly ℤ ![2, 1, 1] ![1, 1, 0] =
      hsymmInt (Fin 3) ℤ 1 * hsymmInt (Fin 3) ℤ 1 := by
    rw [tupleSkewSchurPoly_eq_det_hsymmInt ℤ h211 h110, Matrix.det_fin_three]
    have hEntry : ∀ (i j : Fin 3),
        (Matrix.of fun a b : Fin 3 ↦
          hsymmInt (Fin 3) ℤ ((![2, 1, 1] a) - (![1, 1, 0] b) - (a : ℤ) + (b : ℤ))) i j =
        hsymmInt (Fin 3) ℤ ((![2, 1, 1] i) - (![1, 1, 0] j) - (i : ℤ) + (j : ℤ)) :=
      fun _ _ ↦ rfl
    simp only [hEntry]
    have h00 : ((![2, 1, 1] (0 : Fin 3)) - (![1, 1, 0] (0 : Fin 3)) - ((0 : Fin 3) : ℤ) +
        ((0 : Fin 3) : ℤ)) = 1 := rfl
    have h11 : ((![2, 1, 1] (1 : Fin 3)) - (![1, 1, 0] (1 : Fin 3)) - ((1 : Fin 3) : ℤ) +
        ((1 : Fin 3) : ℤ)) = 0 := rfl
    have h22 : ((![2, 1, 1] (2 : Fin 3)) - (![1, 1, 0] (2 : Fin 3)) - ((2 : Fin 3) : ℤ) +
        ((2 : Fin 3) : ℤ)) = 1 := rfl
    have h10 : ((![2, 1, 1] (1 : Fin 3)) - (![1, 1, 0] (0 : Fin 3)) - ((1 : Fin 3) : ℤ) +
        ((0 : Fin 3) : ℤ)) < 0 := by decide
    have h20 : ((![2, 1, 1] (2 : Fin 3)) - (![1, 1, 0] (0 : Fin 3)) - ((2 : Fin 3) : ℤ) +
        ((0 : Fin 3) : ℤ)) < 0 := by decide
    have h21 : ((![2, 1, 1] (2 : Fin 3)) - (![1, 1, 0] (1 : Fin 3)) - ((2 : Fin 3) : ℤ) +
        ((1 : Fin 3) : ℤ)) < 0 := by decide
    rw [h00, h11, h22, hsymmInt_of_neg h10, hsymmInt_of_neg h20, hsymmInt_of_neg h21,
      hsymmInt_zero]
    ring
  have hev := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℤ)) hcomp
  rw [hdet, map_zsmul, map_mul, map_zero, hsymmInt_of_nonneg (by omega : (0 : ℤ) ≤ 1),
    show (1 : ℤ).toNat = 1 by rfl, hsymm_eq_sum_piAntidiag] at hev
  have hpi1 : (Finset.piAntidiag (Finset.univ : Finset (Fin 3)) 1) =
      {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by decide
  rw [hpi1] at hev
  simp [Fin.prod_univ_three] at hev

end ExampleTwoTwo

end Papers.arxiv_2402_14217
