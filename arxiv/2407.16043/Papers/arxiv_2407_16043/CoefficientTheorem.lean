module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus Albion, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey, "A
   Generalization of Conjugation of Integer Partitions", arXiv:2407.16043,
   https://arxiv.org/abs/2407.16043, DOI: https://doi.org/10.37236/13489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16043.CoefficientAlgebraic
public import Papers.arxiv_2407_16043.CoefficientCombinatorial
public import Papers.arxiv_2407_16043.Errata
public import Papers.arxiv_2407_16043.RemainderReduce

/-!
# Fixed-Statistics Generating Function, Symmetric Form, and Example (`arXiv:2407.16043`)

Completes the second (combinatorial) proof of the fixed-statistics generating function via the
remainder-reduction bijection and yellow-free remainder diagrams, unifies both proofs into the
closed-form polynomial generating function (together with its signed-integer Gaussian binomial
form, polynomial lift, finite-sum evaluation, and excluded boundary cases), establishes the
manifestly $(r, c)$-symmetric $q$-factorial expression over fields and `RatFunc K`, and verifies
the worked polynomial example at $s = 3$, $\boldsymbol{\rho} = (2, 1, 1, 2, 1)$, and
$(r, c) \in \{(2, 3), (3, 2)\}$ (`rc.tex`).

## Main declarations

- **Combinatorial proof**: `partCount_eq_card_yellowFreeDiagrams`,
  `pow_wmaj_mul_coeffRC_partSeries_eq_sum_yellowFreeDiagrams`, `coeffRC_partSeries_combinatorial`.
- **Unified generating function and boundary cases**: `coefficientFormula`,
  `map_coefficientFormula`, `coefficientFormula_eq_qBinomInt`,
  `coeffRC_partSeries_eq_coefficientFormula`, `coeffRC_partSeries_eq_qBinomInt`,
  `coeffRC_partSeries_eq_toPowerSeries`, `partCount_eq_coeff_coefficientFormula`,
  `partCount_eq_zero_of_gt`, `sum_range_partCount_mul_pow`,
  `coeffRC_partSeries_singleton_zero_zero`, `coeffRC_partSeries_nil`.
- **Symmetric $q$-factorial form**: `symmetricCoefficientFormula`,
  `symmetricCoefficientFormula_comm`, `coefficientFormula_eq_symmetricCoefficientFormula`,
  `coefficientFormula_ratFunc_eq_symmetric`, `coefficientFormula_comm`.
- **Generating-function example**: `example_rem_stats`, `coefficientFormula_example_two_three`,
  `coefficientFormula_example_three_two`, `coeff_coefficientFormula_example_two_three_37`,
  `coeff_coefficientFormula_example_three_two_37`, `coeff_coefficientFormula_example_displayed`,
  `partCount_example_37`.

## Source correspondence

- `Theorem \ref{coefficient}` (`rc.tex:487-498`): `coefficientFormula`,
  `coefficientFormula_eq_qBinomInt`, `coeffRC_partSeries_eq_coefficientFormula`,
  `coeffRC_partSeries_eq_qBinomInt`, `coeffRC_partSeries_eq_toPowerSeries`,
  `sum_range_partCount_mul_pow`.
- Second Proof of `Theorem \ref{coefficient}` (`rc.tex:1474-1679`,
  `\eqref{EquationForCombInterpretation}`): `partCount_eq_card_yellowFreeDiagrams`,
  `pow_wmaj_mul_coeffRC_partSeries_eq_sum_yellowFreeDiagrams`, `coeffRC_partSeries_combinatorial`.
- `Corollary \ref{rem:1a}` (`rc.tex:508-516, 1681-1703`, `\eqref{eq:cor}`):
  `symmetricCoefficientFormula`, `symmetricCoefficientFormula_comm`,
  `coefficientFormula_eq_symmetricCoefficientFormula`,
  `coefficientFormula_ratFunc_eq_symmetric`, `coefficientFormula_comm`.
- `Example` (`rc.tex:520-534`): `example_rem_stats`, `coefficientFormula_example_two_three`,
  `coefficientFormula_example_three_two`, `coeff_coefficientFormula_example_two_three_37`,
  `coeff_coefficientFormula_example_three_two_37`, `coeff_coefficientFormula_example_displayed`,
  `partCount_example_37`.
-/

public section

namespace Papers.arxiv_2407_16043

open QAnalogue

/-! ### Second (Combinatorial) Proof via Yellow-Free Remainder Diagrams -/

/-- Bijective identification of `partCount s rem n r c` with the number of yellow-free remainder
diagrams `D ∈ yellowFreeDiagrams m r c` satisfying
$s |D_{\mathrm{int}}| + |\boldsymbol{\rho}| = n + s\,\mathrm{wmaj}(\boldsymbol{\rho})$. -/
theorem partCount_eq_card_yellowFreeDiagrams {s m : ℕ} (hs : 0 < s) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (n r c : ℕ) :
    partCount s rem n r c =
      ((RemainderDiagram.yellowFreeDiagrams m r c).filter fun D ↦
        s * D.interior.card + rem.sum = n + s * wmaj rem).card := by
  rw [partCount_def]
  have hpos : ∀ x ∈ rem, 0 < x := fun x hx ↦ (hrem x hx).1
  have hlt : ∀ x ∈ rem, x < s := fun x hx ↦ (hrem x hx).2
  let e := RemainderDiagram.reducePartitionEquiv (n := n) hs rem hpos hlt
  refine Finset.card_bij
    (fun lam hlam ↦ (e ⟨lam, (Finset.mem_filter.mp hlam).2.1⟩).1)
    (fun lam hlam ↦ ?_) (fun lam₁ h₁ lam₂ h₂ heq ↦ ?_) (fun D hD ↦ ?_)
  · rcases (Finset.mem_filter.mp hlam).2 with ⟨hrem_eq, hr_eq, hc_eq⟩
    set D' := e ⟨lam, hrem_eq⟩
    rcases D'.2 with ⟨hy, hcol, hsz⟩
    have hgr : D'.1.green.card = m := by
      rw [RemainderDiagram.coloured_card, hy, Finset.card_empty, add_zero] at hcol
      exact hcol.trans hlen
    have hr' : D'.1.rStat = r :=
      (RemainderDiagram.rStat_reducePartitionEquiv hs rem hpos hlt ⟨lam, hrem_eq⟩).trans hr_eq
    have hc' : D'.1.cStat = c :=
      (RemainderDiagram.cStat_reducePartitionEquiv hs rem hpos hlt ⟨lam, hrem_eq⟩).trans hc_eq
    exact Finset.mem_filter.mpr
      ⟨RemainderDiagram.mem_yellowFreeDiagrams.mpr ⟨hy, hgr, hr', hc'⟩, hsz⟩
  · exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  · rcases Finset.mem_filter.mp hD with ⟨hmem, hsz⟩
    rcases RemainderDiagram.mem_yellowFreeDiagrams.mp hmem with ⟨hy, hgr, hr, hc⟩
    have hcol : D.coloured.card = rem.length := by
      rw [RemainderDiagram.coloured_card, hy, Finset.card_empty, add_zero, hgr, hlen]
    let D' : {X : RemainderDiagram // X.yellow = ∅ ∧ X.coloured.card = rem.length ∧
        s * X.interior.card + rem.sum = n + s * wmaj rem} := ⟨D, hy, hcol, hsz⟩
    let lam := e.symm D'
    have happ : (e lam).1 = D := congrArg Subtype.val (e.apply_symm_apply D')
    have hr_lam : partDivCount s lam.1 = r := by
      rw [← RemainderDiagram.rStat_reducePartitionEquiv hs rem hpos hlt lam, happ, hr]
    have hc_lam : sCellCount s lam.1 = c := by
      rw [← RemainderDiagram.cStat_reducePartitionEquiv hs rem hpos hlt lam, happ, hc]
    exact ⟨lam.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lam.2, hr_lam, hc_lam⟩, happ⟩

private lemma coeff_X_pow_mul_univ {A : Type*} [Semiring A] (d n : ℕ) (f : PowerSeries A) :
    PowerSeries.coeff n (PowerSeries.X ^ d * f) =
      if d ≤ n then PowerSeries.coeff (n - d) f else 0 := by
  by_cases hle : d ≤ n
  · rw [ite_eq_left hle, PowerSeries.coeff_mul, Finset.sum_eq_single (d, n - d)]
    · rw [PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul]
    · rintro ⟨p₁, p₂⟩ hp hne; rw [PowerSeries.coeff_X_pow]
      split_ifs with hp₁
      · exfalso; apply hne; have := Finset.mem_antidiagonal.mp hp
        ext1; · exact hp₁
        · omega
      · simp
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  · rw [ite_eq_right hle, coeff_X_pow_mul_eq_zero_of_lt (Nat.lt_of_not_le hle)]

private lemma powerSeries_X_pow_mul_injective {A : Type*} [Semiring A] (d : ℕ) :
    Function.Injective (fun f : PowerSeries A ↦ PowerSeries.X ^ d * f) := by
  intro f g h; ext n
  have hn := congrArg (PowerSeries.coeff (n + d)) h
  simpa only [coeff_X_pow_mul_univ, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] using hn

private lemma wmaj_le_interior_card_of_mem_yellowFreeDiagrams {m r c : ℕ} {rem : List ℕ}
    (hlen : rem.length = m) {D : RemainderDiagram}
    (hD : D ∈ RemainderDiagram.yellowFreeDiagrams m r c) :
    wmaj rem ≤ D.interior.card := by
  rcases RemainderDiagram.mem_yellowFreeDiagrams.mp hD with ⟨hy, hgr, _, _⟩
  have hcol : D.coloured.card = rem.length := by
    rw [RemainderDiagram.coloured_card, hy, Finset.card_empty, add_zero, hgr, hlen]
  have hcard :=
    RemainderDiagram.card_interior_reduceDiagramEquiv_symm_add_wmaj rem ⟨D, hy, hcol⟩
  dsimp only at hcard
  omega

/-- Direct combinatorial identity expressing $Q^{\mathrm{wmaj}(\boldsymbol{\rho})}
\mathrm{coeffRC}(r, c, \mathrm{partSeries}(s, \boldsymbol{\rho}, A))$ as $q^{|\boldsymbol{\rho}|}$
times the interior-size generating polynomial of `yellowFreeDiagrams m r c`. -/
theorem pow_wmaj_mul_coeffRC_partSeries_eq_sum_yellowFreeDiagrams {s m : ℕ} (hs : 0 < s)
    {rem : List ℕ} (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (r c : ℕ)
    (A : Type*) [CommSemiring A] :
    let q : PowerSeries A := PowerSeries.X
    let Q : PowerSeries A := q ^ s
    Q ^ wmaj rem * coeffRC r c (partSeries s rem A) =
      q ^ rem.sum *
        ∑ D ∈ RemainderDiagram.yellowFreeDiagrams m r c, Q ^ D.interior.card := by
  intro q Q; dsimp only [q, Q]; ext n
  rw [← pow_mul (PowerSeries.X : PowerSeries A) s (wmaj rem), coeff_X_pow_mul_univ,
    Finset.mul_sum, map_sum]
  have hrhs : ∑ x ∈ RemainderDiagram.yellowFreeDiagrams m r c,
      PowerSeries.coeff n (PowerSeries.X ^ rem.sum * (PowerSeries.X ^ s) ^ x.interior.card) =
      (((RemainderDiagram.yellowFreeDiagrams m r c).filter fun D ↦
        s * D.interior.card + rem.sum = n).card : A) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [← pow_mul, ← pow_add, PowerSeries.coeff_X_pow, add_comm rem.sum]
    by_cases h : s * D.interior.card + rem.sum = n
    · simp [h]
    · have hne : n ≠ s * D.interior.card + rem.sum := fun h' ↦ h h'.symm
      simp [h, hne]
  rw [hrhs]
  by_cases hle : s * wmaj rem ≤ n
  · rw [ite_eq_left hle, coeff_coeffRC, coeff_partSeries, fin3Exp_apply_zero, fin3Exp_apply_one,
      fin3Exp_apply_two, partCount_eq_card_yellowFreeDiagrams hs hlen hrem]
    congr 2; refine Finset.filter_congr fun D _ ↦ ?_; omega
  · rw [ite_eq_right hle]
    have hcard0 : ((RemainderDiagram.yellowFreeDiagrams m r c).filter fun D ↦
        s * D.interior.card + rem.sum = n).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro D hD hsz
      have hw := wmaj_le_interior_card_of_mem_yellowFreeDiagrams hlen hD
      have hmul := Nat.mul_le_mul_left s hw
      omega
    rw [hcard0, Nat.cast_zero]

/-- Second (combinatorial) proof of the fixed-statistics generating function ($0 < s$, $1 \le m$,
$2 \le r + c + m$), deduced directly from `reducePartitionEquiv` and
`RemainderDiagram.sum_yellowFreeDiagrams_pow` without using `CoefficientAlgebraic`. -/
theorem coeffRC_partSeries_combinatorial {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) {r c : ℕ} (hrcm : 2 ≤ r + c + m)
    (A : Type*) [CommSemiring A] :
    let q : PowerSeries A := PowerSeries.X
    let Q : PowerSeries A := q ^ s
    coeffRC r c (partSeries s rem A) =
      q ^ rem.sum * Q ^ (m.choose 2 + r + c - wmaj rem) *
        (qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c +
          Q ^ (m - 1) * (qBinom Q (r + m) m *
            if c = 0 then 0 else qBinom Q (r + c + m - 2) (c - 1))) := by
  intro q Q
  apply powerSeries_X_pow_mul_injective (s * wmaj rem)
  have hid := pow_wmaj_mul_coeffRC_partSeries_eq_sum_yellowFreeDiagrams hs hlen hrem r c A
  dsimp only at hid
  have hwmaj : wmaj rem ≤ m.choose 2 := hlen ▸ wmaj_le_choose_two rem
  rw [RemainderDiagram.sum_yellowFreeDiagrams_pow _ hm hrcm,
    show m.choose 2 + r + c = wmaj rem + (m.choose 2 + r + c - wmaj rem) by omega,
    pow_add ((PowerSeries.X : PowerSeries A) ^ s) (wmaj rem)] at hid
  dsimp only [q, Q]
  rw [pow_mul (PowerSeries.X : PowerSeries A) s (wmaj rem), hid]; ring

/-! ### Unified Generating Function Formula, Polynomial Lift, and Boundary Cases -/

/-- Closed-form polynomial expression in $q \in A$ (with $Q = q^s$ and $m = |\boldsymbol{\rho}|$)
for the generating function of partitions $\lambda$ with
$\boldsymbol{\rho}_s(\lambda) = \boldsymbol{\rho}$ and $(r_s(\lambda), c_s(\lambda)) = (r, c)$. -/
def coefficientFormula {A : Type*} [CommSemiring A] (s : ℕ) (rem : List ℕ) (r c : ℕ) (q : A) :
    A :=
  let m := rem.length
  let Q := q ^ s
  q ^ rem.sum * Q ^ (m.choose 2 + r + c - wmaj rem) *
    (qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c +
      Q ^ (m - 1) * (qBinom Q (r + m) m *
        if c = 0 then 0 else qBinom Q (r + c + m - 2) (c - 1)))

/-- Explicit unfolding of `coefficientFormula`. -/
lemma coefficientFormula_def {A : Type*} [CommSemiring A] (s : ℕ) (rem : List ℕ) (r c : ℕ)
    (q : A) :
    coefficientFormula s rem r c q =
      q ^ rem.sum * (q ^ s) ^ (rem.length.choose 2 + r + c - wmaj rem) *
        (qBinom (q ^ s) (r + rem.length - 1) (rem.length - 1) *
            qBinom (q ^ s) (r + c + rem.length - 2) c +
          (q ^ s) ^ (rem.length - 1) *
            (qBinom (q ^ s) (r + rem.length) rem.length *
              if c = 0 then 0 else qBinom (q ^ s) (r + c + rem.length - 2) (c - 1))) := by rfl

/-- Ring homomorphisms commute with `coefficientFormula`. -/
theorem map_coefficientFormula {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (s : ℕ) (rem : List ℕ) (r c : ℕ) (q : A) :
    f (coefficientFormula s rem r c q) = coefficientFormula s rem r c (f q) := by
  rw [coefficientFormula_def, coefficientFormula_def]
  simp only [map_mul, map_add, map_pow, map_qBinom]
  rcases c with _ | c <;> simp [map_qBinom]

/-- Agreement of `coefficientFormula` with the signed-integer Gaussian binomial formula when
$1 \le |\boldsymbol{\rho}|$ and $2 \le r + c + |\boldsymbol{\rho}|$. -/
theorem coefficientFormula_eq_qBinomInt {A : Type*} [CommSemiring A] (s : ℕ) {rem : List ℕ}
    (hm : 1 ≤ rem.length) {r c : ℕ} (hrcm : 2 ≤ r + c + rem.length) (q : A) :
    let m := rem.length
    let Q := q ^ s
    coefficientFormula s rem r c q =
      q ^ rem.sum * Q ^ (m.choose 2 + r + c - wmaj rem) *
        (qBinomInt Q ((r : ℤ) + m - 1) ((m : ℤ) - 1) *
            qBinomInt Q ((r : ℤ) + c + m - 2) c +
          Q ^ (m - 1) * (qBinomInt Q ((r : ℤ) + m) m *
            qBinomInt Q ((r : ℤ) + c + m - 2) ((c : ℤ) - 1))) := by
  intro m Q; dsimp only [m, Q]; rw [coefficientFormula_def]
  have h1 : ((r : ℤ) + rem.length - 1) = ((r + rem.length - 1 : ℕ) : ℤ) := by omega
  have h2 : ((rem.length : ℤ) - 1) = ((rem.length - 1 : ℕ) : ℤ) := by omega
  have h3 : ((r : ℤ) + c + rem.length - 2) = ((r + c + rem.length - 2 : ℕ) : ℤ) := by omega
  have h4 : ((r : ℤ) + rem.length) = ((r + rem.length : ℕ) : ℤ) := by omega
  rw [h1, h2, h3, h4, qBinomInt_natCast, qBinomInt_natCast, qBinomInt_natCast]
  congr 3
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [qBinomInt_def]
  · rw [ite_eq_right hc.ne', show ((c : ℤ) - 1) = ((c - 1 : ℕ) : ℤ) by omega, qBinomInt_natCast]

/-- Unified fixed-statistics generating-series theorem ($0 < s$, $1 \le m$):
`coeffRC r c (partSeries s rem A)` equals `coefficientFormula s rem r c PowerSeries.X`. -/
theorem coeffRC_partSeries_eq_coefficientFormula {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m)
    {rem : List ℕ} (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (r c : ℕ)
    (A : Type*) [CommSemiring A] :
    coeffRC r c (partSeries s rem A) =
      coefficientFormula s rem r c (PowerSeries.X : PowerSeries A) := by
  rw [coeffRC_partSeries_algebraic hs hm hlen hrem r c A, coefficientFormula_def, hlen]

/-- Fixed-statistics generating-series theorem in signed-integer `qBinomInt` form ($0 < s$,
$1 \le m$, $2 \le r + c + m$). -/
theorem coeffRC_partSeries_eq_qBinomInt {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) {r c : ℕ} (hrcm : 2 ≤ r + c + m)
    (A : Type*) [CommSemiring A] :
    let q : PowerSeries A := PowerSeries.X
    let Q : PowerSeries A := q ^ s
    coeffRC r c (partSeries s rem A) =
      q ^ rem.sum * Q ^ (m.choose 2 + r + c - wmaj rem) *
        (qBinomInt Q ((r : ℤ) + m - 1) ((m : ℤ) - 1) *
            qBinomInt Q ((r : ℤ) + c + m - 2) c +
          Q ^ (m - 1) * (qBinomInt Q ((r : ℤ) + m) m *
            qBinomInt Q ((r : ℤ) + c + m - 2) ((c : ℤ) - 1))) := by
  intro q Q
  have hm' : 1 ≤ rem.length := hlen ▸ hm
  have hrcm' : 2 ≤ r + c + rem.length := hlen ▸ hrcm
  rw [coeffRC_partSeries_eq_coefficientFormula hs hm hlen hrem r c A,
    coefficientFormula_eq_qBinomInt s hm' hrcm']
  dsimp only [q, Q]; subst hlen; rfl

/-- Polynomial lift of the fixed-statistics generating series: `coeffRC r c (partSeries s rem A)`
is the image under `Polynomial.toPowerSeries` of the polynomial
`coefficientFormula s rem r c Polynomial.X`. -/
theorem coeffRC_partSeries_eq_toPowerSeries {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (r c : ℕ)
    (A : Type*) [CommSemiring A] :
    coeffRC r c (partSeries s rem A) =
      (coefficientFormula s rem r c (Polynomial.X : Polynomial A)).toPowerSeries := by
  rw [coeffRC_partSeries_eq_coefficientFormula hs hm hlen hrem r c A]
  symm
  simpa using map_coefficientFormula (Polynomial.coeToPowerSeries.ringHom (R := A)) s rem r c
    (Polynomial.X : Polynomial A)

/-- Coefficient-by-coefficient equality between `(partCount s rem n r c : A)` and the degree-$n$
coefficient of the polynomial `coefficientFormula s rem r c Polynomial.X`. -/
theorem partCount_eq_coeff_coefficientFormula {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (n r c : ℕ)
    (A : Type*) [CommSemiring A] :
    (partCount s rem n r c : A) =
      (coefficientFormula s rem r c (Polynomial.X : Polynomial A)).coeff n := by
  have h := congrArg (PowerSeries.coeff n)
    (coeffRC_partSeries_eq_toPowerSeries hs hm hlen hrem r c A)
  simpa [coeff_coeffRC, coeff_partSeries] using h

/-- Explicit upper bound on partition size: `partCount s rem n r c = 0` whenever
$|\boldsymbol{\rho}| + s (r + m) (c + m) < n$. -/
theorem partCount_eq_zero_of_gt {s m : ℕ} (hs : 0 < s) {rem : List ℕ} (hlen : rem.length = m)
    (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) {n r c : ℕ}
    (hgt : rem.sum + s * ((r + m) * (c + m)) < n) :
    partCount s rem n r c = 0 := by
  rw [partCount_eq_card_yellowFreeDiagrams hs hlen hrem n r c, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro D hD hsz
  rcases RemainderDiagram.mem_yellowFreeDiagrams_iff_fullDiagram.mp hD with ⟨_, _, hcol0, hrow0⟩
  have hcol_le : D.interior.colLen 0 ≤ r + m :=
    (YoungDiagram.colLen_le_of_le
      (fun _ hp ↦ RemainderDiagram.mem_fullDiagram.mpr (.inl hp)) 0).trans_eq hcol0
  have hcard_le : D.interior.card ≤ (r + m) * (c + m) := by
    rw [YoungDiagram.card_eq_sum_range_rowLen D.interior hcol_le]
    calc ∑ i ∈ Finset.range (r + m), D.interior.rowLen i
        ≤ ∑ _i ∈ Finset.range (r + m), (c + m) := Finset.sum_le_sum fun i _ ↦
          ((YoungDiagram.rowLen_le_of_le
            (fun _ hp ↦ RemainderDiagram.mem_fullDiagram.mpr (.inl hp)) i).trans
            (D.fullDiagram.rowLen_anti 0 i (Nat.zero_le _))).trans_eq hrow0
      _ = (r + m) * (c + m) := by simp
  have hmul := Nat.mul_le_mul_left s hcard_le
  omega

/-- Degree bound on the generating polynomial `coefficientFormula s rem r c Polynomial.X`. -/
theorem natDegree_coefficientFormula_le {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (r c : ℕ)
    (A : Type*) [CommSemiring A] :
    (coefficientFormula s rem r c (Polynomial.X : Polynomial A)).natDegree ≤
      rem.sum + s * ((r + m) * (c + m)) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [← partCount_eq_coeff_coefficientFormula hs hm hlen hrem n r c A,
    partCount_eq_zero_of_gt hs hlen hrem hn, Nat.cast_zero]

/-- Finite-sum evaluation of the partition generating function at any $q \in A$ once $N$ exceeds
`natDegree (coefficientFormula s rem r c Polynomial.X)`. -/
theorem sum_range_partCount_mul_pow_of_natDegree_lt {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m)
    {rem : List ℕ} (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (r c : ℕ)
    {A : Type*} [CommSemiring A] (q : A) {N : ℕ}
    (hN : (coefficientFormula s rem r c (Polynomial.X : Polynomial A)).natDegree < N) :
    ∑ n ∈ Finset.range N, (partCount s rem n r c : A) * q ^ n =
      coefficientFormula s rem r c q := by
  set P : Polynomial A := coefficientFormula s rem r c (Polynomial.X : Polynomial A)
  have heval : P.eval q = coefficientFormula s rem r c q := by
    simpa [P] using map_coefficientFormula (Polynomial.evalRingHom q) s rem r c
      (Polynomial.X : Polynomial A)
  rw [← heval, Polynomial.eval_eq_sum_range' hN]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [partCount_eq_coeff_coefficientFormula hs hm hlen hrem n r c A]

/-- Explicit finite-sum evaluation of the partition generating function at any $q \in A$ for all
$N > |\boldsymbol{\rho}| + s (r + m) (c + m)$. -/
theorem sum_range_partCount_mul_pow {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (r c : ℕ)
    {A : Type*} [CommSemiring A] (q : A) {N : ℕ}
    (hN : rem.sum + s * ((r + m) * (c + m)) < N) :
    ∑ n ∈ Finset.range N, (partCount s rem n r c : A) * q ^ n =
      coefficientFormula s rem r c q :=
  sum_range_partCount_mul_pow_of_natDegree_lt hs hm hlen hrem r c q
    ((natDegree_coefficientFormula_le hs hm hlen hrem r c A).trans_lt hN)

/-- Excluded boundary case $(m, r, c) = (1, 0, 0)$ ($\boldsymbol{\rho} = [\rho]$, $0 < \rho < s$):
the generating series `coeffRC 0 0 (partSeries s [ρ] A)` equals $q^\rho$. -/
theorem coeffRC_partSeries_singleton_zero_zero {s ρ : ℕ} (hs : 0 < s) (hpos : 0 < ρ)
    (hlt : ρ < s) (A : Type*) [CommSemiring A] :
    coeffRC 0 0 (partSeries s [ρ] A) = (PowerSeries.X : PowerSeries A) ^ ρ := by
  have hrem : ∀ x ∈ ([ρ] : List ℕ), 0 < x ∧ x < s := fun x hx ↦ by
    rw [List.mem_singleton.mp hx]; exact ⟨hpos, hlt⟩
  rw [coeffRC_partSeries_eq_coefficientFormula hs le_rfl List.length_singleton hrem 0 0 A,
    coefficientFormula_def]
  simp [wmaj_singleton]

/-- Excluded boundary case $m = 0$ ($\boldsymbol{\rho} = []$, $0 < s$): closed-form formula for
`coeffRC r c (partSeries s [] A)`. -/
theorem coeffRC_partSeries_nil {s : ℕ} (hs : 0 < s) (r c : ℕ) (A : Type*) [CommSemiring A] :
    let Q : PowerSeries A := (PowerSeries.X : PowerSeries A) ^ s
    coeffRC r c (partSeries s [] A) =
      if r = 0 then
        if c = 0 then 1 else 0
      else if 1 ≤ c then
        Q ^ (r + c - 1) * qBinom Q (c + r - 2) (c - 1)
      else 0 := by
  intro Q; rw [← emptyPartSeries_def, coeffRC_emptyPartSeries hs r c A]
  by_cases hr : r = 0
  · subst hr; simp [coeffRC_one]
  · simp [hr, coeffRC_zeroTerm, Q]

/-! ### Manifestly $(r, c)$-Symmetric $q$-Factorial Form -/

/-- Manifestly $(r, c)$-symmetric $q$-factorial expression over a field $K$ for the generating
function of partitions with fixed statistics $(r, c)$ and remainder sequence `rem`. -/
def symmetricCoefficientFormula {K : Type*} [Field K] (s : ℕ) (rem : List ℕ) (r c : ℕ) (q : K) :
    K :=
  let m := rem.length
  let Q := q ^ s
  q ^ rem.sum * Q ^ (m.choose 2 + r + c - wmaj rem) *
    (qFactorial Q (r + c + m - 1) / (qFactorial Q r * qFactorial Q c * qFactorial Q (m - 1)) +
      Q ^ (m - 1) * (qFactorial Q (r + c + m - 2) /
        (qFactorial Q (r - 1) * qFactorial Q (c - 1) * qFactorial Q m)))

/-- Explicit unfolding of `symmetricCoefficientFormula`. -/
lemma symmetricCoefficientFormula_def {K : Type*} [Field K] (s : ℕ) (rem : List ℕ) (r c : ℕ)
    (q : K) :
    symmetricCoefficientFormula s rem r c q =
      q ^ rem.sum * (q ^ s) ^ (rem.length.choose 2 + r + c - wmaj rem) *
        (qFactorial (q ^ s) (r + c + rem.length - 1) /
            (qFactorial (q ^ s) r * qFactorial (q ^ s) c * qFactorial (q ^ s) (rem.length - 1)) +
          (q ^ s) ^ (rem.length - 1) *
            (qFactorial (q ^ s) (r + c + rem.length - 2) /
              (qFactorial (q ^ s) (r - 1) * qFactorial (q ^ s) (c - 1) *
                qFactorial (q ^ s) rem.length))) := by rfl

/-- Manifest $(r, c)$-symmetry of `symmetricCoefficientFormula`. -/
theorem symmetricCoefficientFormula_comm {K : Type*} [Field K] (s : ℕ) (rem : List ℕ) (r c : ℕ)
    (q : K) :
    symmetricCoefficientFormula s rem r c q = symmetricCoefficientFormula s rem c r q := by
  rw [symmetricCoefficientFormula_def, symmetricCoefficientFormula_def,
    show rem.length.choose 2 + r + c = rem.length.choose 2 + c + r by omega,
    show r + c + rem.length = c + r + rem.length by omega,
    mul_comm (qFactorial (q ^ s) r) (qFactorial (q ^ s) c),
    mul_comm (qFactorial (q ^ s) (r - 1)) (qFactorial (q ^ s) (c - 1))]

/-- Equality between `coefficientFormula` and `symmetricCoefficientFormula` over a field $K$ when
$1 \le m, 1 \le r, 1 \le c$ and `[r]_Q!`, `[c]_Q!`, `[m]_Q!` are non-zero ($Q = q^s$). -/
theorem coefficientFormula_eq_symmetricCoefficientFormula {K : Type*} [Field K] (s : ℕ)
    {rem : List ℕ} (hm : 1 ≤ rem.length) {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) {q : K}
    (hrf : qFactorial (q ^ s) r ≠ 0) (hcf : qFactorial (q ^ s) c ≠ 0)
    (hmf : qFactorial (q ^ s) rem.length ≠ 0) :
    coefficientFormula s rem r c q = symmetricCoefficientFormula s rem r c q := by
  rw [coefficientFormula_def, symmetricCoefficientFormula_def, ite_eq_right (Nat.ne_of_gt hc),
    qBinom_mul_add_pow_mul_qBinom_eq_div (q ^ s) hm hr hc hrf hcf hmf]

/-- Unconditional rational-function equality in `RatFunc K` at $q = X$ for $1 \le s$,
$1 \le |\boldsymbol{\rho}|$, $1 \le r$, and $1 \le c$. -/
theorem coefficientFormula_ratFunc_eq_symmetric {K : Type*} [Field K] {s : ℕ} (hs : 1 ≤ s)
    {rem : List ℕ} (hm : 1 ≤ rem.length) {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) :
    coefficientFormula s rem r c (RatFunc.X : RatFunc K) =
      symmetricCoefficientFormula s rem r c (RatFunc.X : RatFunc K) :=
  coefficientFormula_eq_symmetricCoefficientFormula s hm hr hc
    (qFactorial_ratFunc_X_pow_ne_zero hs r)
    (qFactorial_ratFunc_X_pow_ne_zero hs c)
    (qFactorial_ratFunc_X_pow_ne_zero hs rem.length)

private def qBinomPosBracket {R : Type*} [CommSemiring R] (x : R) (m a b : ℕ) : R :=
  qBinom x (a + m - 1) (m - 1) * qBinom x (a + b + m - 2) b +
    x ^ (m - 1) * (qBinom x (a + m) m * qBinom x (a + b + m - 2) (b - 1))

private lemma map_qBinomPosBracket {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (x : R) (m a b : ℕ) :
    f (qBinomPosBracket x m a b) = qBinomPosBracket (f x) m a b := by
  simp only [qBinomPosBracket, map_add, map_mul, map_pow, map_qBinom]

private lemma qBinom_bracket_comm {A : Type*} [CommSemiring A] (Q : A) {m : ℕ} (hm : 1 ≤ m)
    (r c : ℕ) :
    qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c +
        Q ^ (m - 1) * (qBinom Q (r + m) m *
          if c = 0 then 0 else qBinom Q (r + c + m - 2) (c - 1)) =
      qBinom Q (c + m - 1) (m - 1) * qBinom Q (c + r + m - 2) r +
        Q ^ (m - 1) * (qBinom Q (c + m) m *
          if r = 0 then 0 else qBinom Q (c + r + m - 2) (r - 1)) := by
  have hzero : ∀ d : ℕ, 1 ≤ d →
      qBinom Q (0 + m - 1) (m - 1) * qBinom Q (0 + d + m - 2) d +
          Q ^ (m - 1) * (qBinom Q (0 + m) m * qBinom Q (0 + d + m - 2) (d - 1)) =
        qBinom Q (d + m - 1) (m - 1) * qBinom Q (d + 0 + m - 2) 0 := by
    intro d hd
    rw [Nat.zero_add, Nat.zero_add, qBinom_self, one_mul, qBinom_self, one_mul, qBinom_zero_right,
      mul_one]
    have hpas := qBinom_succ_succ' Q (d + m - 2) (d - 1)
    rw [show d + m - 2 + 1 = d + m - 1 by omega, show d - 1 + 1 = d by omega,
      show d + m - 2 - (d - 1) = m - 1 by omega] at hpas
    rw [← hpas, ← qBinom_sub_self Q (by omega : d ≤ d + m - 1),
      show d + m - 1 - d = m - 1 by omega]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · rfl
    · rw [ite_eq_right hc.ne', ite_eq_left rfl, mul_zero, mul_zero, add_zero]
      exact hzero c hc
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [ite_eq_left rfl, ite_eq_right hr.ne', mul_zero, mul_zero, add_zero]
      exact (hzero r hr).symm
    · rw [ite_eq_right hc.ne', ite_eq_right hr.ne']
      change qBinomPosBracket Q m r c = qBinomPosBracket Q m c r
      have hrf : qBinomPosBracket (RatFunc.X : RatFunc ℚ) m r c =
          qBinomPosBracket (RatFunc.X : RatFunc ℚ) m c r := by
        dsimp only [qBinomPosBracket]
        rw [qBinom_mul_add_pow_mul_qBinom_eq_div_ratFunc_X hm hr hc,
          qBinom_mul_add_pow_mul_qBinom_eq_div_ratFunc_X hm hc hr,
          show r + c + m = c + r + m by omega,
          mul_comm (qFactorial (RatFunc.X : RatFunc ℚ) r) (qFactorial _ c),
          mul_comm (qFactorial (RatFunc.X : RatFunc ℚ) (r - 1)) (qFactorial _ (c - 1))]
      have hpolyQ : qBinomPosBracket (Polynomial.X : Polynomial ℚ) m r c =
          qBinomPosBracket (Polynomial.X : Polynomial ℚ) m c r := by
        apply IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
        rw [map_qBinomPosBracket, map_qBinomPosBracket, RatFunc.algebraMap_X]; exact hrf
      have hpolyN : qBinomPosBracket (Polynomial.X : Polynomial ℕ) m r c =
          qBinomPosBracket (Polynomial.X : Polynomial ℕ) m c r := by
        apply Polynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective
        have hX : Polynomial.map (Nat.castRingHom ℚ) (Polynomial.X : Polynomial ℕ) =
            (Polynomial.X : Polynomial ℚ) := Polynomial.map_X _
        have hL := map_qBinomPosBracket (Polynomial.mapRingHom (Nat.castRingHom ℚ))
          Polynomial.X m r c
        have hR := map_qBinomPosBracket (Polynomial.mapRingHom (Nat.castRingHom ℚ))
          Polynomial.X m c r
        simp only [Polynomial.coe_mapRingHom, hX] at hL hR
        exact hL.trans (hpolyQ.trans hR.symm)
      have heval := congrArg (Polynomial.eval₂RingHom (Nat.castRingHom A) Q) hpolyN
      rw [map_qBinomPosBracket, map_qBinomPosBracket] at heval
      simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using heval

/-- Symmetry `coefficientFormula s rem r c q = coefficientFormula s rem c r q` over any
commutative semiring $A$ whenever $1 \le |\boldsymbol{\rho}|$. -/
theorem coefficientFormula_comm {A : Type*} [CommSemiring A] (s : ℕ) {rem : List ℕ}
    (hm : 1 ≤ rem.length) (r c : ℕ) (q : A) :
    coefficientFormula s rem r c q = coefficientFormula s rem c r q := by
  rw [coefficientFormula_def, coefficientFormula_def,
    show rem.length.choose 2 + r + c = rem.length.choose 2 + c + r by omega,
    qBinom_bracket_comm (q ^ s) hm r c]

/-! ### Worked Generating-Function Example ($s = 3$, $\boldsymbol{\rho} = (2, 1, 1, 2, 1)$) -/

/-- Verification of the prefactor statistics for $\boldsymbol{\rho} = [2, 1, 1, 2, 1]$, $s = 3$,
$m = 5$, and $(r, c) = (2, 3)$: $|\boldsymbol{\rho}| = 7$, $\mathrm{wmaj}(\boldsymbol{\rho}) = 7$,
$\binom{5}{2} + 2 + 3 - 7 = 8$, and prefactor exponent $7 + 3 \cdot 8 = 31$. -/
theorem example_rem_stats :
    ([2, 1, 1, 2, 1] : List ℕ).length = 5 ∧
    ([2, 1, 1, 2, 1] : List ℕ).sum = 7 ∧
    wmaj [2, 1, 1, 2, 1] = 7 ∧
    (5 : ℕ).choose 2 + 2 + 3 - 7 = 8 ∧
    7 + 3 * 8 = 31 := by decide

private lemma example_qBinom_bracket {A : Type*} [CommSemiring A] (Q : A) :
    qBinom Q 6 4 * qBinom Q 8 3 + Q ^ 4 * (qBinom Q 7 5 * qBinom Q 8 2) =
      1 + 2 * Q + 5 * Q ^ 2 + 9 * Q ^ 3 + 17 * Q ^ 4 + 26 * Q ^ 5 + 40 * Q ^ 6 +
        54 * Q ^ 7 + 72 * Q ^ 8 + 88 * Q ^ 9 + 105 * Q ^ 10 + 116 * Q ^ 11 +
        125 * Q ^ 12 + 126 * Q ^ 13 + 124 * Q ^ 14 + 114 * Q ^ 15 + 102 * Q ^ 16 +
        85 * Q ^ 17 + 69 * Q ^ 18 + 52 * Q ^ 19 + 38 * Q ^ 20 + 25 * Q ^ 21 +
        16 * Q ^ 22 + 9 * Q ^ 23 + 5 * Q ^ 24 + 2 * Q ^ 25 + Q ^ 26 := by
  have h64 : qBinom Q 6 4 =
      1 + Q + 2 * Q ^ 2 + 2 * Q ^ 3 + 3 * Q ^ 4 + 2 * Q ^ 5 + 2 * Q ^ 6 + Q ^ 7 + Q ^ 8 := by
    rw [← qBinom_sub_self Q (by decide : 4 ≤ 6)]
    simp only [Nat.reduceSub, qBinom_succ_succ, qBinom_zero_right, qBinom_zero_left_succ,
      qBinom_self]; ring
  have h75 : qBinom Q 7 5 =
      1 + Q + 2 * Q ^ 2 + 2 * Q ^ 3 + 3 * Q ^ 4 + 3 * Q ^ 5 + 3 * Q ^ 6 + 2 * Q ^ 7 +
        2 * Q ^ 8 + Q ^ 9 + Q ^ 10 := by
    rw [← qBinom_sub_self Q (by decide : 5 ≤ 7)]
    simp only [Nat.reduceSub, qBinom_succ_succ, qBinom_zero_right, qBinom_zero_left_succ,
      qBinom_self]; ring
  have h82 : qBinom Q 8 2 =
      1 + Q + 2 * Q ^ 2 + 2 * Q ^ 3 + 3 * Q ^ 4 + 3 * Q ^ 5 + 4 * Q ^ 6 + 3 * Q ^ 7 +
        3 * Q ^ 8 + 2 * Q ^ 9 + 2 * Q ^ 10 + Q ^ 11 + Q ^ 12 := by
    simp only [qBinom_succ_succ, qBinom_zero_right, qBinom_zero_left_succ, qBinom_self]; ring
  have h83 : qBinom Q 8 3 =
      1 + Q + 2 * Q ^ 2 + 3 * Q ^ 3 + 4 * Q ^ 4 + 5 * Q ^ 5 + 6 * Q ^ 6 + 6 * Q ^ 7 +
        6 * Q ^ 8 + 6 * Q ^ 9 + 5 * Q ^ 10 + 4 * Q ^ 11 + 3 * Q ^ 12 + 2 * Q ^ 13 +
        Q ^ 14 + Q ^ 15 := by
    simp only [qBinom_succ_succ, qBinom_zero_right, qBinom_zero_left_succ, qBinom_self]; ring
  rw [h64, h75, h82, h83]; ring

/-- Explicit expansion of `coefficientFormula 3 [2, 1, 1, 2, 1] 2 3 q` over any commutative
semiring $A$. -/
theorem coefficientFormula_example_two_three {A : Type*} [CommSemiring A] (q : A) :
    coefficientFormula 3 [2, 1, 1, 2, 1] 2 3 q =
      q ^ 31 * (1 + 2 * q ^ 3 + 5 * q ^ 6 + 9 * q ^ 9 + 17 * q ^ 12 + 26 * q ^ 15 +
        40 * q ^ 18 + 54 * q ^ 21 + 72 * q ^ 24 + 88 * q ^ 27 + 105 * q ^ 30 +
        116 * q ^ 33 + 125 * q ^ 36 + 126 * q ^ 39 + 124 * q ^ 42 + 114 * q ^ 45 +
        102 * q ^ 48 + 85 * q ^ 51 + 69 * q ^ 54 + 52 * q ^ 57 + 38 * q ^ 60 +
        25 * q ^ 63 + 16 * q ^ 66 + 9 * q ^ 69 + 5 * q ^ 72 + 2 * q ^ 75 + q ^ 78) := by
  rcases example_rem_stats with ⟨hlen, hsum, hw, hexp, _⟩
  rw [coefficientFormula_def, hlen, hsum, hw, hexp]
  simp only [Nat.reduceAdd, Nat.reduceSub, OfNat.ofNat_ne_zero, ↓reduceIte]
  rw [example_qBinom_bracket (q ^ 3)]; ring

/-- Explicit expansion of `coefficientFormula 3 [2, 1, 1, 2, 1] 3 2 q` over any commutative
semiring $A$. -/
theorem coefficientFormula_example_three_two {A : Type*} [CommSemiring A] (q : A) :
    coefficientFormula 3 [2, 1, 1, 2, 1] 3 2 q =
      q ^ 31 * (1 + 2 * q ^ 3 + 5 * q ^ 6 + 9 * q ^ 9 + 17 * q ^ 12 + 26 * q ^ 15 +
        40 * q ^ 18 + 54 * q ^ 21 + 72 * q ^ 24 + 88 * q ^ 27 + 105 * q ^ 30 +
        116 * q ^ 33 + 125 * q ^ 36 + 126 * q ^ 39 + 124 * q ^ 42 + 114 * q ^ 45 +
        102 * q ^ 48 + 85 * q ^ 51 + 69 * q ^ 54 + 52 * q ^ 57 + 38 * q ^ 60 +
        25 * q ^ 63 + 16 * q ^ 66 + 9 * q ^ 69 + 5 * q ^ 72 + 2 * q ^ 75 + q ^ 78) := by
  rw [coefficientFormula_comm 3 (by decide : 1 ≤ ([2, 1, 1, 2, 1] : List ℕ).length) 3 2 q,
    coefficientFormula_example_two_three]

private lemma coeff_example_poly (n : ℕ) :
    let P := coefficientFormula 3 [2, 1, 1, 2, 1] 2 3 (Polynomial.X : Polynomial ℤ)
    31 ≤ n →
    P.coeff n =
      ((1 + 2 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 6 + 9 * Polynomial.X ^ 9 +
        17 * Polynomial.X ^ 12 + 26 * Polynomial.X ^ 15 + 40 * Polynomial.X ^ 18 +
        54 * Polynomial.X ^ 21 + 72 * Polynomial.X ^ 24 + 88 * Polynomial.X ^ 27 +
        105 * Polynomial.X ^ 30 + 116 * Polynomial.X ^ 33 + 125 * Polynomial.X ^ 36 +
        126 * Polynomial.X ^ 39 + 124 * Polynomial.X ^ 42 + 114 * Polynomial.X ^ 45 +
        102 * Polynomial.X ^ 48 + 85 * Polynomial.X ^ 51 + 69 * Polynomial.X ^ 54 +
        52 * Polynomial.X ^ 57 + 38 * Polynomial.X ^ 60 + 25 * Polynomial.X ^ 63 +
        16 * Polynomial.X ^ 66 + 9 * Polynomial.X ^ 69 + 5 * Polynomial.X ^ 72 +
        2 * Polynomial.X ^ 75 + Polynomial.X ^ 78 : Polynomial ℤ)).coeff (n - 31) := by
  intro P hn; dsimp only [P]
  rw [coefficientFormula_example_two_three, mul_comm (Polynomial.X ^ 31),
    Polynomial.coeff_mul_X_pow', ite_eq_left hn]

/-- The coefficient of $q^{37}$ in `coefficientFormula 3 [2, 1, 1, 2, 1] 2 3 X` over $\mathbb{Z}$
equals $5$. -/
theorem coeff_coefficientFormula_example_two_three_37 :
    (coefficientFormula 3 [2, 1, 1, 2, 1] 2 3 (Polynomial.X : Polynomial ℤ)).coeff 37 =
      5 := by
  rw [coeff_example_poly 37 (by decide)]
  simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]

/-- The coefficient of $q^{37}$ in `coefficientFormula 3 [2, 1, 1, 2, 1] 3 2 X` over $\mathbb{Z}$
equals $5$. -/
theorem coeff_coefficientFormula_example_three_two_37 :
    (coefficientFormula 3 [2, 1, 1, 2, 1] 3 2 (Polynomial.X : Polynomial ℤ)).coeff 37 =
      5 := by
  rw [coefficientFormula_comm 3 (by decide : 1 ≤ ([2, 1, 1, 2, 1] : List ℕ).length) 3 2,
    coeff_coefficientFormula_example_two_three_37]

/-- Verification of all ten displayed low and high coefficients ($q^{31}$ through $q^{43}$ and
$q^{97}$ through $q^{109}$) in the $s = 3$, $\boldsymbol{\rho} = (2, 1, 1, 2, 1)$ example. -/
theorem coeff_coefficientFormula_example_displayed :
    let P := coefficientFormula 3 [2, 1, 1, 2, 1] 2 3 (Polynomial.X : Polynomial ℤ)
    P.coeff 31 = 1 ∧ P.coeff 34 = 2 ∧ P.coeff 37 = 5 ∧ P.coeff 40 = 9 ∧ P.coeff 43 = 17 ∧
    P.coeff 97 = 16 ∧ P.coeff 100 = 9 ∧ P.coeff 103 = 5 ∧ P.coeff 106 = 2 ∧ P.coeff 109 = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [coeff_example_poly _ (by decide)]
     simp [Polynomial.coeff_one, Polynomial.coeff_X_pow])

/-- Exact partition-count corollary: there are $5$ partitions of $37$ with
$\boldsymbol{\rho}_3(\lambda) = [2, 1, 1, 2, 1]$ and $(r_3(\lambda), c_3(\lambda)) = (2, 3)$, and
$5$ with $(r_3(\lambda), c_3(\lambda)) = (3, 2)$. -/
theorem partCount_example_37 :
    partCount 3 [2, 1, 1, 2, 1] 37 2 3 = 5 ∧ partCount 3 [2, 1, 1, 2, 1] 37 3 2 = 5 := by
  have hrem : ∀ x ∈ ([2, 1, 1, 2, 1] : List ℕ), 0 < x ∧ x < 3 := by decide
  have h23 := partCount_eq_coeff_coefficientFormula (by decide : 0 < 3) (by decide : 1 ≤ 5)
    (by decide : ([2, 1, 1, 2, 1] : List ℕ).length = 5) hrem 37 2 3 ℤ
  have h32 := partCount_eq_coeff_coefficientFormula (by decide : 0 < 3) (by decide : 1 ≤ 5)
    (by decide : ([2, 1, 1, 2, 1] : List ℕ).length = 5) hrem 37 3 2 ℤ
  rw [coeff_coefficientFormula_example_two_three_37] at h23
  rw [coeff_coefficientFormula_example_three_two_37] at h32
  exact ⟨by exact_mod_cast h23, by exact_mod_cast h32⟩

end Papers.arxiv_2407_16043
