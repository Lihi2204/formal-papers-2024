module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Cyclic and BCH Codes whose Minimum Distance Equals their
   Maximum BCH bound", arXiv:2402.03965, https://arxiv.org/abs/2402.03965. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H. Bueno-Carreño,
and Juan Jacobo Simón, "Cyclic and BCH Codes whose Minimum Distance Equals their Maximum BCH
bound", arXiv:2402.03965 (v1), https://arxiv.org/abs/2402.03965. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import PaperLib.InformationTheory.LocallyRepairableCode.CyclicBCH
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Preliminaries on Cyclic Codes, the Discrete Fourier Transform, and Cyclotomic Cosets

This module formalizes the first half of Section 2 of José Joaquín Bernal, Diana H. Bueno-Carreño,
and Juan Jacobo Simón, *"Cyclic and BCH Codes whose Minimum Distance Equals their Maximum BCH
bound"* (`arXiv:2402.03965`):
1. Canonical reduction modulo $X^n - 1$ (`Papers.«arxiv-2402.03965».polyModXn`), support in
   `ZMod n` (`Papers.«arxiv-2402.03965».polySupportZMod`), and polynomial weight
   (`Papers.«arxiv-2402.03965».polyWeight`).
2. Defining sets (`Papers.«arxiv-2402.03965».polyDefiningSet`,
   `Papers.«arxiv-2402.03965».codeDefiningSet`), $q$-cyclotomic cosets
   (`Papers.«arxiv-2402.03965».cyclotomicCoset`,
   `Papers.«arxiv-2402.03965».IsUnionOfCyclotomicCosets`), coset cardinality, and root scaling
   $D_\beta(C) = a \cdot D_\alpha(C)$.
3. Discrete Fourier transform (`Papers.«arxiv-2402.03965».dftPoly`,
   `Papers.«arxiv-2402.03965».idftPoly`), coordinatewise product
   (`Papers.«arxiv-2402.03965».hadamardMul`), Fourier inversion, weight identity
   $\omega(f) = n - |D_\alpha(\varphi_{\alpha,f})|$, and cyclotomic-coset descent criteria
   (Remark 3 and Lemma 4).

## Main declarations

* `Papers.«arxiv-2402.03965».polyModXn`, `Papers.«arxiv-2402.03965».polySupportZMod`,
  `Papers.«arxiv-2402.03965».polyWeight`, `Papers.«arxiv-2402.03965».polyDefiningSet`,
  `Papers.«arxiv-2402.03965».codeDefiningSet`, `Papers.«arxiv-2402.03965».cyclotomicCoset`,
  `Papers.«arxiv-2402.03965».IsUnionOfCyclotomicCosets`.
* `Papers.«arxiv-2402.03965».dftPoly`, `Papers.«arxiv-2402.03965».idftPoly`,
  `Papers.«arxiv-2402.03965».hadamardMul`, `Papers.«arxiv-2402.03965».idftPoly_dftPoly`,
  `Papers.«arxiv-2402.03965».dftPoly_idftPoly`,
  `Papers.«arxiv-2402.03965».polyWeight_eq_sub_card_polyDefiningSet_dftPoly`,
  `Papers.«arxiv-2402.03965».isUnionOfCyclotomicCosets_polySupportZMod_of_idftPoly_mem_range`,
  `Papers.«arxiv-2402.03965».idftPoly_mem_range_of_hadamardMul_self_of_isUnionOfCyclotomicCosets`.

## Source correspondence

* `main.tex`, Section 2 (lines 135–194):
  Remark 1 (Eq. (1)), Remark 3, and Lemma 4.
-/

public section

open TauCeti Finset Polynomial

namespace Papers.arxiv_2402_03965
/-! ### Canonical projection modulo $X^n - 1$, polynomial support, and weight -/
noncomputable section PolyModXn
variable {R : Type*} [CommRing R]
/-- Canonical remainder $\overline{f} = f \bmod (X^n - 1)$ of $f \in R[X]$ of degree $< n$. -/
@[expose, nolint defsWithUnderscore]
def polyModXn (n : ℕ) (f : R[X]) : R[X] := f %ₘ (X ^ n - 1)
/-- Defining equation for `polyModXn`. -/
theorem polyModXn_def (n : ℕ) (f : R[X]) : polyModXn n f = f %ₘ (X ^ n - 1) := rfl
private lemma monic_X_pow_sub_one' (n : ℕ) [NeZero n] : (X ^ n - 1 : R[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)
private lemma degree_X_pow_sub_one' [Nontrivial R] (n : ℕ) [NeZero n] : (X ^ n - 1 : R[X]).degree =
    (n : WithBot ℕ) := by
  simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : R)
/-- `polyModXn n` maps `0` to `0`. -/
@[simp, grind =] theorem polyModXn_zero (n : ℕ) : polyModXn n (0 : R[X]) = 0 :=
    Polynomial.zero_modByMonic _
private lemma polyModXn_sub (n : ℕ) (f g : R[X]) : polyModXn n (f - g) = polyModXn n f - polyModXn
    n g :=
  Polynomial.sub_modByMonic f g (X ^ n - 1)
/-- When `n ≠ 0` and `R` is nontrivial, `polyModXn n f` has `degree < n`. -/
theorem degree_polyModXn_lt [Nontrivial R] {n : ℕ} [NeZero n] (f : R[X]) : (polyModXn n f).degree <
    (n : WithBot ℕ) := by
  simpa only [polyModXn_def, degree_X_pow_sub_one' (R := R) n] using
    Polynomial.degree_modByMonic_lt f (monic_X_pow_sub_one' n)
/-- When `n ≠ 0`, `polyModXn n f` has `natDegree < n`. -/
theorem natDegree_polyModXn_lt {n : ℕ} [NeZero n] (f : R[X]) : (polyModXn n f).natDegree < n := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (polyModXn n f) 0, natDegree_zero]; exact NeZero.pos n
  · by_cases h0 : polyModXn n f = 0
    · rw [h0, natDegree_zero]; exact NeZero.pos n
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (degree_polyModXn_lt f)
/-- A polynomial of `degree < n` is fixed by `polyModXn n`. -/
theorem polyModXn_eq_self_of_degree_lt {n : ℕ} [NeZero n] {f : R[X]} (hf : f.degree < (n : WithBot
    ℕ)) : polyModXn n f = f := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact (Polynomial.modByMonic_eq_self_iff (monic_X_pow_sub_one' n)).mpr
      (by rwa [degree_X_pow_sub_one' n])
/-- A polynomial of `natDegree < n` is fixed by `polyModXn n`. -/
theorem polyModXn_eq_self_of_natDegree_lt {n : ℕ} [NeZero n] {f : R[X]} (hf : f.natDegree < n) :
    polyModXn n f = f := by
  by_cases h0 : f = 0
  · simp [h0]
  · exact polyModXn_eq_self_of_degree_lt ((Polynomial.natDegree_lt_iff_degree_lt h0).mp hf)
/-- `polyModXn n` is idempotent when `n ≠ 0`. -/
@[simp, grind =] theorem polyModXn_polyModXn {n : ℕ} [NeZero n] (f : R[X]) : polyModXn n (polyModXn
    n f) = polyModXn n f :=
  polyModXn_eq_self_of_natDegree_lt (natDegree_polyModXn_lt f)
private lemma polyModXn_eq_iff_dvd_sub {n : ℕ} [NeZero n] {f g : R[X]} : polyModXn n f = polyModXn
    n g ↔ (X ^ n - 1 : R[X]) ∣ f - g := by
  rw [← sub_eq_zero, ← polyModXn_sub, polyModXn_def, Polynomial.modByMonic_eq_zero_iff_dvd
    (monic_X_pow_sub_one' n)]
private lemma X_pow_sub_one_dvd_sub_polyModXn {n : ℕ} [NeZero n] (f : R[X]) : (X ^ n - 1 : R[X]) ∣
    f - polyModXn n f :=
  (polyModXn_eq_iff_dvd_sub (n := n)).mp (polyModXn_polyModXn f).symm
/-- `polyModXn n` respects multiplication. -/
theorem polyModXn_mul_polyModXn {n : ℕ} [NeZero n] (f g : R[X]) : polyModXn n (polyModXn n f *
    polyModXn n g) = polyModXn n (f * g) := by
  rw [polyModXn_eq_iff_dvd_sub]; obtain ⟨q₁, hq₁⟩ := X_pow_sub_one_dvd_sub_polyModXn (n := n) f
  obtain ⟨q₂, hq₂⟩ := X_pow_sub_one_dvd_sub_polyModXn (n := n) g
  refine ⟨-(q₁ * polyModXn n g + f * q₂), ?_⟩
  calc polyModXn n f * polyModXn n g - f * g
      = -((f - polyModXn n f) * polyModXn n g + f * (g - polyModXn n g)) := by ring
    _ = (X ^ n - 1) * -(q₁ * polyModXn n g + f * q₂) := by rw [hq₁, hq₂]; ring
/-- Multiplying by `X ^ h` after `polyModXn n` has the same `polyModXn n` as multiplying before. -/
@[simp, grind =] theorem polyModXn_X_pow_mul_polyModXn (n h : ℕ) [NeZero n] (f : R[X]) : polyModXn
    n (X ^ h * polyModXn n f) = polyModXn n (X ^ h * f) := by
  rw [← polyModXn_mul_polyModXn, polyModXn_polyModXn, polyModXn_mul_polyModXn]
/-- Euclidean division of `X ^ h * g` by `X ^ n - 1` with remainder `polyModXn n (X ^ h * g)`. -/
theorem X_pow_mul_eq_X_pow_sub_one_mul_div_add_polyModXn (n h : ℕ) (g : R[X]) : X ^ h *
    g = (X ^ n - 1) * ((X ^ h * g) /ₘ (X ^ n - 1)) + polyModXn n (X ^ h * g) := by
  rw [polyModXn_def, add_comm]; exact (Polynomial.modByMonic_add_div (X ^ h * g) (X ^ n - 1)).symm
private lemma X_pow_sub_one_dvd_X_pow_sub_X_pow_mod (n k : ℕ) : (X ^ n - 1 : R[X]) ∣ X ^ k - X ^ (k
    % n) := by
  have hk : k = k % n + n * (k / n) := (Nat.mod_add_div k n).symm
  rw [show (X ^ k - X ^ (k % n) : R[X]) = X ^ (k % n) * ((X ^ n) ^ (k / n) - 1) by
    rw [mul_sub, mul_one, ← pow_mul, ← pow_add, ← hk]]
  exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one (X ^ n : R[X]) (k / n)) _
private lemma polyModXn_X_pow_mul_eq_sum_zmod {n : ℕ} [NeZero n] (h : ℕ) {g : R[X]} (hg :
    g.natDegree < n) : polyModXn n (X ^ h * g) = ∑ z : ZMod n, Polynomial.monomial (z + (h : ZMod
    n)).val (g.coeff z.val) := by
  set P : R[X] := ∑ z : ZMod n, Polynomial.monomial (z + (h : ZMod n)).val (g.coeff z.val)
  have hP_deg : P.natDegree < n := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
    exact ⟨NeZero.pos n, fun z _ ↦ (Polynomial.natDegree_monomial_le _).trans_lt (z + _).val_lt⟩
  have hg_sum : g = ∑ z : ZMod n, Polynomial.monomial z.val (g.coeff z.val) := by
    conv_lhs => rw [Polynomial.as_sum_range' g n hg]
    let e : ZMod n ≃ Fin n := ⟨fun z ↦ ⟨z.val, z.val_lt⟩, fun i ↦ (i.1 : ZMod n),
      ZMod.natCast_zmod_val, fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2)⟩
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_equiv e (fun z : ZMod n ↦ Polynomial.monomial z.val (g.coeff z.val)) (fun i
      : Fin n ↦ Polynomial.monomial (i : ℕ) (g.coeff (i : ℕ))) fun _ ↦ rfl).symm
  rw [← polyModXn_eq_self_of_natDegree_lt hP_deg, polyModXn_eq_iff_dvd_sub]
  have hdiff : X ^ h * g - P = ∑ z : ZMod n, (X ^ h * Polynomial.monomial z.val (g.coeff z.val) -
    Polynomial.monomial (z + (h : ZMod n)).val (g.coeff z.val)) := by
    have h1 : X ^ h * g - P = X ^ h * (∑ z : ZMod n, Polynomial.monomial z.val (g.coeff z.val)) - P
      := by rw [← hg_sum]
    rw [h1]; dsimp [P]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hdiff]
  refine Finset.dvd_sum fun z _ ↦ ?_
  have hmod : (z + (h : ZMod n)).val = (z.val + h) % n := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, show X ^ h * (C (g.coeff z.val) * X ^
    z.val) = C (g.coeff z.val) * X ^ (z.val + h) by
      rw [mul_left_comm, ← pow_add, add_comm h z.val], ← mul_sub, hmod]
  exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_X_pow_mod n (z.val + h)) _
/-- Coefficient of `polyModXn n (X ^ h * g)` at `(z + h).val`. -/
theorem coeff_polyModXn_X_pow_mul_add {n : ℕ} [NeZero n] (h : ℕ) {g : R[X]} (hg : g.natDegree
    < n) (z : ZMod n) : (polyModXn n (X ^ h * g)).coeff (z + (h : ZMod n)).val = g.coeff z.val :=
    by
  classical
  rw [polyModXn_X_pow_mul_eq_sum_zmod h hg]
  change (Polynomial.lcoeff R (z + (h : ZMod n)).val) (∑ w : ZMod n, Polynomial.monomial (w + (h :
    ZMod n)).val (g.coeff w.val)) = _
  rw [map_sum]; simp only [Polynomial.lcoeff_apply, coeff_monomial]
  rw [Finset.sum_eq_single z (fun w _ hwz ↦ by
      have hne : (w + (h : ZMod n)).val ≠ (z + (h : ZMod n)).val := fun heq ↦ hwz (add_right_cancel
        (ZMod.val_injective n heq))
      simp [hne])
    (fun hm ↦ absurd (Finset.mem_univ z) hm)]
  simp
/-- Coefficient of `polyModXn n (X ^ h * g)` at `w.val`. -/
theorem coeff_polyModXn_X_pow_mul {n : ℕ} [NeZero n] (h : ℕ) {g : R[X]} (hg : g.natDegree <
    n) (w : ZMod n) : (polyModXn n (X ^ h * g)).coeff w.val = g.coeff (w - (h : ZMod n)).val := by
  simpa only [sub_add_cancel] using coeff_polyModXn_X_pow_mul_add h hg (w - (h : ZMod n))
/-- If `g ≠ 0` and `g.natDegree < n`, then `polyModXn n (X ^ h * g) ≠ 0` for every shift `h`. -/
theorem polyModXn_X_pow_mul_ne_zero {n : ℕ} [NeZero n] (h : ℕ) {g : R[X]} (hg0 : g ≠ 0) (hg :
    g.natDegree < n) : polyModXn n (X ^ h * g) ≠ 0 := by
  intro hzero; apply hg0; ext k; rw [coeff_zero]; by_cases hkn : k < n
  · let z : ZMod n := (k : ZMod n); have hz : z.val = k := ZMod.val_natCast_of_lt hkn
    rw [← hz, ← coeff_polyModXn_X_pow_mul_add h hg z, hzero, coeff_zero]
  · exact coeff_eq_zero_of_natDegree_lt (hg.trans_le (Nat.not_lt.mp hkn))
end PolyModXn
/-! ### Support in `ZMod n` and weight of a polynomial -/
section SupportAndWeight
variable {R : Type*} [Semiring R]
/-- The support of `g : R[X]` in `ZMod n`, consisting of all `i` with `g.coeff i.val ≠ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def polySupportZMod (n : ℕ) [NeZero n] (g : R[X]) : Finset (ZMod n) := by
  classical
  exact Finset.univ.filter fun i : ZMod n ↦ g.coeff i.val ≠ 0
/-- Defining equation for `polySupportZMod`. -/
theorem polySupportZMod_def [DecidableEq R] (n : ℕ) [NeZero n] (g : R[X]) : polySupportZMod n g =
    Finset.univ.filter fun i : ZMod n ↦ g.coeff i.val ≠ 0 := by
  unfold polySupportZMod; congr
/-- Membership in `polySupportZMod n g`. -/
@[simp, grind =] theorem mem_polySupportZMod {n : ℕ} [NeZero n] {g : R[X]} {i : ZMod n} : i ∈
    polySupportZMod n g ↔ g.coeff i.val ≠ 0 := by classical simp [polySupportZMod]
/-- The zero polynomial has empty support in `ZMod n`. -/
@[simp] theorem polySupportZMod_zero (n : ℕ) [NeZero n] : polySupportZMod n (0 : R[X]) = ∅ := by
  ext i; simp
/-- For `g.natDegree < n`, `polySupportZMod n g = ∅` if and only if `g = 0`. -/
theorem polySupportZMod_eq_empty_iff {n : ℕ} [NeZero n] {g : R[X]} (hg : g.natDegree < n) :
    polySupportZMod n g = ∅ ↔ g = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext k; rw [coeff_zero]; by_cases hkn : k < n
  · have hmem : ((k : ZMod n)) ∉ polySupportZMod n g := by simp [h]
    rw [mem_polySupportZMod, ZMod.val_natCast_of_lt hkn, not_not] at hmem; exact hmem
  · exact coeff_eq_zero_of_natDegree_lt (hg.trans_le (Nat.not_lt.mp hkn))
/-- The weight $\omega(g) = |\mathrm{supp}(g)|$ of a polynomial `g : R[X]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def polyWeight (g : R[X]) : ℕ := g.support.card
/-- Defining equation for `polyWeight`. -/
theorem polyWeight_def (g : R[X]) : polyWeight g = g.support.card := rfl
/-- The weight of the zero polynomial is `0`. -/
@[simp, grind =] theorem polyWeight_zero : polyWeight (0 : R[X]) = 0 := by simp [polyWeight]
/-- For `g.natDegree < n`, the cardinality of `polySupportZMod n g` equals `polyWeight g`. -/
theorem card_polySupportZMod_eq_polyWeight {n : ℕ} [NeZero n] {g : R[X]} (hg : g.natDegree < n) :
    (polySupportZMod n g).card = polyWeight g := by
  rw [polyWeight_def]
  refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ Polynomial.mem_support_iff.mpr
    (mem_polySupportZMod.mp hi)) (fun a _ b _ hab ↦ ZMod.val_injective n hab) fun k hk ↦ ?_
  have hkn : k < n := (Polynomial.le_natDegree_of_mem_supp k hk).trans_lt hg
  refine ⟨(k : ZMod n), ?_, ZMod.val_natCast_of_lt hkn⟩
  rw [mem_polySupportZMod, ZMod.val_natCast_of_lt hkn]; exact Polynomial.mem_support_iff.mp hk
/-- For `g.natDegree < n`, `polyWeight g` equals the Hamming weight of `polyToCodeword n g`. -/
theorem polyWeight_eq_hammingNorm_polyToCodeword [DecidableEq R] {n : ℕ} {g : R[X]} (hg :
    g.natDegree < n) : polyWeight g = hammingNorm (polyToCodeword n g) := by
  rw [polyWeight_def, hammingNorm]
  refine Finset.card_bij (fun k hk ↦ (⟨k, (Polynomial.le_natDegree_of_mem_supp k hk).trans_lt hg⟩ :
    Fin n)) (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Polynomial.mem_support_iff.mp
    hk⟩) (fun a _ b _ hab ↦ congrArg Fin.val hab) fun i hi ↦ ⟨(i : ℕ),
    Polynomial.mem_support_iff.mpr (Finset.mem_filter.mp hi).2, rfl⟩
/-- The polynomial weight of `codewordToPoly c` equals the Hamming weight of `c`. -/
@[simp, grind =] theorem polyWeight_codewordToPoly [DecidableEq R] {n : ℕ} (c : Fin n → R) :
    polyWeight (codewordToPoly c) = hammingNorm c := by
  cases n with
  | zero =>
    have hc : c = 0 := Subsingleton.elim _ _; rw [hc, map_zero, polyWeight_zero, hammingNorm_zero]
  | succ m =>
    rw [polyWeight_eq_hammingNorm_polyToCodeword (natDegree_codewordToPoly_lt c),
      polyToCodeword_codewordToPoly]
end SupportAndWeight
/-- Shifting `g` by `X ^ h` mod `X ^ n - 1` translates `polySupportZMod n g` by `(h : ZMod n)`. -/
theorem polySupportZMod_polyModXn_X_pow_mul {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (h : ℕ) {g
    : R[X]} (hg : g.natDegree < n) : polySupportZMod n (polyModXn n (X ^ h * g)) = (polySupportZMod
    n g).image (· + (h : ZMod n)) := by
  ext w; rw [mem_polySupportZMod, coeff_polyModXn_X_pow_mul h hg w, Finset.mem_image]
  refine ⟨fun hne ↦ ⟨w - (h : ZMod n), mem_polySupportZMod.mpr hne, sub_add_cancel w _⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩; rw [add_sub_cancel_right]; exact mem_polySupportZMod.mp hz
/-! ### Defining sets of polynomials and codes -/
section DefiningSet
private lemma eval_polyModXn_of_pow_eq_one {L : Type*} [CommRing L] {n : ℕ} [NeZero n] {x : L} (hx
    : x ^ n = 1) (f : L[X]) : (polyModXn n f).eval x = f.eval x := by
  obtain ⟨q, hq⟩ := X_pow_sub_one_dvd_sub_polyModXn (n := n) f
  have hev := congrArg (Polynomial.eval x) hq
  rw [eval_sub, eval_mul, eval_sub, eval_pow, eval_X, eval_one, hx, sub_self, zero_mul,
    sub_eq_zero] at hev
  exact hev.symm
/-- The defining set $D_\alpha(f) = \{i \in \mathbb{Z}_n \mid f(\alpha^i) = 0\}$ of `f` at `α`. -/
@[nolint defsWithUnderscore]
noncomputable def polyDefiningSet (n : ℕ) [NeZero n] {L : Type*} [CommSemiring L] (α : L) (f :
    L[X]) : Finset (ZMod n) := by
  classical
  exact Finset.univ.filter fun i : ZMod n ↦ f.eval (α ^ i.val) = 0
/-- Defining equation for `polyDefiningSet`. -/
theorem polyDefiningSet_def {L : Type*} [CommSemiring L] [DecidableEq L] (n : ℕ) [NeZero n] (α : L)
    (f : L[X]) : polyDefiningSet n α f = Finset.univ.filter fun i : ZMod n ↦ f.eval (α ^ i.val) = 0
    := by
  unfold polyDefiningSet; congr
/-- Membership in `polyDefiningSet n α f`. -/
@[simp, grind =] theorem mem_polyDefiningSet {L : Type*} [CommSemiring L] {n : ℕ} [NeZero n] {α :
    L} {f : L[X]} {i : ZMod n} : i ∈ polyDefiningSet n α f ↔ f.eval (α ^ i.val) = 0 := by
  classical
  simp [polyDefiningSet]
/-- When `α ^ n = 1`, `polyDefiningSet n α (polyModXn n f) = polyDefiningSet n α f`. -/
theorem polyDefiningSet_polyModXn {L : Type*} [CommRing L] {n : ℕ} [NeZero n] {α : L} (hα : α ^ n =
    1) (f : L[X]) : polyDefiningSet n α (polyModXn n f) = polyDefiningSet n α f := by
  ext i
  have hpow : (α ^ i.val) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hα, one_pow]
  rw [mem_polyDefiningSet, mem_polyDefiningSet, eval_polyModXn_of_pow_eq_one hpow]
/-- When `α ^ n = 1` and `α ≠ 0`, `polyDefiningSet n α` is invariant under shifts `X ^ h * f`. -/
theorem polyDefiningSet_polyModXn_X_pow_mul {L : Type*} [CommRing L] [NoZeroDivisors L] {n : ℕ}
    [NeZero n] {α : L} (hα : α ^ n = 1) (hα0 : α ≠ 0) (h : ℕ) (f : L[X]) : polyDefiningSet n α
    (polyModXn n (X ^ h * f)) = polyDefiningSet n α f := by
  rw [polyDefiningSet_polyModXn hα]; ext i
  rw [mem_polyDefiningSet, mem_polyDefiningSet, eval_mul, eval_pow, eval_X, mul_eq_zero,
    or_iff_right (pow_ne_zero h (pow_ne_zero i.val hα0))]
/-- Defining set $D_\alpha(C) = \{i \in \mathbb{Z}_n \mid \forall c \in C, c(\alpha^i) = 0\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def codeDefiningSet {F L : Type*} [CommSemiring F] [CommSemiring L] [Algebra
    F L] {n : ℕ} [NeZero n] (α : L) (C : LinearCode F (Fin n)) : Finset (ZMod n) := by
  classical
  exact Finset.univ.filter fun i : ZMod n ↦ ∀ c ∈ C, ((codewordToPoly c).map (algebraMap F L)).eval
    (α ^ i.val) = 0
/-- Defining equation for `codeDefiningSet`. -/
theorem codeDefiningSet_def {F L : Type*} [CommSemiring F] [CommSemiring L] [Algebra F L] {n : ℕ}
    [NeZero n] (α : L) (C : LinearCode F (Fin n)) : codeDefiningSet α C = @Finset.filter (ZMod n)
    (fun i ↦ ∀ c ∈ C, ((codewordToPoly c).map (algebraMap F L)).eval (α ^ i.val) = 0)
    (Classical.decPred _) Finset.univ := rfl
/-- Membership in `codeDefiningSet α C`. -/
@[simp, grind =] theorem mem_codeDefiningSet {F L : Type*} [CommSemiring F] [CommSemiring L]
    [Algebra F L] {n : ℕ} [NeZero n] {α : L} {C : LinearCode F (Fin n)} {i : ZMod n} : i ∈
    codeDefiningSet α C ↔ ∀ c ∈ C, ((codewordToPoly c).map (algebraMap F L)).eval (α ^ i.val) = 0
    := by
  classical
  simp [codeDefiningSet]
private lemma pow_val_injective_of_isPrimitiveRoot' {L : Type*} [Field L] {n : ℕ} [NeZero n] {α :
    L} (hα : IsPrimitiveRoot α n) : Function.Injective (fun z : ZMod n ↦ α ^ z.val) :=
  fun a b hab ↦ ZMod.val_injective n (hα.pow_inj a.val_lt b.val_lt hab)
private lemma isCoprime_X_sub_C_pow_val' {L : Type*} [Field L] {n : ℕ} [NeZero n] {α : L} (hα :
    IsPrimitiveRoot α n) {a b : ZMod n} (hab : a ≠ b) : IsCoprime (X - C (α ^ a.val)) (X - C (α ^
    b.val)) :=
  Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
    ((pow_val_injective_of_isPrimitiveRoot' hα).ne hab)))
private lemma X_pow_sub_one_eq_prod_linear_factors' {L : Type*} [Field L] {n : ℕ} [NeZero n] {α :
    L} (hα : IsPrimitiveRoot α n) : (X ^ n - 1 : L[X]) = ∏ z : ZMod n, (X - C (α ^ z.val)) := by
  have hmon : (∏ z : ZMod n, (X - C (α ^ z.val))).Monic := monic_prod_of_monic _ _ fun _ _ ↦
    monic_X_sub_C _
  have hdeg : (∏ z : ZMod n, (X - C (α ^ z.val))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp_rw [natDegree_X_sub_C]; simp
  obtain ⟨q, hq⟩ : (∏ z : ZMod n, (X - C (α ^ z.val))) ∣ (X ^ n - 1 : L[X]) := by
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_pow_val' hα hab) fun z _
      ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm,
      pow_mul, hα.pow_eq_one, one_pow, sub_self]
  have hXn0 : (X ^ n - 1 : L[X]) ≠ 0 := (monic_X_pow_sub_one' (R := L) n).ne_zero
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [← C_1, natDegree_X_pow_sub_C, natDegree_mul hmon.ne_zero (fun h ↦ hXn0 (by simpa [h] using
      hq)), hdeg] at hd; omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [(monic_X_pow_sub_one' (R := L) n).leadingCoeff, leadingCoeff_mul, hmon.leadingCoeff,
      one_mul] at hlc
    exact hlc.symm
  have hq1 : C (q.coeff 0) = (1 : L[X]) := by
    simpa [Polynomial.leadingCoeff, hq_deg] using congrArg C hq_lc
  rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hq1, mul_one]
/-- Factorization of any divisor `g ∣ X ^ n - 1` over `polyDefiningSet n α g`. -/
theorem eq_C_leadingCoeff_mul_prod_polyDefiningSet_of_dvd_X_pow_sub_one {L : Type*} [Field L] {n :
    ℕ} [NeZero n] {α : L} (hα : IsPrimitiveRoot α n) {g : L[X]} (hg : g ∣ X ^ n - 1) : g = C
    g.leadingCoeff * ∏ i ∈ polyDefiningSet n α g, (X - C (α ^ i.val)) := by
  classical
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg; rcases hg with ⟨h, hgh⟩
  have hh0 : h ≠ 0 := fun hh ↦ (monic_X_pow_sub_one' (R := L) n).ne_zero (by rw [hgh, hh, mul_zero])
  set P : L[X] := ∏ i ∈ polyDefiningSet n α g, (X - C (α ^ i.val))
  set Q : L[X] := ∏ i ∈ (polyDefiningSet n α g)ᶜ, (X - C (α ^ i.val))
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hP_dvd : P ∣ g := Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_pow_val'
    hα hab) fun i hi ↦ dvd_iff_isRoot.mpr (mem_polyDefiningSet.mp hi)
  have hQ_dvd : Q ∣ h := by
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_pow_val' hα hab) fun i
      hi ↦ dvd_iff_isRoot.mpr ?_
    have hgi : g.eval (α ^ i.val) ≠ 0 := by
      simpa only [Finset.mem_compl, mem_polyDefiningSet] using hi
    have hprod : (g * h).eval (α ^ i.val) = 0 := by
      rw [← hgh, eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one,
        one_pow, sub_self]
    rw [eval_mul] at hprod; exact (mul_eq_zero.mp hprod).resolve_left hgi
  have hP_deg : P.natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hP_dvd hg0
  have hQ_deg : Q.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hQ_dvd hh0
  have hPQ : P * Q = X ^ n - 1 := by
    rw [X_pow_sub_one_eq_prod_linear_factors' hα, ← Finset.prod_union disjoint_compl_right,
      Finset.union_compl]
  have hsum : P.natDegree + Q.natDegree = g.natDegree + h.natDegree := by
    rw [← natDegree_mul hP_monic.ne_zero hQ_monic.ne_zero, hPQ, hgh, natDegree_mul hg0 hh0]
  obtain ⟨r, hr⟩ := hP_dvd; have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hg0)
  have hr_deg : r.natDegree = 0 := by
    have hd := congrArg natDegree hr; rw [natDegree_mul hP_monic.ne_zero hr0] at hd; omega
  have hr_eq : r = C g.leadingCoeff := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]; congr 1; have hlc := congrArg leadingCoeff hr
    rw [leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at hlc
    rw [hlc, Polynomial.leadingCoeff, hr_deg]
  conv_lhs => rw [hr, hr_eq, mul_comm]
/-- For `g ∣ X ^ n - 1` and `IsPrimitiveRoot α n`, `g.natDegree = (polyDefiningSet n α g).card`. -/
theorem natDegree_eq_card_polyDefiningSet_of_dvd_X_pow_sub_one {L : Type*} [Field L] {n : ℕ}
    [NeZero n] {α : L} (hα : IsPrimitiveRoot α n) {g : L[X]} (hg : g ∣ X ^ n - 1) : g.natDegree =
    (polyDefiningSet n α g).card := by
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  conv_lhs => rw [eq_C_leadingCoeff_mul_prod_polyDefiningSet_of_dvd_X_pow_sub_one hα hg]
  rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hg0), natDegree_prod_of_monic _ _ fun _ _ ↦
    monic_X_sub_C _]
  simp_rw [natDegree_X_sub_C]; simp
/-- For `g ∣ X ^ n - 1`, `g ∣ f` iff `polyDefiningSet n α g ⊆ polyDefiningSet n α f`. -/
theorem dvd_iff_polyDefiningSet_subset_of_dvd_X_pow_sub_one {L : Type*} [Field L] {n : ℕ} [NeZero
    n] {α : L} (hα : IsPrimitiveRoot α n) {g : L[X]} (hg : g ∣ X ^ n - 1) (f : L[X]) : g ∣ f ↔
    polyDefiningSet n α g ⊆ polyDefiningSet n α f := by
  refine ⟨fun ⟨q, hq⟩ i hi ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_polyDefiningSet] at hi ⊢; rw [hq, eval_mul, hi, zero_mul]
  · have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
    rw [eq_C_leadingCoeff_mul_prod_polyDefiningSet_of_dvd_X_pow_sub_one hα hg, (isUnit_C.mpr
      (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg0))).mul_left_dvd]
    exact Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_pow_val' hα hab) fun i hi
      ↦ dvd_iff_isRoot.mpr (mem_polyDefiningSet.mp (hsub hi))
/-- Over `L / F`, for `g ∣ X ^ n - 1` in `F[X]`, `g ∣ f` iff their mapped defining sets nest. -/
theorem dvd_iff_polyDefiningSet_map_subset {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    [NeZero n] {α : L} (hα : IsPrimitiveRoot α n) {g : F[X]} (hg : g ∣ X ^ n - 1) (f : F[X]) : g ∣
    f ↔ polyDefiningSet n α (g.map (algebraMap F L)) ⊆ polyDefiningSet n α (f.map (algebraMap F L))
    := by
  have hgL : g.map (algebraMap F L) ∣ (X ^ n - 1 : L[X]) := by
    simpa using Polynomial.map_dvd (algebraMap F L) hg
  rw [← Polynomial.map_dvd_map' (algebraMap F L),
    dvd_iff_polyDefiningSet_subset_of_dvd_X_pow_sub_one hα hgL]
/-- The defining set of `cyclicCodeOfGenPoly n g` equals that of `g.map (algebraMap F L)`. -/
theorem codeDefiningSet_cyclicCodeOfGenPoly {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    [NeZero n] {α : L} (hα : IsPrimitiveRoot α n) {g : F[X]} (hg : g ∣ X ^ n - 1) : codeDefiningSet
    α (cyclicCodeOfGenPoly n g) = polyDefiningSet n α (g.map (algebraMap F L)) := by
  ext i; rw [mem_codeDefiningSet, mem_polyDefiningSet]
  refine ⟨fun hi ↦ ?_, fun hi c hc ↦ ?_⟩
  · rcases lt_or_eq_of_le (natDegree_le_of_dvd_X_pow_sub_one hg) with hlt | heq
    · have hc_mem : polyToCodeword n g ∈ cyclicCodeOfGenPoly n g :=
        polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
          ((Polynomial.degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr hlt)) dvd_rfl
      have hev := hi (polyToCodeword n g) hc_mem
      rwa [codewordToPoly_polyToCodeword_of_natDegree_lt hlt] at hev
    · have hgL : g.map (algebraMap F L) ∣ (X ^ n - 1 : L[X]) := by
        simpa using Polynomial.map_dvd (algebraMap F L) hg
      have hcard := natDegree_eq_card_polyDefiningSet_of_dvd_X_pow_sub_one hα hgL
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective, heq] at hcard
      have huniv : polyDefiningSet n α (g.map (algebraMap F L)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [ZMod.card] using hcard.symm)
      exact mem_polyDefiningSet.mp (huniv ▸ Finset.mem_univ i)
  · obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hc
    rw [hq, Polynomial.map_mul, eval_mul, hi, zero_mul]
/-- Characterization of membership in `cyclicCodeOfGenPoly n g` via `codeDefiningSet`. -/
theorem mem_cyclicCodeOfGenPoly_iff_codeDefiningSet_subset {F L : Type*} [Field F] [Field L]
    [Algebra F L] {n : ℕ} [NeZero n] {α : L} (hα : IsPrimitiveRoot α n) {g : F[X]} (hg : g ∣ X ^ n
    - 1) (c : Fin n → F) : c ∈ cyclicCodeOfGenPoly n g ↔ codeDefiningSet α (cyclicCodeOfGenPoly n
    g) ⊆ polyDefiningSet n α ((codewordToPoly c).map (algebraMap F L)) := by
  rw [mem_cyclicCodeOfGenPoly, codeDefiningSet_cyclicCodeOfGenPoly hα hg,
    dvd_iff_polyDefiningSet_map_subset hα hg]
end DefiningSet
/-! ### $q$-cyclotomic cosets modulo $n$ and defining-set scaling -/
section CyclotomicCosets
/-- The $q$-cyclotomic coset $C_q(a) = \{q^k a \pmod n \mid 0 \le k < n\}$ of `a : ZMod n`. -/
@[expose, nolint defsWithUnderscore]
def cyclotomicCoset (q : ℕ) {n : ℕ} (a : ZMod n) : Finset (ZMod n) :=
  (Finset.range n).image fun k ↦ (q : ZMod n) ^ k * a
/-- Defining equation for `cyclotomicCoset`. -/
theorem cyclotomicCoset_def (q : ℕ) {n : ℕ} (a : ZMod n) : cyclotomicCoset q a =
    (Finset.range n).image fun k ↦ (q : ZMod n) ^ k * a := rfl
/-- Membership in `cyclotomicCoset q a`. -/
@[simp, grind =] theorem mem_cyclotomicCoset {q n : ℕ} {a b : ZMod n} : b ∈
    cyclotomicCoset q a ↔ ∃ k < n, (q : ZMod n) ^ k * a = b := by simp [cyclotomicCoset]
/-- Every `a : ZMod n` belongs to its own $q$-cyclotomic coset `cyclotomicCoset q a`. -/
theorem self_mem_cyclotomicCoset (q : ℕ) {n : ℕ} [NeZero n] (a : ZMod n) : a ∈
    cyclotomicCoset q a := mem_cyclotomicCoset.mpr ⟨0, NeZero.pos n, by simp⟩
/-- Every power `(q : ZMod n) ^ k * a` (`k : ℕ`) belongs to `cyclotomicCoset q a`. -/
theorem pow_mul_mem_cyclotomicCoset (q : ℕ) {n : ℕ} [NeZero n] (a : ZMod n) (k : ℕ) : (q : ZMod n)
    ^ k * a ∈ cyclotomicCoset q a := by
  induction k with
  | zero => simpa using self_mem_cyclotomicCoset q a
  | succ k ih =>
    obtain ⟨m, hm, hma⟩ := mem_cyclotomicCoset.mp ih; by_cases hmn : m + 1 < n
    · exact mem_cyclotomicCoset.mpr ⟨m + 1, hmn, by
        rw [pow_succ', mul_assoc, hma, pow_succ', mul_assoc]⟩
    · have hmeq : m + 1 = n := by omega
      have hlt : Fintype.card (ZMod n) < (Finset.range (n + 1)).card := by
        rw [ZMod.card, Finset.card_range]; exact Nat.lt_succ_self n
      obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (f :=
        fun t : ℕ ↦ (q : ZMod n) ^ t * a) (fun _ _ ↦ Finset.mem_univ _)
      wlog hlt_ij : i < j generalizing i j
      · exact this j hj i hi hij.symm heq.symm (lt_of_le_of_ne (Nat.not_lt.mp hlt_ij) hij.symm)
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hstep : (q : ZMod n) ^ (m + 1) * a = (q : ZMod n) ^ (n - (j - i)) * a := by
        have hsplit : m + 1 = (n - j) + j := by omega
        have hsplit2 : n - (j - i) = (n - j) + i := by omega
        rw [hsplit, hsplit2, pow_add, pow_add, mul_assoc, mul_assoc, heq]
      have hkm : (q : ZMod n) ^ (k + 1) * a = (q : ZMod n) ^ (m + 1) * a := by
        rw [pow_succ', mul_assoc, ← hma, ← mul_assoc, ← pow_succ']
      rw [hkm, hstep]
      exact mem_cyclotomicCoset.mpr ⟨n - (j - i), by omega, rfl⟩
/-- `b ∈ cyclotomicCoset q a` if and only if `b = (q : ZMod n) ^ k * a` for some `k : ℕ`. -/
theorem mem_cyclotomicCoset_iff_exists_pow {q n : ℕ} [NeZero n] {a b : ZMod n} : b ∈
    cyclotomicCoset q a ↔ ∃ k : ℕ, (q : ZMod n) ^ k * a = b :=
  ⟨fun h ↦ let ⟨k, _, hk⟩ := mem_cyclotomicCoset.mp h; ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ hk ▸
    pow_mul_mem_cyclotomicCoset q a k⟩
/-- Image-over-`range r` formula for `cyclotomicCoset q a` when `(q : ZMod n) ^ r = 1`. -/
theorem cyclotomicCoset_eq_image_range {q n r : ℕ} [NeZero n] (hr0 : 0 < r)
    (hr : (q : ZMod n) ^ r = 1) (a : ZMod n) :
    cyclotomicCoset q a = (Finset.range r).image fun k ↦ (q : ZMod n) ^ k * a := by
  ext x; rw [mem_cyclotomicCoset_iff_exists_pow, Finset.mem_image]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k % r, Finset.mem_range.mpr (Nat.mod_lt k hr0), ?_⟩,
    fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  rw [← hk]; conv_rhs => rw [← Nat.mod_add_div k r, pow_add, pow_mul, hr, one_pow, mul_one]
/-- A subset `S : Finset (ZMod n)` is a union of $q$-cyclotomic cosets modulo $n$. -/
@[expose, nolint defsWithUnderscore]
def IsUnionOfCyclotomicCosets (q : ℕ) {n : ℕ} (S : Finset (ZMod n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ cyclotomicCoset q a, b ∈ S
/-- Defining equation for `IsUnionOfCyclotomicCosets`. -/
theorem isUnionOfCyclotomicCosets_def (q : ℕ) {n : ℕ} (S : Finset (ZMod n)) :
    IsUnionOfCyclotomicCosets q S ↔ ∀ a ∈ S, ∀ b ∈ cyclotomicCoset q a, b ∈ S := Iff.rfl
/-- Subset formulation of `IsUnionOfCyclotomicCosets`. -/
theorem isUnionOfCyclotomicCosets_iff_subset {q n : ℕ} {S : Finset (ZMod n)} :
    IsUnionOfCyclotomicCosets q S ↔ ∀ a ∈ S, cyclotomicCoset q a ⊆ S := Iff.rfl
/-- `S` is a union of $q$-cyclotomic cosets iff `S` is closed under `((q : ZMod n) * ·)`. -/
theorem isUnionOfCyclotomicCosets_iff_forall_mul_mem {q n : ℕ} [NeZero n] {S : Finset (ZMod n)} :
    IsUnionOfCyclotomicCosets q S ↔ ∀ a ∈ S, (q : ZMod n) * a ∈ S := by
  refine ⟨fun h a ha ↦ h a ha ((q : ZMod n) * a)
    (by simpa using pow_mul_mem_cyclotomicCoset q a 1), fun h ↦ ?_⟩
  have hpow : ∀ k : ℕ, ∀ a ∈ S, (q : ZMod n) ^ k * a ∈ S := fun k ↦ by
    induction k with
    | zero => intro a ha; simpa using ha
    | succ k ih => intro a ha; rw [pow_succ', mul_assoc]; exact h _ (ih a ha)
  intro a ha b hb; obtain ⟨k, rfl⟩ := mem_cyclotomicCoset_iff_exists_pow.mp hb; exact hpow k a ha
/-- When `Nat.Coprime q n` and `IsUnionOfCyclotomicCosets q S`, `(q : ZMod n) ^ j • S = S`. -/
theorem image_q_pow_mul_eq_self {q n : ℕ} [NeZero n] (hq : Nat.Coprime q n) {S : Finset (ZMod n)}
    (hS : IsUnionOfCyclotomicCosets q S) (j : ℕ) : S.image (fun x ↦ (q : ZMod n) ^ j * x) = S := by
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime q hq
  have hinj : Function.Injective (fun x : ZMod n ↦ (q : ZMod n) ^ j * x) := fun x y hxy ↦
    Units.mul_right_inj (u ^ j) |>.mp (by simpa [u] using hxy)
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (Finset.card_image_of_injective S hinj).ge
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  exact hS a ha _ (pow_mul_mem_cyclotomicCoset q a j)
private lemma isUnionOfCyclotomicCosets_compl {q n : ℕ} [NeZero n] (hq : Nat.Coprime q n) {S :
    Finset (ZMod n)} (hS : IsUnionOfCyclotomicCosets q S) : IsUnionOfCyclotomicCosets q Sᶜ := by
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime q hq
  have hu : (u : ZMod n) = (q : ZMod n) := ZMod.coe_unitOfCoprime q hq
  have himg := image_q_pow_mul_eq_self hq hS 1; simp only [pow_one] at himg
  rw [isUnionOfCyclotomicCosets_iff_forall_mul_mem]
  intro a ha; rw [Finset.mem_compl] at ha ⊢; intro hqa; rw [← himg, Finset.mem_image] at hqa
  obtain ⟨b, hb, hba⟩ := hqa; rw [← hu] at hba; exact ha (Units.mul_right_inj u |>.mp hba ▸ hb)
/-- When `Nat.Coprime q n`, `Sᶜ` is a union of $q$-cyclotomic cosets if and only if `S` is. -/
theorem isUnionOfCyclotomicCosets_compl_iff {q n : ℕ} [NeZero n] (hq : Nat.Coprime q n) {S : Finset
    (ZMod n)} : IsUnionOfCyclotomicCosets q Sᶜ ↔ IsUnionOfCyclotomicCosets q S :=
  ⟨fun h ↦ by simpa using isUnionOfCyclotomicCosets_compl hq h, isUnionOfCyclotomicCosets_compl hq⟩
/-- For coprime `q` and `a.val`, `(cyclotomicCoset q a).card = orderOf (q : ZMod n)`. -/
theorem card_cyclotomicCoset_eq_orderOf {q n : ℕ} [NeZero n] (hq : Nat.Coprime q n) {a : ZMod n}
    (ha : Nat.Coprime a.val n) : (cyclotomicCoset q a).card = orderOf (q : ZMod n) := by
  let ua : (ZMod n)ˣ := ZMod.unitOfCoprime a.val ha
  have hua : (ua : ZMod n) = a := (ZMod.coe_unitOfCoprime a.val ha).trans (ZMod.natCast_zmod_val a)
  let uq : (ZMod n)ˣ := ZMod.unitOfCoprime q hq
  have huq : (uq : ZMod n) = (q : ZMod n) := ZMod.coe_unitOfCoprime q hq
  have hord_pos : 0 < orderOf (q : ZMod n) := by rw [← huq, orderOf_units]; exact orderOf_pos uq
  have hcoset_eq : cyclotomicCoset q a = (Finset.range (orderOf (q : ZMod n))).image fun k ↦ (q :
    ZMod n) ^ k * a := by
    ext b; rw [mem_cyclotomicCoset_iff_exists_pow, Finset.mem_image]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k % orderOf (q : ZMod n), Finset.mem_range.mpr (Nat.mod_lt k hord_pos),
      by rw [pow_mod_orderOf, hk]⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  rw [hcoset_eq, Finset.card_image_of_injOn, Finset.card_range]; intro i hi j hj hij
  have hpow : (q : ZMod n) ^ i = (q : ZMod n) ^ j := Units.mul_left_inj ua |>.mp (by simpa [hua]
    using hij)
  exact pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hpow
/-- Unit version of `card_cyclotomicCoset_eq_orderOf`. -/
theorem card_cyclotomicCoset_eq_orderOf_unitOfCoprime {q n : ℕ} [NeZero n] (hq : Nat.Coprime q n)
    {a : ZMod n} (ha : Nat.Coprime a.val n) : (cyclotomicCoset q a).card = orderOf
    (ZMod.unitOfCoprime q hq) := by
  rw [card_cyclotomicCoset_eq_orderOf hq ha, ← orderOf_units, ZMod.coe_unitOfCoprime]
/-- If `(n : F) ≠ 0` in a finite field `F`, then `Nat.Coprime (Fintype.card F) n`. -/
theorem coprime_card_of_natCast_ne_zero {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : (n : F) ≠
    0) : Nat.Coprime (Fintype.card F) n := by
  let p := ringChar F; rcases FiniteField.card F p with ⟨k, hp, hcard⟩
  have : CharP F p := ringChar.charP F; rw [hcard]
  exact (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hn ((CharP.cast_eq_zero_iff F p n).mpr
    hdvd)).pow_left _
/-- An element `x : L` lies in `Set.range (algebraMap F L)` iff `x ^ Fintype.card F = x`. -/
theorem mem_range_algebraMap_iff_pow_card_eq_self {F L : Type*} [Field F] [Fintype F] [Field L]
    [Algebra F L] {x : L} : x ∈ Set.range (algebraMap F L) ↔ x ^ Fintype.card F = x := by
  classical
  refine ⟨fun ⟨a, ha⟩ ↦ by rw [← ha, ← map_pow, FiniteField.pow_card], fun hx ↦ ?_⟩
  let S : Finset L := Finset.univ.image (algebraMap F L)
  have hS_card : S.card = Fintype.card F := by
    rw [Finset.card_image_of_injective _ (algebraMap F L).injective, Finset.card_univ]
  let P : L[X] := X ^ Fintype.card F - X; have hcard_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hP_deg : P.natDegree = Fintype.card F := by
    dsimp [P]; rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X, natDegree_X_pow]; exact hcard_gt
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hP_deg; omega
  have hS_roots : ∀ y ∈ S, y ∈ P.roots.toFinset := fun y hy ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
    dsimp [P]; rw [eval_sub, eval_pow, eval_X, ← map_pow, FiniteField.pow_card, sub_self]
  have hx_root : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
    dsimp [P]; rw [eval_sub, eval_pow, eval_X, hx, sub_self]
  have hxS : x ∈ S := by
    by_contra hnot
    have hsub : insert x S ⊆ P.roots.toFinset := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hyS; exacts [hx_root, hS_roots y hyS]
    have hle1 : (insert x S).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    have hle2 : P.roots.toFinset.card ≤ P.natDegree := (Multiset.toFinset_card_le P.roots).trans
      (Polynomial.card_roots' P)
    rw [Finset.card_insert_of_notMem hnot, hS_card] at hle1; rw [hP_deg] at hle2
    exact Nat.not_succ_le_self (Fintype.card F) (hle1.trans hle2)
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxS; exact ⟨a, ha⟩
/-- Frobenius identity `(f.map (algebraMap F L)).eval (x ^ q) = ((f.map ...).eval x) ^ q`. -/
theorem eval_map_pow_card {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] (f : F[X]) (x
    : L) : (f.map (algebraMap F L)).eval (x ^ Fintype.card F) = ((f.map (algebraMap F L)).eval x) ^
    Fintype.card F := by
  let p := ringChar F; rcases FiniteField.card F p with ⟨k, hp, hcard⟩; have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := ringChar.charP F
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p; rw [hcard]
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, eval_add, eval_add, ih₁, ih₂, add_pow_char_pow]
  | monomial m a =>
    rw [Polynomial.map_monomial, eval_monomial, eval_monomial, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (p ^ (k : ℕ)) m, ← hcard, ← map_pow, FiniteField.pow_card]
private lemma pow_val_natCast_eq_pow_of_pow_eq_one {L : Type*} [Monoid L] {n : ℕ} {α :
    L} (hα : α ^ n = 1) (m : ℕ) : α ^ (m : ZMod n).val = α ^ m := by
  rw [ZMod.val_natCast]
  conv_rhs =>
    rw [show m = m % n + n * (m / n) from (Nat.mod_add_div m n).symm, pow_add, pow_mul, hα,
      one_pow, mul_one]
/-- The defining set of `f.map (algebraMap F L)` is a union of `|F|`-cyclotomic cosets. -/
theorem isUnionOfCyclotomicCosets_polyDefiningSet_map {F L : Type*} [Field F] [Fintype F] [Field L]
    [Algebra F L] {n : ℕ} [NeZero n] {α : L} (hα : α ^ n = 1) (f : F[X]) :
    IsUnionOfCyclotomicCosets (Fintype.card F) (polyDefiningSet n α (f.map (algebraMap F L))) := by
  rw [isUnionOfCyclotomicCosets_iff_forall_mul_mem]; intro a ha; rw [mem_polyDefiningSet] at ha ⊢
  have hcast : ((a.val * Fintype.card F : ℕ) : ZMod n) = (Fintype.card F : ZMod n) * a := by
    push_cast; rw [ZMod.natCast_zmod_val, mul_comm]
  rw [← hcast, pow_val_natCast_eq_pow_of_pow_eq_one hα, pow_mul, eval_map_pow_card, ha, zero_pow
    Fintype.card_ne_zero]
/-- The defining set `codeDefiningSet α C` is a union of `|F|`-cyclotomic cosets. -/
theorem isUnionOfCyclotomicCosets_codeDefiningSet {F L : Type*} [Field F] [Fintype F] [Field L]
    [Algebra F L] {n : ℕ} [NeZero n] {α : L} (hα : α ^ n = 1) (C : LinearCode F (Fin n)) :
    IsUnionOfCyclotomicCosets (Fintype.card F) (codeDefiningSet α C) := by
  rw [isUnionOfCyclotomicCosets_iff_forall_mul_mem]
  intro a ha; rw [mem_codeDefiningSet] at ha ⊢; intro c hc
  have h := isUnionOfCyclotomicCosets_polyDefiningSet_map hα (codewordToPoly c)
  rw [isUnionOfCyclotomicCosets_iff_forall_mul_mem] at h
  exact mem_polyDefiningSet.mp (h a (mem_polyDefiningSet.mpr (ha c hc)))
/-- Root scaling: if `β ^ m.val = α` with `m.val` coprime to `n`, `D_β(C) = m • D_α(C)`. -/
theorem codeDefiningSet_of_pow_eq {F L : Type*} [CommSemiring F] [CommSemiring L] [Algebra F L] {n
    : ℕ} [NeZero n] {α β : L} (hβ : β ^ n = 1) {m : ZMod n} (hm : Nat.Coprime m.val n) (hβα : β ^
    m.val = α) (C : LinearCode F (Fin n)) : codeDefiningSet β C = (codeDefiningSet α C).image (m *
    ·) := by
  let um : (ZMod n)ˣ := ZMod.unitOfCoprime m.val hm
  have hum : (um : ZMod n) = m := (ZMod.coe_unitOfCoprime m.val hm).trans (ZMod.natCast_zmod_val m)
  have hpow : ∀ i : ZMod n, β ^ (m * i).val = α ^ i.val := fun i ↦ by
    have hcast : ((m.val * i.val : ℕ) : ZMod n) = m * i := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [← hcast, pow_val_natCast_eq_pow_of_pow_eq_one hβ, pow_mul, hβα]
  ext j; rw [mem_codeDefiningSet, Finset.mem_image]
  refine ⟨fun hj ↦ ⟨(↑um⁻¹ : ZMod n) * j, mem_codeDefiningSet.mpr fun c hc ↦ ?_, ?_⟩, ?_⟩
  · rw [← hpow, ← hum, ← mul_assoc, Units.mul_inv, one_mul]; exact hj c hc
  · rw [← hum, ← mul_assoc, Units.mul_inv, one_mul]
  · rintro ⟨i, hi, rfl⟩ c hc; rw [hpow]; exact mem_codeDefiningSet.mp hi c hc
/-- Scaling of defining sets under $\beta^{a q^j} = \alpha$. -/
theorem codeDefiningSet_of_pow_mul_q_pow_eq {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra
    F L] {n : ℕ} [NeZero n] (hq : Nat.Coprime (Fintype.card F) n) {α β : L} (hβ : β ^ n = 1) {a :
    ZMod n} (ha : Nat.Coprime a.val n) (j : ℕ) (hβα : β ^ (a.val * (Fintype.card F) ^ j) = α) (C :
    LinearCode F (Fin n)) : codeDefiningSet β C = (codeDefiningSet α C).image (a * ·) := by
  let q := Fintype.card F; let m : ZMod n := ((a.val * q ^ j : ℕ) : ZMod n)
  have hm_eq : m = a * (q : ZMod n) ^ j := by dsimp [m]; push_cast; rw [ZMod.natCast_zmod_val]
  have hβm : β ^ m.val = α := by rw [pow_val_natCast_eq_pow_of_pow_eq_one hβ, hβα]
  have hm_cop : Nat.Coprime m.val n := by
    rw [ZMod.val_natCast, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact ha.mul_left (hq.pow_left j)
  have hαn : α ^ n = 1 := by rw [← hβm, ← pow_mul, mul_comm, pow_mul, hβ, one_pow]
  rw [codeDefiningSet_of_pow_eq hβ hm_cop hβm C]
  have hcomp : (codeDefiningSet α C).image (m * ·) = ((codeDefiningSet α C).image (fun x ↦ (q :
    ZMod n) ^ j * x)).image (a * ·) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    dsimp; rw [hm_eq, mul_comm a ((q : ZMod n) ^ j), mul_assoc, mul_left_comm]
  rw [hcomp, image_q_pow_mul_eq_self hq (isUnionOfCyclotomicCosets_codeDefiningSet hαn C) j]
end CyclotomicCosets
/-! ### Discrete Fourier transform (Mattson–Solomon polynomial) -/
noncomputable section DiscreteFourierTransform
/-- The discrete Fourier transform (Mattson–Solomon polynomial). -/
@[expose, nolint defsWithUnderscore]
def dftPoly {L : Type*} [CommSemiring L] (n : ℕ) (α : L) (f : L[X]) : L[X] :=
  ∑ j ∈ Finset.range n, Polynomial.monomial j (f.eval (α ^ j))
/-- Defining equation for `dftPoly`. -/
theorem dftPoly_def {L : Type*} [CommSemiring L] (n : ℕ) (α : L) (f : L[X]) : dftPoly n α f = ∑ j ∈
    Finset.range n, Polynomial.monomial j (f.eval (α ^ j)) := rfl
/-- Coefficient of `dftPoly n α f` at index `j`. -/
@[simp, grind =] theorem coeff_dftPoly {L : Type*} [CommSemiring L] (n : ℕ) (α : L) (f : L[X]) (j :
    ℕ) : (dftPoly n α f).coeff j = if j < n then f.eval (α ^ j) else 0 := by
  classical
  rw [dftPoly_def]
  change (Polynomial.lcoeff L j) (∑ k ∈ Finset.range n, Polynomial.monomial k (f.eval (α ^ k))) = _
  rw [map_sum]; simp only [Polynomial.lcoeff_apply, coeff_monomial]; split_ifs with hj
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hm ↦ absurd (Finset.mem_range.mpr hj) hm)]; simp
  · exact Finset.sum_eq_zero fun k hk ↦ by
      have hkj : k ≠ j := fun h ↦ hj (h ▸ Finset.mem_range.mp hk); simp [hkj]
/-- When `n ≠ 0`, `dftPoly n α f` has `natDegree < n`. -/
theorem natDegree_dftPoly_lt {L : Type*} [CommSemiring L] {n : ℕ} [NeZero n] (α : L) (f : L[X]) :
    (dftPoly n α f).natDegree < n := by
  by_cases h0 : dftPoly n α f = 0
  · rw [h0, natDegree_zero]; exact NeZero.pos n
  · refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]; intro k hk; rw [coeff_dftPoly]
    simp [Nat.not_lt.mpr hk]
/-- `dftPoly n α 0 = 0`. -/
@[simp] theorem dftPoly_zero {L : Type*} [CommSemiring L] (n : ℕ) (α : L) : dftPoly n α (0 : L[X])
    = 0 := by ext j; simp [coeff_dftPoly]
/-- When `α ^ n = 1`, `dftPoly n α (polyModXn n f) = dftPoly n α f`. -/
@[simp, grind =] theorem dftPoly_polyModXn {L : Type*} [CommRing L] {n : ℕ} [NeZero n] {α : L} (hα
    : α ^ n = 1) (f : L[X]) : dftPoly n α (polyModXn n f) = dftPoly n α f := by
  ext j; rw [coeff_dftPoly, coeff_dftPoly]; split_ifs with hj
  · have hpow : (α ^ j) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hα, one_pow]
    exact eval_polyModXn_of_pow_eq_one hpow f
  · rfl
/-- The inverse discrete Fourier transform. -/
@[expose, nolint defsWithUnderscore]
def idftPoly {L : Type*} [DivisionRing L] (n : ℕ) (α : L) (g : L[X]) : L[X] :=
  (n : L)⁻¹ • ∑ i ∈ Finset.range n, Polynomial.monomial i (g.eval (α⁻¹ ^ i))
/-- Defining equation for `idftPoly`. -/
theorem idftPoly_def {L : Type*} [DivisionRing L] (n : ℕ) (α : L) (g : L[X]) : idftPoly
    n α g = (n : L)⁻¹ • ∑ i ∈ Finset.range n, Polynomial.monomial i (g.eval (α⁻¹ ^ i)) := rfl
private lemma idftPoly_eq_smul_dftPoly_inv {L : Type*} [Field L] (n : ℕ) (α : L) (g :
    L[X]) : idftPoly n α g = (n : L)⁻¹ • dftPoly n α⁻¹ g := rfl
/-- Coefficient of `idftPoly n α g` at index `i`. -/
@[simp, grind =] theorem coeff_idftPoly {L : Type*} [Field L] (n : ℕ) (α : L) (g : L[X])
    (i : ℕ) : (idftPoly n α g).coeff i = if i < n then (n : L)⁻¹ * g.eval (α⁻¹ ^ i) else 0 := by
  rw [idftPoly_eq_smul_dftPoly_inv]
  change (Polynomial.lcoeff L i) ((n : L)⁻¹ • dftPoly n α⁻¹ g) = _
  rw [map_smul, Polynomial.lcoeff_apply, coeff_dftPoly, smul_eq_mul]
  split_ifs <;> simp
/-- `idftPoly n α g` has `natDegree < n`. -/
theorem natDegree_idftPoly_lt {L : Type*} [Field L] {n : ℕ} [NeZero n] (α : L) (g : L[X]) :
    (idftPoly n α g).natDegree < n :=
  (Polynomial.natDegree_smul_le _ _).trans_lt (natDegree_dftPoly_lt α⁻¹ g)
/-- Coordinatewise (Hadamard) product `(g₁ ⋆ g₂)(X) = ∑_{j=0}^{n-1} (g₁[j] · g₂[j]) X^j`. -/
@[expose, nolint defsWithUnderscore]
def hadamardMul {R : Type*} [Semiring R] (n : ℕ) (g₁ g₂ : R[X]) : R[X] :=
  ∑ j ∈ Finset.range n, Polynomial.monomial j (g₁.coeff j * g₂.coeff j)
/-- Defining equation for `hadamardMul`. -/
theorem hadamardMul_def {R : Type*} [Semiring R] (n : ℕ) (g₁ g₂ : R[X]) : hadamardMul n g₁ g₂ = ∑ j
    ∈ Finset.range n, Polynomial.monomial j (g₁.coeff j * g₂.coeff j) := rfl
/-- Coefficient of `hadamardMul n g₁ g₂` at index `j`. -/
@[simp, grind =] theorem coeff_hadamardMul {R : Type*} [Semiring R] (n : ℕ) (g₁ g₂ : R[X]) (j : ℕ)
    : (hadamardMul n g₁ g₂).coeff j = if j < n then g₁.coeff j * g₂.coeff j else 0 := by
  classical
  rw [hadamardMul_def]
  change (Polynomial.lcoeff R j) (∑ k ∈ Finset.range n, Polynomial.monomial k (g₁.coeff k *
    g₂.coeff k)) = _
  rw [map_sum]; simp only [Polynomial.lcoeff_apply, coeff_monomial]; split_ifs with hj
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hm ↦ absurd (Finset.mem_range.mpr hj) hm)]; simp
  · exact Finset.sum_eq_zero fun k hk ↦ by
      have hkj : k ≠ j := fun h ↦ hj (h ▸ Finset.mem_range.mp hk); simp [hkj]
/-- `dftPoly n α` maps polynomial multiplication to `hadamardMul n`. -/
theorem dftPoly_mul {L : Type*} [CommSemiring L] (n : ℕ) (α : L) (f₁ f₂ : L[X]) : dftPoly n α (f₁ *
    f₂) = hadamardMul n (dftPoly n α f₁) (dftPoly n α f₂) := by
  ext j; rw [coeff_dftPoly, coeff_hadamardMul]; split_ifs with hj
  · rw [coeff_dftPoly, coeff_dftPoly]; simp [hj, eval_mul]
  · rfl
/-- When `α ^ n = 1`, `dftPoly n α` maps multiplication mod `X ^ n - 1` to `hadamardMul n`. -/
theorem dftPoly_polyModXn_mul {L : Type*} [CommRing L] {n : ℕ} [NeZero n] {α : L} (hα : α ^ n = 1)
    (f₁ f₂ : L[X]) : dftPoly n α (polyModXn n (f₁ * f₂)) = hadamardMul n (dftPoly n α f₁) (dftPoly
    n α f₂) := by
  rw [dftPoly_polyModXn hα, dftPoly_mul]
private lemma sum_range_pow_eq_ite' {L : Type*} [Field L] [DecidableEq L] {n : ℕ} {w : L} (hw : w ^
    n = 1) : ∑ k ∈ Finset.range n, w ^ k = if w = 1 then (n : L) else 0 := by
  split_ifs with h1
  · simp [h1]
  · have hmul := geom_sum_mul w n; rw [hw, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h1)
private lemma eval_dftPoly {L : Type*} [CommSemiring L] (n : ℕ) (α : L) (f : L[X]) (x : L) :
    (dftPoly n α f).eval x = ∑ j ∈ Finset.range n, f.eval (α ^ j) * x ^ j := by
  classical
  rw [dftPoly_def]
  refine Finset.induction_on (Finset.range n) (by simp) fun j s hj ih ↦ ?_
  rw [Finset.sum_insert hj, eval_add, eval_monomial, ih, Finset.sum_insert hj]
/-- **Fourier inversion** (`idftPoly ∘ dftPoly = polyModXn`). -/
theorem idftPoly_dftPoly_eq_polyModXn {L : Type*} [Field L] {n : ℕ} [NeZero n] (hn : (n : L) ≠ 0)
    {α : L} (hα : IsPrimitiveRoot α n) (f : L[X]) : idftPoly n α (dftPoly n α f) = polyModXn n f :=
    by
  classical
  rw [← dftPoly_polyModXn hα.pow_eq_one f]; set p := polyModXn n f
  have hp_deg : p.natDegree < n := natDegree_polyModXn_lt f
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have hpow1 : ∀ k : ℕ, (α ^ k) ^ n = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
  ext i; rw [coeff_idftPoly]; split_ifs with hi
  · rw [eval_dftPoly]
    have hexp : ∀ j ∈ Finset.range n, p.eval (α ^ j) * (α⁻¹ ^ i) ^ j = ∑ k ∈ Finset.range n,
      p.coeff k * (α ^ k * (α ^ i)⁻¹) ^ j := fun j _ ↦ by
      rw [Polynomial.eval_eq_sum_range' hp_deg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc]; congr 1
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j k, inv_pow, inv_pow, ← pow_mul, ← pow_mul,
        mul_comm i j]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have horth : ∀ k ∈ Finset.range n, ∑ j ∈ Finset.range n, (α ^ k * (α ^ i)⁻¹) ^ j = if k = i
      then (n : L) else 0 := fun k hk ↦ by
        have hwn : (α ^ k * (α ^ i)⁻¹) ^ n = 1 := by
          rw [mul_pow, inv_pow, hpow1 k, hpow1 i, inv_one, mul_one]
        have hiff : α ^ k * (α ^ i)⁻¹ = 1 ↔ k = i := by
          rw [mul_inv_eq_one₀ (pow_ne_zero i hα0)]
          exact ⟨hα.pow_inj (Finset.mem_range.mp hk) hi, fun h ↦ h ▸ rfl⟩
        rw [sum_range_pow_eq_ite' hwn]; simp only [hiff]
    rw [show ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, p.coeff k * (α ^ k * (α ^ i)⁻¹) ^ j = ∑ k
      ∈ Finset.range n, p.coeff k * (if k = i then (n : L) else 0) from Finset.sum_congr rfl fun k
      hk ↦ by rw [← Finset.mul_sum, horth k hk]]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (fun hm ↦ absurd (Finset.mem_range.mpr
      hi) hm)]
    simp [mul_comm (p.coeff i) (n : L), ← mul_assoc, inv_mul_cancel₀ hn]
  · exact (coeff_eq_zero_of_natDegree_lt (hp_deg.trans_le (Nat.not_lt.mp hi))).symm
/-- **Fourier inversion** when `natDegree < n`: `idftPoly n α (dftPoly n α f) = f`. -/
@[simp, grind =] theorem idftPoly_dftPoly {L : Type*} [Field L] {n : ℕ} [NeZero n] (hn : (n : L) ≠
    0) {α : L} (hα : IsPrimitiveRoot α n) {f : L[X]} (hf : f.natDegree < n) : idftPoly n α (dftPoly
    n α f) = f := by
  rw [idftPoly_dftPoly_eq_polyModXn hn hα, polyModXn_eq_self_of_natDegree_lt hf]
/-- **Inverse Fourier inversion** (`dftPoly ∘ idftPoly = polyModXn`). -/
theorem dftPoly_idftPoly_eq_polyModXn {L : Type*} [Field L] {n : ℕ} [NeZero n] (hn : (n : L) ≠ 0)
    {α : L} (hα : IsPrimitiveRoot α n) (g : L[X]) : dftPoly n α (idftPoly n α g) = polyModXn n g :=
    by
  have hlin : ∀ c : L, ∀ p : L[X], dftPoly n α (c • p) = c • dftPoly n α p := fun c p ↦ by
    ext j
    rw [coeff_dftPoly]
    change _ = (Polynomial.lcoeff L j) (c • dftPoly n α p)
    rw [map_smul, Polynomial.lcoeff_apply, coeff_dftPoly, smul_eq_mul]
    split_ifs <;> simp
  have hinv := idftPoly_dftPoly_eq_polyModXn hn hα.inv g
  rw [idftPoly_eq_smul_dftPoly_inv, inv_inv] at hinv; rw [idftPoly_eq_smul_dftPoly_inv, hlin, hinv]
/-- **Inverse Fourier inversion** when `natDegree < n`: `dftPoly n α (idftPoly n α g) = g`. -/
@[simp, grind =] theorem dftPoly_idftPoly {L : Type*} [Field L] {n : ℕ} [NeZero n] (hn : (n : L) ≠
    0) {α : L} (hα : IsPrimitiveRoot α n) {g : L[X]} (hg : g.natDegree < n) : dftPoly n α (idftPoly
    n α g) = g := by
  rw [dftPoly_idftPoly_eq_polyModXn hn hα, polyModXn_eq_self_of_natDegree_lt hg]
/-- `idftPoly n α` intertwines `hadamardMul n` with multiplication modulo `X ^ n - 1`. -/
theorem idftPoly_hadamardMul {L : Type*} [Field L] {n : ℕ} [NeZero n] (hn : (n : L) ≠ 0) {α : L}
    (hα : IsPrimitiveRoot α n) {g₁ g₂ : L[X]} (hg₁ : g₁.natDegree < n) (hg₂ : g₂.natDegree < n) :
    idftPoly n α (hadamardMul n g₁ g₂) = polyModXn n (idftPoly n α g₁ * idftPoly n α g₂) := by
  conv_lhs => rw [← dftPoly_idftPoly hn hα hg₁, ← dftPoly_idftPoly hn hα hg₂, ←
    dftPoly_polyModXn_mul hα.pow_eq_one]
  exact idftPoly_dftPoly hn hα (natDegree_polyModXn_lt _)
/-- The support of `dftPoly n α f` in `ZMod n` consists of all `i` with `f.eval (α ^ i.val) ≠ 0`. -/
theorem polySupportZMod_dftPoly {L : Type*} [CommSemiring L] [DecidableEq L] (n : ℕ) [NeZero n] (α
    : L) (f : L[X]) : polySupportZMod n (dftPoly n α f) = Finset.univ.filter fun i : ZMod n ↦
    f.eval (α ^ i.val) ≠ 0 := by
  ext i; simp [coeff_dftPoly, i.val_lt]
/-- The complement of `polySupportZMod n (dftPoly n α f)` is `polyDefiningSet n α f`. -/
@[simp, grind =] theorem compl_polySupportZMod_dftPoly_eq_polyDefiningSet {L : Type*} [CommSemiring
    L] (n : ℕ) [NeZero n] (α : L) (f : L[X]) : (polySupportZMod n (dftPoly n α f))ᶜ =
    polyDefiningSet n α f := by
  ext i; simp [coeff_dftPoly, i.val_lt]
/-- The complement of `polyDefiningSet n α f` is `polySupportZMod n (dftPoly n α f)`. -/
@[simp, grind =] theorem compl_polyDefiningSet_eq_polySupportZMod_dftPoly {L : Type*} [CommSemiring
    L] (n : ℕ) [NeZero n] (α : L) (f : L[X]) : (polyDefiningSet n α f)ᶜ = polySupportZMod n
    (dftPoly n α f) := by
  rw [← compl_polySupportZMod_dftPoly_eq_polyDefiningSet, compl_compl]
/-- Support of `f` (`f.natDegree < n`) via nonvanishing of `dftPoly n α f` at `α⁻¹ ^ i.val`. -/
theorem polySupportZMod_eq_of_idftPoly {L : Type*} [Field L] [DecidableEq L] {n : ℕ} [NeZero n] (hn
    : (n : L) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n) {f : L[X]} (hf : f.natDegree < n) :
    polySupportZMod n f = Finset.univ.filter fun i : ZMod n ↦ (dftPoly n α f).eval (α⁻¹ ^ i.val) ≠
    0 := by
  conv_lhs => rw [← idftPoly_dftPoly hn hα hf]
  ext i
  rw [mem_polySupportZMod, Finset.mem_filter, and_iff_right (Finset.mem_univ i), coeff_idftPoly,
    ite_eq_left_iff.mpr (fun h ↦ absurd i.val_lt h), mul_ne_zero_iff, and_iff_right (inv_ne_zero
    hn)]
private lemma inv_pow_val_eq_pow_neg_val {L : Type*} [Field L] {n : ℕ} [NeZero n] {α : L} (hα : α ^
    n = 1) (i : ZMod n) : α⁻¹ ^ i.val = α ^ (-i).val := by
  rw [inv_pow]; refine inv_eq_of_mul_eq_one_right ?_
  have hcast : ((i.val + (-i).val : ℕ) : ZMod n) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  rw [← pow_add, ← pow_val_natCast_eq_pow_of_pow_eq_one hα (i.val + (-i).val), hcast,
    ZMod.val_zero, pow_zero]
/-- Weight formula `polyWeight f = n - (polyDefiningSet n α (dftPoly n α f)).card`. -/
theorem polyWeight_eq_sub_card_polyDefiningSet_dftPoly {L : Type*} [Field L] {n : ℕ} [NeZero n] (hn
    : (n : L) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n) {f : L[X]} (hf : f.natDegree < n) :
    polyWeight f = n - (polyDefiningSet n α (dftPoly n α f)).card := by
  classical
  rw [← card_polySupportZMod_eq_polyWeight hf, polySupportZMod_eq_of_idftPoly hn hα hf]
  set S : Finset (ZMod n) := Finset.univ.filter fun i : ZMod n ↦ (dftPoly n α f).eval (α⁻¹ ^ i.val)
    ≠ 0
  have hcompl : Sᶜ = Finset.univ.filter fun i : ZMod n ↦ (dftPoly n α f).eval (α⁻¹ ^ i.val) = 0 :=
    by
    ext i; simp [S]
  have hcard_compl : Sᶜ.card = (polyDefiningSet n α (dftPoly n α f)).card := by
    rw [hcompl]
    refine Finset.card_bij (fun i _ ↦ -i) (fun i hi ↦ ?_) (fun a _ b _ hab ↦ neg_inj.mp hab) fun j
      hj ↦ ⟨-j, ?_, neg_neg j⟩
    · rw [Finset.mem_filter] at hi
      rw [mem_polyDefiningSet, ← inv_pow_val_eq_pow_neg_val hα.pow_eq_one i]; exact hi.2
    · rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _),
        inv_pow_val_eq_pow_neg_val hα.pow_eq_one (-j), neg_neg]
      exact mem_polyDefiningSet.mp hj
  have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (ZMod.card n)
  rw [← hcard_compl, Finset.card_compl, ZMod.card, Nat.sub_sub_self hle]
private lemma mem_range_map_iff_forall_coeff_mem_range {F L : Type*} [Field F] [Field L] [Algebra F
    L] {p : L[X]} : p ∈ Set.range (Polynomial.map (algebraMap F L)) ↔ ∀ i : ℕ, p.coeff i ∈
    Set.range (algebraMap F L) := by
  classical
  refine ⟨fun ⟨f, hf⟩ i ↦ ⟨f.coeff i, by rw [← hf, Polynomial.coeff_map]⟩, fun h ↦ ?_⟩
  refine ⟨∑ i ∈ p.support, Polynomial.monomial i (Classical.choose (h i)), ?_⟩
  ext i; rw [Polynomial.coeff_map]
  change (algebraMap F L) ((Polynomial.lcoeff F i) (∑ k ∈ p.support, Polynomial.monomial k
    (Classical.choose (h k)))) = p.coeff i
  rw [map_sum]; simp only [Polynomial.lcoeff_apply, coeff_monomial]; by_cases hi : i ∈ p.support
  · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (fun hm ↦ absurd hi hm)]
    simp [Classical.choose_spec (h i)]
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      have hki : k ≠ i := fun h ↦ hi (h ▸ hk); simp [hki], map_zero,
      Polynomial.notMem_support_iff.mp hi]
/-- Criterion for `idftPoly n α g` to have coefficients in `F` via `g(α^j)^|F| = g(α^j)`. -/
theorem mem_range_map_idftPoly_iff_pow_eq {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F
    L] {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : L} (hα : α ^ n = 1) (g : L[X]) : idftPoly n α g ∈
    Set.range (Polynomial.map (algebraMap F L)) ↔ ∀ j < n, (g.eval (α ^ j)) ^ Fintype.card F =
    g.eval (α ^ j) := by
  have hnL : (n : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L) n]; exact (map_ne_zero (algebraMap F L)).mpr hn
  rw [mem_range_map_iff_forall_coeff_mem_range]
  have hunit : ∀ y : L, (n : L)⁻¹ * y ∈ Set.range (algebraMap F L) ↔ y ∈ Set.range (algebraMap F L)
    := fun y ↦ by
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨(n : F) * a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨(n : F)⁻¹ * a, ?_⟩⟩
    · rw [map_mul, map_natCast, ha, ← mul_assoc, mul_inv_cancel₀ hnL, one_mul]
    · rw [map_mul, map_inv₀, map_natCast, ha]
  refine ⟨fun h j hj ↦ ?_, fun h i ↦ ?_⟩
  · let z : ZMod n := (j : ZMod n)
    have hz : z.val = j := ZMod.val_natCast_of_lt hj; have hcoeff := h (-z).val
    rw [coeff_idftPoly, ite_eq_left_iff.mpr (fun hlt ↦ absurd (-z).val_lt hlt), hunit,
      inv_pow_val_eq_pow_neg_val hα (-z), neg_neg, hz, mem_range_algebraMap_iff_pow_card_eq_self]
      at hcoeff
    exact hcoeff
  · rw [coeff_idftPoly]; split_ifs with hi
    · rw [hunit, mem_range_algebraMap_iff_pow_card_eq_self]
      let z : ZMod n := (i : ZMod n); have hz : z.val = i := ZMod.val_natCast_of_lt hi
      rw [← hz, inv_pow_val_eq_pow_neg_val hα z]; exact h (-z).val (-z).val_lt
    · exact ⟨0, map_zero _⟩
/-- Membership of `idftPoly n α g` in `F[X]` is independent of the primitive `n`-th root `α`. -/
theorem mem_range_map_idftPoly_iff_of_isPrimitiveRoot {F L : Type*} [Field F] [Field L] [Algebra F
    L] {n : ℕ} [NeZero n] {α β : L} (hα : IsPrimitiveRoot α n) (hβ : IsPrimitiveRoot β n) (g :
    L[X]) : idftPoly n α g ∈ Set.range (Polynomial.map (algebraMap F L)) ↔ idftPoly n β g ∈
    Set.range (Polynomial.map (algebraMap F L)) := by
  rw [mem_range_map_iff_forall_coeff_mem_range, mem_range_map_iff_forall_coeff_mem_range]
  have hsub : ∀ {γ δ : L}, IsPrimitiveRoot γ n → IsPrimitiveRoot δ n → (∀ i : ℕ, (idftPoly n γ
    g).coeff i ∈ Set.range (algebraMap F L)) → ∀ k : ℕ, (idftPoly n δ g).coeff k ∈ Set.range
    (algebraMap F L) := by
    intro γ δ hγ hδ h k; rw [coeff_idftPoly]; split_ifs with hk
    · have hroot : (X ^ n - 1 : L[X]).eval (δ⁻¹ ^ k) = 0 := by
        rw [eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm, pow_mul, hδ.inv.pow_eq_one,
          one_pow, sub_self]
      rw [X_pow_sub_one_eq_prod_linear_factors' hγ.inv, eval_prod, Finset.prod_eq_zero_iff] at hroot
      obtain ⟨z, _, hz⟩ := hroot; rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hz
      have hcoeff := h z.val
      rwa [coeff_idftPoly, ite_eq_left_iff.mpr (fun hlt ↦ absurd z.val_lt hlt), ← hz] at hcoeff
    · exact ⟨0, map_zero _⟩
  exact ⟨hsub hα hβ, hsub hβ hα⟩
/-- If `idftPoly n α g` has coefficients in `F`, `polySupportZMod n g` is a union of cosets. -/
theorem isUnionOfCyclotomicCosets_polySupportZMod_of_idftPoly_mem_range {F L : Type*} [Field F]
    [Fintype F] [Field L] [Algebra F L] {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : L} (hα :
    IsPrimitiveRoot α n) {g : L[X]} (hg : g.natDegree < n) (hmem : idftPoly n α g ∈ Set.range
    (Polynomial.map (algebraMap F L))) : IsUnionOfCyclotomicCosets (Fintype.card F)
    (polySupportZMod n g) := by
  obtain ⟨f, hf⟩ := hmem
  have hg_eq : g = dftPoly n α (f.map (algebraMap F L)) := by
    rw [hf, dftPoly_idftPoly _ hα hg]
    rw [← map_natCast (algebraMap F L) n]; exact (map_ne_zero (algebraMap F L)).mpr hn
  rw [hg_eq, ← compl_polyDefiningSet_eq_polySupportZMod_dftPoly,
    isUnionOfCyclotomicCosets_compl_iff (coprime_card_of_natCast_ne_zero hn)]
  exact isUnionOfCyclotomicCosets_polyDefiningSet_map hα.pow_eq_one f
/-- Converse: a `hadamardMul`-idempotent with coset-union support has `idftPoly` in `F[X]`. -/
theorem idftPoly_mem_range_of_hadamardMul_self_of_isUnionOfCyclotomicCosets {F L : Type*} [Field F]
    [Fintype F] [Field L] [Algebra F L] {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : L} (hα :
    IsPrimitiveRoot α n) {g : L[X]} (hg : g.natDegree < n) (hidem : hadamardMul n g g = g) (hcoset
    : IsUnionOfCyclotomicCosets (Fintype.card F) (polySupportZMod n g)) : idftPoly n α g ∈
    Set.range (Polynomial.map (algebraMap F L)) := by
  classical
  let q := Fintype.card F
  have hq_cop : Nat.Coprime q n := coprime_card_of_natCast_ne_zero hn
  let G : F[X] := ∑ z ∈ polySupportZMod n g, Polynomial.monomial z.val (1 : F)
  have hG_map : G.map (algebraMap F L) = g := by
    ext k; rw [Polynomial.coeff_map]
    change (algebraMap F L) ((Polynomial.lcoeff F k) (∑ z ∈ polySupportZMod n g,
      Polynomial.monomial z.val (1 : F))) = g.coeff k
    rw [map_sum]; simp only [Polynomial.lcoeff_apply, coeff_monomial]; by_cases hkn : k < n
    · let z : ZMod n := (k : ZMod n); have hz : z.val = k := ZMod.val_natCast_of_lt hkn
      have hsq : g.coeff k * g.coeff k = g.coeff k := by
        have hc := congrArg (fun p : L[X] ↦ p.coeff k) hidem
        rwa [coeff_hadamardMul, ite_eq_left_iff.mpr (fun hlt ↦ absurd hkn hlt)] at hc
      have h01 : g.coeff k = 0 ∨ g.coeff k = 1 := mul_eq_zero.mp (by linear_combination hsq) |>.imp
        id sub_eq_zero.mp
      by_cases hmem : z ∈ polySupportZMod n g
      · rw [Finset.sum_eq_single z
          (fun w _ hwz ↦ by
            have hne : w.val ≠ k := fun h ↦ hwz (ZMod.val_injective n (h.trans hz.symm))
            simp [hne])
          (fun hm ↦ absurd hmem hm)]
        simp only [hz, Finsupp.single_eq_same, map_one]
        exact (h01.resolve_left (hz ▸ mem_polySupportZMod.mp hmem)).symm
      · rw [Finset.sum_eq_zero fun w hw ↦ by
          have hne : w.val ≠ k := fun h ↦ hmem (ZMod.val_injective n (hz.trans h.symm) ▸ hw)
          simp [hne], map_zero]
        rw [mem_polySupportZMod, hz, not_not] at hmem; exact hmem.symm
    · rw [Finset.sum_eq_zero fun w _ ↦ by
        have hne : w.val ≠ k := ne_of_lt (w.val_lt.trans_le (Nat.not_lt.mp hkn))
        simp [hne], map_zero, coeff_eq_zero_of_natDegree_lt (hg.trans_le (Nat.not_lt.mp hkn))]
  rw [mem_range_map_idftPoly_iff_pow_eq hn hα.pow_eq_one]
  intro j _; rw [← hG_map, ← eval_map_pow_card]; dsimp [G]
  have heval_sum : ∀ x : L, ((∑ z ∈ polySupportZMod n g, Polynomial.monomial z.val (1 : F)).map
    (algebraMap F L)).eval x = ∑ z ∈ polySupportZMod n g, x ^ z.val := fun x ↦ by
    rw [Polynomial.map_sum]
    refine Finset.induction_on (polySupportZMod n g) (by simp) fun z s hz ih ↦ ?_
    rw [Finset.sum_insert hz, eval_add, Polynomial.map_monomial, eval_monomial, map_one, one_mul,
      ih, Finset.sum_insert hz]
  rw [heval_sum, heval_sum]; have himg := image_q_pow_mul_eq_self hq_cop hcoset 1
  simp only [pow_one] at himg
  conv_rhs => rw [← himg]
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime q hq_cop
  have hu : (u : ZMod n) = (q : ZMod n) := ZMod.coe_unitOfCoprime q hq_cop
  have hinj : Function.Injective (fun z : ZMod n ↦ (q : ZMod n) * z) := fun x y hxy ↦
    Units.mul_right_inj u |>.mp (by rwa [hu])
  rw [Finset.sum_image fun x _ y _ hxy ↦ hinj hxy]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hpowj : (α ^ j) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
  have hcast : ((q * z.val : ℕ) : ZMod n) = (q : ZMod n) * z := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [← hcast, pow_val_natCast_eq_pow_of_pow_eq_one hpowj, pow_mul]
end DiscreteFourierTransform

end Papers.arxiv_2402_03965
