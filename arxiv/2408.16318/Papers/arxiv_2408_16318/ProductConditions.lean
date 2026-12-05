module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias S. Kotsireas, Christoph Koutschan,
   Arne Winterhof, "Quaternary Legendre pairs II", arXiv:2408.16318,
   https://arxiv.org/abs/2408.16318v1, DOI: https://doi.org/10.1016/j.disc.2025.114501. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.LegendrePair
public import PaperLib.NumberTheory.Cyclotomic.NormSquare
public import TauCeti.Data.Rat.SquarefreePart

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Cyclotomic Norm Conditions for Products of Power Spectral Densities

This module formalizes Section 2.2 and Section 4 (including Example 8) of Kotsireas, Koutschan,
and Winterhof, *"Quaternary Legendre pairs II"* (`arXiv:2408.16318`, `arXiv:2408.16318v1`), under
standard Lean axioms:

1. **Cyclotomic Galois correspondence, norm-square obstructions, and relative norms**
   (`lemma_one_brock`, `lemma_two_twoSquare`, `lemma_three_brock_prime`,
   `lemma_three_mod_four_eq_three`, `lemma_three_fermat_prime`, `cyclotomic_galois_bijection`,
   `relNorm_four_eq_prod_range`, `norm_adjoin_int_eq_normSq_subfields`).
2. **Cyclotomic norm products of DFTs, CRT modulus, and complementary PSD products**
   (`dft_mem_adjoin_roots`, `norm_dft_three_eq_of_not_four_dvd`, `theorem_seven_one`,
   `theorem_seven_three_of_coprime`, `theorem_seven_three_rhs`, `oddPrimeRadFour`,
   `crt_combined_modulus`, `complementary_prod_one`, `complementary_prod_three`,
   `complementary_prod_three_any_d`).
3. **Disproof and sharp repairs of the $3\ell/d$ norm-product identity when $3 \mid d$**
   (`erratumSeqA12`, `erratumSeqB12`, `isQuaternaryLegendrePair_erratumSeq12`,
   `erratum_theorem_seven_three_twelve`, `erratum_norm_dft_three_not_four_dvd`).
4. **Exhaustive length-$6$ filtering analysis** (`prime_eq_or_mod_eq_one_of_fermat`,
   `example_eight_prime_mod_twelve`, `example_eight_products_len_six`, `quaternarySeqFinset`,
   `example_eight_card_total`, `example_eight_card_balanced`, `example_eight_card_psd_three`,
   `example_eight_card_psd_le`, `passesLenSixCompProdTest`, `example_eight_card_surviving`,
   `example_eight_surviving_paf`, `example_eight_card_partner_A`).

## Main declarations

- `Papers.arxiv_2408_16318.lemma_one_brock`, `Papers.arxiv_2408_16318.lemma_two_twoSquare`,
  `Papers.arxiv_2408_16318.lemma_three_brock_prime`,
  `Papers.arxiv_2408_16318.lemma_three_mod_four_eq_three`,
  `Papers.arxiv_2408_16318.lemma_three_fermat_prime`,
  `Papers.arxiv_2408_16318.cyclotomic_galois_bijection`,
  `Papers.arxiv_2408_16318.relNorm_four_eq_prod_range`,
  `Papers.arxiv_2408_16318.norm_adjoin_int_eq_normSq_subfields`.
- `Papers.arxiv_2408_16318.dft_mem_adjoin_roots`,
  `Papers.arxiv_2408_16318.norm_dft_three_eq_of_not_four_dvd`,
  `Papers.arxiv_2408_16318.theorem_seven_one`,
  `Papers.arxiv_2408_16318.theorem_seven_three_of_coprime`,
  `Papers.arxiv_2408_16318.theorem_seven_three_rhs`,
  `Papers.arxiv_2408_16318.oddPrimeRadFour`, `Papers.arxiv_2408_16318.crt_combined_modulus`,
  `Papers.arxiv_2408_16318.complementary_prod_one`,
  `Papers.arxiv_2408_16318.complementary_prod_three`,
  `Papers.arxiv_2408_16318.complementary_prod_three_any_d`.
- `Papers.arxiv_2408_16318.erratumSeqA12`, `Papers.arxiv_2408_16318.erratumSeqB12`,
  `Papers.arxiv_2408_16318.isQuaternaryLegendrePair_erratumSeq12`,
  `Papers.arxiv_2408_16318.erratum_theorem_seven_three_twelve`,
  `Papers.arxiv_2408_16318.erratum_norm_dft_three_not_four_dvd`.
- `Papers.arxiv_2408_16318.prime_eq_or_mod_eq_one_of_fermat`,
  `Papers.arxiv_2408_16318.quaternarySeqFinset`,
  `Papers.arxiv_2408_16318.passesLenSixCompProdTest`,
  `Papers.arxiv_2408_16318.example_eight_prime_mod_twelve`,
  `Papers.arxiv_2408_16318.example_eight_products_len_six`,
  `Papers.arxiv_2408_16318.example_eight_card_total`,
  `Papers.arxiv_2408_16318.example_eight_card_balanced`,
  `Papers.arxiv_2408_16318.example_eight_card_psd_three`,
  `Papers.arxiv_2408_16318.example_eight_card_psd_le`,
  `Papers.arxiv_2408_16318.example_eight_card_surviving`,
  `Papers.arxiv_2408_16318.example_eight_surviving_paf`,
  `Papers.arxiv_2408_16318.example_eight_card_partner_A`.

## Source correspondence & errata

- Section 2.2 (`main.tex`, `arXiv:2408.16318v1`):
  Lemmas 1–3 → `lemma_one_brock`,
  `lemma_two_twoSquare`, `lemma_three_*`; Galois correspondence → `cyclotomic_galois_bijection`;
  Equations `(\ref{NU4})`–`(\ref{alphap})` → `relNorm_four_eq_prod_range`,
  `norm_adjoin_int_eq_normSq_subfields`.
- Section 4: Theorem 7 → `theorem_seven_one`,
  `theorem_seven_three_of_coprime`, `theorem_seven_three_rhs`; CRT modulus → `oddPrimeRadFour`,
  `crt_combined_modulus`; complementary products → `complementary_prod_*`; Example 8 →
  `prime_eq_or_mod_eq_one_of_fermat`, `passesLenSixCompProdTest`, `example_eight_*`.
- **Source discrepancies**: In Section 4 (`main.tex` lines 407, 409, and Theorem 7 lines 425–429 of
  `arXiv:2408.16318v1`), equating $N(\mathrm{DFT}(A, 3\ell/d))$ with $N(\mathrm{DFT}(A, \ell/d))$
  ($4 \nmid d$) or $\prod_{\gcd(4j+3,n)=1} \mathrm{PSD}(A, (4j+3 \bmod d)\ell/d)$ ($4 \mid d$)
  requires $\gcd(3, d) = 1$, as disproved by `(erratumSeqA12, erratumSeqB12)` for $\ell = 12$
  (`erratum_theorem_seven_three_twelve`, `erratum_norm_dft_three_not_four_dvd`) and repaired via
  `Nat.Coprime 3 d` and via replacing $3$ by $d - 1$ (`theorem_seven_three_rhs`).
-/

public section

namespace Papers.arxiv_2408_16318

open LegendrePair

/-- Local classical decidability for predicates on length-$6$ complex sequences. -/
noncomputable local instance instDecidablePredSeq6 (P : (Fin 6 → ℂ) → Prop) : DecidablePred P :=
  Classical.decPred P

/-! ### Section 2.2: Cyclotomic Norm-Square Obstructions and Relative Norms -/

/-- If $\alpha \in \mathbb{Q}(\zeta_n)$ ($n \ne 0$) satisfies $\|\alpha\|^2 = m$ for a nonzero
integer $m$, then for every prime $p \mid \mathrm{sf}(m)$ with $\gcd(p, n) = 1$,
$f = \mathrm{ord}_n(p)$ is either odd or even with $p^{f/2} \not\equiv -1 \pmod{n}$. -/
theorem lemma_one_brock {n : ℕ} [NeZero n] {α : ℂ}
    (hα : α ∈ Complex.cyclotomicIntermediateField n) {m : ℤ} (hm : m ≠ 0)
    (hαm : ‖α‖ ^ 2 = (m : ℝ)) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ (m : ℚ).squarefreePart) (hcop : p.Coprime n) :
    Odd (orderOf (p : ZMod n)) ∨
      (Even (orderOf (p : ZMod n)) ∧ (p : ZMod n) ^ (orderOf (p : ZMod n) / 2) ≠ -1) :=
  Complex.brock_turyn_squarefreePart hα hm hαm hp hdvd hcop

/-- If $m = \|\alpha\|^2 \in \mathbb{Z} \setminus \{0\}$ for $\alpha \in \mathbb{Z}[i]$, every
prime divisor $p$ of the square-free part of $m$ satisfies $p = 2$ or $p \equiv 1 \pmod{4}$. -/
theorem lemma_two_twoSquare {α : GaussianInt} {m : ℤ} (hm : m ≠ 0)
    (hαm : ‖(α : ℂ)‖ ^ 2 = (m : ℝ)) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ (m : ℚ).squarefreePart) : p = 2 ∨ p % 4 = 1 :=
  Complex.brock_turyn_four_squarefreePart
    (GaussianInt.coe_mem_cyclotomicIntermediateField_four α) hm hαm hp hdvd

/-- For an odd prime $q > 2$, if $\alpha \in \mathbb{Q}(\zeta_q)$ satisfies
$\|\alpha\|^2 = m \in \mathbb{Z} \setminus \{0\}$, then every prime divisor $p$ of the square-free
part of $m$ satisfies $p = q$ or $\mathrm{ord}_q(p)$ is odd. -/
theorem lemma_three_brock_prime {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) {α : ℂ}
    (hα : α ∈ Complex.cyclotomicIntermediateField q) {m : ℤ} (hm : m ≠ 0)
    (hαm : ‖α‖ ^ 2 = (m : ℝ)) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ (m : ℚ).squarefreePart) : p = q ∨ Odd (orderOf (p : ZMod q)) :=
  Complex.brock_turyn_prime_squarefreePart hq hq2 hα hm hαm hp hdvd

/-- For a prime $q \equiv 3 \pmod{4}$, if $\alpha \in \mathbb{Q}(\zeta_q)$ satisfies
$\|\alpha\|^2 = m \in \mathbb{Z} \setminus \{0\}$, then every prime divisor $p$ of the square-free
part of $m$ satisfies $p = q$ or is a quadratic residue modulo $q$. -/
theorem lemma_three_mod_four_eq_three {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) {α : ℂ}
    (hα : α ∈ Complex.cyclotomicIntermediateField q) {m : ℤ} (hm : m ≠ 0)
    (hαm : ‖α‖ ^ 2 = (m : ℝ)) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ (m : ℚ).squarefreePart) : p = q ∨ IsSquare (p : ZMod q) :=
  Complex.brock_turyn_prime_mod_four_eq_three_squarefreePart hq hq3 hα hm hαm hp hdvd

/-- For a Fermat prime $q = 2^s + 1$, if $\alpha \in \mathbb{Q}(\zeta_q)$ satisfies
$\|\alpha\|^2 = m \in \mathbb{Z} \setminus \{0\}$, then every prime divisor $p$ of the square-free
part of $m$ satisfies $p = q$ or $p \equiv 1 \pmod{q}$. -/
theorem lemma_three_fermat_prime {q s : ℕ} (hq : q.Prime) (hq_eq : q = 2 ^ s + 1) {α : ℂ}
    (hα : α ∈ Complex.cyclotomicIntermediateField q) {m : ℤ} (hm : m ≠ 0)
    (hαm : ‖α‖ ^ 2 = (m : ℝ)) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ (m : ℚ).squarefreePart) : p = q ∨ p % q = 1 :=
  Complex.brock_turyn_fermat_prime_squarefreePart hq hq_eq hα hm hαm hp hdvd

/-- For $n \ne 0$, $\mathbb{Q}(\zeta_n)/\mathbb{Q}$ is finite Galois with Galois group
$(\mathbb{Z}/n\mathbb{Z})^\times$ acting by $\psi_u(\zeta) = \zeta^u$ on $n$-th roots of unity,
and `IsGalois.intermediateFieldEquivSubgroup` gives an order-reversing bijection inverse to
`IntermediateField.fixedField` and `IntermediateField.fixingSubgroup`. -/
theorem cyclotomic_galois_bijection (n : ℕ) [NeZero n] :
    let _ : IsCyclotomicExtension ({n} : Set ℕ) ℚ (Complex.cyclotomicIntermediateField n) :=
      Complex.isCyclotomicExtension_cyclotomicIntermediateField n
    let _ : FiniteDimensional ℚ (Complex.cyclotomicIntermediateField n) :=
      IsCyclotomicExtension.finiteDimensional {n} ℚ (Complex.cyclotomicIntermediateField n)
    let _ : IsGalois ℚ (Complex.cyclotomicIntermediateField n) :=
      IsCyclotomicExtension.isGalois {n} ℚ (Complex.cyclotomicIntermediateField n)
    IsGalois ℚ (Complex.cyclotomicIntermediateField n) ∧
    (∀ (u : (ZMod n)ˣ) (x : Complex.cyclotomicIntermediateField n),
      x ^ n = 1 → (Complex.cyclotomicGalEquivUnitsZMod n).symm u x = x ^ (u : ZMod n).val) ∧
    (∀ F : IntermediateField ℚ (Complex.cyclotomicIntermediateField n),
      OrderDual.ofDual (IsGalois.intermediateFieldEquivSubgroup F) = F.fixingSubgroup ∧
      IntermediateField.fixedField F.fixingSubgroup = F) ∧
    (∀ U : Subgroup Gal(Complex.cyclotomicIntermediateField n/ℚ),
      IsGalois.intermediateFieldEquivSubgroup.symm (OrderDual.toDual U) =
        IntermediateField.fixedField U ∧
      (IntermediateField.fixedField U).fixingSubgroup = U) ∧
    (∀ (U : Subgroup Gal(Complex.cyclotomicIntermediateField n/ℚ))
        (x : Complex.cyclotomicIntermediateField n),
      x ∈ IntermediateField.fixedField U ↔ ∀ ψ ∈ U, ψ x = x) ∧
    (∀ (F : IntermediateField ℚ (Complex.cyclotomicIntermediateField n))
        (ψ : Gal(Complex.cyclotomicIntermediateField n/ℚ)),
      ψ ∈ F.fixingSubgroup ↔ ∀ x ∈ F, ψ x = x) := by
  intro _ _ hgal
  refine ⟨hgal, fun u x hx ↦ ?_, fun F ↦ ⟨rfl, IsGalois.fixedField_fixingSubgroup F⟩,
    fun U ↦ ⟨rfl, IntermediateField.fixingSubgroup_fixedField U⟩,
    IntermediateField.mem_fixedField_iff, IntermediateField.mem_fixingSubgroup_iff⟩
  rw [← Complex.cyclotomicSubfieldAut_def]
  exact Complex.cyclotomicSubfieldAut_apply_of_pow_eq_one u hx

private lemma prod_units_mod_four_eq_prod_range {M : Type*} [CommMonoid M] {n r : ℕ} [NeZero n]
    (_h4 : 4 ∣ n) (hr : r < 4) (f : ℕ → M) :
    (∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
        (fun u : (ZMod n)ˣ ↦ ZMod.val (u : ZMod n) % 4 = r), f (ZMod.val (u : ZMod n))) =
      ∏ j ∈ (Finset.range (n / 4)).filter (fun j ↦ (4 * j + r).Coprime n), f (4 * j + r) := by
  symm; refine Finset.prod_bij
    (fun j hj ↦ ZMod.unitOfCoprime (4 * j + r) (Finset.mem_filter.mp hj).2)
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun u hu ↦ ?_) (fun j hj ↦ ?_)
  · have hj_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [Finset.mem_filter, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : 4 * j + r < n)]
    exact ⟨Finset.mem_univ _, by omega⟩
  · have hj₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
    have hj₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
    have hval := congrArg (fun w : (ZMod n)ˣ ↦ ZMod.val (w : ZMod n)) heq
    simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : 4 * j₁ + r < n),
      Nat.mod_eq_of_lt (by omega : 4 * j₂ + r < n)] at hval; omega
  · rw [Finset.mem_filter] at hu
    let j : ℕ := ZMod.val (u : ZMod n) / 4
    have hval_lt : ZMod.val (u : ZMod n) < n := ZMod.val_lt (u : ZMod n)
    have hval_eq : 4 * j + r = ZMod.val (u : ZMod n) := by omega
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      hval_eq ▸ ZMod.val_coe_unit_coprime u⟩, ?_⟩
    ext; rw [ZMod.coe_unitOfCoprime, hval_eq, ZMod.natCast_zmod_val]
  · have hj_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 4 * j + r < n)]

/-- When $4 \mid n$ ($n \ne 0$), `Complex.cyclotomicRelNormFour n x` lies in $\mathbb{Q}(i)$,
equals $\prod_{j=0, \gcd(4j+1, n)=1}^{n/4 - 1} \psi_{4j+1}(x)$, and satisfies
$N_{\mathbb{Q}(\zeta_n)/\mathbb{Q}}(x) = \|\mathrm{cyclotomicRelNormFour}(n, x)\|^2$. -/
theorem relNorm_four_eq_prod_range {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    (x : Complex.cyclotomicIntermediateField n) :
    Complex.cyclotomicRelNormFour n x ∈ Complex.cyclotomicIntermediateField 4 ∧
      Complex.cyclotomicRelNormFour n x =
        (∏ j ∈ ((Finset.range (n / 4)).filter (fun j ↦ (4 * j + 1).Coprime n)).attach,
          Complex.cyclotomicRingHom n
            (ZMod.unitOfCoprime (4 * j.1 + 1) (Finset.mem_filter.mp j.2).2) (x : ℂ)) ∧
      ((Algebra.norm ℚ x : ℚ) : ℂ) = ((‖Complex.cyclotomicRelNormFour n x‖ ^ 2 : ℝ) : ℂ) := by
  refine ⟨Complex.cyclotomicRelNormFour_mem h4 x, ?_,
    Complex.norm_eq_normSq_cyclotomicRelNormFour h4 x⟩
  rw [Complex.cyclotomicRelNormFour_def]
  have hfilt : (Finset.univ : Finset (ZMod n)ˣ).filter (· ∈ ZMod.modFourOneSubgroup n) =
      (Finset.univ : Finset (ZMod n)ˣ).filter
        (fun u : (ZMod n)ˣ ↦ ZMod.val (u : ZMod n) % 4 = 1) := by
    ext u; simp [ZMod.mem_modFourOneSubgroup_iff h4]
  let f : ℕ → ℂ := fun m ↦ if hm : m.Coprime n then
    Complex.cyclotomicRingHom n (ZMod.unitOfCoprime m hm) (x : ℂ) else 1
  have hL : (∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
        (fun u : (ZMod n)ˣ ↦ ZMod.val (u : ZMod n) % 4 = 1),
        (Complex.cyclotomicSubfieldAut n u x : ℂ)) =
      ∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
        (fun u : (ZMod n)ˣ ↦ ZMod.val (u : ZMod n) % 4 = 1), f (ZMod.val (u : ZMod n)) := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_; dsimp only [f]; split_ifs with hm
    · have hu_eq : u = ZMod.unitOfCoprime (ZMod.val (u : ZMod n)) hm := by
        ext; rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
      rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe]
      exact congrArg (fun g ↦ (Complex.cyclotomicSubfieldAut n g x : ℂ)) hu_eq
    · exact absurd (ZMod.val_coe_unit_coprime u) hm
  have hR : (∏ j ∈ (Finset.range (n / 4)).filter (fun j ↦ (4 * j + 1).Coprime n), f (4 * j + 1)) =
      ∏ j ∈ ((Finset.range (n / 4)).filter (fun j ↦ (4 * j + 1).Coprime n)).attach,
        Complex.cyclotomicRingHom n
          (ZMod.unitOfCoprime (4 * j.1 + 1) (Finset.mem_filter.mp j.2).2) (x : ℂ) := by
    rw [← Finset.prod_attach _ (fun j ↦ f (4 * j + 1))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp only [f]; split_ifs with hm
    · rfl
    · exact absurd (Finset.mem_filter.mp j.2).2 hm
  rw [hfilt, hL, prod_units_mod_four_eq_prod_range h4 (by norm_num) f, hR]

/-- For $4 \mid n$ ($n \ne 0$) and $z \in \mathbb{Z}[\mu_n]$, the global Galois product
$\prod_{u \in (\mathbb{Z}/n\mathbb{Z})^\times} \sigma_u(z)$ equals a unique integer $M \ge 0$
admitting norm-square representations in $\mathbb{Q}(i)$ and in $\mathbb{Q}(\zeta_q)$ for every
odd prime $q \mid n$, with `Complex.cyclotomicRelNormPrime n q` in $\mathbb{Q}(\zeta_q)$. -/
theorem norm_adjoin_int_eq_normSq_subfields {n : ℕ} [NeZero n] (h4 : 4 ∣ n) {z : ℂ}
    (hz : z ∈ Algebra.adjoin ℤ {w : ℂ | w ^ n = 1}) :
    ∃! M : ℤ,
      (∏ u : (ZMod n)ˣ, Complex.cyclotomicRingHom n u z) = (M : ℂ) ∧
      0 ≤ M ∧
      (∃ α₄ ∈ Complex.cyclotomicIntermediateField 4, (M : ℝ) = ‖α₄‖ ^ 2) ∧
      (∀ q : ℕ, q.Prime → 2 < q → q ∣ n →
        Complex.cyclotomicRelNormPrime n q
            ⟨z, Complex.mem_cyclotomicIntermediateField_of_mem_adjoin_int hz⟩ ∈
          Complex.cyclotomicIntermediateField q ∧
        ∃ αq ∈ Complex.cyclotomicIntermediateField q, (M : ℝ) = ‖αq‖ ^ 2) := by
  obtain ⟨M, ⟨hprod, hnonneg, hM4, -⟩, _⟩ := Complex.cyclotomic_int_norm_obstruction h4 hz
  let x : Complex.cyclotomicIntermediateField n :=
    ⟨z, Complex.mem_cyclotomicIntermediateField_of_mem_adjoin_int hz⟩
  refine ⟨M, ⟨hprod, hnonneg,
    ⟨Complex.cyclotomicRelNormFour n x, Complex.cyclotomicRelNormFour_mem h4 x, hM4⟩,
    fun q hq hq2 hqn ↦ ⟨Complex.cyclotomicRelNormPrime_mem hq.ne_zero hqn x,
      Complex.cyclotomicHalfNormPrime n q x,
      Complex.cyclotomicHalfNormPrime_mem hq.ne_zero hqn x, ?_⟩⟩,
    fun M' ⟨hprod', _, _, _⟩ ↦ Int.cast_injective (hprod'.symm.trans hprod)⟩
  rw [hM4, ← Complex.ratCast_norm_eq_normSq_cyclotomicRelNormFour h4 x,
    Complex.ratCast_norm_eq_normSq_cyclotomicHalfNormPrime hq hq2 hqn x]

/-! ### Section 4: Cyclotomic Norm Products of DFTs and PSDs -/

private lemma primRoot_div_eq {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd0 : 0 < d) (hd : d ∣ ℓ) :
    primRoot ℓ ^ (ℓ / d) = primRoot d := by
  simpa [Nat.mul_div_cancel' hd] using primRoot_mul_pow d (Nat.div_pos (Nat.le_of_dvd hℓ hd) hd0)

private lemma I_pow_lcm_four_eq_one (d : ℕ) : Complex.I ^ Nat.lcm 4 d = 1 := by
  obtain ⟨c, hc⟩ := Nat.dvd_lcm_left 4 d; rw [hc, pow_mul, Complex.I_pow_four, one_pow]

private lemma primRoot_pow_lcm_four_eq_one (d : ℕ) : primRoot d ^ Nat.lcm 4 d = 1 := by
  obtain ⟨c, hc⟩ := Nat.dvd_lcm_right 4 d; rw [hc, pow_mul, primRoot_pow_eq_one, one_pow]

/-- For $0 < \ell$, $1 < d$ with $d \mid \ell$, and any quaternary sequence
$A : \mathrm{Fin}\,\ell \to \mathbb{C}$, every decimated DFT value $\mathrm{DFT}(A, k(\ell / d))$
belongs to the integral cyclotomic subring $\mathbb{Z}[\mu_{\mathrm{lcm}(4, d)}]$. -/
theorem dft_mem_adjoin_roots {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d) (hd : d ∣ ℓ)
    {A : Fin ℓ → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) (k : ℕ) :
    dft A (k * (ℓ / d)) ∈ Algebra.adjoin ℤ {w : ℂ | w ^ Nat.lcm 4 d = 1} := by
  let n : ℕ := Nat.lcm 4 d
  rw [dft_def, dftWith_def]
  refine sum_mem fun j _ ↦ mul_mem ?_ ?_
  · have hI : Complex.I ∈ Algebra.adjoin ℤ {w : ℂ | w ^ n = 1} :=
      Algebra.subset_adjoin (I_pow_lcm_four_eq_one d)
    rcases mem_quaternaryAlphabet_iff.mp (hA j) with h | h | h | h <;> rw [h]
    exacts [one_mem _, neg_mem (one_mem _), hI, neg_mem hI]
  · have hrew : primRoot ℓ ^ (j.val * (k * (ℓ / d))) = (primRoot ℓ ^ (ℓ / d)) ^ (j.val * k) := by
      rw [← pow_mul]; congr 1; ring
    rw [hrew, primRoot_div_eq hℓ (by omega) hd]
    exact pow_mem (Algebra.subset_adjoin (primRoot_pow_lcm_four_eq_one d)) _

private lemma cyclotomicRingHom_quaternary_of_mod_four_one {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    {u : (ZMod n)ˣ} (hu : u ∈ ZMod.modFourOneSubgroup n) {z : ℂ} (hz : z ∈ quaternaryAlphabet) :
    Complex.cyclotomicRingHom n u z = z := by
  have hval : (u : ZMod n).val % 4 = 1 := (ZMod.mem_modFourOneSubgroup_iff h4).mp hu
  have hIn : Complex.I ^ n = 1 := by
    obtain ⟨c, rfl⟩ := h4; rw [pow_mul, Complex.I_pow_four, one_pow]
  have hI : Complex.cyclotomicRingHom n u Complex.I = Complex.I := by
    rw [Complex.cyclotomicRingHom_apply_of_pow_eq_one u hIn]
    have hdiv : (u : ZMod n).val = 4 * ((u : ZMod n).val / 4) + 1 := by omega
    rw [hdiv, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, pow_one]
  rcases mem_quaternaryAlphabet_iff.mp hz with rfl | rfl | rfl | rfl
  exacts [map_one _, by rw [map_neg, map_one], hI, by rw [map_neg, hI]]

private lemma cyclotomicRingHom_dft_of_dvd {n ℓ d : ℕ} [NeZero n] (h4n : 4 ∣ n) (hdn : d ∣ n)
    (hℓ : 0 < ℓ) (hd1 : 1 < d) (hd : d ∣ ℓ) {A : Fin ℓ → ℂ}
    (hA : ∀ j, A j ∈ quaternaryAlphabet) (s : ℕ) {u : (ZMod n)ˣ}
    (hu : u ∈ ZMod.modFourOneSubgroup n) :
    Complex.cyclotomicRingHom n u (dft A (s * (ℓ / d))) =
      dft A (((u : ZMod n).val * s % d) * (ℓ / d)) := by
  rw [dft_def, dftWith_def, dft_def, dftWith_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, cyclotomicRingHom_quaternary_of_mod_four_one h4n hu (hA j)]; congr 1
  have hpn : primRoot d ^ n = 1 := by
    obtain ⟨c, hc⟩ := hdn; rw [hc, pow_mul, primRoot_pow_eq_one, one_pow]
  rw [show primRoot ℓ ^ (j.val * (s * (ℓ / d))) = (primRoot ℓ ^ (ℓ / d)) ^ (j.val * s) by
      rw [← pow_mul]; congr 1; ring,
    show primRoot ℓ ^ (j.val * (((u : ZMod n).val * s % d) * (ℓ / d))) =
      (primRoot ℓ ^ (ℓ / d)) ^ (j.val * ((u : ZMod n).val * s % d)) by
      rw [← pow_mul]; congr 1; ring,
    primRoot_div_eq hℓ (by omega) hd, map_pow,
    Complex.cyclotomicRingHom_apply_of_pow_eq_one u hpn,
    show (primRoot d ^ (u : ZMod n).val) ^ (j.val * s) =
      (primRoot d ^ ((u : ZMod n).val * s)) ^ j.val by rw [← pow_mul, ← pow_mul]; congr 1; ring,
    show primRoot d ^ (j.val * ((u : ZMod n).val * s % d)) =
      (primRoot d ^ ((u : ZMod n).val * s % d)) ^ j.val by rw [← pow_mul]; congr 1; ring]
  congr 1; nth_rw 1 [← Nat.div_add_mod ((u : ZMod n).val * s) d]
  rw [pow_add, pow_mul, primRoot_pow_eq_one, one_pow, one_mul]

private lemma cyclotomicRingHom_normSq_eq {n : ℕ} [NeZero n] {z : ℂ}
    (hz : z ∈ Complex.cyclotomicIntermediateField n) (u : (ZMod n)ˣ) :
    Complex.cyclotomicRingHom n u ((‖z‖ ^ 2 : ℝ) : ℂ) =
      ((‖Complex.cyclotomicRingHom n u z‖ ^ 2 : ℝ) : ℂ) := by
  let x : Complex.cyclotomicIntermediateField n := ⟨z, hz⟩
  have hnorm (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  rw [hnorm z, hnorm (Complex.cyclotomicRingHom n u z), map_mul]; congr 1
  have hux : Complex.cyclotomicRingHom n u z = (Complex.cyclotomicSubfieldAut n u x : ℂ) := by
    change Complex.cyclotomicRingHom n u (x : ℂ) = _
    rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe]
  rw [← Complex.coe_cyclotomicSubfieldAut_neg_one n x, hux,
    ← Complex.coe_cyclotomicSubfieldAut_neg_one]
  change Complex.cyclotomicRingHom n u ((Complex.cyclotomicSubfieldAut n (-1) x :
      Complex.cyclotomicIntermediateField n) : ℂ) = _
  rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe,
    ← Complex.cyclotomicSubfieldAut_mul_apply, ← Complex.cyclotomicSubfieldAut_mul_apply,
    mul_comm u (-1)]

private lemma normSq_cyclotomicRelNormFour_dft {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d)
    (hd : d ∣ ℓ) {A : Fin ℓ → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) (s : ℕ) :
    let _ : NeZero (Nat.lcm 4 d) := ⟨Nat.ne_of_gt (Nat.lcm_pos (by norm_num) (by omega))⟩
    ‖Complex.cyclotomicRelNormFour (Nat.lcm 4 d)
        ⟨dft A (s * (ℓ / d)), Complex.mem_cyclotomicIntermediateField_of_mem_adjoin_int
          (dft_mem_adjoin_roots hℓ hd1 hd hA s)⟩‖ ^ 2 =
      ∏ u ∈ (Finset.univ : Finset (ZMod (Nat.lcm 4 d))ˣ).filter
          (· ∈ ZMod.modFourOneSubgroup (Nat.lcm 4 d)),
        psd A (((u : ZMod (Nat.lcm 4 d)).val * s % d) * (ℓ / d)) := by
  dsimp only; let n : ℕ := Nat.lcm 4 d
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.lcm_pos (by norm_num) (by omega))⟩
  rw [Complex.cyclotomicRelNormFour_def, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  let x : Complex.cyclotomicIntermediateField n :=
    ⟨dft A (s * (ℓ / d)), Complex.mem_cyclotomicIntermediateField_of_mem_adjoin_int
      (dft_mem_adjoin_roots hℓ hd1 hd hA s)⟩
  have heq : (Complex.cyclotomicSubfieldAut n u x : ℂ) =
      Complex.cyclotomicRingHom n u (dft A (s * (ℓ / d))) := by
    change (Complex.cyclotomicSubfieldAut n u x : ℂ) = Complex.cyclotomicRingHom n u (x : ℂ)
    rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe]
  rw [heq, cyclotomicRingHom_dft_of_dvd (Nat.dvd_lcm_left 4 d) (Nat.dvd_lcm_right 4 d) hℓ hd1 hd
    hA s (Finset.mem_filter.mp hu).2, psd_eq_norm_dft_sq]

/-- When $4 \nmid d$ and $\gcd(3, d) = 1$ ($0 < \ell$, $1 < d$, $d \mid \ell$), the global
cyclotomic norms of $\mathrm{DFT}(A, \ell / d)$ and $\mathrm{DFT}(A, 3(\ell / d))$ in
$\mathbb{Q}(\zeta_{\mathrm{lcm}(4, d)})$ coincide for every quaternary sequence $A$. -/
theorem norm_dft_three_eq_of_not_four_dvd {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d) (hd : d ∣ ℓ)
    (h4d : ¬ 4 ∣ d) (hcop3 : Nat.Coprime 3 d) {A : Fin ℓ → ℂ}
    (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    let _ : NeZero (Nat.lcm 4 d) := ⟨Nat.ne_of_gt (Nat.lcm_pos (by norm_num) (by omega))⟩
    (∏ u : (ZMod (Nat.lcm 4 d))ˣ,
        Complex.cyclotomicRingHom (Nat.lcm 4 d) u (dft A (ℓ / d))) =
      ∏ u : (ZMod (Nat.lcm 4 d))ˣ,
        Complex.cyclotomicRingHom (Nat.lcm 4 d) u (dft A (3 * (ℓ / d))) := by
  dsimp only; let n : ℕ := Nat.lcm 4 d
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.lcm_pos (by norm_num) (by omega))⟩
  have h4 : 4 ∣ n := Nat.dvd_lcm_left 4 d
  let m : ℕ := if d % 4 = 2 then d + 3 else 2 * d + 3
  have hm4 : m % 4 = 1 := by dsimp [m]; split_ifs <;> omega
  have hmd : m % d = 3 % d := by
    dsimp [m]; split_ifs
    · exact Nat.add_mod_left d 3
    · rw [add_comm, mul_comm 2 d, Nat.add_mul_mod_self_left]
  have hm_cop4 : m.Coprime 4 := (Nat.coprime_two_right.mpr ⟨m / 2, by omega⟩).pow_right 2
  have hm_copd : m.Coprime d := by
    rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmd, ← Nat.gcd_rec, Nat.gcd_comm]
  let v : (ZMod n)ˣ := ZMod.unitOfCoprime m
    ((hm_cop4.mul_right hm_copd).coprime_dvd_right (Nat.lcm_dvd_mul 4 d))
  have hv_mem : v ∈ ZMod.modFourOneSubgroup n := by
    rwa [ZMod.mem_modFourOneSubgroup_iff h4, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.mod_mod_of_dvd m h4]
  have hv_mod_d : (v : ZMod n).val % d = 3 % d := by
    rwa [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_mod_of_dvd m (Nat.dvd_lcm_right 4 d)]
  have hdft_conj : Complex.cyclotomicRingHom n v (dft A (ℓ / d)) = dft A (3 * (ℓ / d)) := by
    have h1 := cyclotomicRingHom_dft_of_dvd h4 (Nat.dvd_lcm_right 4 d) hℓ hd1 hd hA 1 hv_mem
    rw [one_mul, mul_one, hv_mod_d] at h1; rw [h1]
    conv_rhs => rw [← dft_mod A (3 * (ℓ / d))]
    congr 1; let k : ℕ := ℓ / d
    have hmul : k * d = ℓ := by rw [mul_comm]; exact Nat.mul_div_cancel' hd
    change (3 % d) * k = (3 * k) % ℓ
    rw [← hmul, mul_comm (3 % d) k, mul_comm 3 k, Nat.mul_mod_mul_left]
  have hz1 : dft A (ℓ / d) ∈ Algebra.adjoin ℤ {w : ℂ | w ^ n = 1} := by
    simpa only [one_mul] using dft_mem_adjoin_roots hℓ hd1 hd hA 1
  let x : Complex.cyclotomicIntermediateField n :=
    ⟨dft A (ℓ / d), Complex.mem_cyclotomicIntermediateField_of_mem_adjoin_int hz1⟩
  change (∏ u : (ZMod n)ˣ, Complex.cyclotomicRingHom n u (dft A (ℓ / d))) =
    ∏ u : (ZMod n)ˣ, Complex.cyclotomicRingHom n u (dft A (3 * (ℓ / d)))
  rw [← hdft_conj]
  have hterm₁ (u : (ZMod n)ˣ) : Complex.cyclotomicRingHom n u (dft A (ℓ / d)) =
      (Complex.cyclotomicSubfieldAut n u x : ℂ) := by
    change Complex.cyclotomicRingHom n u (x : ℂ) = _
    rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe]
  have hterm₂ (u : (ZMod n)ˣ) :
      Complex.cyclotomicRingHom n u (Complex.cyclotomicRingHom n v (dft A (ℓ / d))) =
        (Complex.cyclotomicSubfieldAut n (u * v) x : ℂ) := by
    rw [hterm₁ v, Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe,
      Complex.cyclotomicSubfieldAut_mul_apply]
  simp_rw [hterm₂, hterm₁]
  exact Fintype.prod_equiv (Equiv.mulRight v).symm _ _ fun u ↦ by
    rw [Equiv.mulRight_symm_apply, inv_mul_cancel_right]

private lemma theorem_seven_base_aux {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d) (hd : d ∣ ℓ)
    {A : Fin ℓ → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) (s : ℕ) :
    let n : ℕ := Nat.lcm 4 d
    let _ : NeZero n := ⟨Nat.ne_of_gt (Nat.lcm_pos (by norm_num) (by omega))⟩
    ∃ M : ℤ,
      (∏ u : (ZMod n)ˣ, Complex.cyclotomicRingHom n u (dft A (s * (ℓ / d)))) = (M : ℂ) ∧
      (∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter (· ∈ ZMod.modFourOneSubgroup n),
        Complex.cyclotomicRingHom n u ((psd A (s * (ℓ / d)) : ℝ) : ℂ)) = (M : ℂ) ∧
      (∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter (· ∈ ZMod.modFourOneSubgroup n),
        psd A (((u : ZMod n).val * s % d) * (ℓ / d))) = (M : ℝ) ∧
      0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
        (p = 2 ∨ p % 4 = 1) ∧
        ∀ q : ℕ, q.Prime → 2 < q → q ∣ n → p = q ∨ Odd (orderOf (p : ZMod q))) := by
  dsimp only; let n : ℕ := Nat.lcm 4 d
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.lcm_pos (by norm_num) (by omega))⟩
  have h4 : 4 ∣ n := Nat.dvd_lcm_left 4 d
  have hz : dft A (s * (ℓ / d)) ∈ Algebra.adjoin ℤ {w : ℂ | w ^ n = 1} :=
    dft_mem_adjoin_roots hℓ hd1 hd hA s
  obtain ⟨M, ⟨hprod, hnonneg, hM_rel, hprimes⟩, _⟩ :=
    Complex.cyclotomic_int_norm_obstruction h4 hz
  have hrel_psd : (∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
        (· ∈ ZMod.modFourOneSubgroup n),
      psd A (((u : ZMod n).val * s % d) * (ℓ / d))) = (M : ℝ) :=
    (normSq_cyclotomicRelNormFour_dft hℓ hd1 hd hA s).symm.trans hM_rel.symm
  have hpsi_psd : (∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
        (· ∈ ZMod.modFourOneSubgroup n),
      Complex.cyclotomicRingHom n u ((psd A (s * (ℓ / d)) : ℝ) : ℂ)) = (M : ℂ) := by
    have hcongr : ∀ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter (· ∈ ZMod.modFourOneSubgroup n),
        Complex.cyclotomicRingHom n u ((psd A (s * (ℓ / d)) : ℝ) : ℂ) =
          ((psd A (((u : ZMod n).val * s % d) * (ℓ / d)) : ℝ) : ℂ) := fun u hu ↦ by
      rw [psd_eq_norm_dft_sq, cyclotomicRingHom_normSq_eq
          (Complex.mem_cyclotomicIntermediateField_of_mem_adjoin_int hz) u,
        cyclotomicRingHom_dft_of_dvd h4 (Nat.dvd_lcm_right 4 d) hℓ hd1 hd hA s
          (Finset.mem_filter.mp hu).2, ← psd_eq_norm_dft_sq]
    rw [Finset.prod_congr rfl hcongr, ← Complex.ofReal_prod, hrel_psd, Complex.ofReal_intCast]
  exact ⟨M, hprod, hpsi_psd, hrel_psd, hnonneg, hprimes⟩

/-- For $0 < \ell$, $1 < d$ with $d \mid \ell$, $n = \mathrm{lcm}(4, d)$, and any quaternary
sequence $A : \mathrm{Fin}\,\ell \to \mathbb{C}$, the global cyclotomic norm of
$\mathrm{DFT}(A, \ell / d)$, the $U_4$-relative product of $\mathrm{PSD}(A, \ell / d)$, and
$\prod_{j=0, \gcd(4j+1, n)=1}^{n/4 - 1} \mathrm{PSD}(A, (4j+1 \bmod d)(\ell / d))$ all equal a
unique nonnegative integer $M \in \mathbb{Z}$ whose nonzero square-free part has only prime
divisors $p$ satisfying $p = 2 \vee p \equiv 1 \pmod{4}$ and
$p = q \vee \mathrm{Odd}(\mathrm{ord}_q(p))$ for every odd prime $q \mid n$. -/
theorem theorem_seven_one {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d) (hd : d ∣ ℓ)
    {A : Fin ℓ → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    let _ : NeZero (Nat.lcm 4 d) := ⟨Nat.ne_of_gt (Nat.lcm_pos (by norm_num) (by omega))⟩
    ∃! M : ℤ,
      (∏ u : (ZMod (Nat.lcm 4 d))ˣ,
          Complex.cyclotomicRingHom (Nat.lcm 4 d) u (dft A (ℓ / d))) = (M : ℂ) ∧
      (∏ u ∈ (Finset.univ : Finset (ZMod (Nat.lcm 4 d))ˣ).filter
          (· ∈ ZMod.modFourOneSubgroup (Nat.lcm 4 d)),
        Complex.cyclotomicRingHom (Nat.lcm 4 d) u ((psd A (ℓ / d) : ℝ) : ℂ)) = (M : ℂ) ∧
      (∏ u ∈ (Finset.univ : Finset (ZMod (Nat.lcm 4 d))ˣ).filter
          (· ∈ ZMod.modFourOneSubgroup (Nat.lcm 4 d)),
        psd A (((u : ZMod (Nat.lcm 4 d)).val % d) * (ℓ / d))) = (M : ℝ) ∧
      (∏ j ∈ (Finset.range (Nat.lcm 4 d / 4)).filter
          (fun j ↦ (4 * j + 1).Coprime (Nat.lcm 4 d)),
        psd A (((4 * j + 1) % d) * (ℓ / d))) = (M : ℝ) ∧
      0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
        (p = 2 ∨ p % 4 = 1) ∧
        ∀ q : ℕ, q.Prime → 2 < q → q ∣ Nat.lcm 4 d →
          p = q ∨ Odd (orderOf (p : ZMod q))) := by
  dsimp only; let n : ℕ := Nat.lcm 4 d
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.lcm_pos (by norm_num) (by omega))⟩
  have h4 : 4 ∣ n := Nat.dvd_lcm_left 4 d
  obtain ⟨M, hprod, hpsi_psd, hrel_psd, hnonneg, hprimes⟩ := theorem_seven_base_aux hℓ hd1 hd hA 1
  simp only [one_mul, mul_one] at hprod hpsi_psd hrel_psd
  have hfilt : (Finset.univ : Finset (ZMod n)ˣ).filter (· ∈ ZMod.modFourOneSubgroup n) =
      (Finset.univ : Finset (ZMod n)ˣ).filter
        (fun u : (ZMod n)ˣ ↦ ZMod.val (u : ZMod n) % 4 = 1) := by
    ext u; simp [ZMod.mem_modFourOneSubgroup_iff h4]
  have hrange_psd : (∏ j ∈ (Finset.range (n / 4)).filter (fun j ↦ (4 * j + 1).Coprime n),
        psd A (((4 * j + 1) % d) * (ℓ / d))) = (M : ℝ) := by
    rw [← prod_units_mod_four_eq_prod_range h4 (by norm_num)
      (fun m ↦ psd A ((m % d) * (ℓ / d))), ← hfilt, hrel_psd]
  exact ⟨M, ⟨hprod, hpsi_psd, hrel_psd, hrange_psd, hnonneg, hprimes⟩,
    fun M' ⟨hprod', _, _, _, _, _⟩ ↦ Int.cast_injective (hprod'.symm.trans hprod)⟩

private lemma theorem_seven_mod_four_three_aux {ℓ d s : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d)
    (hd : d ∣ ℓ) (h4d : 4 ∣ d) (hs4 : s % 4 = 3) (hscop : s.Coprime d)
    {A : Fin ℓ → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    let n : ℕ := Nat.lcm 4 d
    let _ : NeZero n := ⟨Nat.ne_of_gt (Nat.lcm_pos (by norm_num) (by omega))⟩
    ∃! M : ℤ,
      (∏ u : (ZMod n)ˣ, Complex.cyclotomicRingHom n u (dft A (s * (ℓ / d)))) = (M : ℂ) ∧
      (∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter (· ∈ ZMod.modFourOneSubgroup n),
        Complex.cyclotomicRingHom n u ((psd A (s * (ℓ / d)) : ℝ) : ℂ)) = (M : ℂ) ∧
      (∏ j ∈ (Finset.range (n / 4)).filter (fun j ↦ (4 * j + 3).Coprime n),
        psd A (((4 * j + 3) % d) * (ℓ / d))) = (M : ℝ) ∧
      0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
        (p = 2 ∨ p % 4 = 1) ∧
        ∀ q : ℕ, q.Prime → 2 < q → q ∣ n → p = q ∨ Odd (orderOf (p : ZMod q))) := by
  dsimp only; let n : ℕ := Nat.lcm 4 d; have hn_eq : n = d := Nat.lcm_eq_right h4d
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.lcm_pos (by norm_num) (by omega))⟩
  have h4 : 4 ∣ n := Nat.dvd_lcm_left 4 d
  obtain ⟨M, hprod, hpsi_psd, hrel_psd, hnonneg, hprimes⟩ := theorem_seven_base_aux hℓ hd1 hd hA s
  let v : (ZMod n)ˣ := ZMod.unitOfCoprime s (hn_eq ▸ hscop)
  have hv_mod4 : (v : ZMod n).val % 4 = 3 := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_mod_of_dvd s h4, hs4]
  have hmul_bij : (∏ u ∈ (Finset.univ : Finset (ZMod n)ˣ).filter (· ∈ ZMod.modFourOneSubgroup n),
        psd A (((u : ZMod n).val * s % d) * (ℓ / d))) =
      ∏ w ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
          (fun w : (ZMod n)ˣ ↦ ZMod.val (w : ZMod n) % 4 = 3),
        psd A ((ZMod.val (w : ZMod n) % d) * (ℓ / d)) := by
    refine Finset.prod_bij (fun u _ ↦ u * v) (fun u hu ↦ ?_)
      (fun _ _ _ _ h ↦ mul_right_cancel (b := v) h) (fun w hw ↦ ?_) (fun u _ ↦ ?_)
    · rw [Finset.mem_filter, ZMod.mem_modFourOneSubgroup_iff h4] at hu
      rw [Finset.mem_filter, Units.val_mul, ZMod.val_mul, Nat.mod_mod_of_dvd _ h4, Nat.mul_mod,
        hu.2, hv_mod4]
      exact ⟨Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_filter] at hw
      refine ⟨w * v⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_right w v⟩
      rw [ZMod.mem_modFourOneSubgroup_iff h4]
      have h1 : ZMod.val (((w * v⁻¹) * v : (ZMod n)ˣ) : ZMod n) % 4 = 3 := by
        rw [inv_mul_cancel_right, hw.2]
      have h2 : ZMod.val (((w * v⁻¹) * v : (ZMod n)ˣ) : ZMod n) % 4 =
          (ZMod.val ((w * v⁻¹ : (ZMod n)ˣ) : ZMod n) % 4) * 3 % 4 := by
        rw [Units.val_mul, ZMod.val_mul, Nat.mod_mod_of_dvd _ h4, Nat.mul_mod, hv_mod4]
      have h3 := h1.symm.trans h2; omega
    · congr 2; rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.val_mul, ZMod.val_natCast,
        Nat.mul_mod_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_right 4 d)]
  have hrange_psd : (∏ j ∈ (Finset.range (n / 4)).filter (fun j ↦ (4 * j + 3).Coprime n),
        psd A (((4 * j + 3) % d) * (ℓ / d))) = (M : ℝ) := by
    rw [← prod_units_mod_four_eq_prod_range h4 (by norm_num)
      (fun m ↦ psd A ((m % d) * (ℓ / d))), ← hmul_bij, hrel_psd]
  exact ⟨M, ⟨hprod, hpsi_psd, hrange_psd, hnonneg, hprimes⟩,
    fun M' ⟨hprod', _, _, _, _⟩ ↦ Int.cast_injective (hprod'.symm.trans hprod)⟩

/-- When $4 \mid d$ and $\gcd(3, d) = 1$ ($0 < \ell$, $1 < d$, $d \mid \ell$), the global
cyclotomic norm of $\mathrm{DFT}(A, 3(\ell / d))$, the $U_4$-relative product of
$\mathrm{PSD}(A, 3(\ell / d))$, and
$\prod_{j=0, \gcd(4j+3, n)=1}^{n/4 - 1} \mathrm{PSD}(A, (4j+3 \bmod d)(\ell / d))$ all equal a
unique nonnegative integer $M \in \mathbb{Z}$ satisfying the same prime-divisor obstructions as
in `theorem_seven_one`. -/
theorem theorem_seven_three_of_coprime {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d) (hd : d ∣ ℓ)
    (h4d : 4 ∣ d) (hcop3 : Nat.Coprime 3 d) {A : Fin ℓ → ℂ}
    (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    let _ : NeZero (Nat.lcm 4 d) := ⟨Nat.ne_of_gt (Nat.lcm_pos (by norm_num) (by omega))⟩
    ∃! M : ℤ,
      (∏ u : (ZMod (Nat.lcm 4 d))ˣ,
          Complex.cyclotomicRingHom (Nat.lcm 4 d) u (dft A (3 * (ℓ / d)))) = (M : ℂ) ∧
      (∏ u ∈ (Finset.univ : Finset (ZMod (Nat.lcm 4 d))ˣ).filter
          (· ∈ ZMod.modFourOneSubgroup (Nat.lcm 4 d)),
        Complex.cyclotomicRingHom (Nat.lcm 4 d) u ((psd A (3 * (ℓ / d)) : ℝ) : ℂ)) = (M : ℂ) ∧
      (∏ j ∈ (Finset.range (Nat.lcm 4 d / 4)).filter
          (fun j ↦ (4 * j + 3).Coprime (Nat.lcm 4 d)),
        psd A (((4 * j + 3) % d) * (ℓ / d))) = (M : ℝ) ∧
      0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
        (p = 2 ∨ p % 4 = 1) ∧
        ∀ q : ℕ, q.Prime → 2 < q → q ∣ Nat.lcm 4 d →
          p = q ∨ Odd (orderOf (p : ZMod q))) :=
  theorem_seven_mod_four_three_aux hℓ hd1 hd h4d (by norm_num) hcop3 hA

/-- Unconditionally for every $4 \mid d$ ($0 < \ell$, $1 < d$, $d \mid \ell$, without requiring
$\gcd(3, d) = 1$), replacing $3$ by $d - 1$ identifies
$\prod_{j=0, \gcd(4j+3, n)=1}^{n/4 - 1} \mathrm{PSD}(A, (4j+3 \bmod d)(\ell / d))$ with the
global cyclotomic norm of $\mathrm{DFT}(A, (d - 1)(\ell / d))$, hence with a nonnegative integer
$M \in \mathbb{Z}$ whose nonzero square-free part has only prime divisors satisfying
$p = 2 \vee p \equiv 1 \pmod{4}$ and $p = q \vee \mathrm{Odd}(\mathrm{ord}_q(p))$ for every odd
prime $q \mid n$. -/
theorem theorem_seven_three_rhs {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d) (hd : d ∣ ℓ)
    (h4d : 4 ∣ d) {A : Fin ℓ → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    let _ : NeZero (Nat.lcm 4 d) := ⟨Nat.ne_of_gt (Nat.lcm_pos (by norm_num) (by omega))⟩
    ∃! M : ℤ,
      (∏ u : (ZMod (Nat.lcm 4 d))ˣ,
          Complex.cyclotomicRingHom (Nat.lcm 4 d) u (dft A ((d - 1) * (ℓ / d)))) = (M : ℂ) ∧
      (∏ u ∈ (Finset.univ : Finset (ZMod (Nat.lcm 4 d))ˣ).filter
          (· ∈ ZMod.modFourOneSubgroup (Nat.lcm 4 d)),
        Complex.cyclotomicRingHom (Nat.lcm 4 d) u ((psd A ((d - 1) * (ℓ / d)) : ℝ) : ℂ)) =
          (M : ℂ) ∧
      (∏ j ∈ (Finset.range (Nat.lcm 4 d / 4)).filter
          (fun j ↦ (4 * j + 3).Coprime (Nat.lcm 4 d)),
        psd A (((4 * j + 3) % d) * (ℓ / d))) = (M : ℝ) ∧
      0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
        (p = 2 ∨ p % 4 = 1) ∧
        ∀ q : ℕ, q.Prime → 2 < q → q ∣ Nat.lcm 4 d →
          p = q ∨ Odd (orderOf (p : ZMod q))) := by
  have hd4_ge : 4 ≤ d := Nat.le_of_dvd (by omega) h4d
  have hcop : (d - 1).Coprime d := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using
      (Nat.coprime_self_add_right (m := d - 1) (n := 1)).mpr (Nat.coprime_one_right _)
  exact theorem_seven_mod_four_three_aux hℓ hd1 hd h4d (by omega) hcop hA

private lemma coprime_lcm_mod_pos_lt {ℓ d m : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d) (hd : d ∣ ℓ)
    (hcop : m.Coprime (Nat.lcm 4 d)) :
    1 ≤ (m % d) * (ℓ / d) ∧ (m % d) * (ℓ / d) < ℓ := by
  have hmod_ne : m % d ≠ 0 := fun h0 ↦ by
    have := Nat.eq_one_of_dvd_coprimes (hcop.coprime_dvd_right (Nat.dvd_lcm_right 4 d))
      (Nat.dvd_of_mod_eq_zero h0) dvd_rfl; omega
  have hk_pos : 0 < ℓ / d := Nat.div_pos (Nat.le_of_dvd hℓ hd) (by omega)
  exact ⟨Nat.mul_pos (Nat.pos_of_ne_zero hmod_ne) hk_pos,
    (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt m (by omega)) hk_pos).trans_eq
      (Nat.mul_div_cancel' hd)⟩

/-- Combined Chinese remainder modulus $4 \prod_{q \mid n,\, q > 2} q$ for the prime-divisor
obstructions of Section 4, where $q$ ranges over all odd prime divisors of $n$. -/
def oddPrimeRadFour (n : ℕ) : ℕ := 4 * ∏ q ∈ n.primeFactors.filter (2 < ·), q

/-- Definitional unfolding of `oddPrimeRadFour`. -/
theorem oddPrimeRadFour_def (n : ℕ) :
    oddPrimeRadFour n = 4 * ∏ q ∈ n.primeFactors.filter (2 < ·), q := by rfl

private lemma crt_combined_modulus_imp {n p₁ p₂ : ℕ} (h4 : 4 ∣ n) (hp₁ : p₁.Prime)
    (hc₁ : p₁.Coprime n) (hmod : p₁ ≡ p₂ [MOD oddPrimeRadFour n])
    (h₁ : (p₁ = 2 ∨ p₁ % 4 = 1) ∧
      ∀ q : ℕ, q.Prime → 2 < q → q ∣ n → (p₁ = q ∨ Odd (orderOf (p₁ : ZMod q)))) :
    (p₂ = 2 ∨ p₂ % 4 = 1) ∧
      ∀ q : ℕ, q.Prime → 2 < q → q ∣ n → (p₂ = q ∨ Odd (orderOf (p₂ : ZMod q))) := by
  have hn0 : n ≠ 0 := fun h0 ↦ hp₁.ne_one (by simpa [h0] using hc₁)
  have hp₁2 : p₁ ≠ 2 := fun h2 ↦ absurd
    (Nat.eq_one_of_dvd_coprimes (h2 ▸ hc₁) dvd_rfl (dvd_trans (by norm_num) h4)) (by norm_num)
  have hmod4 : p₁ % 4 = p₂ % 4 := hmod.of_dvd ⟨_, oddPrimeRadFour_def n⟩
  refine ⟨Or.inr (hmod4 ▸ h₁.1.resolve_left hp₁2), fun q hq hq2 hqn ↦ ?_⟩
  have hp₁q : p₁ ≠ q := fun heq ↦
    hq.ne_one (Nat.eq_one_of_dvd_coprimes (heq ▸ hc₁) dvd_rfl hqn)
  have hqdvd : q ∣ oddPrimeRadFour n := oddPrimeRadFour_def n ▸ dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩, hq2⟩)) 4
  have hcast : (p₁ : ZMod q) = (p₂ : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff p₁ p₂ q).mpr (hmod.of_dvd hqdvd)
  exact Or.inr (hcast ▸ (h₁.2 q hq hq2 hqn).resolve_left hp₁q)

/-- For primes $p_1, p_2$ coprime to $n$ ($4 \mid n$) congruent modulo
`oddPrimeRadFour n` $= 4 \prod_{q \mid n,\, q > 2} q$, the combined modulo-$4$ and odd-prime
multiplicative-order conditions hold for $p_1$ if and only if they hold for $p_2$. -/
theorem crt_combined_modulus {n p₁ p₂ : ℕ} (h4 : 4 ∣ n) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hc₁ : p₁.Coprime n) (hc₂ : p₂.Coprime n) (hmod : p₁ ≡ p₂ [MOD oddPrimeRadFour n]) :
    ((p₁ = 2 ∨ p₁ % 4 = 1) ∧
      ∀ q : ℕ, q.Prime → 2 < q → q ∣ n → (p₁ = q ∨ Odd (orderOf (p₁ : ZMod q)))) ↔
    ((p₂ = 2 ∨ p₂ % 4 = 1) ∧
      ∀ q : ℕ, q.Prime → 2 < q → q ∣ n → (p₂ = q ∨ Odd (orderOf (p₂ : ZMod q)))) :=
  ⟨crt_combined_modulus_imp h4 hp₁ hc₁ hmod, crt_combined_modulus_imp h4 hp₂ hc₂ hmod.symm⟩

private lemma complementary_prod_of_rhs_aux {ℓ d r : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d) (hd : d ∣ ℓ)
    {A B : Fin ℓ → ℂ} (hAB : IsQuaternaryLegendrePair A B) {M : ℤ}
    (hrange : (∏ j ∈ (Finset.range (Nat.lcm 4 d / 4)).filter
        (fun j ↦ (4 * j + r).Coprime (Nat.lcm 4 d)),
      psd B (((4 * j + r) % d) * (ℓ / d))) = (M : ℝ))
    (hnonneg : 0 ≤ M)
    (hprimes : M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
      (p = 2 ∨ p % 4 = 1) ∧
      ∀ q : ℕ, q.Prime → 2 < q → q ∣ Nat.lcm 4 d → p = q ∨ Odd (orderOf (p : ZMod q))) :
    ∃! M' : ℤ,
      (∏ j ∈ (Finset.range (Nat.lcm 4 d / 4)).filter
          (fun j ↦ (4 * j + r).Coprime (Nat.lcm 4 d)),
        (2 * (ℓ : ℝ) + 2 - psd A (((4 * j + r) % d) * (ℓ / d)))) = (M' : ℝ) ∧
      0 ≤ M' ∧
      (M' ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M' : ℚ).squarefreePart →
        (p = 2 ∨ p % 4 = 1) ∧
        ∀ q : ℕ, q.Prime → 2 < q → q ∣ Nat.lcm 4 d → p = q ∨ Odd (orderOf (p : ZMod q))) := by
  have hcongr : (∏ j ∈ (Finset.range (Nat.lcm 4 d / 4)).filter
        (fun j ↦ (4 * j + r).Coprime (Nat.lcm 4 d)),
      (2 * (ℓ : ℝ) + 2 - psd A (((4 * j + r) % d) * (ℓ / d)))) = (M : ℝ) := by
    rw [← hrange]; refine Finset.prod_congr rfl fun j hj ↦ ?_
    rcases coprime_lcm_mod_pos_lt hℓ hd1 hd (Finset.mem_filter.mp hj).2 with ⟨hs1, hsℓ⟩
    linarith [hAB.psd_add_eq hs1 hsℓ]
  exact ⟨M, ⟨hcongr, hnonneg, hprimes⟩,
    fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans hcongr)⟩

/-- For any quaternary Legendre pair $(A, B)$ of length $\ell > 0$ and divisor $d > 1$ of $\ell$,
the complementary product
$\prod_{j=0, \gcd(4j+1, n)=1}^{n/4 - 1} (2\ell + 2 - \mathrm{PSD}(A, (4j+1 \bmod d)(\ell / d)))$
($n = \mathrm{lcm}(4, d)$) equals a unique nonnegative integer $M$ satisfying the cyclotomic
prime-divisor obstructions. -/
theorem complementary_prod_one {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d) (hd : d ∣ ℓ)
    {A B : Fin ℓ → ℂ} (hAB : IsQuaternaryLegendrePair A B) :
    ∃! M : ℤ,
      (∏ j ∈ (Finset.range (Nat.lcm 4 d / 4)).filter
          (fun j ↦ (4 * j + 1).Coprime (Nat.lcm 4 d)),
        (2 * (ℓ : ℝ) + 2 - psd A (((4 * j + 1) % d) * (ℓ / d)))) = (M : ℝ) ∧
      0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
        (p = 2 ∨ p % 4 = 1) ∧
        ∀ q : ℕ, q.Prime → 2 < q → q ∣ Nat.lcm 4 d →
          p = q ∨ Odd (orderOf (p : ZMod q))) := by
  obtain ⟨M, ⟨-, -, -, hrange, hnonneg, hprimes⟩, _⟩ :=
    theorem_seven_one hℓ hd1 hd (isQuaternaryLegendrePair_iff.mp hAB).2.1
  exact complementary_prod_of_rhs_aux hℓ hd1 hd hAB hrange hnonneg hprimes

/-- For any quaternary Legendre pair $(A, B)$ of length $\ell > 0$ and divisor $d > 1$ of $\ell$
with $4 \mid d$, the complementary product
$\prod_{j=0, \gcd(4j+3, n)=1}^{n/4 - 1} (2\ell + 2 - \mathrm{PSD}(A, (4j+3 \bmod d)(\ell / d)))$
($n = \mathrm{lcm}(4, d) = d$) equals a unique nonnegative integer $M$ satisfying the cyclotomic
prime-divisor obstructions. -/
theorem complementary_prod_three {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d) (hd : d ∣ ℓ)
    (h4d : 4 ∣ d) {A B : Fin ℓ → ℂ} (hAB : IsQuaternaryLegendrePair A B) :
    ∃! M : ℤ,
      (∏ j ∈ (Finset.range (Nat.lcm 4 d / 4)).filter
          (fun j ↦ (4 * j + 3).Coprime (Nat.lcm 4 d)),
        (2 * (ℓ : ℝ) + 2 - psd A (((4 * j + 3) % d) * (ℓ / d)))) = (M : ℝ) ∧
      0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
        (p = 2 ∨ p % 4 = 1) ∧
        ∀ q : ℕ, q.Prime → 2 < q → q ∣ Nat.lcm 4 d →
          p = q ∨ Odd (orderOf (p : ZMod q))) := by
  obtain ⟨M, ⟨-, -, hrange, hnonneg, hprimes⟩, _⟩ :=
    theorem_seven_three_rhs hℓ hd1 hd h4d (isQuaternaryLegendrePair_iff.mp hAB).2.1
  exact complementary_prod_of_rhs_aux hℓ hd1 hd hAB hrange hnonneg hprimes

/-- Generalization of `complementary_prod_three` to every divisor $d > 1$ of $\ell$ (dropping
$4 \mid d$): for any quaternary Legendre pair $(A, B)$ of length $\ell > 0$, the complementary
product
$\prod_{j=0, \gcd(4j+3, n)=1}^{n/4 - 1} (2\ell + 2 - \mathrm{PSD}(A, (4j+3 \bmod d)(\ell / d)))$
($n = \mathrm{lcm}(4, d)$) equals a unique nonnegative integer $M$ satisfying the cyclotomic
prime-divisor obstructions. -/
theorem complementary_prod_three_any_d {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd1 : 1 < d) (hd : d ∣ ℓ)
    {A B : Fin ℓ → ℂ} (hAB : IsQuaternaryLegendrePair A B) :
    ∃! M : ℤ,
      (∏ j ∈ (Finset.range (Nat.lcm 4 d / 4)).filter
          (fun j ↦ (4 * j + 3).Coprime (Nat.lcm 4 d)),
        (2 * (ℓ : ℝ) + 2 - psd A (((4 * j + 3) % d) * (ℓ / d)))) = (M : ℝ) ∧
      0 ≤ M ∧
      (M ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (M : ℚ).squarefreePart →
        (p = 2 ∨ p % 4 = 1) ∧
        ∀ q : ℕ, q.Prime → 2 < q → q ∣ Nat.lcm 4 d →
          p = q ∨ Odd (orderOf (p : ZMod q))) := by
  rcases isQuaternaryLegendrePair_iff.mp hAB with ⟨hA, hB, -⟩
  have hAB_star : IsQuaternaryLegendrePair (star A) (star B) := by
    refine (isQuaternaryLegendrePair_iff_psd_add_eq
      (fun j ↦ star_mem_quaternaryAlphabet (hA j))
      (fun j ↦ star_mem_quaternaryAlphabet (hB j))).mpr fun s hs1 hsℓ ↦ ?_
    change psd (star A) s + psd (star B) s = 2 * (ℓ : ℝ) + 2
    rw [← psd_sub_eq_psd_conj A (le_of_lt hsℓ), ← psd_sub_eq_psd_conj B (le_of_lt hsℓ)]
    exact hAB.psd_add_eq (by omega) (by omega)
  obtain ⟨M, ⟨hrange, hnonneg, hprimes⟩, _⟩ := complementary_prod_one hℓ hd1 hd hAB_star
  let n : ℕ := Nat.lcm 4 d; have hn_pos : 0 < n := Nat.lcm_pos (by norm_num) (by omega)
  have h4 : 4 ∣ n := Nat.dvd_lcm_left 4 d; have hdn : d ∣ n := Nat.dvd_lcm_right 4 d
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  have : Fact (1 < n) := ⟨by have := Nat.le_of_dvd hn_pos h4; omega⟩
  have h40 : n % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  have hprod_eq : (∏ j ∈ (Finset.range (n / 4)).filter (fun j ↦ (4 * j + 3).Coprime n),
        (2 * (ℓ : ℝ) + 2 - psd A (((4 * j + 3) % d) * (ℓ / d)))) =
      ∏ j ∈ (Finset.range (n / 4)).filter (fun j ↦ (4 * j + 1).Coprime n),
        (2 * (ℓ : ℝ) + 2 - psd (star A) (((4 * j + 1) % d) * (ℓ / d))) := by
    rw [← prod_units_mod_four_eq_prod_range h4 (by norm_num)
        (fun m ↦ 2 * (ℓ : ℝ) + 2 - psd A ((m % d) * (ℓ / d))),
      ← prod_units_mod_four_eq_prod_range h4 (by norm_num)
        (fun m ↦ 2 * (ℓ : ℝ) + 2 - psd (star A) ((m % d) * (ℓ / d)))]; symm
    refine Finset.prod_bij (fun u _ ↦ -u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun w hw ↦ ⟨-w, ?_, neg_neg w⟩) (fun u _ ↦ ?_)
    · rw [Finset.mem_filter] at hu ⊢; have := ZMod.val_lt (u : ZMod n)
      rw [Units.val_neg, ZMod.neg_val, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Units.ne_zero u)]
      exact ⟨Finset.mem_univ _, by omega⟩
    · rw [Finset.mem_filter] at hw ⊢; have := ZMod.val_lt (w : ZMod n)
      rw [Units.val_neg, ZMod.neg_val, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Units.ne_zero w)]
      exact ⟨Finset.mem_univ _, by omega⟩
    · have hval_lt : ZMod.val (u : ZMod n) < n := ZMod.val_lt _
      let r : ℕ := ZMod.val (u : ZMod n) % d
      have hr0 : r ≠ 0 := fun h0 ↦ by
        have := Nat.eq_one_of_dvd_coprimes ((ZMod.val_coe_unit_coprime u).coprime_dvd_right hdn)
          (Nat.dvd_of_mod_eq_zero h0) dvd_rfl; omega
      have hr_lt : r < d := Nat.mod_lt _ (by omega); obtain ⟨qn, hqn⟩ := hdn
      have hmod_neg : (n - ZMod.val (u : ZMod n)) % d = d - r := by
        let qu : ℕ := ZMod.val (u : ZMod n) / d
        have hval_eq : ZMod.val (u : ZMod n) = d * qu + r := (Nat.div_add_mod _ d).symm
        have hqu_le : qu + 1 ≤ qn := by nlinarith
        have hsub : n - ZMod.val (u : ZMod n) = (d - r) + d * (qn - (qu + 1)) := by
          have : d * qu + d ≤ d * qn := by simpa [Nat.mul_succ] using Nat.mul_le_mul_left d hqu_le
          have : d * (qn - (qu + 1)) = d * qn - (d * qu + d) := by rw [Nat.mul_sub, Nat.mul_succ]
          omega
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [Units.val_neg, ZMod.neg_val,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Units.ne_zero u), hmod_neg,
        Nat.sub_mul, Nat.mul_div_cancel' hd,
        psd_sub_eq_psd_conj A (le_trans (Nat.mul_le_mul_right _ (le_of_lt hr_lt))
          (le_of_eq (Nat.mul_div_cancel' hd)))]
  exact ⟨M, ⟨hprod_eq.trans hrange, hnonneg, hprimes⟩,
    fun M' ⟨hM', _, _⟩ ↦ Int.cast_injective (α := ℝ) (hM'.symm.trans (hprod_eq.trans hrange))⟩

/-! ### Section 4 Erratum Counterexample ($\ell = 12$) -/

/-- First sequence of a normalized length-$12$ quaternary Legendre pair witnessing the failure of
the unguarded $3\ell/d$ norm-product identities when $3 \mid d$. -/
def erratumSeqA12 : Fin 12 → ℂ := ![1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1]

/-- Definitional unfolding of `erratumSeqA12`. -/
theorem erratumSeqA12_def :
    erratumSeqA12 = ![1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1] := by rfl

/-- Second sequence of a normalized length-$12$ quaternary Legendre pair witnessing the failure of
the unguarded $3\ell/d$ norm-product identities when $3 \mid d$. -/
noncomputable def erratumSeqB12 : Fin 12 → ℂ :=
  ![1, 1, -1, 1, 1, -1, -1, 1, Complex.I, 1, -1, -1]

/-- Definitional unfolding of `erratumSeqB12`. -/
theorem erratumSeqB12_def :
    erratumSeqB12 = ![1, 1, -1, 1, 1, -1, -1, 1, Complex.I, 1, -1, -1] := by rfl

private lemma sum_fin_twelve {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ j : Fin 12, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  iterate 6 rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_six]; rfl

private lemma paf_erratumSeqB12 :
    paf erratumSeqB12 0 = 12 ∧ paf erratumSeqB12 1 = -2 ∧ paf erratumSeqB12 2 = -6 ∧
    paf erratumSeqB12 3 = 2 ∧ paf erratumSeqB12 4 = 2 ∧ paf erratumSeqB12 5 = -2 ∧
    paf erratumSeqB12 6 = 2 ∧ paf erratumSeqB12 7 = -2 ∧ paf erratumSeqB12 8 = 2 ∧
    paf erratumSeqB12 9 = 2 ∧ paf erratumSeqB12 10 = -6 ∧ paf erratumSeqB12 11 = -2 := by
  simp only [paf_def, erratumSeqB12_def, sum_fin_twelve]; norm_num [Complex.ext_iff]

/-- `(erratumSeqA12, erratumSeqB12)` is a normalized quaternary Legendre pair of length $12$
satisfying $a_0 = b_0 = 1$, $\sum_j a_j = 0$, and $\sum_j b_j = 1 + i$. -/
theorem isQuaternaryLegendrePair_erratumSeq12 :
    IsQuaternaryLegendrePair erratumSeqA12 erratumSeqB12 ∧
      erratumSeqA12 0 = 1 ∧ erratumSeqB12 0 = 1 ∧
      ∑ j, erratumSeqA12 j = 0 ∧ ∑ j, erratumSeqB12 j = 1 + Complex.I := by
  refine ⟨isQuaternaryLegendrePair_iff.mpr ⟨fun j ↦ ?_, fun j ↦ ?_, isLegendrePair_iff.mpr ?_⟩,
    by rw [erratumSeqA12_def]; rfl, by rw [erratumSeqB12_def]; rfl,
    by simp [erratumSeqA12_def, sum_fin_twelve],
    by simp only [erratumSeqB12_def, sum_fin_twelve]; norm_num [Complex.ext_iff]⟩
  · fin_cases j <;> simp [erratumSeqA12_def, mem_quaternaryAlphabet_iff]
  · fin_cases j <;> simp [erratumSeqB12_def, mem_quaternaryAlphabet_iff]
  · intro s hs1 hs6
    rcases paf_erratumSeqB12 with ⟨-, hb1, hb2, hb3, hb4, hb5, hb6, -, -, -, -, -⟩
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [hb1, hb2, hb3, hb4, hb5, hb6, paf_def, erratumSeqA12_def, sum_fin_twelve]

private lemma psd_erratumSeqB12_values :
    psd erratumSeqB12 0 = 2 ∧ psd erratumSeqB12 3 = 26 ∧ psd erratumSeqB12 4 = 26 ∧
    psd erratumSeqB12 7 = 2 ∧ psd erratumSeqB12 8 = 26 ∧ psd erratumSeqB12 11 = 2 := by
  let ζ : ℂ := primRoot 12
  have hζ : IsPrimitiveRoot ζ 12 := isPrimitiveRoot_primRoot (by norm_num)
  have h12 : ζ ^ 12 = 1 := primRoot_pow_eq_one 12
  have h6 : ζ ^ 6 = -1 := primRoot_pow_half_of_even (by norm_num) (by decide)
  have h2_ne : ζ ^ 2 + 1 ≠ 0 := fun h0 ↦ by
    have := hζ.dvd_of_pow_eq_one 4 (by linear_combination (ζ ^ 2 - 1) * h0); omega
  have h4 : ζ ^ 4 = ζ ^ 2 - 1 :=
    sub_eq_zero.mp (mul_left_cancel₀ h2_ne (by linear_combination h6))
  have h5 : ζ ^ 5 = ζ ^ 3 - ζ := by linear_combination ζ * h4
  have h7 : ζ ^ 7 = -ζ := by linear_combination ζ * h6
  have h8 : ζ ^ 8 = -ζ ^ 2 := by linear_combination ζ ^ 2 * h6
  have h9 : ζ ^ 9 = -ζ ^ 3 := by linear_combination ζ ^ 3 * h6
  have h10 : ζ ^ 10 = 1 - ζ ^ 2 := by linear_combination ζ ^ 4 * h6 - h4
  have h11 : ζ ^ 11 = ζ - ζ ^ 3 := by linear_combination ζ ^ 5 * h6 - h5
  have hmod (m : ℕ) : primRoot 12 ^ m = ζ ^ (m % 12) := by
    change ζ ^ m = ζ ^ (m % 12)
    nth_rw 1 [← Nat.div_add_mod m 12]; rw [pow_add, pow_mul, h12, one_pow, one_mul]
  rcases paf_erratumSeqB12 with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11⟩
  have hpsd0 : psd erratumSeqB12 0 = 2 := by
    rw [psd_zero, isQuaternaryLegendrePair_erratumSeq12.2.2.2.2, ← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply]
  have heval (s : ℕ) : ((psd erratumSeqB12 s : ℝ) : ℂ) =
      12 + (-2) * ζ ^ (s % 12) + (-6) * ζ ^ ((2 * s) % 12) + 2 * ζ ^ ((3 * s) % 12) +
      2 * ζ ^ ((4 * s) % 12) + (-2) * ζ ^ ((5 * s) % 12) + 2 * ζ ^ ((6 * s) % 12) +
      (-2) * ζ ^ ((7 * s) % 12) + 2 * ζ ^ ((8 * s) % 12) + 2 * ζ ^ ((9 * s) % 12) +
      (-6) * ζ ^ ((10 * s) % 12) + (-2) * ζ ^ ((11 * s) % 12) := by
    rw [psd_eq_sum_star_paf, sum_fin_twelve]; dsimp
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11]
    simp only [zero_mul, one_mul, map_neg, map_ofNat, hmod]; ring
  refine ⟨hpsd0, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply Complex.ofReal_injective; rw [heval]; norm_num [h4, h5, h6, h7, h8, h9, h10, h11]; ring

private lemma prod_cyclotomicRingHom_dft_twelve (s d : ℕ) (hd : d = 3 ∨ d = 12) :
    (∏ u : (ZMod 12)ˣ, Complex.cyclotomicRingHom 12 u (dft erratumSeqB12 (s * (12 / d)))) =
      ((psd erratumSeqB12 ((1 * s % d) * (12 / d)) *
        psd erratumSeqB12 ((5 * s % d) * (12 / d)) : ℝ) : ℂ) := by
  have hB := (isQuaternaryLegendrePair_iff.mp isQuaternaryLegendrePair_erratumSeq12.1).2.1
  have h4 : (4 : ℕ) ∣ 12 := by decide
  have hset : (Finset.univ : Finset (ZMod 12)ˣ).filter (· ∈ ZMod.modFourOneSubgroup 12) =
      {1, ZMod.unitOfCoprime 5 (by decide)} := by decide
  have go {d0 : ℕ} (hd1 : 1 < d0) (hdd : d0 ∣ 12) (hlcm : Nat.lcm 4 d0 = 12) :
      (∏ u : (ZMod 12)ˣ, Complex.cyclotomicRingHom 12 u (dft erratumSeqB12 (s * (12 / d0)))) =
        ((psd erratumSeqB12 ((1 * s % d0) * (12 / d0)) *
          psd erratumSeqB12 ((5 * s % d0) * (12 / d0)) : ℝ) : ℂ) := by
    have hz : dft erratumSeqB12 (s * (12 / d0)) ∈ Algebra.adjoin ℤ {w : ℂ | w ^ 12 = 1} := by
      have hz0 := dft_mem_adjoin_roots (by norm_num) hd1 hdd hB s; rwa [hlcm] at hz0
    obtain ⟨M, ⟨hprod, -, hrel, -⟩, _⟩ := Complex.cyclotomic_int_norm_obstruction h4 hz
    let x : Complex.cyclotomicIntermediateField 12 :=
      ⟨dft erratumSeqB12 (s * (12 / d0)),
        Complex.mem_cyclotomicIntermediateField_of_mem_adjoin_int hz⟩
    have hterm (u : (ZMod 12)ˣ) (hu : u ∈ ZMod.modFourOneSubgroup 12) :
        ‖(Complex.cyclotomicSubfieldAut 12 u x : ℂ)‖ ^ 2 =
          psd erratumSeqB12 (((u : ZMod 12).val * s % d0) * (12 / d0)) := by
      have hc : (Complex.cyclotomicSubfieldAut 12 u x : ℂ) =
          Complex.cyclotomicRingHom 12 u (x : ℂ) := by
        rw [Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe]
      rw [hc]
      change ‖Complex.cyclotomicRingHom 12 u (dft erratumSeqB12 (s * (12 / d0)))‖ ^ 2 = _
      rw [cyclotomicRingHom_dft_of_dvd h4 hdd (by norm_num) hd1 hdd hB s hu,
        psd_eq_norm_dft_sq]
    have h5m : ZMod.unitOfCoprime 5 (by decide) ∈ ZMod.modFourOneSubgroup 12 := by decide
    have h1v : ((1 : (ZMod 12)ˣ) : ZMod 12).val = 1 := by decide
    have h5v : ((ZMod.unitOfCoprime 5 (by decide) : (ZMod 12)ˣ) : ZMod 12).val = 5 := by decide
    have hrel_eq : ‖Complex.cyclotomicRelNormFour 12 x‖ ^ 2 =
        psd erratumSeqB12 ((1 * s % d0) * (12 / d0)) *
          psd erratumSeqB12 ((5 * s % d0) * (12 / d0)) := by
      rw [Complex.cyclotomicRelNormFour_def, norm_prod, ← Finset.prod_pow, hset,
        Finset.prod_pair (by decide), hterm 1 (Subgroup.one_mem _), hterm _ h5m, h1v, h5v]
    rw [hprod, ← Complex.ofReal_intCast, hrel, hrel_eq]
  rcases hd with rfl | rfl <;> exact go (by norm_num) (by norm_num) (by decide)

/-- Counterexample for $\ell = d = 12$ ($4 \mid d$, $3 \mid d$): on the normalized quaternary
Legendre pair `(erratumSeqA12, erratumSeqB12)`, the global cyclotomic norm of
$\mathrm{DFT}(B, 3(\ell / d))$ equals $676$, whereas
$\prod_{j=0, \gcd(4j+3, 12)=1}^{2} \mathrm{PSD}(B, (4j+3 \bmod 12)(\ell / d)) = 4 \ne 676$. -/
theorem erratum_theorem_seven_three_twelve :
    (∏ u : (ZMod 12)ˣ, Complex.cyclotomicRingHom 12 u (dft erratumSeqB12 (3 * (12 / 12)))) =
        676 ∧
      (∏ j ∈ (Finset.range 3).filter (fun j ↦ (4 * j + 3).Coprime 12),
        psd erratumSeqB12 (((4 * j + 3) % 12) * (12 / 12))) = 4 ∧
      (∏ u : (ZMod 12)ˣ, Complex.cyclotomicRingHom 12 u (dft erratumSeqB12 (3 * (12 / 12)))) ≠
        ((∏ j ∈ (Finset.range 3).filter (fun j ↦ (4 * j + 3).Coprime 12),
          psd erratumSeqB12 (((4 * j + 3) % 12) * (12 / 12)) : ℝ) : ℂ) := by
  rcases psd_erratumSeqB12_values with ⟨_, h3, _, h7, _, h11⟩
  have hlhs : (∏ u : (ZMod 12)ˣ,
      Complex.cyclotomicRingHom 12 u (dft erratumSeqB12 (3 * (12 / 12)))) = 676 := by
    rw [prod_cyclotomicRingHom_dft_twelve 3 12 (Or.inr rfl)]; norm_num [h3]
  have hrhs : (∏ j ∈ (Finset.range 3).filter (fun j ↦ (4 * j + 3).Coprime 12),
      psd erratumSeqB12 (((4 * j + 3) % 12) * (12 / 12))) = 4 := by
    have hfilt : (Finset.range 3).filter (fun j ↦ (4 * j + 3).Coprime 12) = {1, 2} := by decide
    rw [hfilt, Finset.prod_pair (by decide)]; norm_num [h7, h11]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Counterexample for $\ell = 12, d = 3$ ($4 \nmid d$, $3 \mid d$): on `erratumSeqB12`, the
global cyclotomic norm of $\mathrm{DFT}(B, \ell / d)$ equals $676$, whereas that of
$\mathrm{DFT}(B, 3(\ell / d))$ equals $4 \ne 676$. -/
theorem erratum_norm_dft_three_not_four_dvd :
    (∏ u : (ZMod 12)ˣ, Complex.cyclotomicRingHom 12 u (dft erratumSeqB12 (12 / 3))) = 676 ∧
      (∏ u : (ZMod 12)ˣ, Complex.cyclotomicRingHom 12 u (dft erratumSeqB12 (3 * (12 / 3)))) = 4 ∧
      (∏ u : (ZMod 12)ˣ, Complex.cyclotomicRingHom 12 u (dft erratumSeqB12 (12 / 3))) ≠
        ∏ u : (ZMod 12)ˣ, Complex.cyclotomicRingHom 12 u (dft erratumSeqB12 (3 * (12 / 3))) := by
  rcases psd_erratumSeqB12_values with ⟨h0, _, h4, _, h8, _⟩
  have h1 : (∏ u : (ZMod 12)ˣ,
      Complex.cyclotomicRingHom 12 u (dft erratumSeqB12 (12 / 3))) = 676 := by
    have h := prod_cyclotomicRingHom_dft_twelve 1 3 (Or.inl rfl)
    norm_num [h4, h8] at h ⊢; exact h
  have h3 : (∏ u : (ZMod 12)ˣ,
      Complex.cyclotomicRingHom 12 u (dft erratumSeqB12 (3 * (12 / 3)))) = 4 := by
    have h := prod_cyclotomicRingHom_dft_twelve 3 3 (Or.inl rfl)
    norm_num [h0] at h ⊢; exact h
  exact ⟨h1, h3, by rw [h1, h3]; norm_num⟩

/-! ### Example 8: Modulo-$12$ Obstruction and Exhaustive Counts for $\ell = 6$ -/

/-- For a Fermat prime $q = 2^s + 1$ and any prime $p$, the condition
$p = q \vee \mathrm{Odd}(\mathrm{ord}_q(p))$ implies $p = q \vee p \equiv 1 \pmod{q}$. -/
theorem prime_eq_or_mod_eq_one_of_fermat {q s p : ℕ} (hq : q.Prime) (hq_eq : q = 2 ^ s + 1)
    (hp : p.Prime) (hord : p = q ∨ Odd (orderOf (p : ZMod q))) :
    p = q ∨ p % q = 1 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · subst hq_eq; exact hp.eq_two_or_odd
  · rcases hord with rfl | hodd
    · exact Or.inl rfl
    · right; have : Fact q.Prime := ⟨hq⟩
      have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
        rcases (Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd with rfl; simp at hodd
      let u : (ZMod q)ˣ := ZMod.unitOfCoprime p hcop
      have hord_eq : orderOf (p : ZMod q) = orderOf u := by
        rw [← ZMod.coe_unitOfCoprime p hcop]
        exact orderOf_injective (Units.coeHom (ZMod q)) Units.coeHom_injective u
      have hdvd_card : orderOf (p : ZMod q) ∣ 2 ^ s := by
        have h := orderOf_dvd_card (x := u)
        rw [← hord_eq, ZMod.card_units_eq_totient, Nat.totient_prime hq] at h
        simpa [hq_eq] using h
      have hp1 : (p : ZMod q) = 1 := orderOf_eq_one_iff.mp
        (((Nat.coprime_two_right.mpr hodd).pow_right s).eq_one_of_dvd hdvd_card)
      have : Fact (1 < q) := ⟨by have := le_self_pow₀ (by norm_num : 1 ≤ 2) hs0; omega⟩
      simpa [ZMod.val_natCast, ZMod.val_one q] using congrArg ZMod.val hp1

/-- By the Chinese remainder theorem and primality, a prime $p$ satisfies both
$(p = 2 \vee p \equiv 1 \pmod{4})$ and $(p = 3 \vee p \equiv 1 \pmod{3})$ if and only if
$p \equiv 1 \pmod{12}$. -/
theorem example_eight_prime_mod_twelve {p : ℕ} (hp : p.Prime) :
    ((p = 2 ∨ p % 4 = 1) ∧ (p = 3 ∨ p % 3 = 1)) ↔ p % 12 = 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd <;> omega

/-- For any quaternary sequence $A : \mathrm{Fin}\,6 \to \mathbb{C}$, both products
$\mathrm{PSD}(A, 2)\,\mathrm{PSD}(A, 4)$ and $\mathrm{PSD}(A, 1)\,\mathrm{PSD}(A, 5)$ are casts of
unique nonnegative integers whose nonzero square-free parts have only prime divisors
$p \equiv 1 \pmod{12}$. -/
theorem example_eight_products_len_six {A : Fin 6 → ℂ} (hA : ∀ j, A j ∈ quaternaryAlphabet) :
    (∃! m₂ : ℤ, psd A 2 * psd A 4 = (m₂ : ℝ) ∧ 0 ≤ m₂ ∧
      (m₂ ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m₂ : ℚ).squarefreePart → p % 12 = 1)) ∧
    (∃! m₁ : ℤ, psd A 1 * psd A 5 = (m₁ : ℝ) ∧ 0 ≤ m₁ ∧
      (m₁ ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m₁ : ℚ).squarefreePart → p % 12 = 1)) := by
  have hfilt : (Finset.range (12 / 4)).filter (fun j ↦ (4 * j + 1).Coprime 12) = {0, 1} := by
    decide
  have hmod12 {p : ℕ} (hp : p.Prime) (h : (p = 2 ∨ p % 4 = 1) ∧
      ∀ q : ℕ, q.Prime → 2 < q → q ∣ 12 → p = q ∨ Odd (orderOf (p : ZMod q))) : p % 12 = 1 :=
    (example_eight_prime_mod_twelve hp).mp ⟨h.1, prime_eq_or_mod_eq_one_of_fermat Nat.prime_three
      (s := 1) (by norm_num) hp (h.2 3 Nat.prime_three (by norm_num) (by norm_num))⟩
  constructor
  · obtain ⟨m₂, ⟨-, -, -, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 6) (d := 3) (by norm_num) (by norm_num) (by norm_num) hA
    change (∏ j ∈ (Finset.range (12 / 4)).filter (fun j ↦ (4 * j + 1).Coprime 12),
      psd A (((4 * j + 1) % 3) * 2)) = (m₂ : ℝ) at hrange
    rw [hfilt, Finset.prod_pair (by decide)] at hrange; norm_num at hrange
    exact ⟨m₂, ⟨hrange, hnonneg, fun hm0 p hp hdvd ↦ hmod12 hp (hprimes hm0 p hp hdvd)⟩,
      fun m' hm' ↦ Int.cast_injective (α := ℝ) (hm'.1.symm.trans hrange)⟩
  · obtain ⟨m₁, ⟨-, -, -, hrange, hnonneg, hprimes⟩, _⟩ :=
      theorem_seven_one (ℓ := 6) (d := 6) (by norm_num) (by norm_num) (by norm_num) hA
    change (∏ j ∈ (Finset.range (12 / 4)).filter (fun j ↦ (4 * j + 1).Coprime 12),
      psd A (((4 * j + 1) % 6) * 1)) = (m₁ : ℝ) at hrange
    rw [hfilt, Finset.prod_pair (by decide)] at hrange; norm_num at hrange
    exact ⟨m₁, ⟨hrange, hnonneg, fun hm0 p hp hdvd ↦ hmod12 hp (hprimes hm0 p hp hdvd)⟩,
      fun m' hm' ↦ Int.cast_injective (α := ℝ) (hm'.1.symm.trans hrange)⟩

/-- The finite set of all quaternary sequences of length $\ell$ over $\{1, -1, i, -i\}$. -/
noncomputable def quaternarySeqFinset (ℓ : ℕ) : Finset (Fin ℓ → ℂ) :=
  Fintype.piFinset fun _ ↦ quaternaryAlphabet

/-- Definitional unfolding of `quaternarySeqFinset`. -/
theorem quaternarySeqFinset_def (ℓ : ℕ) :
    quaternarySeqFinset ℓ = Fintype.piFinset fun _ ↦ quaternaryAlphabet := by rfl

@[simp, grind =]
theorem mem_quaternarySeqFinset_iff {ℓ : ℕ} {A : Fin ℓ → ℂ} :
    A ∈ quaternarySeqFinset ℓ ↔ ∀ j : Fin ℓ, A j ∈ quaternaryAlphabet := by
  rw [quaternarySeqFinset_def, Fintype.mem_piFinset]

/-- There are $4^6 = 4096$ quaternary sequences of length $6$. -/
theorem example_eight_card_total : (quaternarySeqFinset 6).card = 4096 := by
  rw [quaternarySeqFinset_def, Fintype.card_piFinset]; simp [card_quaternaryAlphabet]

private def quatCode : Fin 4 → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1), (0, -1)]
private noncomputable def quatVal (c : Fin 4) : ℂ :=
  ((quatCode c).1 : ℂ) + ((quatCode c).2 : ℂ) * Complex.I
private lemma quatVal_mem (c : Fin 4) : quatVal c ∈ quaternaryAlphabet := by
  fin_cases c <;> simp [quatVal, quatCode, mem_quaternaryAlphabet_iff]
private lemma quatVal_injective : Function.Injective quatVal := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;>
    first | rfl | norm_num [Complex.ext_iff, quatVal, quatCode] at hab
private lemma quatVal_surj {z : ℂ} (hz : z ∈ quaternaryAlphabet) :
    ∃ c : Fin 4, quatVal c = z := by
  rcases mem_quaternaryAlphabet_iff.mp hz with rfl | rfl | rfl | rfl
  exacts [⟨0, by simp [quatVal, quatCode]⟩, ⟨1, by simp [quatVal, quatCode]⟩,
    ⟨2, by simp [quatVal, quatCode]⟩, ⟨3, by simp [quatVal, quatCode]⟩]
private abbrev Code2 := Fin 4 × Fin 4
private abbrev Code3 := Fin 4 × Fin 4 × Fin 4
private noncomputable def mkSeq6One (u : Code2) (v : Code3) : Fin 6 → ℂ :=
  ![1, quatVal u.1, quatVal u.2, quatVal v.1, quatVal v.2.1, quatVal v.2.2]
private lemma mkSeq6One_mem_and_zero (u : Code2) (v : Code3) :
    mkSeq6One u v ∈ quaternarySeqFinset 6 ∧ mkSeq6One u v 0 = 1 := by
  refine ⟨mem_quaternarySeqFinset_iff.mpr fun j ↦ ?_, rfl⟩
  fin_cases j; · simp [mkSeq6One]
  all_goals exact quatVal_mem _
private lemma exists_code_of_mem_seq6_one {X : Fin 6 → ℂ} (hX : X ∈ quaternarySeqFinset 6)
    (hX0 : X 0 = 1) : ∃ u : Code2, ∃ v : Code3, mkSeq6One u v = X := by
  rw [mem_quaternarySeqFinset_iff] at hX
  obtain ⟨c₁, hc₁⟩ := quatVal_surj (hX 1); obtain ⟨c₂, hc₂⟩ := quatVal_surj (hX 2)
  obtain ⟨c₃, hc₃⟩ := quatVal_surj (hX 3); obtain ⟨c₄, hc₄⟩ := quatVal_surj (hX 4)
  obtain ⟨c₅, hc₅⟩ := quatVal_surj (hX 5)
  exact ⟨(c₁, c₂), (c₃, c₄, c₅),
    by ext j; fin_cases j <;> simp [mkSeq6One, hX0, hc₁, hc₂, hc₃, hc₄, hc₅]⟩
private lemma card_filter_seq6_one (P : (Fin 6 → ℂ) → Prop)
    [DecidablePred fun X ↦ X 0 = 1 ∧ P X] (bP : Code2 → Code3 → Bool)
    (hbP : ∀ u v, P (mkSeq6One u v) ↔ bP u v = true) :
    ((quaternarySeqFinset 6).filter (fun X ↦ X 0 = 1 ∧ P X)).card =
      ∑ u : Code2, ((Finset.univ : Finset Code3).filter (fun v ↦ bP u v)).card := by
  have hsum : ∑ u : Code2, ((Finset.univ : Finset Code3).filter (fun v ↦ bP u v)).card =
      (((Finset.univ : Finset Code2) ×ˢ (Finset.univ : Finset Code3)).filter
        (fun p ↦ bP p.1 p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.card_filter _ _
  rw [hsum]; symm
  refine Finset.card_bij (fun p _ ↦ mkSeq6One p.1 p.2) (fun p hp ↦ ?_)
    (fun ⟨⟨a₁, a₂⟩, a₃, a₄, a₅⟩ _ ⟨⟨b₁, b₂⟩, b₃, b₄, b₅⟩ _ heq ↦ ?_) (fun X hX ↦ ?_)
  · rw [Finset.mem_filter] at hp ⊢
    exact ⟨(mkSeq6One_mem_and_zero p.1 p.2).1, (mkSeq6One_mem_and_zero p.1 p.2).2,
      (hbP p.1 p.2).mpr hp.2⟩
  · have := quatVal_injective (congrFun heq 1); have := quatVal_injective (congrFun heq 2)
    have := quatVal_injective (congrFun heq 3); have := quatVal_injective (congrFun heq 4)
    have := quatVal_injective (congrFun heq 5); simp_all [mkSeq6One]
  · rcases Finset.mem_filter.mp hX with ⟨hXmem, hX0, hXP⟩
    obtain ⟨u, v, hXeq⟩ := exists_code_of_mem_seq6_one hXmem hX0
    exact ⟨(u, v),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbP u v).mp (hXeq.symm ▸ hXP)⟩, hXeq⟩
private lemma sum_code2_eq (f : Code2 → ℕ) :
    ∑ u : Code2, f u =
      (f (0, 0) + f (0, 1) + f (0, 2) + f (0, 3)) + (f (1, 0) + f (1, 1) + f (1, 2) + f (1, 3)) +
      (f (2, 0) + f (2, 1) + f (2, 2) + f (2, 3)) + (f (3, 0) + f (3, 1) + f (3, 2) + f (3, 3)) :=
  by rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_four]
private def codeSeq (u : Code2) (v : Code3) : Fin 6 → ℤ × ℤ :=
  ![(1, 0), quatCode u.1, quatCode u.2, quatCode v.1, quatCode v.2.1, quatCode v.2.2]
private def codeMulConj (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 + x.2 * y.2, x.2 * y.1 - x.1 * y.2)
private def codeSum (u : Code2) (v : Code3) : ℤ × ℤ :=
  (∑ j : Fin 6, (codeSeq u v j).1, ∑ j : Fin 6, (codeSeq u v j).2)
private def codePaf (u : Code2) (v : Code3) (s : ℕ) : ℤ × ℤ :=
  (∑ j : Fin 6, (codeMulConj (codeSeq u v j)
      (codeSeq u v ⟨(j.val + s) % 6, Nat.mod_lt _ (by omega)⟩)).1,
   ∑ j : Fin 6, (codeMulConj (codeSeq u v j)
      (codeSeq u v ⟨(j.val + s) % 6, Nat.mod_lt _ (by omega)⟩)).2)
private lemma mkSeq6One_eq_codeSeq (u : Code2) (v : Code3) (j : Fin 6) :
    mkSeq6One u v j = ((codeSeq u v j).1 : ℂ) + ((codeSeq u v j).2 : ℂ) * Complex.I := by
  fin_cases j <;> simp [mkSeq6One, codeSeq, quatVal, quatCode]
private lemma sum_mkSeq6One_eq (u : Code2) (v : Code3) :
    ∑ j : Fin 6, mkSeq6One u v j = ((codeSum u v).1 : ℂ) + ((codeSum u v).2 : ℂ) * Complex.I := by
  simp only [mkSeq6One_eq_codeSeq, codeSum, Finset.sum_add_distrib, ← Finset.sum_mul,
    Int.cast_sum]
private lemma paf_mkSeq6One_eq (u : Code2) (v : Code3) (s : ℕ) :
    paf (mkSeq6One u v) s = ((codePaf u v s).1 : ℂ) + ((codePaf u v s).2 : ℂ) * Complex.I := by
  rw [paf_def, codePaf]; push_cast; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mkSeq6One_eq_codeSeq, codeMulConj, map_add, map_mul,
    map_intCast, Complex.star_def, Complex.conj_I, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination
    -(codeSeq u v j).2 * (codeSeq u v ⟨(j.val + s) % 6, by omega⟩).2 * Complex.I_sq
private lemma primRoot_six_eq :
    primRoot 6 = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [primRoot_def]
  have hexp : 2 * ↑Real.pi * Complex.I / ((6 : ℕ) : ℂ) =
      (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
private lemma psd_mkSeq6One_formulas (u : Code2) (v : Code3) :
    let p1 := (codePaf u v 1).1; let q1 := (codePaf u v 1).2
    let p2 := (codePaf u v 2).1; let q2 := (codePaf u v 2).2
    let p3 := (codePaf u v 3).1
    psd (mkSeq6One u v) 3 = ((6 - 2 * p1 + 2 * p2 - p3 : ℤ) : ℝ) ∧
    psd (mkSeq6One u v) 1 = ((6 + p1 - p2 - p3 : ℤ) : ℝ) + Real.sqrt 3 * ((q1 + q2 : ℤ) : ℝ) ∧
    psd (mkSeq6One u v) 5 = ((6 + p1 - p2 - p3 : ℤ) : ℝ) - Real.sqrt 3 * ((q1 + q2 : ℤ) : ℝ) ∧
    psd (mkSeq6One u v) 2 = ((6 - p1 - p2 + p3 : ℤ) : ℝ) + Real.sqrt 3 * ((q1 - q2 : ℤ) : ℝ) ∧
    psd (mkSeq6One u v) 4 = ((6 - p1 - p2 + p3 : ℤ) : ℝ) - Real.sqrt 3 * ((q1 - q2 : ℤ) : ℝ) := by
  have hpaf0 : paf (mkSeq6One u v) 0 = 6 := by
    simpa using paf_zero_of_norm_eq_one fun j ↦ norm_eq_one_of_mem_quaternaryAlphabet
      (mem_quaternarySeqFinset_iff.mp (mkSeq6One_mem_and_zero u v).1 j)
  have hpaf4 := paf_sub (mkSeq6One u v) (s := 2) (by norm_num)
  have hpaf5 := paf_sub (mkSeq6One u v) (s := 1) (by norm_num)
  have hpaf3_symm := paf_sub (mkSeq6One u v) (s := 3) (by norm_num)
  have hq3_zero : (codePaf u v 3).2 = 0 := by
    rw [paf_mkSeq6One_eq] at hpaf3_symm
    have him := congrArg Complex.im hpaf3_symm; simp at him
    exact_mod_cast (by linarith : ((codePaf u v 3).2 : ℝ) = 0)
  have hpaf3_real : paf (mkSeq6One u v) 3 = ((codePaf u v 3).1 : ℂ) := by
    rw [paf_mkSeq6One_eq, hq3_zero]; simp
  let ζ : ℂ := primRoot 6
  have hζ : IsPrimitiveRoot ζ 6 := isPrimitiveRoot_primRoot (by norm_num)
  have hζ6 : ζ ^ 6 = 1 := primRoot_pow_eq_one 6
  have hζ3 : ζ ^ 3 = -1 := primRoot_pow_half_of_even (by norm_num) (by decide)
  have hζ_add : ζ + 1 ≠ 0 := fun h0 ↦ by
    have := hζ.dvd_of_pow_eq_one 2 (by linear_combination (ζ - 1) * h0); omega
  have hζ2 : ζ ^ 2 = ζ - 1 := sub_eq_zero.mp (mul_left_cancel₀ hζ_add (by linear_combination hζ3))
  have hζ4 : ζ ^ 4 = -ζ := by linear_combination ζ * hζ3
  have hζ5 : ζ ^ 5 = 1 - ζ := by linear_combination ζ ^ 2 * hζ3 - hζ2
  have hmod (m : ℕ) : primRoot 6 ^ m = ζ ^ (m % 6) := by
    change ζ ^ m = ζ ^ (m % 6)
    nth_rw 1 [← Nat.div_add_mod m 6]; rw [pow_add, pow_mul, hζ6, one_pow, one_mul]
  have hre (s : ℕ) : psd (mkSeq6One u v) s =
      (6 + star (paf (mkSeq6One u v) 1) * ζ ^ (s % 6) +
        star (paf (mkSeq6One u v) 2) * ζ ^ ((2 * s) % 6) +
        ((codePaf u v 3).1 : ℂ) * ζ ^ ((3 * s) % 6) +
        paf (mkSeq6One u v) 2 * ζ ^ ((4 * s) % 6) +
        paf (mkSeq6One u v) 1 * ζ ^ ((5 * s) % 6)).re := by
    rw [← Complex.ofReal_re (psd (mkSeq6One u v) s), psd_eq_sum_star_paf, Fin.sum_univ_six]
    congr 1; dsimp; rw [hpaf0, hpaf3_real, hpaf4, hpaf5]
    simp only [zero_mul, one_mul, map_ofNat, map_intCast, starRingEnd_self_apply,
      Complex.star_def, hmod]; ring
  have hzre : ζ.re = 1 / 2 := by change (primRoot 6).re = 1 / 2; rw [primRoot_six_eq]; simp
  have hzim : ζ.im = Real.sqrt 3 / 2 := by
    change (primRoot 6).im = Real.sqrt 3 / 2; rw [primRoot_six_eq]; simp
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hre 3, paf_mkSeq6One_eq u v 1, paf_mkSeq6One_eq u v 2]; norm_num [hζ3]; ring
  · rw [hre 1, paf_mkSeq6One_eq u v 1, paf_mkSeq6One_eq u v 2]
    norm_num [hζ2, hζ3, hζ4, hζ5]; rw [hzre, hzim]; ring
  · rw [hre 5, paf_mkSeq6One_eq u v 1, paf_mkSeq6One_eq u v 2]
    norm_num [hζ2, hζ3, hζ4, hζ5]; rw [hzre, hzim]; ring
  · rw [hre 2, paf_mkSeq6One_eq u v 1, paf_mkSeq6One_eq u v 2]
    norm_num [hζ2, hζ4]; rw [hzre, hzim]; ring
  · rw [hre 4, paf_mkSeq6One_eq u v 1, paf_mkSeq6One_eq u v 2]
    norm_num [hζ2, hζ4]; rw [hzre, hzim]; ring
private def codeCompM1 (u : Code2) (v : Code3) : ℤ :=
  (8 - (codePaf u v 1).1 + (codePaf u v 2).1 + (codePaf u v 3).1) ^ 2 -
    3 * ((codePaf u v 1).2 + (codePaf u v 2).2) ^ 2
private def codeCompM2 (u : Code2) (v : Code3) : ℤ :=
  (8 + (codePaf u v 1).1 + (codePaf u v 2).1 - (codePaf u v 3).1) ^ 2 -
    3 * ((codePaf u v 1).2 - (codePaf u v 2).2) ^ 2
private lemma comp_prod_mkSeq6One_eq (u : Code2) (v : Code3) :
    (14 - psd (mkSeq6One u v) 1) * (14 - psd (mkSeq6One u v) 5) = (codeCompM1 u v : ℝ) ∧
    (14 - psd (mkSeq6One u v) 2) * (14 - psd (mkSeq6One u v) 4) = (codeCompM2 u v : ℝ) := by
  rcases psd_mkSeq6One_formulas u v with ⟨-, h1, h5, h2, h4⟩
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [h1, h5, h2, h4, codeCompM1, codeCompM2]; push_cast
  exact ⟨by linear_combination -((codePaf u v 1).2 + (codePaf u v 2).2 : ℝ) ^ 2 * hsq,
    by linear_combination -((codePaf u v 1).2 - (codePaf u v 2).2 : ℝ) ^ 2 * hsq⟩
private def bBalanced (u : Code2) (v : Code3) : Bool := decide (codeSum u v = (1, 1))
private def bPsd3 (u : Code2) (v : Code3) : Bool :=
  bBalanced u v &&
    decide (6 - 2 * (codePaf u v 1).1 + 2 * (codePaf u v 2).1 - (codePaf u v 3).1 = 10)
private def bPsdLe (u : Code2) (v : Code3) : Bool :=
  bPsd3 u v && decide (0 ≤ 8 - (codePaf u v 1).1 + (codePaf u v 2).1 + (codePaf u v 3).1 ∧
    0 ≤ codeCompM1 u v ∧ 0 ≤ 8 + (codePaf u v 1).1 + (codePaf u v 2).1 - (codePaf u v 3).1 ∧
    0 ≤ codeCompM2 u v)
private lemma balanced_mkSeq6One_iff (u : Code2) (v : Code3) :
    ∑ j, mkSeq6One u v j = 1 + Complex.I ↔ bBalanced u v = true := by
  rw [sum_mkSeq6One_eq, bBalanced, decide_eq_true_iff, Complex.ext_iff, Prod.ext_iff]; simp
private lemma psd3_mkSeq6One_iff (u : Code2) (v : Code3) :
    (∑ j, mkSeq6One u v j = 1 + Complex.I ∧ psd (mkSeq6One u v) 3 = 10) ↔ bPsd3 u v = true := by
  rw [bPsd3, Bool.and_eq_true, ← balanced_mkSeq6One_iff, (psd_mkSeq6One_formulas u v).1,
    decide_eq_true_iff]; exact and_congr_right fun _ ↦ by norm_cast
private lemma psdLe_mkSeq6One_iff (u : Code2) (v : Code3) :
    (∑ j, mkSeq6One u v j = 1 + Complex.I ∧ psd (mkSeq6One u v) 3 = 10 ∧
      ∀ s, 1 ≤ s → s ≤ 5 → psd (mkSeq6One u v) s ≤ 14) ↔ bPsdLe u v = true := by
  rw [bPsdLe, Bool.and_eq_true, ← and_assoc, psd3_mkSeq6One_iff, decide_eq_true_iff]
  refine and_congr_right fun h3 ↦ ?_
  have hp3 : psd (mkSeq6One u v) 3 = 10 := ((psd3_mkSeq6One_iff u v).mpr h3).2
  rcases psd_mkSeq6One_formulas u v with ⟨-, h1, h5, h2, h4⟩
  rcases comp_prod_mkSeq6One_eq u v with ⟨hm1, hm2⟩
  have hpair (α β : ℝ) : (α ≤ 14 ∧ β ≤ 14) ↔ 0 ≤ (14 - α) + (14 - β) ∧ 0 ≤ (14 - α) * (14 - β) :=
    ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by nlinarith⟩, fun ⟨hs, hp⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  have h15 : (psd (mkSeq6One u v) 1 ≤ 14 ∧ psd (mkSeq6One u v) 5 ≤ 14) ↔
      0 ≤ 8 - (codePaf u v 1).1 + (codePaf u v 2).1 + (codePaf u v 3).1 ∧ 0 ≤ codeCompM1 u v := by
    rw [hpair, hm1, show (14 - psd (mkSeq6One u v) 1) + (14 - psd (mkSeq6One u v) 5) =
      ((2 * (8 - (codePaf u v 1).1 + (codePaf u v 2).1 + (codePaf u v 3).1) : ℤ) : ℝ) by
      rw [h1, h5]; push_cast; ring]; norm_cast; omega
  have h24 : (psd (mkSeq6One u v) 2 ≤ 14 ∧ psd (mkSeq6One u v) 4 ≤ 14) ↔
      0 ≤ 8 + (codePaf u v 1).1 + (codePaf u v 2).1 - (codePaf u v 3).1 ∧ 0 ≤ codeCompM2 u v := by
    rw [hpair, hm2, show (14 - psd (mkSeq6One u v) 2) + (14 - psd (mkSeq6One u v) 4) =
      ((2 * (8 + (codePaf u v 1).1 + (codePaf u v 2).1 - (codePaf u v 3).1) : ℤ) : ℝ) by
      rw [h2, h4]; push_cast; ring]; norm_cast; omega
  refine ⟨fun hall ↦ ?_, fun ⟨ha, hb, hc, hd⟩ s hs1 hs5 ↦ ?_⟩
  · exact ⟨(h15.mp ⟨hall 1 (by omega) (by omega), hall 5 (by omega) (by omega)⟩).1,
      (h15.mp ⟨hall 1 (by omega) (by omega), hall 5 (by omega) (by omega)⟩).2,
      (h24.mp ⟨hall 2 (by omega) (by omega), hall 4 (by omega) (by omega)⟩).1,
      (h24.mp ⟨hall 2 (by omega) (by omega), hall 4 (by omega) (by omega)⟩).2⟩
  · rcases h15.mpr ⟨ha, hb⟩ with ⟨h_1, h_5⟩; rcases h24.mpr ⟨hc, hd⟩ with ⟨h_2, h_4⟩
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with rfl | rfl | rfl | rfl | rfl
    exacts [h_1, h_2, by linarith, h_4, h_5]

/-- Among the $4096$ quaternary sequences of length $6$, exactly $100$ satisfy $B_0 = 1$ and
$\sum_{j=0}^5 B_j = 1 + i$. -/
theorem example_eight_card_balanced :
    ((quaternarySeqFinset 6).filter (fun B ↦ B 0 = 1 ∧ ∑ j, B j = 1 + Complex.I)).card = 100 := by
  rw [card_filter_seq6_one (fun B ↦ ∑ j, B j = 1 + Complex.I) bBalanced balanced_mkSeq6One_iff,
    sum_code2_eq]; decide

/-- Among the normalized balanced quaternary sequences of length $6$, exactly $36$ satisfy
$\mathrm{PSD}(B, 3) = 10$. -/
theorem example_eight_card_psd_three :
    ((quaternarySeqFinset 6).filter
      (fun B ↦ B 0 = 1 ∧ ∑ j, B j = 1 + Complex.I ∧ psd B 3 = 10)).card = 36 := by
  rw [card_filter_seq6_one (fun B ↦ ∑ j, B j = 1 + Complex.I ∧ psd B 3 = 10) bPsd3
    psd3_mkSeq6One_iff, sum_code2_eq]; decide

/-- Among the $36$ sequences with $\mathrm{PSD}(B, 3) = 10$, exactly $20$ satisfy the PSD bound
$\mathrm{PSD}(B, s) \le 14$ for all $1 \le s \le 5$. -/
theorem example_eight_card_psd_le :
    ((quaternarySeqFinset 6).filter (fun B ↦
      B 0 = 1 ∧ ∑ j, B j = 1 + Complex.I ∧ psd B 3 = 10 ∧
      ∀ s, 1 ≤ s → s ≤ 5 → psd B s ≤ 14)).card = 20 := by
  rw [card_filter_seq6_one (fun B ↦ ∑ j, B j = 1 + Complex.I ∧ psd B 3 = 10 ∧
    ∀ s, 1 ≤ s → s ≤ 5 → psd B s ≤ 14) bPsdLe psdLe_mkSeq6One_iff, sum_code2_eq]; decide

/-- Complementary PSD product test for candidate length-$6$ sequences $B$: both
$(14 - \mathrm{PSD}(B, 2))(14 - \mathrm{PSD}(B, 4))$ and
$(14 - \mathrm{PSD}(B, 1))(14 - \mathrm{PSD}(B, 5))$ are integers whose nonzero square-free parts
have only prime divisors $p \equiv 1 \pmod{12}$. -/
def passesLenSixCompProdTest (B : Fin 6 → ℂ) : Prop :=
  (∃ m₂ : ℤ, (14 - psd B 2) * (14 - psd B 4) = (m₂ : ℝ) ∧
    (m₂ ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m₂ : ℚ).squarefreePart → p % 12 = 1)) ∧
  (∃ m₁ : ℤ, (14 - psd B 1) * (14 - psd B 5) = (m₁ : ℝ) ∧
    (m₁ ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m₁ : ℚ).squarefreePart → p % 12 = 1))

/-- Definitional unfolding of `passesLenSixCompProdTest`. -/
theorem passesLenSixCompProdTest_def (B : Fin 6 → ℂ) :
    passesLenSixCompProdTest B =
      ((∃ m₂ : ℤ, (14 - psd B 2) * (14 - psd B 4) = (m₂ : ℝ) ∧
        (m₂ ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m₂ : ℚ).squarefreePart → p % 12 = 1)) ∧
      (∃ m₁ : ℤ, (14 - psd B 1) * (14 - psd B 5) = (m₁ : ℝ) ∧
        (m₁ ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m₁ : ℚ).squarefreePart → p % 12 = 1))) := by rfl

@[simp, grind =]
theorem passesLenSixCompProdTest_iff {B : Fin 6 → ℂ} :
    passesLenSixCompProdTest B ↔
      (∃ m₂ : ℤ, (14 - psd B 2) * (14 - psd B 4) = (m₂ : ℝ) ∧
        (m₂ ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m₂ : ℚ).squarefreePart → p % 12 = 1)) ∧
      (∃ m₁ : ℤ, (14 - psd B 1) * (14 - psd B 5) = (m₁ : ℝ) ∧
        (m₁ ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m₁ : ℚ).squarefreePart → p % 12 = 1)) := Iff.rfl

private def bSurviving (u : Code2) (v : Code3) : Bool :=
  bPsdLe u v && decide (codeCompM2 u v = 144 ∧ codeCompM1 u v = 16)
private lemma bPsdLe_comp_cases (u : Code2) :
    ∀ v : Code3, bPsdLe u v = true →
      (codeCompM2 u v = 144 ∧ codeCompM1 u v = 16) ∨ codeCompM2 u v = 24 := by
  rcases u with ⟨u₁, u₂⟩; fin_cases u₁ <;> fin_cases u₂ <;> decide
private lemma squarefreePart_sq_pos {c : ℤ} (hc : c ≠ 0) :
    ((c ^ 2 : ℤ) : ℚ).squarefreePart = 1 := by
  rw [show ((c ^ 2 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) * (c : ℚ) ^ 2 by push_cast; ring,
    Rat.squarefreePart_mul_sq _ (Int.cast_ne_zero.mpr hc),
    Rat.squarefreePart_intCast_of_squarefree squarefree_one]
private lemma squarefree_six_int : Squarefree (6 : ℤ) := by
  rintro d ⟨k, hk⟩
  have hk1 : 1 ≤ k := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg d) (by omega : k ≤ 0); omega
  have hd2 : d * d ≤ 6 := by have := le_mul_of_one_le_right (mul_self_nonneg d) hk1; omega
  have hbd : -2 ≤ d ∧ d ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl | rfl | rfl <;>
    first | exact isUnit_one | exact isUnit_one.neg | omega
private lemma surviving_mkSeq6One_iff (u : Code2) (v : Code3) :
    (∑ j, mkSeq6One u v j = 1 + Complex.I ∧ psd (mkSeq6One u v) 3 = 10 ∧
      (∀ s, 1 ≤ s → s ≤ 5 → psd (mkSeq6One u v) s ≤ 14) ∧
      passesLenSixCompProdTest (mkSeq6One u v)) ↔ bSurviving u v = true := by
  rw [bSurviving, Bool.and_eq_true, ← and_assoc, ← and_assoc,
    and_assoc (a := _ = 1 + Complex.I), psdLe_mkSeq6One_iff u v, decide_eq_true_iff]
  refine and_congr_right fun hle ↦ ?_; rcases comp_prod_mkSeq6One_eq u v with ⟨hm1, hm2⟩
  rcases bPsdLe_comp_cases u v hle with ⟨h144, h16⟩ | h24
  · refine iff_of_true ⟨⟨144, by rw [hm2, h144], fun _ p hp hdvd ↦ ?_⟩,
        ⟨16, by rw [hm1, h16], fun _ p hp hdvd ↦ ?_⟩⟩ ⟨h144, h16⟩
    · rw [show ((144 : ℤ) : ℚ) = ((12 ^ 2 : ℤ) : ℚ) by norm_num,
        squarefreePart_sq_pos (c := 12) (by norm_num)] at hdvd
      exact absurd (Int.ofNat_dvd.mp hdvd) hp.not_dvd_one
    · rw [show ((16 : ℤ) : ℚ) = ((4 ^ 2 : ℤ) : ℚ) by norm_num,
        squarefreePart_sq_pos (c := 4) (by norm_num)] at hdvd
      exact absurd (Int.ofNat_dvd.mp hdvd) hp.not_dvd_one
  · refine iff_of_false (fun hpass ↦ ?_) (by omega)
    obtain ⟨m₂, hm₂_eq, hm₂_pr⟩ := hpass.1
    have : m₂ = 24 := Int.cast_injective (α := ℝ) (hm₂_eq.symm.trans (h24 ▸ hm2))
    subst this
    have hsf24 : ((24 : ℤ) : ℚ).squarefreePart = 6 := by
      rw [show ((24 : ℤ) : ℚ) = ((6 : ℤ) : ℚ) * (2 : ℚ) ^ 2 by norm_num,
        Rat.squarefreePart_mul_sq _ (by norm_num),
        Rat.squarefreePart_intCast_of_squarefree squarefree_six_int]
    have := hm₂_pr (by norm_num) 2 Nat.prime_two (by rw [hsf24]; norm_num); omega

/-- Exactly $4$ normalized balanced quaternary sequences of length $6$ survive all PSD bounds and
the complementary modulo-$12$ PSD product test `passesLenSixCompProdTest`. -/
theorem example_eight_card_surviving :
    ((quaternarySeqFinset 6).filter (fun B ↦
      B 0 = 1 ∧ ∑ j, B j = 1 + Complex.I ∧ psd B 3 = 10 ∧
      (∀ s, 1 ≤ s → s ≤ 5 → psd B s ≤ 14) ∧ passesLenSixCompProdTest B)).card = 4 := by
  rw [card_filter_seq6_one (fun B ↦ ∑ j, B j = 1 + Complex.I ∧ psd B 3 = 10 ∧
    (∀ s, 1 ≤ s → s ≤ 5 → psd B s ≤ 14) ∧ passesLenSixCompProdTest B) bSurviving
    surviving_mkSeq6One_iff, sum_code2_eq]; decide

private lemma bSurviving_paf_eq (u : Code2) :
    ∀ v : Code3, bSurviving u v = true →
      codePaf u v 1 = (0, 0) ∧ codePaf u v 2 = (0, 0) ∧ codePaf u v 3 = (-4, 0) := by
  rcases u with ⟨u₁, u₂⟩; fin_cases u₁ <;> fin_cases u₂ <;> decide

/-- Every surviving candidate $B$ among the $4$ filtered length-$6$ sequences has periodic
autocorrelation values $\mathrm{PAF}(B, 1) = 0$, $\mathrm{PAF}(B, 2) = 0$, and
$\mathrm{PAF}(B, 3) = -4$. -/
theorem example_eight_surviving_paf {B : Fin 6 → ℂ}
    (hB : B ∈ (quaternarySeqFinset 6).filter (fun B ↦
      B 0 = 1 ∧ ∑ j, B j = 1 + Complex.I ∧ psd B 3 = 10 ∧
      (∀ s, 1 ≤ s → s ≤ 5 → psd B s ≤ 14) ∧ passesLenSixCompProdTest B)) :
    paf B 1 = 0 ∧ paf B 2 = 0 ∧ paf B 3 = -4 := by
  rcases Finset.mem_filter.mp hB with ⟨hBmem, hB0, hBP⟩
  obtain ⟨u, v, rfl⟩ := exists_code_of_mem_seq6_one hBmem hB0
  rcases bSurviving_paf_eq u v ((surviving_mkSeq6One_iff u v).mp hBP) with ⟨h1, h2, h3⟩
  simp [paf_mkSeq6One_eq, h1, h2, h3]

private def bPartnerA (u : Code2) (v : Code3) : Bool :=
  decide (codePaf u v 1 = (-2, 0) ∧ codePaf u v 2 = (-2, 0) ∧ codePaf u v 3 = (2, 0))
private lemma paf_mkSeq6One_eq_int (u : Code2) (v : Code3) (s : ℕ) (a : ℤ) :
    paf (mkSeq6One u v) s = (a : ℂ) ↔ codePaf u v s = (a, 0) := by
  rw [paf_mkSeq6One_eq, Complex.ext_iff, Prod.ext_iff]; simp
private lemma partnerA_mkSeq6One_iff (u : Code2) (v : Code3) :
    (paf (mkSeq6One u v) 1 = -2 ∧ paf (mkSeq6One u v) 2 = -2 ∧ paf (mkSeq6One u v) 3 = 2) ↔
      bPartnerA u v = true := by
  rw [bPartnerA, decide_eq_true_iff, ← paf_mkSeq6One_eq_int, ← paf_mkSeq6One_eq_int,
    ← paf_mkSeq6One_eq_int]; norm_num
private lemma bPartnerA_sum_zero (u : Code2) :
    ∀ v : Code3, bPartnerA u v = true → codeSum u v = (0, 0) := by
  rcases u with ⟨u₁, u₂⟩; fin_cases u₁ <;> fin_cases u₂ <;> decide

/-- There are exactly $12$ quaternary sequences $A$ of length $6$ with $A_0 = 1$,
$\mathrm{PAF}(A, 1) = -2$, $\mathrm{PAF}(A, 2) = -2$, and $\mathrm{PAF}(A, 3) = 2$; every such $A$
satisfies $\sum_{j=0}^5 A_j = 0$ and forms a quaternary Legendre pair with each of the $4$
surviving $B$-sequences. -/
theorem example_eight_card_partner_A :
    ((quaternarySeqFinset 6).filter (fun A ↦
      A 0 = 1 ∧ paf A 1 = -2 ∧ paf A 2 = -2 ∧ paf A 3 = 2)).card = 12 ∧
    ∀ A ∈ (quaternarySeqFinset 6).filter (fun A ↦
        A 0 = 1 ∧ paf A 1 = -2 ∧ paf A 2 = -2 ∧ paf A 3 = 2),
      ∑ j, A j = 0 ∧
      ∀ B ∈ (quaternarySeqFinset 6).filter (fun B ↦
          B 0 = 1 ∧ ∑ j, B j = 1 + Complex.I ∧ psd B 3 = 10 ∧
          (∀ s, 1 ≤ s → s ≤ 5 → psd B s ≤ 14) ∧ passesLenSixCompProdTest B),
        IsLegendrePair A B ∧ IsQuaternaryLegendrePair A B := by
  refine ⟨by rw [card_filter_seq6_one (fun A ↦ paf A 1 = -2 ∧ paf A 2 = -2 ∧ paf A 3 = 2)
      bPartnerA partnerA_mkSeq6One_iff, sum_code2_eq]; decide, fun A hA ↦ ?_⟩
  rcases Finset.mem_filter.mp hA with ⟨hAmem, hA0, ha1, ha2, ha3⟩
  have hAsum : ∑ j, A j = 0 := by
    obtain ⟨u, v, rfl⟩ := exists_code_of_mem_seq6_one hAmem hA0
    have hcs := bPartnerA_sum_zero u v ((partnerA_mkSeq6One_iff u v).mp ⟨ha1, ha2, ha3⟩)
    simp [sum_mkSeq6One_eq, hcs]
  refine ⟨hAsum, fun B hB ↦ ?_⟩
  rcases example_eight_surviving_paf hB with ⟨hb1, hb2, hb3⟩
  have hBmem := (Finset.mem_filter.mp hB).1
  have hLP : IsLegendrePair A B := isLegendrePair_iff.mpr fun s hs1 hs3 ↦ by
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl <;>
      norm_num [ha1, ha2, ha3, hb1, hb2, hb3]
  exact ⟨hLP, isQuaternaryLegendrePair_iff.mpr
    ⟨mem_quaternarySeqFinset_iff.mp hAmem, mem_quaternarySeqFinset_iff.mp hBmem, hLP⟩⟩

end Papers.arxiv_2408_16318
