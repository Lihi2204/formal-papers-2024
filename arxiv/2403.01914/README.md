# Linear Congruences in Several Variables with Congruence Restrictions (`arXiv:2403.01914`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of C. G. Karthick Babu, Ranjan Bera, and B. Sury,
*Linear Congruences in several variables with congruence restrictions*.

## Source & Attribution

- **Title**: *Linear Congruences in several variables with congruence restrictions*
- **Author(s)**: C. G. Karthick Babu, Ranjan Bera, B. Sury
- **Copyright**: Copyright © 2026 C. G. Karthick Babu, Ranjan Bera, B. Sury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.01914 (`arXiv:2403.01914v1`); DOI: https://doi.org/10.1007/s00605-026-02221-2; Monatshefte für Mathematik (Rank #193)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Scope**: Formalizes all 21 compiled mathematical items (Theorems 1–7, Lemmas 1–7, Section 6 additive-character/Möbius/totient/invertibility/orbicyclic results and definitions) together with all 5 worked numerical and polynomial examples (Section 4.2 (i)–(ii), Section 4.4, and Section 6.2 Examples 1–2) from `karthickranjansury.tex`.
- **Namespace & Carriers**: Every declaration lives in `namespace Papers.arxiv_2403_01914`, built directly on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (including `ZMod.ramanujanSum`, `ZMod.intRamanujanSum`, `ZMod.stdAddChar`, `ArithmeticFunction.moebius`, `Nat.totient`, `Polynomial.polyNorm`, `Polynomial.polyTotient`, `Polynomial.monicDivisors`, `Polynomial.polyMoebius`, and `Polynomial.modTopAddChar`).

## Module Map

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| `Papers.arxiv_2403_01914` | Root export importing all eight modules | Entire paper |
| [`IntPrelims.lean`](Papers/arxiv_2403_01914/IntPrelims.lean) | Multivariate arithmetic convolution, Möbius inversion, DFT mod `r`, Cauchy convolution, integer GCD/LCM lemmas | Sections 2, 3.1 |
| [`IntCongruences.lean`](Papers/arxiv_2403_01914/IntCongruences.lean) | `gcdIndicator`, single & sum restricted congruences, twisted orbicyclic identity, CRT, Theorems 1–3 | Sections 1, 3.2, 4.1, 4.3 |
| [`IntExamples.lean`](Papers/arxiv_2403_01914/IntExamples.lean) | Worked integer examples (Theorem 2 vs Smith normal form; Theorem 3 Ramanujan-sum table and first principles) | Sections 4.2, 4.4 |
| [`PolyArith.lean`](Papers/arxiv_2403_01914/PolyArith.lean) | Polynomial additive characters `E(G, H)`, uniqueness/orthogonality, multivariate arithmetic functions over `F[X]` | Section 6 (`basic def ff`) |
| [`PolyRamanujan.lean`](Papers/arxiv_2403_01914/PolyRamanujan.lean) | Polynomial Ramanujan sums `η(G, H)`, Hölder formula, polynomial DFT/IDFT, `ρ_{H, H₁}`, twisted orbicyclic identity | Section 6 (`basic def ff`) |
| [`PolySingleCong.lean`](Papers/arxiv_2403_01914/PolySingleCong.lean) | Polynomial GCD/LCM identities, CRT over `F[X]`, single restricted congruence (Theorem 5), restricted sums (Theorem 6) | Sections 5, 6.1 |
| [`PolyCongruences.lean`](Papers/arxiv_2403_01914/PolyCongruences.lean) | Systems of polynomial linear congruences without and with gcd restrictions (Theorems 4 and 7) | Sections 5, 6.1 |
| [`PolyExamples.lean`](Papers/arxiv_2403_01914/PolyExamples.lean) | Worked examples over `F[X]` verifying Theorem 4 (`q^5` solutions) and Theorem 7 (`(q - 1)(q - 2)` solutions) | Section 6.2 |

## Source-to-Lean Correspondence

| Source Label / Item (`karthickranjansury.tex`) | Lean Declaration(s) in `Papers.arxiv_2403_01914` | Module |
|:--- |:--- |:--- |
| Theorem 1 (L212–217, multi-variable CRT solvability) | `exists_int_linearCongSys_iff` | [`IntCongruences.lean`](Papers/arxiv_2403_01914/IntCongruences.lean) |
| Theorem 2 (`soln of congs thm`, L258–268) | `linearCongSys_nonempty_iff`, `card_linearCongSysFinset`, `card_linearCongSysFinset_eq_ite` | [`IntCongruences.lean`](Papers/arxiv_2403_01914/IntCongruences.lean) |
| Theorem 3 (`Theorem 3`, L322–342) | `card_restrictedLinearCongSysFinset` | [`IntCongruences.lean`](Papers/arxiv_2403_01914/IntCongruences.lean) |
| Multivariate convolution, invertibility & Lemma 1 (`MIF lemma`, L385–408) | `multivarConv`, `multivarUnit`, `multivarMoebius`, `multivar_invertible_iff`, `multivar_moebius_inversion`, `multivar_moebius_inversion_iff` | [`IntPrelims.lean`](Papers/arxiv_2403_01914/IntPrelims.lean) |
| DFT, IDFT, `r`-even DFT & Cauchy convolution (L409–432) | `IsPeriodicMod`, `IsEvenMod`, `dftMod`, `fourier_inversion_mod`, `dftMod_of_isEvenMod`, `dftMod_of_isEvenMod_ramanujanSum`, `cauchyConvMod`, `finCauchyConvMod`, `dftMod_cauchyConvMod`, `dftMod_finCauchyConvMod` | [`IntPrelims.lean`](Papers/arxiv_2403_01914/IntPrelims.lean) |
| Lemma 2 (`coprime lcmgcd lem`, L441–447) | `gcd_mul_of_coprime`, `lcm_mul_of_coprime` | [`IntPrelims.lean`](Papers/arxiv_2403_01914/IntPrelims.lean) |
| Lemma 3 (`1var lcmgcd lem`, L453–458) | `lcm_div_gcd_eq_div_gcd` | [`IntPrelims.lean`](Papers/arxiv_2403_01914/IntPrelims.lean) |
| Lemma 4 (`lcmgcd lem`, L476–482) | `lcm_prod_div_prod_gcd` | [`IntPrelims.lean`](Papers/arxiv_2403_01914/IntPrelims.lean) |
| `ϱ_{r,t}` indicator & DFT (L505–520) | `gcdIndicator`, `dftMod_gcdIndicator`, `dftMod_gcdIndicator_ramanujanSum` | [`IntCongruences.lean`](Papers/arxiv_2403_01914/IntCongruences.lean) |
| Lemma 5 (`without coeff lem`, L529–534) | `restrictedSumSolFinset`, `restrictedSumSolCount`, `restrictedSumSolCount_eq_ramanujan`, `restrictedSumSolCount_eq_divisor_sum` | [`IntCongruences.lean`](Papers/arxiv_2403_01914/IntCongruences.lean) |
| Lemma 6 (`lemma 6`, L536–545) | `singleCongResFinset`, `singleCongResCount`, `singleCongResCount_pos_iff`, `singleCongResCount_eq`, `singleCongResCount_eq_prod_primes` | [`IntCongruences.lean`](Papers/arxiv_2403_01914/IntCongruences.lean) |
| Twisted orbicyclic function & Lemma 7 (`MI of E`, L548–569) | `twistedOrbicyclic`, `twistedOrbicyclicSum`, `sum_divisors_twistedOrbicyclic` | [`IntCongruences.lean`](Papers/arxiv_2403_01914/IntCongruences.lean) |
| Section 4.2 Example (i) (L635–656) | `ex1_card_via_thm2`, `ex1_scaled_iff`, `ex1_snf`, `ex1_inv_dvd`, `ex1_butson_stewart_count`, `ex1_counts_agree` | [`IntExamples.lean`](Papers/arxiv_2403_01914/IntExamples.lean) |
| Section 4.2 Example (ii) (L660–682) | `ex2_card_via_thm2`, `ex2_scaled_iff`, `ex2_snf`, `ex2_inv_dvd`, `ex2_butson_stewart_count`, `ex2_counts_agree` | [`IntExamples.lean`](Papers/arxiv_2403_01914/IntExamples.lean) |
| Section 4.4 Restricted Example (L747–837) | `ex3_ramanujan_sum_table`, `ex3_card_via_thm3`, `ex3_first_principles_eq` | [`IntExamples.lean`](Papers/arxiv_2403_01914/IntExamples.lean) |
| Theorem 4 (`soln of congs thm ff`, L865–873) | `polyLinearCongSysSet`, `polyLinearCongSysCount`, `polyLinearCongSys_nonempty_iff`, `exists_poly_linearCongSys_iff`, `polyLinearCongSysCount_eq`, `polyLinearCongSysCount_eq_ite` | [`PolyCongruences.lean`](Papers/arxiv_2403_01914/PolyCongruences.lean) |
| Theorem 5 (`sing lin thm ff`, L886–899) | `polySingleCongResSet`, `polySingleCongResCount`, `polySingleCongResCount_pos_iff`, `exists_poly_singleCongRes_iff`, `polySingleCongResCount_eq` | [`PolySingleCong.lean`](Papers/arxiv_2403_01914/PolySingleCong.lean) |
| Theorem 6 (`without coeff thm ff`, L906–916) | `polyRestrictedSumSolSet`, `polyRestrictedSumSolCount`, `polyRestrictedSumSolCount_eq_polyTwistedOrbicyclic`, `polyRestrictedSumSolCount_eq_divisor_sum` | [`PolySingleCong.lean`](Papers/arxiv_2403_01914/PolySingleCong.lean) |
| Theorem 7 (`res lin cong ff`, L919–937) | `polyRestrictedLinearCongSysSet`, `polyRestrictedLinearCongSysCount`, `polyRestrictedLinearCongSysCount_eq` | [`PolyCongruences.lean`](Papers/arxiv_2403_01914/PolyCongruences.lean) |
| `E(G, H)`, Lemma 6.1 & Lemma 6.2 (`ortho of E lem`, L941–984) | `polyModAddChar`, `polyAddChar`, `existsUnique_polyAddChar_eq`, `sum_polyAddChar_eq` | [`PolyArith.lean`](Papers/arxiv_2403_01914/PolyArith.lean) |
| Polynomial `η(G, H)`, `μ`, `φ` & properties (i)–(iii) (L991–1039) | `polyRamanujanSum`, `sum_monicDivisors_polyRamanujanSum`, `polyTotient_eq_sum_monicDivisors_moebius`, `polyRamanujanSum_eq_sum_monicDivisors_gcd`, `polyRamanujanSum_mul_of_isCoprime`, `polyRamanujanSum_eq_holder` | [`PolyRamanujan.lean`](Papers/arxiv_2403_01914/PolyRamanujan.lean) |
| Multivariate `F[X]` convolution, Lemma 6.3 & Lemma 6.4 (`IMF`, L1041–1083) | `IsPolyArithFun`, `polyMultivarConv`, `polyMultivarUnit`, `polyMultivar_invertible_iff`, `polyMultivar_moebius_inversion`, `polyMultivar_moebius_inversion_iff` | [`PolyArith.lean`](Papers/arxiv_2403_01914/PolyArith.lean) |
| Polynomial DFT/IDFT, Cauchy conv., `ρ_{H, H₁}` & Lemma 6.5 (`MI of E ff`, L1084–1165) | `IsPolyPeriodicMod`, `IsPolyEvenMod`, `polyDft`, `polyIdft_polyDft`, `polyDft_of_isPolyEvenMod`, `polyCauchyConv`, `polyFinCauchyConv`, `polyDft_polyFinCauchyConv`, `polyGcdIndicator`, `polyDft_polyGcdIndicator`, `polyTwistedOrbicyclic`, `sum_monicDivisors_polyTwistedOrbicyclic` | [`PolyRamanujan.lean`](Papers/arxiv_2403_01914/PolyRamanujan.lean) |
| Section 6.2 Example 1 (L1171–1187) | `polyEx1_particular_sol`, `polyEx1_ambient_card`, `polyEx1_count_via_thm4`, `polyEx1_count_first_principles` | [`PolyExamples.lean`](Papers/arxiv_2403_01914/PolyExamples.lean) |
| Section 6.2 Example 2 (L1191–1263) | `polyEx2_particular_sol`, `polyEx2_ramanujan_table`, `polyEx2_count_via_thm7`, `polyEx2_count_first_principles` | [`PolyExamples.lean`](Papers/arxiv_2403_01914/PolyExamples.lean) |

## Mathematical & Notational Notes

- **Polynomial GCDs and divisibility**: In `F[X]`, `gcd` returns the unique monic associate (when nonzero); restricted gcd conditions `(X_j, H_i) = T_{ij}` are stated via `Associated (gcd (Quotient.out (x j)) (H i)) (T i j)`, matching the paper's convention up to units of `F[X]`.
- **Generality of polynomial results**: Theorems 4–7 are stated for arbitrary nonzero moduli `H_i ≠ 0` (covering all non-constant polynomials `deg(H_i) ≥ 1`, and remaining valid for degree-`0` nonzero polynomials as well); Section 6.2 Example 2 holds over any finite field `F` with `(2 : F) ≠ 0`, subsuming odd-prime finite fields `𝔽_q`.
- **Typographical indices in source**: In Theorem 7 (`\label{res lin cong ff}`, line 928), the source writes `D_i` for the inner factor `D_l` in the product over `l` (matching `d_l` in Theorem 3 and `D_j` in Section 6.2 Example 2); the formalization uses the mathematically intended index `l`. No formalization notes were found (`## Formalization Notes`).
