module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samin Riasat, Hessam Mahdavifar, "Decoding
   Analog Subspace Codes: Algorithms for Character-Polynomial Codes", arXiv:2407.03606 (v1),
   https://arxiv.org/abs/2407.03606v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.GuruswamiSudan
public import Papers.arxiv_2407_03606.CPCode
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Unique and List Decoding Algorithms for Character-Polynomial Codes

This module formalizes Sections 3.1.2 and 3.2 of Samin Riasat and Hessam Mahdavifar,
*Decoding Analog Subspace Codes: Algorithms for Character-Polynomial Codes* (`arXiv:2407.03606v1`,
lines 542–821).

## Main declarations

* `Papers.arxiv_2407_03606.nearestRootOfUnity`, `Papers.arxiv_2407_03606.canonicalZModChar`,
  `Papers.arxiv_2407_03606.nearestRootOfUnity_pow_eq_one`,
  `Papers.arxiv_2407_03606.nearestRootOfUnity_canonicalZModChar`,
  `Papers.arxiv_2407_03606.norm_sub_nearestRootOfUnity_le`: explicit unit-circle nearest-point
  projection onto the $p$-th roots of unity and its optimality with respect to the canonical
  additive character of $\mathbb{Z}/p\mathbb{Z}$.
* `Papers.arxiv_2407_03606.charQuantize`,
  `Papers.arxiv_2407_03606.norm_sub_charQuantize_le`,
  `Papers.arxiv_2407_03606.charQuantize_apply_of_injective`,
  `Papers.arxiv_2407_03606.charQuantize_apply_of_card_eq_prime`,
  `Papers.arxiv_2407_03606.hammingDist_charQuantize_le_of_injective`: nearest-point character
  quantizer over arbitrary finite fields, exact recovery on character values when $\chi$ is
  injective, and coordinatewise Hamming-distance contraction.
* `Papers.arxiv_2407_03606.grsUniqueDecode`,
  `Papers.arxiv_2407_03606.grsUniqueDecode_eq_some_of_two_mul_hammingDist_lt`,
  `Papers.arxiv_2407_03606.cpUniqueDecode`,
  `Papers.arxiv_2407_03606.cpUniqueDecode_eq_some_of_two_mul_hammingDist_lt`,
  `Papers.arxiv_2407_03606.cpUniqueDecode_eq_some_of_two_mul_hammingDist_cpEncode_lt`:
  explicit GRS and CP unique decoders recovering any message polynomial within fewer than
  $d / 2 = (n - k + 1) / 2$ errors over prime fields $q = p$.
* `Papers.arxiv_2407_03606.cpListDecode`, `Papers.arxiv_2407_03606.cpListDecodeWeighted`,
  `Papers.arxiv_2407_03606.cpListDecode_eq_cpListDecodeWeighted`,
  `Papers.arxiv_2407_03606.mem_cpListDecode_iff`,
  `Papers.arxiv_2407_03606.mem_cpListDecode_iff_radius`,
  `Papers.arxiv_2407_03606.mem_cpListDecode_iff_cpEncode`,
  `Papers.arxiv_2407_03606.mem_cpListDecode_of_hammingDist_le`,
  `Papers.arxiv_2407_03606.card_cpListDecode_le`: Guruswami–Sudan list decoder for CP codes,
  equivalence between the $\alpha_i^{-1}$-rescaled RS formulation and the weighted GRS formulation,
  exact decoding-ball characterization up to $n - \tau_s$, and polynomial list-size upper bounds.
* `Papers.arxiv_2407_03606.cpListDecodeLiteral`,
  `Papers.arxiv_2407_03606.cpListDecodeLiteral_zmod5_counterexample`: formalization of the
  literal combination of $\alpha_i^{-1}$-rescaled inputs with weighted GRS list decoding, together
  with a zero-error counterexample over $\mathbb{F}_5$ ($n = 4, k = 2, s = 2$).

## Source correspondence

- Specification: `update.tex` (`arXiv:2407.03606v1`), Sections
  3.1.2 and 3.2 (lines 542–821).
- `\eqref{eq:chi-inverse}`: `nearestRootOfUnity`, `canonicalZModChar`,
  `nearestRootOfUnity_pow_eq_one`, `nearestRootOfUnity_canonicalZModChar`,
  `norm_sub_nearestRootOfUnity_le`, `charQuantize`, `norm_sub_charQuantize_le`,
  `charQuantize_apply_of_injective`, `charQuantize_apply_of_card_eq_prime`,
  `hammingDist_charQuantize_le_of_injective`.
- `\label{alg:cp}`: `grsUniqueDecode`, `grsUniqueDecode_eq_some_of_two_mul_hammingDist_lt`,
  `cpUniqueDecode`, `cpUniqueDecode_eq_some_of_two_mul_hammingDist_lt`,
  `cpUniqueDecode_eq_some_of_two_mul_hammingDist_cpEncode_lt`.
- `\label{alg:cplist}` and `\label{thm:gs-radius}`: `cpListDecode`, `cpListDecodeWeighted`,
  `cpListDecode_eq_cpListDecodeWeighted`, `mem_cpListDecode_iff`,
  `mem_cpListDecode_iff_radius`, `mem_cpListDecode_iff_cpEncode`,
  `mem_cpListDecode_of_hammingDist_le`, `card_cpListDecode_le`.

## Formalization Notes

1. In `\label{alg:cplist}` (`arXiv:2407.03606v1`, line 769), the received coordinates are
   rescaled as $y_i \gets \alpha_i^{-1} \phi(m_i')$ before calling $\mathrm{GS}(y, s)$, while
   line 734 defines $\mathrm{GS}(y, s)$ for the weighted GRS code
   $\mathrm{GRS}(\mathcal{F}(k - 1, q))$ with column multipliers $v_i = \alpha_i$ (line 308).
   Because $\phi(m_i') = f(\alpha_i) = \alpha_i g(\alpha_i)$ already carries the factor
   $\alpha_i$, dividing by $\alpha_i$ yields unweighted Reed–Solomon evaluations $g(\alpha_i)$.
   Feeding $y_i = \alpha_i^{-1} \phi(m_i')$ into the $\alpha$-weighted GRS Guruswami–Sudan
   decoder (`cpListDecodeLiteral`) fails to recover $f(X) = X$ even at zero channel noise over
   $\mathbb{F}_5$ with $n = 4, k = 2, s = 2$ (`cpListDecodeLiteral_zmod5_counterexample`). The
   decoder succeeds when either unweighted RS list decoding (`cpListDecode`) or unrescaled inputs
   $\phi(m_i')$ with $\alpha$-weighted GRS list decoding (`cpListDecodeWeighted`) are used
   (`cpListDecode_eq_cpListDecodeWeighted`).
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2407_03606

noncomputable section

/-! ### 1. Nearest-Point Unit-Circle Quantization -/

section Quantization

/-- Explicit nearest-point projection
$z \mapsto \exp\left(\frac{2\pi i}{p}\left\lfloor \frac{p \arg(z)}{2\pi} + \frac{1}{2}
\right\rfloor\right)$ onto the group of $p$-th roots of unity on the unit circle. -/
def nearestRootOfUnity (p : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p * ⌊(p : ℝ) * Complex.arg z / (2 * Real.pi) + 1 / 2⌋)

/-- Defining formula for `nearestRootOfUnity`. -/
theorem nearestRootOfUnity_def (p : ℕ) (z : ℂ) :
    nearestRootOfUnity p z =
      Complex.exp
        (2 * Real.pi * Complex.I / p * ⌊(p : ℝ) * Complex.arg z / (2 * Real.pi) + 1 / 2⌋) :=
  (rfl)

/-- Every value of `nearestRootOfUnity p z` lies on the complex unit circle. -/
@[simp]
theorem norm_nearestRootOfUnity (p : ℕ) (z : ℂ) : ‖nearestRootOfUnity p z‖ = 1 := by
  rw [nearestRootOfUnity_def]
  have hcast :
      (2 : ℂ) * Real.pi * Complex.I / p *
          (⌊(p : ℝ) * Complex.arg z / (2 * Real.pi) + 1 / 2⌋ : ℂ) =
        ((2 * Real.pi / (p : ℝ) *
          (⌊(p : ℝ) * Complex.arg z / (2 * Real.pi) + 1 / 2⌋ : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      Complex.ofReal_intCast]
    ring
  rw [hcast]
  exact Complex.norm_exp_ofReal_mul_I _

/-- For `1 ≤ p`, `nearestRootOfUnity p z` is a $p$-th root of unity. -/
theorem nearestRootOfUnity_pow_eq_one {p : ℕ} (hp : 1 ≤ p) (z : ℂ) :
    (nearestRootOfUnity p z) ^ p = 1 := by
  rw [nearestRootOfUnity_def, ← Complex.exp_nat_mul]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp :
      (p : ℂ) *
          (2 * Real.pi * Complex.I / p *
            ⌊(p : ℝ) * Complex.arg z / (2 * Real.pi) + 1 / 2⌋) =
        (⌊(p : ℝ) * Complex.arg z / (2 * Real.pi) + 1 / 2⌋ : ℂ) *
          (2 * Real.pi * Complex.I) := by
    field_simp [hp0]
  rw [hexp]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- Canonical primitive complex additive character
$a \mapsto \exp(2\pi i \, a.\mathrm{val} / p)$ on the prime field $\mathbb{Z}/p\mathbb{Z}$. -/
def canonicalZModChar (p : ℕ) [Fact (Nat.Prime p)] : AddChar (ZMod p) ℂ where
  toFun a := Complex.exp (2 * Real.pi * Complex.I * (a.val : ℝ) / p)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
    have hζ : Complex.exp (2 * Real.pi * Complex.I / p) ^ p = 1 := by
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hp0]
      exact Complex.exp_two_pi_mul_I
    have hval : ∀ x : ZMod p,
        Complex.exp (2 * Real.pi * Complex.I * (x.val : ℝ) / p) =
          AddChar.zmodChar p hζ x := by
      intro x
      rw [AddChar.zmodChar_apply, ← Complex.exp_nat_mul]
      congr 1
      simp only [Complex.ofReal_natCast]
      ring
    rw [hval (a + b), hval a, hval b, AddChar.map_add_eq_mul]

/-- Evaluation formula for `canonicalZModChar`. -/
@[simp, grind =]
theorem canonicalZModChar_apply (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) :
    canonicalZModChar p a = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℝ) / p) :=
  (rfl)

/-- `canonicalZModChar p` is a nontrivial additive character on `ZMod p`. -/
theorem canonicalZModChar_ne_one (p : ℕ) [Fact (Nat.Prime p)] : canonicalZModChar p ≠ 1 := by
  have hp : Nat.Prime p := Fact.out
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le
  let θ : ℝ := 2 * Real.pi / (p : ℝ)
  have h1 : canonicalZModChar p 1 = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [canonicalZModChar_apply, ZMod.val_one p]
    congr 1
    simp only [θ, Nat.cast_one, Complex.ofReal_one, mul_one, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
    ring
  have hθ_pos : 0 < θ := div_pos Real.two_pi_pos hp_pos
  have hθ_le : θ ≤ Real.pi := by
    rw [div_le_iff₀ hp_pos]
    nlinarith [Real.pi_pos]
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], hθ_le⟩
  have harg : Complex.arg (canonicalZModChar p 1) = θ := by
    rw [h1, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr (by
      simpa [two_mul] using hθ_mem)]
  intro htriv
  have hval1 : canonicalZModChar p 1 = 1 := DFunLike.congr_fun htriv 1
  rw [hval1, Complex.arg_one] at harg
  exact hθ_pos.ne' harg.symm

/-- `canonicalZModChar p` is injective on `ZMod p`. -/
theorem injective_canonicalZModChar (p : ℕ) [Fact (Nat.Prime p)] :
    Function.Injective (canonicalZModChar p) :=
  injective_addChar_of_card_eq_prime Fact.out (ZMod.card p) (canonicalZModChar_ne_one p)

private lemma exp_two_pi_div_int_eq_canonicalZModChar (p : ℕ) [Fact (Nat.Prime p)] (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I / p * (m : ℂ)) = canonicalZModChar p (m : ZMod p) := by
  have hp : Nat.Prime p := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let q : ℤ := m / (p : ℤ)
  have hmod : ((m : ZMod p).val : ℤ) = m % (p : ℤ) := ZMod.val_intCast m
  have hm_eq : m = (p : ℤ) * q + ((m : ZMod p).val : ℤ) := by
    rw [hmod]
    exact (Int.mul_ediv_add_emod m (p : ℤ)).symm
  rw [canonicalZModChar_apply]
  have hexp :
      (2 : ℂ) * Real.pi * Complex.I / p * (m : ℂ) =
        2 * Real.pi * Complex.I * (((m : ZMod p).val : ℝ) : ℂ) / p +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hm_c : (m : ℂ) = (p : ℂ) * (q : ℂ) + ((m : ZMod p).val : ℂ) := by
      exact_mod_cast hm_eq
    rw [hm_c]
    simp only [Complex.ofReal_natCast]
    field_simp [hp0]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I q, mul_one]

/-- `nearestRootOfUnity p z` equals `canonicalZModChar p` applied to the rounded integer class
in `ZMod p`. -/
theorem nearestRootOfUnity_eq_canonicalZModChar_floor (p : ℕ) [Fact (Nat.Prime p)] (z : ℂ) :
    nearestRootOfUnity p z =
      canonicalZModChar p (⌊(p : ℝ) * Complex.arg z / (2 * Real.pi) + 1 / 2⌋ : ZMod p) := by
  rw [nearestRootOfUnity_def]
  exact exp_two_pi_div_int_eq_canonicalZModChar p _

/-- `nearestRootOfUnity p` fixes every value of `canonicalZModChar p`. -/
theorem nearestRootOfUnity_canonicalZModChar (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) :
    nearestRootOfUnity p (canonicalZModChar p a) = canonicalZModChar p a := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ha_lt : a.val < p := ZMod.val_lt a
  let θ : ℝ := 2 * Real.pi * (a.val : ℝ) / (p : ℝ)
  have hθ_cast :
      (2 : ℂ) * Real.pi * Complex.I * (a.val : ℝ) / p = (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  by_cases hhalf : 2 * a.val ≤ p
  · have hθ_nonneg : 0 ≤ θ := by positivity
    have hθ_le : θ ≤ Real.pi := by
      rw [div_le_iff₀ hp_pos]
      have hcast : 2 * (a.val : ℝ) ≤ (p : ℝ) := by exact_mod_cast hhalf
      nlinarith [Real.pi_pos]
    have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], hθ_le⟩
    have harg : Complex.arg (canonicalZModChar p a) = θ := by
      rw [canonicalZModChar_apply, hθ_cast, Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr (by simpa [two_mul] using hθ_mem)]
    have hval_real : (p : ℝ) * Complex.arg (canonicalZModChar p a) / (2 * Real.pi) + 1 / 2 =
        ((a.val : ℤ) : ℝ) + 1 / 2 := by
      rw [harg]
      dsimp only [θ]
      field_simp [hp_pos.ne', Real.pi_ne_zero]
      push_cast
      ring
    have hfl : ⌊(p : ℝ) * Complex.arg (canonicalZModChar p a) / (2 * Real.pi) + 1 / 2⌋ =
        (a.val : ℤ) := by
      rw [hval_real, Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [nearestRootOfUnity_def, hfl, canonicalZModChar_apply]
    congr 1
    simp only [Int.cast_natCast, Complex.ofReal_natCast]
    ring
  · push Not at hhalf
    let θ' : ℝ := θ - 2 * Real.pi
    have hexp' : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ' : ℂ) * Complex.I) := by
      have hsum : (θ : ℂ) * Complex.I = (θ' : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        simp only [θ', Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      rw [hsum, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hθ_gt : Real.pi < θ := by
      rw [lt_div_iff₀ hp_pos]
      have hcast : (p : ℝ) < 2 * (a.val : ℝ) := by exact_mod_cast hhalf
      nlinarith [Real.pi_pos]
    have hθ_lt : θ < 2 * Real.pi := by
      rw [div_lt_iff₀ hp_pos]
      have hcast : (a.val : ℝ) < (p : ℝ) := by exact_mod_cast ha_lt
      nlinarith [Real.pi_pos]
    have hθ'_mem : θ' ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith [Real.pi_pos]⟩
    have harg : Complex.arg (canonicalZModChar p a) = θ' := by
      rw [canonicalZModChar_apply, hθ_cast, hexp', Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr (by simpa [two_mul] using hθ'_mem)]
    have hval_real : (p : ℝ) * Complex.arg (canonicalZModChar p a) / (2 * Real.pi) + 1 / 2 =
        (((a.val : ℤ) - (p : ℤ) : ℤ) : ℝ) + 1 / 2 := by
      rw [harg]
      dsimp only [θ', θ]
      field_simp [hp_pos.ne', Real.pi_ne_zero]
      push_cast
      ring
    have hfl : ⌊(p : ℝ) * Complex.arg (canonicalZModChar p a) / (2 * Real.pi) + 1 / 2⌋ =
        (a.val : ℤ) - (p : ℤ) := by
      rw [hval_real, Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [nearestRootOfUnity_def, hfl, canonicalZModChar_apply]
    have hexp_eq :
        (2 : ℂ) * Real.pi * Complex.I / p * (((a.val : ℤ) - (p : ℤ) : ℤ) : ℂ) =
          2 * Real.pi * Complex.I * (a.val : ℝ) / p + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      push_cast
      field_simp [hp0]
      ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-1), mul_one]

private lemma norm_sub_exp_mul_I_sq (z : ℂ) (φ : ℝ) :
    ‖z - Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 =
      ‖z‖ ^ 2 + 1 - 2 * ‖z‖ * Real.cos (Complex.arg z - φ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (z - Complex.exp ((φ : ℂ) * Complex.I)).re =
      ‖z‖ * Real.cos (Complex.arg z) - Real.cos φ := by
    rw [Complex.sub_re, Complex.norm_mul_cos_arg, Complex.exp_ofReal_mul_I_re]
  have him : (z - Complex.exp ((φ : ℂ) * Complex.I)).im =
      ‖z‖ * Real.sin (Complex.arg z) - Real.sin φ := by
    rw [Complex.sub_im, Complex.norm_mul_sin_arg, Complex.exp_ofReal_mul_I_im]
  rw [hre, him, Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq (Complex.arg z)
  have h2 := Real.cos_sq_add_sin_sq φ
  linear_combination ‖z‖ ^ 2 * h1 + h2

private lemma abs_sub_floor_add_half_le_half (x : ℝ) :
    |x - (⌊x + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := by
  have hle : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hlt : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_sub_floor_add_half_le (x : ℝ) (n : ℤ) :
    |x - (⌊x + 1 / 2⌋ : ℝ)| ≤ |x - (n : ℝ)| := by
  set m : ℤ := ⌊x + 1 / 2⌋
  have hm_half : |x - (m : ℝ)| ≤ 1 / 2 := abs_sub_floor_add_half_le_half x
  have hle : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hlt : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hnm
    have h2 : 1 / 2 ≤ x - (n : ℝ) := by linarith
    exact hm_half.trans (h2.trans (le_abs_self _))
  · exact le_rfl
  · have h1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hmn
    have h2 : 1 / 2 ≤ (n : ℝ) - x := by linarith
    have h3 : (n : ℝ) - x ≤ |x - (n : ℝ)| := by
      simpa [neg_sub] using neg_le_abs (x - (n : ℝ))
    exact hm_half.trans (h2.trans h3)

/-- Nearest-point optimality on the unit circle: `nearestRootOfUnity p z` minimizes Euclidean
distance to `z` among all values of `canonicalZModChar p`. -/
theorem norm_sub_nearestRootOfUnity_le (p : ℕ) [Fact (Nat.Prime p)] (z : ℂ) (a : ZMod p) :
    ‖z - nearestRootOfUnity p z‖ ≤ ‖z - canonicalZModChar p a‖ := by
  have hp : Nat.Prime p := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le
  let θ : ℝ := Complex.arg z
  let x : ℝ := (p : ℝ) * θ / (2 * Real.pi)
  let m : ℤ := ⌊x + 1 / 2⌋
  let φ₁ : ℝ := 2 * Real.pi / (p : ℝ) * (m : ℝ)
  have hu₁ : nearestRootOfUnity p z = Complex.exp ((φ₁ : ℂ) * Complex.I) := by
    rw [nearestRootOfUnity_def]
    congr 1
    simp only [φ₁, m, x, θ, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, Complex.ofReal_intCast]
    ring
  let y : ℝ := θ - 2 * Real.pi * (a.val : ℝ) / (p : ℝ)
  obtain ⟨k, hk_mem, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos y (-Real.pi)
  let n : ℤ := (a.val : ℤ) - (p : ℤ) * k
  let φ₂ : ℝ := 2 * Real.pi / (p : ℝ) * (n : ℝ)
  have hu₂ : canonicalZModChar p a = Complex.exp ((φ₂ : ℂ) * Complex.I) := by
    rw [canonicalZModChar_apply]
    have hexp_eq :
        (2 : ℂ) * Real.pi * Complex.I * (a.val : ℝ) / p =
          (φ₂ : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) := by
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      dsimp only [φ₂, n]
      push_cast
      field_simp [hp0]
      ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I k, mul_one]
  have hψ₂_eq : θ - φ₂ = y + k • (2 * Real.pi) := by
    rw [zsmul_eq_mul]
    dsimp only [φ₂, n, y]
    push_cast
    field_simp [hp_pos.ne']
    ring
  have hψ₂_abs : |θ - φ₂| ≤ Real.pi := by
    rw [hψ₂_eq]
    have hk_mem' : -Real.pi < y + k • (2 * Real.pi) ∧ y + k • (2 * Real.pi) ≤ Real.pi := by
      simpa [two_mul] using hk_mem
    exact abs_le.mpr ⟨hk_mem'.1.le, hk_mem'.2⟩
  have hdiff₁ : θ - φ₁ = (2 * Real.pi / (p : ℝ)) * (x - (m : ℝ)) := by
    dsimp only [φ₁, x]
    field_simp [hp_pos.ne', Real.pi_ne_zero]
  have hdiff₂ : θ - φ₂ = (2 * Real.pi / (p : ℝ)) * (x - (n : ℝ)) := by
    dsimp only [φ₂, x]
    field_simp [hp_pos.ne', Real.pi_ne_zero]
  have hscale_pos : 0 < 2 * Real.pi / (p : ℝ) := div_pos Real.two_pi_pos hp_pos
  have habs_le : |θ - φ₁| ≤ |θ - φ₂| := by
    rw [hdiff₁, hdiff₂, abs_mul, abs_mul, abs_of_pos hscale_pos]
    exact mul_le_mul_of_nonneg_left (abs_sub_floor_add_half_le x n) hscale_pos.le
  have hcos_le : Real.cos (θ - φ₂) ≤ Real.cos (θ - φ₁) := by
    rw [← Real.cos_abs (θ - φ₂), ← Real.cos_abs (θ - φ₁)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hψ₂_abs habs_le
  have hsq : ‖z - nearestRootOfUnity p z‖ ^ 2 ≤ ‖z - canonicalZModChar p a‖ ^ 2 := by
    rw [hu₁, hu₂, norm_sub_exp_mul_I_sq, norm_sub_exp_mul_I_sq]
    change ‖z‖ ^ 2 + 1 - 2 * ‖z‖ * Real.cos (θ - φ₁) ≤
      ‖z‖ ^ 2 + 1 - 2 * ‖z‖ * Real.cos (θ - φ₂)
    nlinarith [norm_nonneg z]
  nlinarith [norm_nonneg (z - nearestRootOfUnity p z), norm_nonneg (z - canonicalZModChar p a)]

/-- Nearest-point character quantizer over an arbitrary finite field `F` and complex additive
character `χ`, selecting a field element `a : F` minimizing `‖z - χ a‖`. -/
def charQuantize (F : Type*) [Field F] [Fintype F] (χ : AddChar F ℂ) (z : ℂ) : F :=
  Classical.choose
    (Finset.exists_min_image Finset.univ (fun a : F ↦ ‖z - χ a‖) Finset.univ_nonempty)

/-- Defining choice specification for `charQuantize`. -/
theorem charQuantize_def (F : Type*) [Field F] [Fintype F] (χ : AddChar F ℂ) (z : ℂ) :
    charQuantize F χ z =
      Classical.choose
        (Finset.exists_min_image Finset.univ (fun a : F ↦ ‖z - χ a‖) Finset.univ_nonempty) :=
  (rfl)

/-- `charQuantize F χ z` attains the minimum Euclidean distance from `z` to the character image
`χ(F)`. -/
theorem norm_sub_charQuantize_le (F : Type*) [Field F] [Fintype F] (χ : AddChar F ℂ)
    (z : ℂ) (a : F) :
    ‖z - χ (charQuantize F χ z)‖ ≤ ‖z - χ a‖ :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun b : F ↦ ‖z - χ b‖) Finset.univ_nonempty)).2
    a (Finset.mem_univ a)

/-- For `ZMod p` with `canonicalZModChar p`, the quantized point `canonicalZModChar p
(charQuantize (ZMod p) (canonicalZModChar p) z)` achieves the exact same distance to `z` as
`nearestRootOfUnity p z`. -/
theorem norm_sub_canonicalZModChar_charQuantize_eq (p : ℕ) [Fact (Nat.Prime p)] (z : ℂ) :
    ‖z - canonicalZModChar p (charQuantize (ZMod p) (canonicalZModChar p) z)‖ =
      ‖z - nearestRootOfUnity p z‖ := by
  refine le_antisymm ?_ (norm_sub_nearestRootOfUnity_le p z _)
  rw [nearestRootOfUnity_eq_canonicalZModChar_floor p z]
  exact norm_sub_charQuantize_le (ZMod p) (canonicalZModChar p) z _

/-- When `χ` is injective, `charQuantize F χ` is a left inverse to `χ`. -/
@[simp]
theorem charQuantize_apply_of_injective {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : Function.Injective χ) (a : F) :
    charQuantize F χ (χ a) = a := by
  have hle := norm_sub_charQuantize_le F χ (χ a) a
  rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hle
  exact hχ hle.symm

/-- Over a prime field `F` of cardinality `p`, `charQuantize F χ` is a left inverse to any
nontrivial additive character `χ ≠ 1`. -/
theorem charQuantize_apply_of_card_eq_prime {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (hp : Nat.Prime p) (hcard : Fintype.card F = p) {χ : AddChar F ℂ} (hχ : χ ≠ 1) (a : F) :
    charQuantize F χ (χ a) = a :=
  charQuantize_apply_of_injective (injective_addChar_of_card_eq_prime hp hcard hχ) a

/-- **Hamming-distance contraction under injective character quantization**: quantizing a complex
received vector `m'` coordinatewise never increases its Hamming distance to `fun i ↦ χ (c i)`. -/
theorem hammingDist_charQuantize_le_of_injective {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} {χ : AddChar F ℂ} (hχ : Function.Injective χ)
    (m' : Fin n → ℂ) (c : Fin n → F) :
    hammingDist (fun i ↦ charQuantize F χ (m' i)) c ≤ hammingDist m' (fun i ↦ χ (c i)) := by
  classical
  simp only [hammingDist]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro heq
  apply hi
  rw [heq, charQuantize_apply_of_injective hχ]

/-- Prime-field corollary of `hammingDist_charQuantize_le_of_injective` for any nontrivial
additive character `χ ≠ 1`. -/
theorem hammingDist_charQuantize_le_of_card_eq_prime {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n p : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (m' : Fin n → ℂ) (c : Fin n → F) :
    hammingDist (fun i ↦ charQuantize F χ (m' i)) c ≤ hammingDist m' (fun i ↦ χ (c i)) :=
  hammingDist_charQuantize_le_of_injective (injective_addChar_of_card_eq_prime hp hcard hχ) m' c

private lemma hammingDist_charQuantize_eq_cpEncode {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n p : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    (α : Fin n → Fˣ) {χ : AddChar F ℂ} (hχ : χ ≠ 1) (m' : Fin n → ℂ) (f : F[X]) :
    hammingDist (fun i ↦ charQuantize F χ (m' i)) (fun i ↦ f.eval (α i : F)) =
      hammingDist (fun i ↦ χ (charQuantize F χ (m' i)))
        (cpEncode (fun i ↦ (α i : F)) χ f) := by
  classical
  have hinj := injective_addChar_of_card_eq_prime hp hcard hχ
  simp only [hammingDist, cpEncode_apply]
  congr 1
  ext i
  simp [hinj.ne_iff]

end Quantization

/-! ### 2. Unique CP Decoding (`< d / 2` Errors) -/

section UniqueDecoding

private lemma injective_units_val' {F : Type*} [Field F] {n : ℕ} {α : Fin n → Fˣ}
    (hα : Function.Injective α) : Function.Injective (fun i : Fin n ↦ (α i : F)) :=
  fun _ _ h ↦ hα (Units.ext h)

private lemma hammingNorm_sub_eq_hammingDist {ι : Type*} [Fintype ι]
    {R : Type*} [AddGroup R] [DecidableEq R] (x y : ι → R) :
    hammingNorm (x - y) = hammingDist x y := by
  simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]

/-- Explicit unique decoder for Generalized Reed–Solomon codes up to `< (n - k + 1) / 2` errors,
built by filtering the asymptotic Guruswami–Sudan list decoder at multiplicity
`s = (k - 1) * n + 1`. -/
def grsUniqueDecode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) (y : Fin n → F) :
    Option (Polynomial.degreeLT F k) :=
  ((TauCeti.gsListDecode α v k ((k - 1) * n + 1) y).filter fun g ↦
    2 * hammingDist y (TauCeti.grsEvalLinearMap α v k g) < n - k + 1).toList.head?

/-- Defining equation for `grsUniqueDecode`. -/
theorem grsUniqueDecode_def {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) (y : Fin n → F) :
    grsUniqueDecode α v k y =
      ((TauCeti.gsListDecode α v k ((k - 1) * n + 1) y).filter fun g ↦
        2 * hammingDist y (TauCeti.grsEvalLinearMap α v k g) < n - k + 1).toList.head? :=
  (rfl)

/-- **Unique GRS recovery within `< d / 2` errors**: when `1 ≤ k ≤ n` and `α` is injective, any
`g ∈ Polynomial.degreeLT F k` whose GRS codeword lies within Hamming distance `< (n - k + 1) / 2`
of `y` is uniquely returned by `grsUniqueDecode α v k y`. -/
theorem grsUniqueDecode_eq_some_of_two_mul_hammingDist_lt {F : Type*} [Field F] [DecidableEq F]
    {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {α : Fin n → F} (hα : Function.Injective α)
    (v : Fin n → Fˣ) (y : Fin n → F) (g : Polynomial.degreeLT F k)
    (hdist : 2 * hammingDist y (TauCeti.grsEvalLinearMap α v k g) < n - k + 1) :
    grsUniqueDecode α v k y = some g := by
  let s : ℕ := (k - 1) * n + 1
  let e : ℕ := hammingDist y (TauCeti.grsEvalLinearMap α v k g)
  have hs1 : 1 ≤ s := by omega
  have hs_gt : (k - 1) * n < s := by omega
  have he_le : e ≤ n - k := by omega
  have hne_pos : 1 ≤ n - e := by omega
  have hprod_lt : (k - 1) * n < (n - e) ^ 2 := by
    have hz : ((k - 1 : ℕ) : ℤ) * (n : ℤ) < ((n - e : ℕ) : ℤ) ^ 2 := by
      have hk_z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1
      have hne_z : ((n - e : ℕ) : ℤ) = (n : ℤ) - (e : ℤ) := Nat.cast_sub (by omega)
      rw [hk_z, hne_z]
      have h1 : (n : ℤ) + (k : ℤ) ≤ 2 * ((n : ℤ) - (e : ℤ)) := by omega
      have h2 : 0 ≤ (n : ℤ) + (k : ℤ) := by omega
      have h3 : ((n : ℤ) + (k : ℤ)) ^ 2 ≤ (2 * ((n : ℤ) - (e : ℤ))) ^ 2 := by nlinarith
      have h4 : 1 ≤ (n : ℤ) := by omega
      nlinarith [sq_nonneg ((n : ℤ) - (k : ℤ))]
    exact_mod_cast hz
  have hsqrt_lt : Real.sqrt (((k - 1) * n : ℕ) : ℝ) < ((n - e : ℕ) : ℝ) := by
    refine (Real.sqrt_lt' (Nat.cast_pos.mpr hne_pos)).mpr ?_
    exact_mod_cast hprod_lt
  have hfl_lt : ⌊Real.sqrt (((k - 1) * n : ℕ) : ℝ)⌋ < ((n - e : ℕ) : ℤ) :=
    Int.floor_lt.mpr hsqrt_lt
  have hrad := TauCeti.gsDecodingRadius_eq_gsAsymptoticRadius_of_gt hs_gt
  rw [TauCeti.gsDecodingRadius_def, TauCeti.gsAsymptoticRadius_def] at hrad
  have hfl_nonneg : 0 ≤ ⌊Real.sqrt (((k - 1) * n : ℕ) : ℝ)⌋ :=
    Int.floor_nonneg.mpr (Real.sqrt_nonneg _)
  have ht : TauCeti.gsDecodingThreshold n k s ≤ n := by omega
  have hdist_gs : e ≤ n - TauCeti.gsDecodingThreshold n k s := by omega
  have hg_in_gs : g ∈ TauCeti.gsListDecode α v k s y :=
    (TauCeti.mem_gsListDecode_iff hα v hs1 ht y g).mpr hdist_gs
  let S : Finset (Polynomial.degreeLT F k) :=
    (TauCeti.gsListDecode α v k s y).filter fun g' ↦
      2 * hammingDist y (TauCeti.grsEvalLinearMap α v k g') < n - k + 1
  have hS_sing : S = {g} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hg_in_gs, hdist⟩, ?_⟩
    intro g' hg'
    by_contra hneq
    have hd_min : n - k + 1 ≤ hammingNorm (TauCeti.grsEvalLinearMap α v k (g' - g)) := by
      have h := TauCeti.card_sub_add_one_le_hammingNorm_grsEvalLinearMap hα v hk1
        (by simpa using hk) (sub_ne_zero.mpr hneq)
      simpa using h
    rw [map_sub, hammingNorm_sub_eq_hammingDist] at hd_min
    have htri := hammingDist_triangle_left
      (TauCeti.grsEvalLinearMap α v k g') (TauCeti.grsEvalLinearMap α v k g) y
    have hg'_dist := (Finset.mem_filter.mp hg').2
    omega
  rw [grsUniqueDecode_def]
  change S.toList.head? = some g
  rw [hS_sing, Finset.toList_singleton, List.head?_cons]

/-- Equivalence characterizing `grsUniqueDecode α v k y = some g` when `1 ≤ k ≤ n` and `α` is
injective. -/
theorem grsUniqueDecode_eq_some_iff {F : Type*} [Field F] [DecidableEq F]
    {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {α : Fin n → F} (hα : Function.Injective α)
    (v : Fin n → Fˣ) (y : Fin n → F) (g : Polynomial.degreeLT F k) :
    grsUniqueDecode α v k y = some g ↔
      2 * hammingDist y (TauCeti.grsEvalLinearMap α v k g) < n - k + 1 := by
  refine ⟨fun h ↦ ?_, grsUniqueDecode_eq_some_of_two_mul_hammingDist_lt hk1 hk hα v y g⟩
  rw [grsUniqueDecode_def] at h
  have hmem : g ∈ ((TauCeti.gsListDecode α v k ((k - 1) * n + 1) y).filter fun g' ↦
      2 * hammingDist y (TauCeti.grsEvalLinearMap α v k g') < n - k + 1).toList :=
    List.mem_of_head? h
  rw [Finset.mem_toList, Finset.mem_filter] at hmem
  exact hmem.2

/-- `grsUniqueDecode α v k y` returns `none` if and only if no codeword lies within `< (n - k + 1)
/ 2` errors of `y`. -/
theorem grsUniqueDecode_eq_none_iff {F : Type*} [Field F] [DecidableEq F]
    {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {α : Fin n → F} (hα : Function.Injective α)
    (v : Fin n → Fˣ) (y : Fin n → F) :
    grsUniqueDecode α v k y = none ↔
      ∀ g : Polynomial.degreeLT F k,
        ¬ 2 * hammingDist y (TauCeti.grsEvalLinearMap α v k g) < n - k + 1 := by
  cases h : grsUniqueDecode α v k y with
  | none =>
    simp only [true_iff]
    intro g hg
    have hsome := grsUniqueDecode_eq_some_of_two_mul_hammingDist_lt hk1 hk hα v y g hg
    rw [h] at hsome
    simp at hsome
  | some g =>
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    exact ⟨g, (grsUniqueDecode_eq_some_iff hk1 hk hα v y g).mp h⟩

/-- **Unique CP decoding algorithm (Algorithm 1)**: quantize each complex coordinate
$y_i \gets \mathrm{charQuantize}\;F\;\chi\;(m'_i)$, run the $\alpha$-weighted GRS unique decoder
on $y$, and return $X g(X)$ when a unique polynomial $g \in \mathcal{F}(k - 1, q)$ is found. -/
def cpUniqueDecode (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (α : Fin n → Fˣ) (k : ℕ) (χ : AddChar F ℂ) (m' : Fin n → ℂ) : Option F[X] :=
  Option.map (fun g ↦ Polynomial.X * g.1)
    (grsUniqueDecode (fun i ↦ (α i : F)) α k (fun i ↦ charQuantize F χ (m' i)))

/-- Defining equation for `cpUniqueDecode`. -/
theorem cpUniqueDecode_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (α : Fin n → Fˣ) (k : ℕ) (χ : AddChar F ℂ) (m' : Fin n → ℂ) :
    cpUniqueDecode F α k χ m' =
      Option.map (fun g ↦ Polynomial.X * g.1)
        (grsUniqueDecode (fun i ↦ (α i : F)) α k (fun i ↦ charQuantize F χ (m' i))) :=
  (rfl)

/-- Whenever `grsUniqueDecode` returns `some g` with `g.1 ∈ cpQuotPolySubspace F p k` and `0 < p`,
`cpUniqueDecode` returns `some (Polynomial.X * g.1)` in `cpMsgPolySubspace F p k`. -/
theorem mem_cpMsgPolySubspace_of_cpUniqueDecode_eq_some {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n p k : ℕ} (hp : 0 < p) (α : Fin n → Fˣ) (χ : AddChar F ℂ)
    (m' : Fin n → ℂ) {g : Polynomial.degreeLT F k}
    (hgrs : grsUniqueDecode (fun i ↦ (α i : F)) α k (fun i ↦ charQuantize F χ (m' i)) = some g)
    (hg : g.1 ∈ cpQuotPolySubspace F p k) :
    cpUniqueDecode F α k χ m' = some (Polynomial.X * g.1) ∧
      Polynomial.X * g.1 ∈ cpMsgPolySubspace F p k := by
  rw [cpUniqueDecode_def, hgrs]
  exact ⟨rfl, X_mul_mem_cpMsgPolySubspace hp hg⟩

/-- Over a prime field `F` of cardinality `p` with injective `α : Fin n → Fˣ` and `k ≤ n`, any
polynomial returned by `cpUniqueDecode` automatically belongs to `cpMsgPolySubspace F p k`. -/
theorem mem_cpMsgPolySubspace_of_cpUniqueDecode_eq_some_of_card_eq_prime {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n p k : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    {α : Fin n → Fˣ} (hα : Function.Injective α) (hk : k ≤ n) (χ : AddChar F ℂ)
    (m' : Fin n → ℂ) {f : F[X]} (hdec : cpUniqueDecode F α k χ m' = some f) :
    f ∈ cpMsgPolySubspace F p k := by
  rw [cpUniqueDecode_def] at hdec
  cases hgrs : grsUniqueDecode (fun i ↦ (α i : F)) α k (fun i ↦ charQuantize F χ (m' i)) with
  | none => rw [hgrs] at hdec; simp at hdec
  | some g =>
    rw [hgrs, Option.map_some, Option.some.injEq] at hdec
    subst hdec
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hn_le : n ≤ p - 1 := by
      have hle := Fintype.card_le_of_injective α hα
      rw [Fintype.card_fin, Fintype.card_units, hcard] at hle
      exact hle
    have hkp : k < p := by omega
    have hg_quot : g.1 ∈ cpQuotPolySubspace F p k := by
      rw [cpQuotPolySubspace_eq_degreeLT_of_lt F hkp]
      exact g.2
    exact X_mul_mem_cpMsgPolySubspace hp.pos hg_quot

/-- **Unique CP recovery from `< d / 2` quantized errors**: for `0 < p`, `1 ≤ k ≤ n`, injective
`α`, and `f : cpMsgPolySubspace F p k`, if the quantized received word lies within Hamming distance
`< (n - k + 1) / 2` of the unmodulated evaluation `(f(α_1), ..., f(α_n))`, then `cpUniqueDecode`
recovers `some f.1`. -/
theorem cpUniqueDecode_eq_some_of_two_mul_hammingDist_lt {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n p k : ℕ} (hp : 0 < p) (hk1 : 1 ≤ k) (hk : k ≤ n)
    {α : Fin n → Fˣ} (hα : Function.Injective α) (χ : AddChar F ℂ) (m' : Fin n → ℂ)
    (f : cpMsgPolySubspace F p k)
    (hdist : 2 * hammingDist (fun i ↦ charQuantize F χ (m' i)) (fun i ↦ f.1.eval (α i : F)) <
      n - k + 1) :
    cpUniqueDecode F α k χ m' = some f.1 := by
  let g : Polynomial.degreeLT F k :=
    ⟨Polynomial.divX f.1, cpQuotPolySubspace_le_degreeLT F p k (divX_mem_cpQuotPolySubspace hp f.2)⟩
  have heval_eq :
      TauCeti.grsEvalLinearMap (fun i ↦ (α i : F)) α k g = fun i ↦ f.1.eval (α i : F) := by
    ext i
    rw [TauCeti.grsEvalLinearMap_apply]
    have h := (congrFun (evalPolyLinearMap_one_eq_grs_divX F α f.2) i).symm
    simpa [evalPolyLinearMap_apply, g] using h
  have hdist_grs :
      2 * hammingDist (fun i ↦ charQuantize F χ (m' i))
        (TauCeti.grsEvalLinearMap (fun i ↦ (α i : F)) α k g) < n - k + 1 := by
    rwa [heval_eq]
  have hgrs := grsUniqueDecode_eq_some_of_two_mul_hammingDist_lt hk1 hk
    (injective_units_val' hα) α (fun i ↦ charQuantize F χ (m' i)) g hdist_grs
  rw [cpUniqueDecode_def, hgrs, Option.map_some]
  congr 1
  have hf0 : f.1.coeff 0 = 0 := coeff_zero_of_mem_cpMsgPolySubspace f.2
  simpa [g, hf0] using Polynomial.X_mul_divX_add f.1

/-- **Unique CP recovery from `< d / 2` quantized complex errors**: over a prime field `F` of
cardinality `p` with `χ ≠ 1`, if the quantized complex word `i ↦ χ (charQuantize F χ (m' i))` lies
within Hamming distance `< (n - k + 1) / 2` of `cpEncode (fun i ↦ (α i : F)) χ f.1`, then
`cpUniqueDecode` recovers `some f.1`. -/
theorem cpUniqueDecode_eq_some_of_two_mul_hammingDist_quantized_cpEncode_lt {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n p k : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    (hk1 : 1 ≤ k) (hk : k ≤ n) {α : Fin n → Fˣ} (hα : Function.Injective α)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (m' : Fin n → ℂ) (f : cpMsgPolySubspace F p k)
    (hdist :
      2 * hammingDist (fun i ↦ χ (charQuantize F χ (m' i)))
        (cpEncode (fun i ↦ (α i : F)) χ f.1) < n - k + 1) :
    cpUniqueDecode F α k χ m' = some f.1 := by
  rw [← hammingDist_charQuantize_eq_cpEncode hp hcard α hχ m' f.1] at hdist
  exact cpUniqueDecode_eq_some_of_two_mul_hammingDist_lt hp.pos hk1 hk hα χ m' f hdist

/-- **Unique CP recovery from `< d / 2` complex errors (Algorithm 1 correctness)**: over a prime
field `F` of cardinality `p` (`1 ≤ k ≤ n`, `α` injective, `χ ≠ 1`), if the complex received word
`m'` satisfies `2 * hammingDist m' (cpEncode (fun i ↦ (α i : F)) χ f.1) < n - k + 1`, then
`cpUniqueDecode F α k χ m' = some f.1`. -/
theorem cpUniqueDecode_eq_some_of_two_mul_hammingDist_cpEncode_lt {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n p k : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    (hk1 : 1 ≤ k) (hk : k ≤ n) {α : Fin n → Fˣ} (hα : Function.Injective α)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (m' : Fin n → ℂ) (f : cpMsgPolySubspace F p k)
    (hdist : 2 * hammingDist m' (cpEncode (fun i ↦ (α i : F)) χ f.1) < n - k + 1) :
    cpUniqueDecode F α k χ m' = some f.1 := by
  classical
  have hcon := hammingDist_charQuantize_le_of_card_eq_prime hp hcard hχ m'
    (fun i ↦ f.1.eval (α i : F))
  exact cpUniqueDecode_eq_some_of_two_mul_hammingDist_lt hp.pos hk1 hk hα χ m' f
    (by exact (Nat.mul_le_mul_left 2 hcon).trans_lt hdist)

/-- At zero errors, `cpUniqueDecode` recovers `some f.1` for every `f : cpMsgPolySubspace F p k`.
-/
theorem cpUniqueDecode_cpEncode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n p k : ℕ}
    (hp : Nat.Prime p) (hcard : Fintype.card F = p) (hk1 : 1 ≤ k) (hk : k ≤ n)
    {α : Fin n → Fˣ} (hα : Function.Injective α) {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (f : cpMsgPolySubspace F p k) :
    cpUniqueDecode F α k χ (cpEncode (fun i ↦ (α i : F)) χ f.1) = some f.1 :=
  cpUniqueDecode_eq_some_of_two_mul_hammingDist_cpEncode_lt hp hcard hk1 hk hα hχ _ f
    (by simp)

/-- Exact characterization of `cpUniqueDecode F α k χ m' = some f.1` in terms of quantized
Hamming distance when `0 < p`, `1 ≤ k ≤ n`, and `α` is injective. -/
theorem cpUniqueDecode_eq_some_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n p k : ℕ} (hp : 0 < p) (hk1 : 1 ≤ k) (hk : k ≤ n)
    {α : Fin n → Fˣ} (hα : Function.Injective α) (χ : AddChar F ℂ) (m' : Fin n → ℂ)
    (f : cpMsgPolySubspace F p k) :
    cpUniqueDecode F α k χ m' = some f.1 ↔
      2 * hammingDist (fun i ↦ charQuantize F χ (m' i)) (fun i ↦ f.1.eval (α i : F)) <
        n - k + 1 := by
  refine ⟨fun h ↦ ?_, cpUniqueDecode_eq_some_of_two_mul_hammingDist_lt hp hk1 hk hα χ m' f⟩
  rw [cpUniqueDecode_def] at h
  cases hgrs : grsUniqueDecode (fun i ↦ (α i : F)) α k (fun i ↦ charQuantize F χ (m' i)) with
  | none => rw [hgrs] at h; simp at h
  | some g =>
    rw [hgrs, Option.map_some, Option.some.injEq] at h
    have hdist := (grsUniqueDecode_eq_some_iff hk1 hk (injective_units_val' hα) α
      (fun i ↦ charQuantize F χ (m' i)) g).mp hgrs
    have heval_eq :
        TauCeti.grsEvalLinearMap (fun i ↦ (α i : F)) α k g = fun i ↦ f.1.eval (α i : F) := by
      ext i
      rw [TauCeti.grsEvalLinearMap_apply, ← h, Polynomial.eval_mul, Polynomial.eval_X]
    rwa [heval_eq] at hdist

/-- Exact prime-field characterization of `cpUniqueDecode F α k χ m' = some f.1` in terms of
quantized complex Hamming distance to `cpEncode (fun i ↦ (α i : F)) χ f.1`. -/
theorem cpUniqueDecode_eq_some_iff_quantized_cpEncode {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n p k : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    (hk1 : 1 ≤ k) (hk : k ≤ n) {α : Fin n → Fˣ} (hα : Function.Injective α)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (m' : Fin n → ℂ) (f : cpMsgPolySubspace F p k) :
    cpUniqueDecode F α k χ m' = some f.1 ↔
      2 * hammingDist (fun i ↦ χ (charQuantize F χ (m' i)))
        (cpEncode (fun i ↦ (α i : F)) χ f.1) < n - k + 1 := by
  rw [cpUniqueDecode_eq_some_iff hp.pos hk1 hk hα χ m' f,
    hammingDist_charQuantize_eq_cpEncode hp hcard α hχ m' f.1]

/-- Uniqueness of the message polynomial in `cpMsgPolySubspace F p k` within `< (n - k + 1) / 2`
quantized errors of `m'`. -/
theorem unique_cpMsgPolySubspace_of_two_mul_hammingDist_lt {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n p k : ℕ} (hp : 0 < p) (hk1 : 1 ≤ k) (hk : k ≤ n)
    {α : Fin n → Fˣ} (hα : Function.Injective α) (χ : AddChar F ℂ) (m' : Fin n → ℂ)
    {f₁ f₂ : cpMsgPolySubspace F p k}
    (h₁ : 2 * hammingDist (fun i ↦ charQuantize F χ (m' i)) (fun i ↦ f₁.1.eval (α i : F)) <
      n - k + 1)
    (h₂ : 2 * hammingDist (fun i ↦ charQuantize F χ (m' i)) (fun i ↦ f₂.1.eval (α i : F)) <
      n - k + 1) :
    f₁ = f₂ := by
  have hd₁ := cpUniqueDecode_eq_some_of_two_mul_hammingDist_lt hp hk1 hk hα χ m' f₁ h₁
  have hd₂ := cpUniqueDecode_eq_some_of_two_mul_hammingDist_lt hp hk1 hk hα χ m' f₂ h₂
  rw [hd₁, Option.some.injEq] at hd₂
  exact Subtype.ext hd₂

/-- Uniqueness of the message polynomial in `cpMsgPolySubspace F p k` within `< (n - k + 1) / 2`
complex errors of `m'`. -/
theorem unique_cpMsgPolySubspace_of_two_mul_hammingDist_cpEncode_lt {F : Type*} [Field F]
    [Fintype F] {n p k : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    (hk1 : 1 ≤ k) (hk : k ≤ n) {α : Fin n → Fˣ} (hα : Function.Injective α)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (m' : Fin n → ℂ) {f₁ f₂ : cpMsgPolySubspace F p k}
    (h₁ : 2 * hammingDist m' (cpEncode (fun i ↦ (α i : F)) χ f₁.1) < n - k + 1)
    (h₂ : 2 * hammingDist m' (cpEncode (fun i ↦ (α i : F)) χ f₂.1) < n - k + 1) :
    f₁ = f₂ := by
  classical
  have hd₁ := cpUniqueDecode_eq_some_of_two_mul_hammingDist_cpEncode_lt hp hcard hk1 hk hα hχ m'
    f₁ h₁
  have hd₂ := cpUniqueDecode_eq_some_of_two_mul_hammingDist_cpEncode_lt hp hcard hk1 hk hα hχ m'
    f₂ h₂
  rw [hd₁, Option.some.injEq] at hd₂
  exact Subtype.ext hd₂

end UniqueDecoding

/-! ### 3. List Decoding of CP Codes and Guruswami–Sudan Decoding Radius -/

section ListDecoding

/-- **CP list-decoding algorithm (Algorithm 2)**: compute $y_i \gets \alpha_i^{-1}
\mathrm{charQuantize}\;F\;\chi\;(m'_i)$, run the unweighted Reed–Solomon Guruswami–Sudan list
decoder `TauCeti.gsListDecode (fun i ↦ (α i : F)) 1 k s y`, and return
$\{X g(X) \in \mathcal{F}_p(k, q) : g \in L\}$. -/
def cpListDecode (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (p k : ℕ) (α : Fin n → Fˣ) (χ : AddChar F ℂ) (m' : Fin n → ℂ) (s : ℕ) :
    Finset (cpMsgPolySubspace F p k) := by
  classical
  let y : Fin n → F := fun i ↦ (α i : F)⁻¹ * charQuantize F χ (m' i)
  let L : Finset (Polynomial.degreeLT F k) :=
    TauCeti.gsListDecode (fun i ↦ (α i : F)) 1 k s y
  exact ((L.image (fun g ↦ Polynomial.X * g.1)).filter
    (· ∈ cpMsgPolySubspace F p k)).subtype (· ∈ cpMsgPolySubspace F p k)

/-- Defining equation for `cpListDecode`. -/
theorem cpListDecode_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (p k : ℕ) (α : Fin n → Fˣ) (χ : AddChar F ℂ) (m' : Fin n → ℂ) (s : ℕ) :
    cpListDecode F p k α χ m' s =
      (by
        classical
        let y : Fin n → F := fun i ↦ (α i : F)⁻¹ * charQuantize F χ (m' i)
        let L : Finset (Polynomial.degreeLT F k) :=
          TauCeti.gsListDecode (fun i ↦ (α i : F)) 1 k s y
        exact ((L.image (fun g ↦ Polynomial.X * g.1)).filter
          (· ∈ cpMsgPolySubspace F p k)).subtype (· ∈ cpMsgPolySubspace F p k)) :=
  (rfl)

/-- Weighted GRS formulation of CP list decoding, feeding the unrescaled quantized coordinates
$z_i = \mathrm{charQuantize}\;F\;\chi\;(m'_i)$ directly into `TauCeti.gsListDecode (fun i ↦
(α i : F)) α k s z`. -/
def cpListDecodeWeighted (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (p k : ℕ) (α : Fin n → Fˣ) (χ : AddChar F ℂ) (m' : Fin n → ℂ) (s : ℕ) :
    Finset (cpMsgPolySubspace F p k) := by
  classical
  let z : Fin n → F := fun i ↦ charQuantize F χ (m' i)
  let L : Finset (Polynomial.degreeLT F k) :=
    TauCeti.gsListDecode (fun i ↦ (α i : F)) α k s z
  exact ((L.image (fun g ↦ Polynomial.X * g.1)).filter
    (· ∈ cpMsgPolySubspace F p k)).subtype (· ∈ cpMsgPolySubspace F p k)

/-- Defining equation for `cpListDecodeWeighted`. -/
theorem cpListDecodeWeighted_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (p k : ℕ) (α : Fin n → Fˣ) (χ : AddChar F ℂ) (m' : Fin n → ℂ) (s : ℕ) :
    cpListDecodeWeighted F p k α χ m' s =
      (by
        classical
        let z : Fin n → F := fun i ↦ charQuantize F χ (m' i)
        let L : Finset (Polynomial.degreeLT F k) :=
          TauCeti.gsListDecode (fun i ↦ (α i : F)) α k s z
        exact ((L.image (fun g ↦ Polynomial.X * g.1)).filter
          (· ∈ cpMsgPolySubspace F p k)).subtype (· ∈ cpMsgPolySubspace F p k)) :=
  (rfl)

private lemma hammingDist_inv_mul_one_eq {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → Fˣ) (k : ℕ) (z : Fin n → F) (g : Polynomial.degreeLT F k) :
    hammingDist (fun i ↦ (α i : F)⁻¹ * z i)
        (TauCeti.grsEvalLinearMap (fun i ↦ (α i : F)) 1 k g) =
      hammingDist z (TauCeti.grsEvalLinearMap (fun i ↦ (α i : F)) α k g) := by
  simp only [hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.grsEvalLinearMap_apply,
    Pi.one_apply, Units.val_one, one_mul, ne_eq, not_iff_not]
  exact ⟨fun h ↦ by rw [← h, mul_inv_cancel_left₀ (α i).ne_zero],
    fun h ↦ by rw [h, inv_mul_cancel_left₀ (α i).ne_zero]⟩

/-- Unweighted Reed–Solomon Guruswami–Sudan list decoding on `i ↦ (α i : F)⁻¹ * z i` produces the
exact same polynomial list as `α`-weighted GRS Guruswami–Sudan list decoding on `z`. -/
theorem gsListDecode_one_inv_mul_eq_gsListDecode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → Fˣ} (hα : Function.Injective α) (k s : ℕ) (z : Fin n → F) :
    TauCeti.gsListDecode (fun i ↦ (α i : F)) 1 k s (fun i ↦ (α i : F)⁻¹ * z i) =
      TauCeti.gsListDecode (fun i ↦ (α i : F)) α k s z := by
  by_cases h : 1 ≤ s ∧ TauCeti.gsDecodingThreshold n k s ≤ n
  · ext g
    rw [TauCeti.mem_gsListDecode_iff (injective_units_val' hα) 1 h.1 h.2 _ g,
      TauCeti.mem_gsListDecode_iff (injective_units_val' hα) α h.1 h.2 z g,
      hammingDist_inv_mul_one_eq α k z g]
  · classical
    rw [TauCeti.gsListDecode_def, TauCeti.gsListDecode_def]
    rw [dite_eq_right (fun h' ↦ absurd h' h), dite_eq_right (fun h' ↦ absurd h' h)]

/-- Exact equivalence between `cpListDecode` (unweighted RS GS decoder on $\alpha_i^{-1}$-rescaled
quantized coordinates) and `cpListDecodeWeighted` ($\alpha$-weighted GRS GS decoder on unrescaled
quantized coordinates). -/
theorem cpListDecode_eq_cpListDecodeWeighted {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (p k : ℕ) {α : Fin n → Fˣ} (hα : Function.Injective α)
    (χ : AddChar F ℂ) (m' : Fin n → ℂ) (s : ℕ) :
    cpListDecode F p k α χ m' s = cpListDecodeWeighted F p k α χ m' s := by
  classical
  ext f
  simp only [cpListDecode_def, cpListDecodeWeighted_def, Finset.mem_subtype, Finset.mem_filter,
    Finset.mem_image]
  rw [gsListDecode_one_inv_mul_eq_gsListDecode hα k s (fun i ↦ charQuantize F χ (m' i))]

/-- Membership in `cpListDecode` in terms of `TauCeti.gsListDecode`. -/
theorem mem_cpListDecode_iff_exists {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n p k s : ℕ} (α : Fin n → Fˣ) (χ : AddChar F ℂ) (m' : Fin n → ℂ)
    (f : cpMsgPolySubspace F p k) :
    f ∈ cpListDecode F p k α χ m' s ↔
      ∃ g ∈ TauCeti.gsListDecode (fun i ↦ (α i : F)) 1 k s
        (fun i ↦ (α i : F)⁻¹ * charQuantize F χ (m' i)), Polynomial.X * g.1 = f.1 := by
  classical
  rw [cpListDecode_def, Finset.mem_subtype, Finset.mem_filter, Finset.mem_image]
  exact and_iff_left f.2

private lemma exists_X_mul_eq_iff_divX_mem {F : Type*} [Field F] {p k : ℕ}
    (hp : 0 < p) (L : Finset (Polynomial.degreeLT F k)) (f : cpMsgPolySubspace F p k) :
    (∃ g ∈ L, Polynomial.X * g.1 = f.1) ↔
      (⟨Polynomial.divX f.1,
        cpQuotPolySubspace_le_degreeLT F p k (divX_mem_cpQuotPolySubspace hp f.2)⟩ :
          Polynomial.degreeLT F k) ∈ L := by
  have hf_eq : Polynomial.X * Polynomial.divX f.1 = f.1 := by
    have hf0 : f.1.coeff 0 = 0 := coeff_zero_of_mem_cpMsgPolySubspace f.2
    simpa [hf0] using Polynomial.X_mul_divX_add f.1
  constructor
  · rintro ⟨g, hg, hmul⟩
    have hgx : g.1 = Polynomial.divX f.1 :=
      mul_left_cancel₀ Polynomial.X_ne_zero (hmul.trans hf_eq.symm)
    have hsub : g = ⟨Polynomial.divX f.1,
        cpQuotPolySubspace_le_degreeLT F p k (divX_mem_cpQuotPolySubspace hp f.2)⟩ :=
      Subtype.ext hgx
    rwa [← hsub]
  · intro hmem
    exact ⟨_, hmem, hf_eq⟩

/-- When `0 < p`, `f ∈ cpListDecode F p k α χ m' s` holds if and only if its quotient polynomial
`Polynomial.divX f.1` belongs to the underlying Guruswami–Sudan list. -/
theorem mem_cpListDecode_iff_divX_mem {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n p k s : ℕ} (hp : 0 < p) (α : Fin n → Fˣ) (χ : AddChar F ℂ) (m' : Fin n → ℂ)
    (f : cpMsgPolySubspace F p k) :
    f ∈ cpListDecode F p k α χ m' s ↔
      (⟨Polynomial.divX f.1,
        cpQuotPolySubspace_le_degreeLT F p k (divX_mem_cpQuotPolySubspace hp f.2)⟩ :
          Polynomial.degreeLT F k) ∈
        TauCeti.gsListDecode (fun i ↦ (α i : F)) 1 k s
          (fun i ↦ (α i : F)⁻¹ * charQuantize F χ (m' i)) := by
  rw [mem_cpListDecode_iff_exists]
  exact exists_X_mul_eq_iff_divX_mem hp _ f

/-- **Guruswami–Sudan CP list-decoding ball characterization (`ℕ`-radius form)**: for `0 < p`,
injective `α`, `1 ≤ s`, and `TauCeti.gsDecodingThreshold n k s ≤ n`, `f` is returned by
`cpListDecode` if and only if the quantized received word lies within Hamming distance
`n - TauCeti.gsDecodingThreshold n k s` of `(f(α_1), ..., f(α_n))`. -/
theorem mem_cpListDecode_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n p k s : ℕ} (hp : 0 < p) {α : Fin n → Fˣ} (hα : Function.Injective α)
    (hs : 1 ≤ s) (ht : TauCeti.gsDecodingThreshold n k s ≤ n)
    (χ : AddChar F ℂ) (m' : Fin n → ℂ) (f : cpMsgPolySubspace F p k) :
    f ∈ cpListDecode F p k α χ m' s ↔
      hammingDist (fun i ↦ charQuantize F χ (m' i)) (fun i ↦ f.1.eval (α i : F)) ≤
        n - TauCeti.gsDecodingThreshold n k s := by
  rw [cpListDecode_eq_cpListDecodeWeighted p k hα χ m' s]
  have hmem_iff :
      f ∈ cpListDecodeWeighted F p k α χ m' s ↔
        (⟨Polynomial.divX f.1,
          cpQuotPolySubspace_le_degreeLT F p k (divX_mem_cpQuotPolySubspace hp f.2)⟩ :
            Polynomial.degreeLT F k) ∈
          TauCeti.gsListDecode (fun i ↦ (α i : F)) α k s (fun i ↦ charQuantize F χ (m' i)) := by
    classical
    rw [cpListDecodeWeighted_def, Finset.mem_subtype, Finset.mem_filter, Finset.mem_image,
      and_iff_left f.2]
    exact exists_X_mul_eq_iff_divX_mem hp _ f
  rw [hmem_iff, TauCeti.mem_gsListDecode_iff (injective_units_val' hα) α hs ht]
  have heval_eq :
      TauCeti.grsEvalLinearMap (fun i ↦ (α i : F)) α k
        ⟨Polynomial.divX f.1,
          cpQuotPolySubspace_le_degreeLT F p k (divX_mem_cpQuotPolySubspace hp f.2)⟩ =
        fun i ↦ f.1.eval (α i : F) := by
    ext i
    rw [TauCeti.grsEvalLinearMap_apply]
    have h := (congrFun (evalPolyLinearMap_one_eq_grs_divX F α f.2) i).symm
    simpa [evalPolyLinearMap_apply] using h
  rw [heval_eq]

/-- **Guruswami–Sudan CP list-decoding ball characterization (`ℤ`-radius form)**: unconditionally
for `0 < p`, injective `α`, and `1 ≤ s`, `f ∈ cpListDecode F p k α χ m' s` holds if and only if
the quantized Hamming distance is at most `TauCeti.gsDecodingRadius n k s`. -/
theorem mem_cpListDecode_iff_radius {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n p k s : ℕ} (hp : 0 < p) {α : Fin n → Fˣ} (hα : Function.Injective α)
    (hs : 1 ≤ s) (χ : AddChar F ℂ) (m' : Fin n → ℂ) (f : cpMsgPolySubspace F p k) :
    f ∈ cpListDecode F p k α χ m' s ↔
      (hammingDist (fun i ↦ charQuantize F χ (m' i)) (fun i ↦ f.1.eval (α i : F)) : ℤ) ≤
        TauCeti.gsDecodingRadius n k s := by
  by_cases ht : TauCeti.gsDecodingThreshold n k s ≤ n
  · rw [mem_cpListDecode_iff hp hα hs ht χ m' f, TauCeti.gsDecodingRadius_def]
    omega
  · have hemp :
        TauCeti.gsListDecode (fun i ↦ (α i : F)) 1 k s
          (fun i ↦ (α i : F)⁻¹ * charQuantize F χ (m' i)) = ∅ := by
      classical
      rw [TauCeti.gsListDecode_def]
      exact dite_eq_right (fun h ↦ absurd h.2 ht)
    rw [mem_cpListDecode_iff_exists, hemp, TauCeti.gsDecodingRadius_def]
    simp only [Finset.notMem_empty, false_and, exists_false, false_iff]
    omega

/-- **Prime-field complex-domain quantized ball characterization**: over a prime field `F` of
cardinality `p` (`1 ≤ s`, `TauCeti.gsDecodingThreshold n k s ≤ n`, `α` injective, `χ ≠ 1`),
`f ∈ cpListDecode F p k α χ m' s` holds if and only if the quantized complex word
`fun i ↦ χ (charQuantize F χ (m' i))` lies within Hamming distance
`n - TauCeti.gsDecodingThreshold n k s` of `cpEncode (fun i ↦ (α i : F)) χ f.1`. -/
theorem mem_cpListDecode_iff_cpEncode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n p k s : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    {α : Fin n → Fˣ} (hα : Function.Injective α) (hs : 1 ≤ s)
    (ht : TauCeti.gsDecodingThreshold n k s ≤ n) {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (m' : Fin n → ℂ) (f : cpMsgPolySubspace F p k) :
    f ∈ cpListDecode F p k α χ m' s ↔
      hammingDist (fun i ↦ χ (charQuantize F χ (m' i)))
        (cpEncode (fun i ↦ (α i : F)) χ f.1) ≤ n - TauCeti.gsDecodingThreshold n k s := by
  rw [mem_cpListDecode_iff hp.pos hα hs ht χ m' f,
    hammingDist_charQuantize_eq_cpEncode hp hcard α hχ m' f.1]

/-- `ℤ`-radius form of `mem_cpListDecode_iff_cpEncode`. -/
theorem mem_cpListDecode_iff_cpEncode_radius {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n p k s : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    {α : Fin n → Fˣ} (hα : Function.Injective α) (hs : 1 ≤ s)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (m' : Fin n → ℂ) (f : cpMsgPolySubspace F p k) :
    f ∈ cpListDecode F p k α χ m' s ↔
      (hammingDist (fun i ↦ χ (charQuantize F χ (m' i)))
        (cpEncode (fun i ↦ (α i : F)) χ f.1) : ℤ) ≤ TauCeti.gsDecodingRadius n k s := by
  rw [mem_cpListDecode_iff_radius hp.pos hα hs χ m' f,
    hammingDist_charQuantize_eq_cpEncode hp hcard α hχ m' f.1]

/-- **Guruswami–Sudan CP list-decoding guarantee for complex received words**: over a prime field
`F` of cardinality `p` (`1 ≤ s`, `TauCeti.gsDecodingThreshold n k s ≤ n`, `α` injective, `χ ≠ 1`),
every `f : cpMsgPolySubspace F p k` whose CP codeword lies within Hamming distance
`n - TauCeti.gsDecodingThreshold n k s` of `m'` is returned in `cpListDecode F p k α χ m' s`. -/
theorem mem_cpListDecode_of_hammingDist_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n p k s : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    {α : Fin n → Fˣ} (hα : Function.Injective α) (hs : 1 ≤ s)
    (ht : TauCeti.gsDecodingThreshold n k s ≤ n) {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (m' : Fin n → ℂ) (f : cpMsgPolySubspace F p k)
    (hdist : hammingDist m' (cpEncode (fun i ↦ (α i : F)) χ f.1) ≤
      n - TauCeti.gsDecodingThreshold n k s) :
    f ∈ cpListDecode F p k α χ m' s := by
  classical
  rw [mem_cpListDecode_iff hp.pos hα hs ht χ m' f]
  exact (hammingDist_charQuantize_le_of_card_eq_prime hp hcard hχ m'
    (fun i ↦ f.1.eval (α i : F))).trans hdist

/-- `ℤ`-radius form of `mem_cpListDecode_of_hammingDist_le`. -/
theorem mem_cpListDecode_of_hammingDist_le_radius {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n p k s : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    {α : Fin n → Fˣ} (hα : Function.Injective α) (hs : 1 ≤ s)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (m' : Fin n → ℂ) (f : cpMsgPolySubspace F p k)
    (hdist : (hammingDist m' (cpEncode (fun i ↦ (α i : F)) χ f.1) : ℤ) ≤
      TauCeti.gsDecodingRadius n k s) :
    f ∈ cpListDecode F p k α χ m' s := by
  classical
  rw [mem_cpListDecode_iff_radius hp.pos hα hs χ m' f]
  have hcon := hammingDist_charQuantize_le_of_card_eq_prime hp hcard hχ m'
    (fun i ↦ f.1.eval (α i : F))
  exact (Nat.cast_le.mpr hcon).trans hdist

/-- At zero errors, every `f : cpMsgPolySubspace F p k` belongs to `cpListDecode F p k α χ
(cpEncode (fun i ↦ (α i : F)) χ f.1) s` whenever `1 ≤ s` and
`TauCeti.gsDecodingThreshold n k s ≤ n`. -/
theorem mem_cpListDecode_cpEncode {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n p k s : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    {α : Fin n → Fˣ} (hα : Function.Injective α) (hs : 1 ≤ s)
    (ht : TauCeti.gsDecodingThreshold n k s ≤ n) {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (f : cpMsgPolySubspace F p k) :
    f ∈ cpListDecode F p k α χ (cpEncode (fun i ↦ (α i : F)) χ f.1) s :=
  mem_cpListDecode_of_hammingDist_le hp hcard hα hs ht hχ _ f (by simp)

private lemma card_cpListDecode_le_card_gsListDecode {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (p k : ℕ) (α : Fin n → Fˣ) (χ : AddChar F ℂ)
    (m' : Fin n → ℂ) (s : ℕ) :
    (cpListDecode F p k α χ m' s).card ≤
      (TauCeti.gsListDecode (fun i ↦ (α i : F)) 1 k s
        (fun i ↦ (α i : F)⁻¹ * charQuantize F χ (m' i))).card := by
  classical
  rw [cpListDecode_def]
  set L := TauCeti.gsListDecode (fun i ↦ (α i : F)) 1 k s
    (fun i ↦ (α i : F)⁻¹ * charQuantize F χ (m' i))
  set T := (L.image (fun g ↦ Polynomial.X * g.1)).filter (· ∈ cpMsgPolySubspace F p k)
  have hsub_card : (T.subtype (· ∈ cpMsgPolySubspace F p k)).card ≤ T.card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_subtype.mp hy
  calc (T.subtype (· ∈ cpMsgPolySubspace F p k)).card
      ≤ T.card := hsub_card
    _ ≤ (L.image (fun g ↦ Polynomial.X * g.1)).card := Finset.card_filter_le _ _
    _ ≤ L.card := Finset.card_image_le

/-- **Polynomial list-size upper bound for CP list decoding**: for `2 ≤ k` and `1 ≤ s`, the
list returned by `cpListDecode F p k α χ m' s` contains at most
`TauCeti.gsWeightBound n k s / (k - 1)` codewords. -/
theorem card_cpListDecode_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (p : ℕ) {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (α : Fin n → Fˣ) (χ : AddChar F ℂ) (m' : Fin n → ℂ) :
    (cpListDecode F p k α χ m' s).card ≤ TauCeti.gsWeightBound n k s / (k - 1) :=
  (card_cpListDecode_le_card_gsListDecode p k α χ m' s).trans
    (TauCeti.card_gsListDecode_le (fun i ↦ (α i : F)) 1 hk hs _)

/-- At `k = 0`, `cpListDecode F p 0 α χ m' s` returns at most one codeword. -/
theorem card_cpListDecode_zero_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (p : ℕ) (α : Fin n → Fˣ) (χ : AddChar F ℂ) (m' : Fin n → ℂ) (s : ℕ) :
    (cpListDecode F p 0 α χ m' s).card ≤ 1 :=
  (card_cpListDecode_le_card_gsListDecode p 0 α χ m' s).trans
    (TauCeti.card_gsListDecode_zero_le_one (fun i ↦ (α i : F)) 1 s _)

/-- At `k = 1`, `cpListDecode F p 1 α χ m' s` returns at most `n` codewords. -/
theorem card_cpListDecode_one_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (p : ℕ) (α : Fin n → Fˣ) (χ : AddChar F ℂ) (m' : Fin n → ℂ) (s : ℕ) :
    (cpListDecode F p 1 α χ m' s).card ≤ n :=
  (card_cpListDecode_le_card_gsListDecode p 1 α χ m' s).trans
    (TauCeti.card_gsListDecode_one_le (fun i ↦ (α i : F)) 1 s _)

end ListDecoding

/-! ### 4. Erratum Counterexample for Algorithm 2 -/

section ErratumCounterexample

/-- Literal combination of Algorithm 2 line 769 ($y_i \gets \alpha_i^{-1} \phi(m'_i)$) with
line 734 ($\alpha$-weighted GRS Guruswami–Sudan list decoding `TauCeti.gsListDecode (fun i ↦
(α i : F)) α k s y`). -/
def cpListDecodeLiteral (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (p k : ℕ) (α : Fin n → Fˣ) (χ : AddChar F ℂ) (m' : Fin n → ℂ) (s : ℕ) :
    Finset (cpMsgPolySubspace F p k) := by
  classical
  let y : Fin n → F := fun i ↦ (α i : F)⁻¹ * charQuantize F χ (m' i)
  let L : Finset (Polynomial.degreeLT F k) :=
    TauCeti.gsListDecode (fun i ↦ (α i : F)) α k s y
  exact ((L.image (fun g ↦ Polynomial.X * g.1)).filter
    (· ∈ cpMsgPolySubspace F p k)).subtype (· ∈ cpMsgPolySubspace F p k)

/-- Defining equation for `cpListDecodeLiteral`. -/
theorem cpListDecodeLiteral_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (p k : ℕ) (α : Fin n → Fˣ) (χ : AddChar F ℂ) (m' : Fin n → ℂ) (s : ℕ) :
    cpListDecodeLiteral F p k α χ m' s =
      (by
        classical
        let y : Fin n → F := fun i ↦ (α i : F)⁻¹ * charQuantize F χ (m' i)
        let L : Finset (Polynomial.degreeLT F k) :=
          TauCeti.gsListDecode (fun i ↦ (α i : F)) α k s y
        exact ((L.image (fun g ↦ Polynomial.X * g.1)).filter
          (· ∈ cpMsgPolySubspace F p k)).subtype (· ∈ cpMsgPolySubspace F p k)) :=
  (rfl)

/-- Local primality fact for `5`, used to synthesize `Field (ZMod 5)`. -/
local instance instFactPrimeFiveDecoding : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Zero-error counterexample to `cpListDecodeLiteral` over $\mathbb{F}_5$**: for $q = p = 5$,
$n = 4$, $k = 2$, $s = 2$, $\alpha = (1, 2, 3, 4)$ enumerating $\mathbb{F}_5^\times$,
$f(X) = X \in \mathcal{F}_5(2, 5)$, and zero channel noise $m' = \mathrm{CP}(f)$, the repaired
decoder `cpListDecode` recovers $f$, whereas the literal combination `cpListDecodeLiteral` of
$\alpha_i^{-1}$-rescaled inputs with $\alpha$-weighted GRS decoding fails to include $f$. -/
theorem cpListDecodeLiteral_zmod5_counterexample :
    let α : Fin 4 → (ZMod 5)ˣ := fun i ↦
      Units.mk0 ((i.1 + 1 : ℕ) : ZMod 5) (by fin_cases i <;> decide)
    let f : cpMsgPolySubspace (ZMod 5) 5 2 :=
      ⟨Polynomial.X, by
        refine ⟨?_, fun j ↦ ?_⟩
        · rw [msgPolySubspace_def, Polynomial.mem_degreeLT, Polynomial.degree_X]
          exact WithBot.coe_lt_coe.mpr (by omega)
        · rw [Polynomial.coeff_X]
          exact ite_eq_right (by omega)⟩
    let m' : Fin 4 → ℂ := cpEncode (fun i ↦ (α i : ZMod 5)) (canonicalZModChar 5) f.1
    Function.Injective α ∧
      Set.range (fun i : Fin 4 ↦ (α i : ZMod 5)) = {x : ZMod 5 | x ≠ 0} ∧
      canonicalZModChar 5 ≠ 1 ∧
      TauCeti.gsDecodingThreshold 4 2 2 ≤ 4 ∧
      hammingDist m' (cpEncode (fun i ↦ (α i : ZMod 5)) (canonicalZModChar 5) f.1) = 0 ∧
      f ∈ cpListDecode (ZMod 5) 5 2 α (canonicalZModChar 5) m' 2 ∧
      f ∉ cpListDecodeLiteral (ZMod 5) 5 2 α (canonicalZModChar 5) m' 2 := by
  intro α f m'
  have hα : Function.Injective α := by
    intro i j hij
    have hval : (α i : ZMod 5) = (α j : ZMod 5) := congrArg Units.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hval (by decide)
  have hα_range : Set.range (fun i : Fin 4 ↦ (α i : ZMod 5)) = {x : ZMod 5 | x ≠ 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact (α i).ne_zero
    · intro hx
      fin_cases x
      · exact absurd rfl hx
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hχ : canonicalZModChar 5 ≠ 1 := canonicalZModChar_ne_one 5
  have hwb : TauCeti.gsWeightBound 4 2 2 = 4 := by
    rw [TauCeti.gsWeightBound_def]
    have hge : (4 : ℝ) ≤ Real.sqrt (((2 - 1) * 4 * 2 * (2 + 1) : ℕ) : ℝ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hlt : Real.sqrt (((2 - 1) * 4 * 2 * (2 + 1) : ℕ) : ℝ) < (4 : ℝ) + 1 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr ⟨hge, hlt⟩
  have hth : TauCeti.gsDecodingThreshold 4 2 2 = 3 := by
    rw [TauCeti.gsDecodingThreshold_def, hwb]
  have hth_le : TauCeti.gsDecodingThreshold 4 2 2 ≤ 4 := by omega
  have hdist0 :
      hammingDist m' (cpEncode (fun i ↦ (α i : ZMod 5)) (canonicalZModChar 5) f.1) = 0 :=
    hammingDist_self _
  have hmem_rep : f ∈ cpListDecode (ZMod 5) 5 2 α (canonicalZModChar 5) m' 2 :=
    mem_cpListDecode_of_hammingDist_le (Fact.out : Nat.Prime 5) (ZMod.card 5) hα
      (by omega) hth_le hχ m' f (by rw [hdist0]; exact Nat.zero_le _)
  have hnot_lit : f ∉ cpListDecodeLiteral (ZMod 5) 5 2 α (canonicalZModChar 5) m' 2 := by
    intro hmem
    classical
    rw [cpListDecodeLiteral_def, Finset.mem_subtype, Finset.mem_filter, Finset.mem_image] at hmem
    obtain ⟨⟨g, hg_gs, hmul⟩, _⟩ := hmem
    have hy_eq :
        (fun i : Fin 4 ↦
            (α i : ZMod 5)⁻¹ * charQuantize (ZMod 5) (canonicalZModChar 5) (m' i)) =
          fun _ : Fin 4 ↦ (1 : ZMod 5) := by
      ext i
      have hm'i : m' i = canonicalZModChar 5 (α i : ZMod 5) := by
        simp [m', f, cpEncode_apply]
      rw [hm'i, charQuantize_apply_of_injective (injective_canonicalZModChar 5),
        inv_mul_cancel₀ (α i).ne_zero]
    rw [hy_eq] at hg_gs
    have hg1 : g.1 = 1 :=
      mul_left_cancel₀ Polynomial.X_ne_zero (hmul.trans (mul_one Polynomial.X).symm)
    have hdist_le :=
      (TauCeti.mem_gsListDecode_iff (injective_units_val' hα) α (by omega) hth_le
        (fun _ : Fin 4 ↦ (1 : ZMod 5)) g).mp hg_gs
    rw [hth] at hdist_le
    have heval_eq :
        TauCeti.grsEvalLinearMap (fun i ↦ (α i : ZMod 5)) α 2 g =
          fun i : Fin 4 ↦ (α i : ZMod 5) := by
      ext i
      rw [TauCeti.grsEvalLinearMap_apply, hg1, Polynomial.eval_one, mul_one]
    rw [heval_eq] at hdist_le
    have hsub :
        ({1, 2, 3} : Finset (Fin 4)) ⊆
          Finset.univ.filter fun i : Fin 4 ↦ (1 : ZMod 5) ≠ (α i : ZMod 5) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      rcases hi with rfl | rfl | rfl <;> decide
    have hcard3 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    have hge3 : 3 ≤ hammingDist (fun _ : Fin 4 ↦ (1 : ZMod 5)) (fun i : Fin 4 ↦ (α i : ZMod 5)) :=
      hcard3 ▸ Finset.card_le_card hsub
    omega
  exact ⟨hα, hα_range, hχ, hth_le, hdist0, hmem_rep, hnot_lit⟩

end ErratumCounterexample

end

end Papers.arxiv_2407_03606
