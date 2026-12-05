module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov, "Polynomials whose divisors
   are enumerated by $SL_2(N_0)$", arXiv:2405.03552 (v1), https://arxiv.org/abs/2405.03552v1.
   Original paper copyright (c) 2024 Anton Shakov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2405_03552.Classification

/-!
# Examples, Inverse Algorithm, and Prime-Divisor Products

This module formalizes Section 4 of Anton Shakov, *Polynomials in $\mathbf{Z}[x]$ whose divisors
are enumerated by $SL_2(\mathbf{N}_0)$* (`arXiv:2405.03552v1`), establishing Theorem
`\label{divisorcount}`, the interior primality characterization on $SL_2(\mathbb{N})$ (`1 ≤ n`)
with its $n = 0$ boundary counterexample, Algorithm `\label{computinginverses}` (`computeFHatInv`),
the worked example $(37, 100) \in \mathcal{D}_{\phi_1}$ and family bijections, and the alternating
rational product representations of primes in $\mathcal{P}(f)$.

## Main declarations

* `IsEnumerable.fHatSndFiberEquivDivisors`, `IsEnumerable.card_FHat_snd_eq_sigma_zero`,
  `card_sl2_phi0_eq_sigma_zero`, `card_sl2_phi1_eq_sigma_zero`, `card_sl2_phi3_eq_sigma_zero`,
  `card_sl2_psi2_eq_sigma_zero`, `card_sl2_psi2_eq_sigma_zero_of_pos`.
* `IsEnumerable.natAbs_eval_prime_iff_not_exists_interior`, `phi0_prime_iff_not_exists_interior`,
  `phi1_prime_iff_not_exists_interior`, `psi2_prime_iff_not_exists_interior`,
  `phi3_prime_iff_not_exists_interior`, `IsEnumerable.not_prime_eval_zero_and_not_exists_interior`,
  `interior_primality_zero_discrepancy`.
* `computeFHatInv`, `FHat_computeFHatInv`, `computeFHatInv_FHat`, `example_phi1_37_100`,
  `example_phi1_37_100_complement`, `example_phi1_37_100_steps`, `divisorPairsEquiv`,
  `divisorPairsEquiv_FHatDiv`, `divisorPairsEquiv_coe`.
* `primeDivisors`, `primeDivisors_phiPoly_zero`, `altStepSeq`, `altStepSeq_fst_rat_prod`,
  `exists_strictMono_rat_prod_of_mem_primeDivisors`,
  `exists_strictMono_rat_prod_of_mod_four_eq_one`, `example_fraction_113`.

## Source correspondence

* Section 4: `\label{divisorcount}`
  (`IsEnumerable.card_FHat_snd_eq_sigma_zero`, `card_sl2_phi0_eq_sigma_zero`,
  `card_sl2_phi1_eq_sigma_zero`, `card_sl2_phi3_eq_sigma_zero`, `card_sl2_psi2_eq_sigma_zero`,
  `card_sl2_psi2_eq_sigma_zero_of_pos`); interior primality Corollary
  (`IsEnumerable.natAbs_eval_prime_iff_not_exists_interior`, `phi0_prime_iff_not_exists_interior`,
  `phi1_prime_iff_not_exists_interior`, `psi2_prime_iff_not_exists_interior`,
  `phi3_prime_iff_not_exists_interior`); `\label{computinginverses}` (`computeFHatInv`,
  `FHat_computeFHatInv`, `computeFHatInv_FHat`); worked example $(37, 100)$ and bijections
  (`example_phi1_37_100`, `example_phi1_37_100_complement`, `example_phi1_37_100_steps`,
  `divisorPairsEquiv`); $\mathcal{P}(f)$ (`primeDivisors`, `primeDivisors_phiPoly_zero`);
  `\label{recursion}` (`altStepSeq`, `altStepSeq_fst_rat_prod`); prime alternating products
  (`exists_strictMono_rat_prod_of_mem_primeDivisors`,
  `exists_strictMono_rat_prod_of_mod_four_eq_one`); and `\label{fraction}` (`example_fraction_113`).

## Formalization Notes

* Section 4 (`arXiv:2405.03552v1`, Corollary after Theorem `\label{divisorcount}`, lines
  1108--1123): the equivalence between primality of $|f(n)|$ and nonexistence of an interior matrix
  $A \in SL_2(\mathbb{N})$ in the fiber over $n$ requires $1 \le n$. At $n = 0$, every
  $f \in \{\phi_0, \phi_1, \psi_2, \phi_3\}$ has $|f(0)| = 1$ (not prime), whereas every interior
  matrix $A \in SL_2(\mathbb{N})$ satisfies $(\hat{F}_f(A))_2 \ge |f(1)| + 1 \ge 3 > 0$
  (`interior_primality_zero_discrepancy`). Restricting to $1 \le n$ makes the equivalence hold.
-/

public section

namespace Papers.arxiv_2405_03552

open PaperLib Matrix SpecialLinearNat Polynomial

section DivisorCounting

/-- Equivalence between the second-coordinate fiber `{A : SpecialLinearNat // (FHat f A).2 = n}` of
an enumerable polynomial `f` and the finite set of positive divisors of `(f.eval n).natAbs`. -/
noncomputable def IsEnumerable.fHatSndFiberEquivDivisors {f : ℤ[X]} (hf : IsEnumerable f)
    (n : ℕ) : {A : SpecialLinearNat // (FHat f A).2 = n} ≃ ((f.eval (n : ℤ)).natAbs).divisors := by
  have hf_ne := hf.eval_ne_zero
  let e := Equiv.ofBijective (FHatDiv f hf_ne) ((isEnumerable_iff_bijective_FHatDiv hf_ne).mp hf)
  refine
    { toFun := fun x ↦ ⟨(FHat f x.1).1, Nat.mem_divisors.mpr ⟨?_, Int.natAbs_ne_zero.mpr (hf_ne n)⟩⟩
      invFun := fun d ↦
        let hd : (d.1, n) ∈ divisorPairs f :=
          mem_divisorPairs_iff.mpr (Int.natCast_dvd.mpr (Nat.mem_divisors.mp d.2).1)
        ⟨e.symm ⟨(d.1, n), hd⟩, by
          have h : (FHatDiv f hf_ne (e.symm ⟨(d.1, n), hd⟩) : ℕ × ℕ) = (d.1, n) :=
            congrArg Subtype.val (e.apply_symm_apply ⟨(d.1, n), hd⟩)
          rw [FHatDiv_coe] at h; exact congrArg Prod.snd h⟩
      left_inv := fun x ↦ ?_
      right_inv := fun d ↦ ?_ }
  · have hmem := FHat_mem_divisorPairs hf_ne x.1
    rw [mem_divisorPairs_iff, x.2] at hmem; exact Int.natCast_dvd.mp hmem
  · apply Subtype.ext; apply e.injective
    rw [e.apply_symm_apply]; exact Subtype.ext (by simp [e, x.2.symm])
  · apply Subtype.ext
    let hd : (d.1, n) ∈ divisorPairs f :=
      mem_divisorPairs_iff.mpr (Int.natCast_dvd.mpr (Nat.mem_divisors.mp d.2).1)
    have h : (FHatDiv f hf_ne (e.symm ⟨(d.1, n), hd⟩) : ℕ × ℕ) = (d.1, n) :=
      congrArg Subtype.val (e.apply_symm_apply ⟨(d.1, n), hd⟩)
    rw [FHatDiv_coe] at h; exact congrArg Prod.fst h

/-- Underlying natural divisor given by `IsEnumerable.fHatSndFiberEquivDivisors`. -/
@[simp, grind =]
theorem IsEnumerable.fHatSndFiberEquivDivisors_coe {f : ℤ[X]} (hf : IsEnumerable f) (n : ℕ)
    (x : {A : SpecialLinearNat // (FHat f A).2 = n}) :
    (hf.fHatSndFiberEquivDivisors n x : ℕ) = (FHat f x.1).1 := by rfl

/-- For every enumerable polynomial `f` and every `n : ℕ`, the fiber of `(FHat f ·).2` over `n` has
cardinality `ArithmeticFunction.sigma 0 (f.eval n).natAbs`. -/
theorem IsEnumerable.card_FHat_snd_eq_sigma_zero {f : ℤ[X]} (hf : IsEnumerable f) (n : ℕ) :
    Nat.card {A : SpecialLinearNat // (FHat f A).2 = n} =
      ArithmeticFunction.sigma 0 (f.eval (n : ℤ)).natAbs := by
  rw [Nat.card_congr (hf.fHatSndFiberEquivDivisors n), Nat.card_eq_fintype_card,
    Fintype.card_coe, ArithmeticFunction.sigma_zero_apply]

private lemma natAbs_eval_phi0 (n : ℕ) : ((phiPoly 0).eval (n : ℤ)).natAbs = n ^ 2 + 1 := by
  rw [show (phiPoly 0).eval (n : ℤ) = ((n ^ 2 + 1 : ℕ) : ℤ) by simp, Int.natAbs_natCast]

private lemma natAbs_eval_phi1 (n : ℕ) : ((phiPoly 1).eval (n : ℤ)).natAbs = n ^ 2 + n + 1 := by
  rw [show (phiPoly 1).eval (n : ℤ) = ((n ^ 2 + n + 1 : ℕ) : ℤ) by simp, Int.natAbs_natCast]

private lemma natAbs_eval_phi3 (n : ℕ) :
    ((phiPoly 3).eval (n : ℤ)).natAbs = n ^ 2 + 3 * n + 1 := by
  rw [show (phiPoly 3).eval (n : ℤ) = ((n ^ 2 + 3 * n + 1 : ℕ) : ℤ) by simp, Int.natAbs_natCast]

private lemma natAbs_eval_psi2_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ((psiPoly 2).eval (n : ℤ)).natAbs = n ^ 2 + 2 * n - 1 := by
  have hev_pos := psiPoly_eval_pos_of_pos (show (0 : ℤ) < 2 by decide) hn
  zify [show 1 ≤ n ^ 2 + 2 * n by nlinarith]; rw [abs_of_pos hev_pos, eval_psiPoly]

/-- **Theorem `\label{divisorcount}` (part 1)**: the number of matrices in `SpecialLinearNat` with
`a * c + b * d = n` equals `σ₀(n ^ 2 + 1)`. -/
theorem card_sl2_phi0_eq_sigma_zero (n : ℕ) :
    Nat.card {A : SpecialLinearNat //
        toNatMatrix A 0 0 * toNatMatrix A 1 0 + toNatMatrix A 0 1 * toNatMatrix A 1 1 = n} =
      ArithmeticFunction.sigma 0 (n ^ 2 + 1) := by
  rw [← natAbs_eval_phi0, ← isEnumerable_phiPoly_zero.card_FHat_snd_eq_sigma_zero n]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun A ↦ by simp [FHat_phiPoly_zero])

/-- **Theorem `\label{divisorcount}` (part 2)**: the number of matrices in `SpecialLinearNat` with
`a * c + b * c + b * d = n` equals `σ₀(n ^ 2 + n + 1)`. -/
theorem card_sl2_phi1_eq_sigma_zero (n : ℕ) :
    Nat.card {A : SpecialLinearNat //
        toNatMatrix A 0 0 * toNatMatrix A 1 0 + toNatMatrix A 0 1 * toNatMatrix A 1 0 +
          toNatMatrix A 0 1 * toNatMatrix A 1 1 = n} =
      ArithmeticFunction.sigma 0 (n ^ 2 + n + 1) := by
  rw [← natAbs_eval_phi1, ← isEnumerable_phiPoly_one.card_FHat_snd_eq_sigma_zero n]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun A ↦ by simp [FHat_phiPoly_one])

/-- **Theorem `\label{divisorcount}` (part 3)**: the number of matrices in `SpecialLinearNat` with
`a * c + 3 * b * c + b * d = n` equals `σ₀(n ^ 2 + 3 * n + 1)`. -/
theorem card_sl2_phi3_eq_sigma_zero (n : ℕ) :
    Nat.card {A : SpecialLinearNat //
        toNatMatrix A 0 0 * toNatMatrix A 1 0 + 3 * toNatMatrix A 0 1 * toNatMatrix A 1 0 +
          toNatMatrix A 0 1 * toNatMatrix A 1 1 = n} =
      ArithmeticFunction.sigma 0 (n ^ 2 + 3 * n + 1) := by
  rw [← natAbs_eval_phi3, ← isEnumerable_phiPoly_three.card_FHat_snd_eq_sigma_zero n]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun A ↦ by simp [FHat_phiPoly_three])

/-- **Theorem `\label{divisorcount}` (part 4, all `n : ℕ`)**: the number of matrices in
`SpecialLinearNat` with `max (a * c) (b * d) + 2 * b * c - min (a * c) (b * d) = n` equals
`σ₀(|ψ₂(n)|)`. -/
theorem card_sl2_psi2_eq_sigma_zero (n : ℕ) :
    Nat.card {A : SpecialLinearNat //
        max (toNatMatrix A 0 0 * toNatMatrix A 1 0) (toNatMatrix A 0 1 * toNatMatrix A 1 1) +
          2 * toNatMatrix A 0 1 * toNatMatrix A 1 0 -
          min (toNatMatrix A 0 0 * toNatMatrix A 1 0) (toNatMatrix A 0 1 * toNatMatrix A 1 1) =
          n} = ArithmeticFunction.sigma 0 ((psiPoly 2).eval (n : ℤ)).natAbs := by
  rw [← isEnumerable_psiPoly_two.card_FHat_snd_eq_sigma_zero n]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun A ↦ by simp [FHat_psiPoly_two])

/-- **Theorem `\label{divisorcount}` (part 4, `1 ≤ n`)**: for `1 ≤ n`, the number of matrices in
`SpecialLinearNat` with `max (a * c) (b * d) + 2 * b * c - min (a * c) (b * d) = n` equals
`σ₀(n ^ 2 + 2 * n - 1)`. -/
theorem card_sl2_psi2_eq_sigma_zero_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {A : SpecialLinearNat //
        max (toNatMatrix A 0 0 * toNatMatrix A 1 0) (toNatMatrix A 0 1 * toNatMatrix A 1 1) +
          2 * toNatMatrix A 0 1 * toNatMatrix A 1 0 -
          min (toNatMatrix A 0 0 * toNatMatrix A 1 0) (toNatMatrix A 0 1 * toNatMatrix A 1 1) =
          n} = ArithmeticFunction.sigma 0 (n ^ 2 + 2 * n - 1) := by
  rw [card_sl2_psi2_eq_sigma_zero, natAbs_eval_psi2_of_pos hn]

end DivisorCounting

section InteriorPrimality

/-- General interior primality characterization: for an enumerable polynomial `f` and `1 ≤ n`,
`(f.eval n).natAbs` is prime if and only if no interior matrix `A ∈ SL_2(ℕ)` satisfies
`(FHat f A).2 = n`. -/
theorem IsEnumerable.natAbs_eval_prime_iff_not_exists_interior {f : ℤ[X]} (hf : IsEnumerable f)
    {n : ℕ} (hn : 1 ≤ n) :
    (f.eval (n : ℤ)).natAbs.Prime ↔
      ¬ ∃ A : SpecialLinearNat, IsInterior A ∧ (FHat f A).2 = n := by
  have hf_ne := hf.eval_ne_zero; have hf0 := hf.natAbs_eval_zero
  have hbij := (isEnumerable_iff_bijective_FHatDiv hf_ne).mp hf
  have hgt := lt_natAbs_eval_of_pos hf hn
  constructor
  · rintro hprime ⟨A, hInt, hAn⟩
    have hmem := FHat_mem_divisorPairs hf_ne A; rw [mem_divisorPairs_iff, hAn] at hmem
    rcases hprime.eq_one_or_self_of_dvd _ (Int.natCast_dvd.mp hmem) with hm1 | hmN
    · exact ((isInterior_iff_ne_pow A).mp hInt).1 n
        (hbij.1 (Subtype.ext (Prod.ext (by simp [hm1]) (by simp [hAn]))))
    · exact ((isInterior_iff_ne_pow A).mp hInt).2 n
        (hbij.1 (Subtype.ext (Prod.ext (by simp [FHat_genT_pow hf_ne hf0, hmN])
          (by simp [FHat_genT_pow hf_ne hf0, hAn]))))
  · intro hno; rw [Nat.prime_def]
    refine ⟨by omega, fun m hm_dvd ↦ ?_⟩
    obtain ⟨A, hA⟩ := hbij.2 ⟨(m, n), mem_divisorPairs_iff.mpr (Int.natCast_dvd.mpr hm_dvd)⟩
    have hFA : FHat f A = (m, n) := by simpa using congrArg Subtype.val hA
    have hnot_int : ¬ IsInterior A := fun hInt ↦ hno ⟨A, hInt, congrArg Prod.snd hFA⟩
    rw [isInterior_iff_ne_pow, not_and_or] at hnot_int; push Not at hnot_int
    rcases hnot_int with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [FHat_genS_pow] at hFA; exact Or.inl (congrArg Prod.fst hFA).symm
    · rw [FHat_genT_pow hf_ne hf0] at hFA
      have hk : k = n := congrArg Prod.snd hFA
      subst hk; exact Or.inr (congrArg Prod.fst hFA).symm

/-- For `1 ≤ n`, `n ^ 2 + 1` is prime if and only if no interior matrix `A ∈ SL_2(ℕ)` satisfies
`a * c + b * d = n`. -/
theorem phi0_prime_iff_not_exists_interior {n : ℕ} (hn : 1 ≤ n) :
    (n ^ 2 + 1).Prime ↔ ¬ ∃ A : SpecialLinearNat, IsInterior A ∧
      toNatMatrix A 0 0 * toNatMatrix A 1 0 + toNatMatrix A 0 1 * toNatMatrix A 1 1 = n := by
  have h := isEnumerable_phiPoly_zero.natAbs_eval_prime_iff_not_exists_interior hn
  rw [natAbs_eval_phi0] at h; simpa [FHat_phiPoly_zero] using h

/-- For `1 ≤ n`, `n ^ 2 + n + 1` is prime if and only if no interior matrix `A ∈ SL_2(ℕ)` satisfies
`a * c + b * c + b * d = n`. -/
theorem phi1_prime_iff_not_exists_interior {n : ℕ} (hn : 1 ≤ n) :
    (n ^ 2 + n + 1).Prime ↔ ¬ ∃ A : SpecialLinearNat, IsInterior A ∧
      toNatMatrix A 0 0 * toNatMatrix A 1 0 + toNatMatrix A 0 1 * toNatMatrix A 1 0 +
        toNatMatrix A 0 1 * toNatMatrix A 1 1 = n := by
  have h := isEnumerable_phiPoly_one.natAbs_eval_prime_iff_not_exists_interior hn
  rw [natAbs_eval_phi1] at h; simpa [FHat_phiPoly_one] using h

/-- For `1 ≤ n`, `n ^ 2 + 2 * n - 1` is prime if and only if no interior matrix `A ∈ SL_2(ℕ)`
satisfies `max (a * c) (b * d) + 2 * b * c - min (a * c) (b * d) = n`. -/
theorem psi2_prime_iff_not_exists_interior {n : ℕ} (hn : 1 ≤ n) :
    (n ^ 2 + 2 * n - 1).Prime ↔ ¬ ∃ A : SpecialLinearNat, IsInterior A ∧
      max (toNatMatrix A 0 0 * toNatMatrix A 1 0) (toNatMatrix A 0 1 * toNatMatrix A 1 1) +
        2 * toNatMatrix A 0 1 * toNatMatrix A 1 0 -
        min (toNatMatrix A 0 0 * toNatMatrix A 1 0) (toNatMatrix A 0 1 * toNatMatrix A 1 1) =
        n := by
  have h := isEnumerable_psiPoly_two.natAbs_eval_prime_iff_not_exists_interior hn
  rw [natAbs_eval_psi2_of_pos hn] at h; simpa [FHat_psiPoly_two] using h

/-- For `1 ≤ n`, `n ^ 2 + 3 * n + 1` is prime if and only if no interior matrix `A ∈ SL_2(ℕ)`
satisfies `a * c + 3 * b * c + b * d = n`. -/
theorem phi3_prime_iff_not_exists_interior {n : ℕ} (hn : 1 ≤ n) :
    (n ^ 2 + 3 * n + 1).Prime ↔ ¬ ∃ A : SpecialLinearNat, IsInterior A ∧
      toNatMatrix A 0 0 * toNatMatrix A 1 0 + 3 * toNatMatrix A 0 1 * toNatMatrix A 1 0 +
        toNatMatrix A 0 1 * toNatMatrix A 1 1 = n := by
  have h := isEnumerable_phiPoly_three.natAbs_eval_prime_iff_not_exists_interior hn
  rw [natAbs_eval_phi3] at h; simpa [FHat_phiPoly_three] using h

/-- At `n = 0`, every enumerable polynomial `f` has `(f.eval 0).natAbs = 1` (not prime), while no
interior matrix maps to `0` under `(FHat f ·).2`. -/
theorem IsEnumerable.not_prime_eval_zero_and_not_exists_interior {f : ℤ[X]} (hf : IsEnumerable f) :
    ¬ (f.eval 0).natAbs.Prime ∧ ¬ ∃ A : SpecialLinearNat, IsInterior A ∧ (FHat f A).2 = 0 := by
  refine ⟨by rw [hf.natAbs_eval_zero]; exact Nat.not_prime_one, fun ⟨A, hInt, h0⟩ ↦ ?_⟩
  have hge := hf.interior_FHat_snd_ge hInt; omega

/-- Source-erratum counterexample at `n = 0` for the interior primality Corollary (`main.tex`,
lines 1108--1123): for every `f ∈ {phiPoly 0, phiPoly 1, psiPoly 2, phiPoly 3}`, `|f(0)|` is not
prime, yet no interior matrix `A ∈ SL_2(ℕ)` satisfies `(FHat f A).2 = 0`. -/
theorem interior_primality_zero_discrepancy :
    ∀ f ∈ ({phiPoly 0, phiPoly 1, psiPoly 2, phiPoly 3} : Set ℤ[X]),
      ¬ (f.eval 0).natAbs.Prime ∧ ¬ ∃ A : SpecialLinearNat, IsInterior A ∧ (FHat f A).2 = 0 := by
  rintro f (rfl | rfl | rfl | rfl)
  exacts [isEnumerable_phiPoly_zero.not_prime_eval_zero_and_not_exists_interior,
    isEnumerable_phiPoly_one.not_prime_eval_zero_and_not_exists_interior,
    isEnumerable_psiPoly_two.not_prime_eval_zero_and_not_exists_interior,
    isEnumerable_phiPoly_three.not_prime_eval_zero_and_not_exists_interior]

end InteriorPrimality

section ComputingInversesAndHighway

/-- **Algorithm `\label{computinginverses}`**: recursive procedure computing the inverse matrix
`FHat f⁻¹(p) ∈ SpecialLinearNat` of a divisor pair `p ∈ divisorPairs f` by alternating Euclidean
division `sBar^{-⌊n/m⌋}` (`genS ^ (p.2 / p.1)`) and complementation `cBar f`
(`SpecialLinearNat.comp`). Returns `1` on junk inputs outside enumerable divisor pairs. -/
noncomputable def computeFHatInv (f : ℤ[X]) (p : ℕ × ℕ) : SpecialLinearNat :=
  if p.1 = 0 ∨ p = (1, 0) then 1
  else if p.1 ≤ p.2 then
    genS ^ (p.2 / p.1) * computeFHatInv f (p.1, p.2 % p.1)
  else
    let m' := (f.eval (p.2 : ℤ)).natAbs / p.1
    if m' = 0 ∨ p.2 < m' then 1
    else SpecialLinearNat.comp (computeFHatInv f (m', p.2))
termination_by 2 * p.2 + if p.1 ≤ p.2 then 0 else 1
decreasing_by
  · have hmod : p.2 % p.1 < p.1 := Nat.mod_lt _ (by omega)
    split_ifs <;> omega
  · split_ifs with h1
    · omega
    · exfalso; exact ‹¬ (m' = 0 ∨ p.2 < m')› (Or.inr (Nat.lt_of_not_ge h1))

/-- Base value `computeFHatInv f (1, 0) = 1`. -/
@[simp, grind =]
theorem computeFHatInv_one_zero (f : ℤ[X]) : computeFHatInv f (1, 0) = 1 := by
  rw [computeFHatInv]; simp

private lemma computeFHatInv_of_le (f : ℤ[X]) {p : ℕ × ℕ} (hp1 : p.1 ≠ 0) (hne : p ≠ (1, 0))
    (hle : p.1 ≤ p.2) :
    computeFHatInv f p = genS ^ (p.2 / p.1) * computeFHatInv f (p.1, p.2 % p.1) := by
  conv_lhs => rw [computeFHatInv]
  rw [ite_eq_right_iff.mpr (by rintro (h0 | h10); exacts [(hp1 h0).elim, (hne h10).elim]),
    ite_eq_left_iff.mpr fun h ↦ (h hle).elim]

private lemma computeFHatInv_of_lt (f : ℤ[X]) {p : ℕ × ℕ} (hp1 : p.1 ≠ 0) (hne : p ≠ (1, 0))
    (hlt : p.2 < p.1) (hm' : (cBar f p).1 ≠ 0) (hm'_le : (cBar f p).1 ≤ p.2) :
    computeFHatInv f p = SpecialLinearNat.comp (computeFHatInv f (cBar f p)) := by
  have hnle : ¬ p.1 ≤ p.2 := by omega
  rw [cBar_fst] at hm' hm'_le; conv_lhs => rw [computeFHatInv]
  rw [ite_eq_right_iff.mpr (by rintro (h0 | h10); exacts [(hp1 h0).elim, (hne h10).elim]),
    ite_eq_right_iff.mpr fun h ↦ (hnle h).elim]; dsimp only
  have hcond := not_or.mpr ⟨hm', not_lt.mpr hm'_le⟩
  rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, cBar_def]

private lemma FHat_genS_pow_mul (f : ℤ[X]) (q : ℕ) (A : SpecialLinearNat) :
    FHat f (genS ^ q * A) = sBar^[q] (FHat f A) := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ', mul_assoc, FHat_genS_mul, ih, Function.iterate_succ_apply']

private lemma mod_mem_divisorPairs {f : ℤ[X]} (m n : ℕ) (hp : (m, n) ∈ divisorPairs f) :
    (m, n % m) ∈ divisorPairs f := by
  rw [mem_divisorPairs_iff] at hp ⊢; dsimp only
  have hsub : (m : ℤ) ∣ f.eval (n : ℤ) - f.eval ((n % m : ℕ) : ℤ) := by
    refine dvd_trans ⟨(n / m : ℕ), ?_⟩ (sub_dvd_eval_sub (n : ℤ) ((n % m : ℕ) : ℤ) f)
    have hz : (m : ℤ) * (n / m : ℕ) + (n % m : ℕ) = (n : ℤ) := by exact_mod_cast Nat.div_add_mod n m
    linarith
  simpa using dvd_sub hp hsub

private lemma FHat_computeFHatInv_aux {f : ℤ[X]} (hf : IsEnumerable f) :
    ∀ M : ℕ, ∀ p : ℕ × ℕ, p ∈ divisorPairs f →
      2 * p.2 + (if p.1 ≤ p.2 then 0 else 1) = M → FHat f (computeFHatInv f p) = p := by
  have hf_ne := hf.eval_ne_zero; have hf0 := hf.natAbs_eval_zero
  intro M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro p hp hM
    by_cases h10 : p = (1, 0)
    · subst h10; simp
    · have hp1 : p.1 ≠ 0 := fst_ne_zero_of_mem_divisorPairs hp (hf_ne p.2)
      by_cases hle : p.1 ≤ p.2
      · rw [computeFHatInv_of_le f hp1 h10 hle, FHat_genS_pow_mul]
        have hmod_lt : p.2 % p.1 < p.1 := Nat.mod_lt _ (Nat.pos_of_ne_zero hp1)
        rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim] at hM
        have hrec := ih (2 * (p.2 % p.1) + if p.1 ≤ p.2 % p.1 then 0 else 1)
          (by split_ifs <;> omega) (p.1, p.2 % p.1) (mod_mem_divisorPairs p.1 p.2 hp) rfl
        rw [hrec, sBar_iterate]
        exact Prod.ext rfl (by dsimp only; linarith [Nat.div_add_mod p.2 p.1])
      · have hlt : p.2 < p.1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim] at hM
        have hm' : (cBar f p).1 ≠ 0 := cBar_fst_ne_zero hp (hf_ne p.2)
        have hmin := (divisor_pair_bounds_of_isEnumerable hf hp h10).1
        have hm'_le : (cBar f p).1 ≤ p.2 := by
          rw [cBar_fst]
          rcases min_choice p.1 ((f.eval (p.2 : ℤ)).natAbs / p.1) with h1 | h1 <;>
            rw [h1] at hmin <;> omega
        rw [computeFHatInv_of_lt f hp1 h10 hlt hm' hm'_le, FHat_comp hf_ne hf0]
        have hrec := ih (2 * (cBar f p).2 + if (cBar f p).1 ≤ (cBar f p).2 then 0 else 1)
          (by rw [cBar_snd, ite_eq_left_iff.mpr fun h ↦ (h hm'_le).elim]; omega)
          (cBar f p) (cBar_mem_divisorPairs hp hp1) rfl
        rw [hrec, cBar_cBar_eq hp (hf_ne p.2)]

/-- Right-inverse correctness of Algorithm `\label{computinginverses}`: for every enumerable
polynomial `f` and every `p ∈ divisorPairs f`, `FHat f (computeFHatInv f p) = p`. -/
theorem FHat_computeFHatInv {f : ℤ[X]} (hf : IsEnumerable f) {p : ℕ × ℕ}
    (hp : p ∈ divisorPairs f) : FHat f (computeFHatInv f p) = p :=
  FHat_computeFHatInv_aux hf _ p hp rfl

/-- Left-inverse correctness of Algorithm `\label{computinginverses}`: for every enumerable
polynomial `f` and every `A : SpecialLinearNat`, `computeFHatInv f (FHat f A) = A`. -/
theorem computeFHatInv_FHat {f : ℤ[X]} (hf : IsEnumerable f) (A : SpecialLinearNat) :
    computeFHatInv f (FHat f A) = A :=
  ((isEnumerable_iff_bijective_FHatDiv hf.eval_ne_zero).mp hf).1
    (Subtype.ext (by rw [FHatDiv_coe, FHatDiv_coe,
      FHat_computeFHatInv hf (FHat_mem_divisorPairs hf.eval_ne_zero A)]))

/-- Intermediate reduction chain of the Section 4 worked example for `(37, 100) ∈ D_{φ₁}`
(`main.tex`, lines 1163--1187). -/
theorem example_phi1_37_100_steps :
    sBarInv^[2] (37, 100) = (37, 26) ∧ cBar (phiPoly 1) (37, 26) = (19, 26) ∧
      sBarInv (19, 26) = (19, 7) ∧ cBar (phiPoly 1) (19, 7) = (3, 7) ∧
      sBarInv^[2] (3, 7) = (3, 1) ∧ cBar (phiPoly 1) (3, 1) = (1, 1) ∧ sBarInv (1, 1) = (1, 0) :=
  ⟨by ext <;> simp, by ext <;> simp, by ext <;> simp, by ext <;> simp,
    by ext <;> simp, by ext <;> simp, by ext <;> simp⟩

/-- Worked inverse calculation and family "relatives" for `(37, 100) ∈ divisorPairs (phiPoly 1)`
(`main.tex`, lines 1152--1237): `computeFHatInv (phiPoly 1) (37, 100)` yields
`S ^ 2 * T * S ^ 2 * T = [[3, 4], [8, 11]]`, which maps under `PhiMap 1`, `PhiMap 0`, `PsiMap 2`,
and `PhiMap 3` to `(37, 100)`, `(25, 68)`, `(31, 84)`, and `(61, 164)`. -/
theorem example_phi1_37_100 :
    (37, 100) ∈ divisorPairs (phiPoly 1) ∧
      genS ^ 2 * genT * genS ^ 2 * genT = ofEntries 3 4 8 11 rfl ∧
      computeFHatInv (phiPoly 1) (37, 100) = ofEntries 3 4 8 11 rfl ∧
      (PhiMap 1 (ofEntries 3 4 8 11 rfl) : ℕ × ℕ) = (37, 100) ∧
      (PhiMap 0 (ofEntries 3 4 8 11 rfl) : ℕ × ℕ) = (25, 68) ∧
      (PsiMap 2 (ofEntries 3 4 8 11 rfl) : ℕ × ℕ) = (31, 84) ∧
      (PhiMap 3 (ofEntries 3 4 8 11 rfl) : ℕ × ℕ) = (61, 164) := by
  have hphi1 : (PhiMap 1 (ofEntries 3 4 8 11 rfl) : ℕ × ℕ) = (37, 100) := by ext <;> simp
  have hinv : computeFHatInv (phiPoly 1) (37, 100) = ofEntries 3 4 8 11 rfl := by
    have hF : FHat (phiPoly 1) (ofEntries 3 4 8 11 rfl) = (37, 100) := by
      rw [FHat_phiPoly_one, hphi1]
    rw [← hF, computeFHatInv_FHat isEnumerable_phiPoly_one]
  refine ⟨by rw [mem_divisorPairs_iff, eval_phiPoly]; decide, ?_, hinv, hphi1,
    by ext <;> simp, by ext <;> simp, by ext <;> simp⟩
  apply SpecialLinearNat.ext_nat; intro i j
  fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Complementary factor check on `comp [[3, 4], [8, 11]] = [[11, 8], [4, 3]]` (`main.tex`,
lines 1239--1247), recovering the complementary divisors `185`, `233`, and `449`. -/
theorem example_phi1_37_100_complement :
    SpecialLinearNat.comp (ofEntries 3 4 8 11 rfl) = ofEntries 11 8 4 3 rfl ∧
      (PhiMap 0 (ofEntries 11 8 4 3 rfl) : ℕ × ℕ).1 = 185 ∧
      (PsiMap 2 (ofEntries 11 8 4 3 rfl) : ℕ × ℕ).1 = 233 ∧
      (PhiMap 3 (ofEntries 11 8 4 3 rfl) : ℕ × ℕ).1 = 449 :=
  ⟨by simp, by simp, by simp, by simp⟩

/-- Canonical "highway" bijection `divisorPairs f ≃ divisorPairs g` between the divisor-pair sets
of any two enumerable polynomials `f` and `g` (`main.tex`, line 1251). -/
noncomputable def divisorPairsEquiv {f g : ℤ[X]} (hf : IsEnumerable f) (hg : IsEnumerable g) :
    divisorPairs f ≃ divisorPairs g :=
  (Equiv.ofBijective (FHatDiv f hf.eval_ne_zero)
      ((isEnumerable_iff_bijective_FHatDiv hf.eval_ne_zero).mp hf)).symm.trans
    (Equiv.ofBijective (FHatDiv g hg.eval_ne_zero)
      ((isEnumerable_iff_bijective_FHatDiv hg.eval_ne_zero).mp hg))

/-- `divisorPairsEquiv` sends `FHatDiv f _ A` to `FHatDiv g _ A` for the same matrix `A`. -/
@[simp, grind =]
theorem divisorPairsEquiv_FHatDiv {f g : ℤ[X]} (hf : IsEnumerable f) (hg : IsEnumerable g)
    (A : SpecialLinearNat) :
    divisorPairsEquiv hf hg (FHatDiv f hf.eval_ne_zero A) = FHatDiv g hg.eval_ne_zero A := by
  simp [divisorPairsEquiv]

/-- Explicit formula for `divisorPairsEquiv` via `computeFHatInv`. -/
theorem divisorPairsEquiv_coe {f g : ℤ[X]} (hf : IsEnumerable f) (hg : IsEnumerable g)
    (p : divisorPairs f) :
    (divisorPairsEquiv hf hg p : ℕ × ℕ) = FHat g (computeFHatInv f p.1) := by
  let ef := Equiv.ofBijective (FHatDiv f hf.eval_ne_zero)
    ((isEnumerable_iff_bijective_FHatDiv hf.eval_ne_zero).mp hf)
  have hp : FHatDiv f hf.eval_ne_zero (ef.symm p) = p := ef.apply_symm_apply p
  have hp_val : FHat f (ef.symm p) = p.1 := by simpa using congrArg Subtype.val hp
  conv_lhs => rw [← hp]
  rw [divisorPairsEquiv_FHatDiv, FHatDiv_coe, ← hp_val, computeFHatInv_FHat hf]

end ComputingInversesAndHighway

section PrimeDivisorsAndAlternatingProducts

/-- The set $\mathcal{P}(f)$ of primes dividing `f.eval n` for some `n : ℕ` (`main.tex:1259`). -/
def primeDivisors (f : ℤ[X]) : Set ℕ := {p : ℕ | p.Prime ∧ ∃ n : ℕ, (p : ℤ) ∣ f.eval (n : ℤ)}

/-- Definitional unfolding of `primeDivisors`. -/
theorem primeDivisors_def (f : ℤ[X]) :
    primeDivisors f = {p : ℕ | p.Prime ∧ ∃ n : ℕ, (p : ℤ) ∣ f.eval (n : ℤ)} := by rfl

/-- Membership characterization for `primeDivisors`. -/
@[simp, grind =]
theorem mem_primeDivisors_iff {f : ℤ[X]} {p : ℕ} :
    p ∈ primeDivisors f ↔ p.Prime ∧ ∃ n : ℕ, (p : ℤ) ∣ f.eval (n : ℤ) := by rfl

/-- Prime divisors of $\phi_0(X) = X^2 + 1$: a prime `p` divides `n ^ 2 + 1` for some `n : ℕ` if
and only if `p % 4 = 1` or `p = 2` (`main.tex`, line 1263). -/
theorem primeDivisors_phiPoly_zero :
    primeDivisors (phiPoly 0) = {p : ℕ | p.Prime ∧ (p % 4 = 1 ∨ p = 2)} := by
  ext p; simp only [mem_primeDivisors_iff, Set.mem_ofPred]
  refine and_congr_right fun hp ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨n, hn⟩
    have hdvd : p ∣ n ^ 2 + 1 := Int.natCast_dvd_natCast.mp (by simpa [eval_phiPoly] using hn)
    have hz : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hsq : IsSquare (-1 : ZMod p) := ⟨(n : ZMod p), by push_cast at hz; linear_combination -hz⟩
    have hmod3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    by_cases h2 : 2 ∣ p
    · exact Or.inr ((Nat.Prime.dvd_iff_eq hp (by decide : 2 ≠ 1)).mp h2)
    · exact Or.inl (by omega)
  · rintro (hp1 | rfl)
    · obtain ⟨x, hx⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (show p % 4 ≠ 3 by omega)
      have hz : ((x.val ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val, sq, ← hx]; ring
      have hdvd : p ∣ x.val ^ 2 + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hz
      exact ⟨x.val, by simpa [eval_phiPoly] using Int.natCast_dvd_natCast.mpr hdvd⟩
    · exact ⟨1, by simp⟩

/-- Sequence `(m_k, n_k)` generated from `(1, 0)` by alternating `sBar^[α k]` and `cBar f`
(`main.tex`, line 1271). -/
def altStepSeq (f : ℤ[X]) (α : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => cBar f (sBar^[α (k + 1)] (altStepSeq f α k))

/-- Initial value `altStepSeq f α 0 = (1, 0)`. -/
@[simp, grind =]
theorem altStepSeq_zero (f : ℤ[X]) (α : ℕ → ℕ) : altStepSeq f α 0 = (1, 0) := by rfl

/-- Step equation for `altStepSeq`. -/
theorem altStepSeq_succ (f : ℤ[X]) (α : ℕ → ℕ) (k : ℕ) :
    altStepSeq f α (k + 1) = cBar f (sBar^[α (k + 1)] (altStepSeq f α k)) := by rfl

/-- Second-coordinate recurrence `n_{k+1} = n_k + α_{k+1} * m_k` (`main.tex`, line 1273). -/
theorem altStepSeq_snd_succ (f : ℤ[X]) (α : ℕ → ℕ) (k : ℕ) :
    (altStepSeq f α (k + 1)).2 = (altStepSeq f α k).2 + α (k + 1) * (altStepSeq f α k).1 := by
  rw [altStepSeq_succ]; simp [add_comm]

/-- First-coordinate recurrence `m_{k+1} = |f(n_{k+1})| / m_k` (`main.tex`, line 1275). -/
theorem altStepSeq_fst_succ (f : ℤ[X]) (α : ℕ → ℕ) (k : ℕ) :
    (altStepSeq f α (k + 1)).1 =
      (f.eval ((altStepSeq f α (k + 1)).2 : ℤ)).natAbs / (altStepSeq f α k).1 := by
  rw [altStepSeq_succ]; simp

private lemma sBar_iterate_mem_divisorPairs {f : ℤ[X]} {p : ℕ × ℕ} (hp : p ∈ divisorPairs f)
    (q : ℕ) : sBar^[q] p ∈ divisorPairs f := by
  induction q generalizing p with
  | zero => exact hp
  | succ q ih => rw [Function.iterate_succ_apply]; exact ih (sBar_mem_divisorPairs hp)

private lemma altStepSeq_mem_and_fst_pos {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    (α : ℕ → ℕ) (k : ℕ) : altStepSeq f α k ∈ divisorPairs f ∧ 0 < (altStepSeq f α k).1 := by
  induction k with
  | zero => exact ⟨one_zero_mem_divisorPairs f, Nat.zero_lt_one⟩
  | succ k ih =>
    have hs := sBar_iterate_mem_divisorPairs ih.1 (α (k + 1))
    rw [altStepSeq_succ]
    exact ⟨cBar_mem_divisorPairs hs (by simp [Nat.ne_of_gt ih.2]),
      Nat.pos_of_ne_zero (cBar_fst_ne_zero hs (hf _))⟩

/-- **Proposition `\label{recursion}`**: for any polynomial `f` nonvanishing on `ℕ` with
`|f(0)| = 1` and any step sequence `α : ℕ → ℕ`, the first coordinate `m_k` of `altStepSeq f α k`
equals the alternating rational product `∏_{i=0}^k |f(n_{k - i})|^{(-1)^i}`. -/
theorem altStepSeq_fst_rat_prod {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    (hf0 : (f.eval 0).natAbs = 1) (α : ℕ → ℕ) (k : ℕ) :
    ((altStepSeq f α k).1 : ℚ) = ∏ i ∈ Finset.range (k + 1),
      (((f.eval ((altStepSeq f α (k - i)).2 : ℤ)).natAbs : ℚ) ^ ((-1 : ℤ) ^ i)) := by
  induction k with
  | zero => simp [hf0]
  | succ k ih =>
    rw [Finset.prod_range_succ']
    have hprod_inv :
        (∏ i ∈ Finset.range (k + 1),
            (((f.eval ((altStepSeq f α (k + 1 - (i + 1))).2 : ℤ)).natAbs : ℚ) ^
              ((-1 : ℤ) ^ (i + 1)))) = ((altStepSeq f α k).1 : ℚ)⁻¹ := by
      rw [ih, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hpow : (-1 : ℤ) ^ (i + 1) = -((-1 : ℤ) ^ i) := by rw [pow_succ]; ring
      rw [Nat.succ_sub_succ_eq_sub, hpow, zpow_neg]
    rw [hprod_inv]; simp only [Nat.sub_zero, pow_zero, zpow_one]
    obtain ⟨hmem, hpos⟩ := altStepSeq_mem_and_fst_pos hf α k
    have hs := sBar_iterate_mem_divisorPairs hmem (α (k + 1))
    have hmul_eq : (altStepSeq f α (k + 1)).1 * (altStepSeq f α k).1 =
        (f.eval ((altStepSeq f α (k + 1)).2 : ℤ)).natAbs := by
      simpa [altStepSeq_succ, cBar_snd, sBar_iterate] using cBar_fst_mul_eq hs
    have hmk_ne : ((altStepSeq f α k).1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpos
    have hmul_q : ((altStepSeq f α (k + 1)).1 : ℚ) * ((altStepSeq f α k).1 : ℚ) =
        ((f.eval ((altStepSeq f α (k + 1)).2 : ℤ)).natAbs : ℚ) := by exact_mod_cast hmul_eq
    rw [← hmul_q, mul_comm ((altStepSeq f α k).1 : ℚ)⁻¹, mul_assoc, mul_inv_cancel₀ hmk_ne, mul_one]

private lemma altStepSeq_congr {f : ℤ[X]} {α β : ℕ → ℕ} :
    ∀ {t : ℕ}, (∀ j, 1 ≤ j → j ≤ t → α j = β j) → altStepSeq f α t = altStepSeq f β t
  | 0, _ => rfl
  | t + 1, h => by
    rw [altStepSeq_succ, altStepSeq_succ, h (t + 1) (by omega) le_rfl,
      altStepSeq_congr fun j hj1 hjt ↦ h j hj1 (by omega)]

private lemma exists_altStepSeq_of_lt_fst {f : ℤ[X]} (hf : IsEnumerable f) :
    ∀ r m : ℕ, (m, r) ∈ divisorPairs f → 1 ≤ r → r < m →
      ∃ (k : ℕ) (α : ℕ → ℕ), (∀ j ≤ k, 1 ≤ α (j + 1)) ∧ altStepSeq f α (k + 1) = (m, r) := by
  have hf_ne := hf.eval_ne_zero; have hf0 := hf.natAbs_eval_zero
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro m hmem hr1 hrm
    have hne : (m, r) ≠ (1, 0) := fun h ↦ by have := congrArg Prod.snd h; omega
    set m' := (f.eval (r : ℤ)).natAbs / m
    have hc_eq : cBar f (m, r) = (m', r) := Prod.ext (cBar_fst f (m, r)) (cBar_snd f (m, r))
    have hm'_pos : 0 < m' :=
      Nat.pos_of_ne_zero (by simpa [hc_eq] using cBar_fst_ne_zero hmem (hf_ne r))
    have hmin : min m m' ≤ r := (divisor_pair_bounds_of_isEnumerable hf hmem hne).1
    have hm'_le : m' ≤ r := by rcases min_choice m m' with h1 | h1 <;> rw [h1] at hmin <;> omega
    set q := r / m'; set r' := r % m'
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hm'_pos).mpr (by omega)
    have hr'_lt : r' < m' := Nat.mod_lt r hm'_pos
    have hc_mem : (m', r) ∈ divisorPairs f := hc_eq ▸ cBar_mem_divisorPairs hmem (by omega)
    have hmod_mem : (m', r') ∈ divisorPairs f := mod_mem_divisorPairs m' r hc_mem
    have hstep : cBar f (sBar^[q] (m', r')) = (m, r) := by
      have hs : sBar^[q] (m', r') = (m', r) := by
        rw [sBar_iterate]; ext; exacts [rfl, by dsimp [q, r']; linarith [Nat.div_add_mod r m']]
      rw [hs, ← hc_eq, cBar_cBar_eq hmem (hf_ne r)]
    rcases Nat.eq_zero_or_pos r' with hr'0 | hr'_pos
    · rw [hr'0] at hmod_mem hstep
      have hm'1 : m' = 1 :=
        Nat.dvd_one.mp (hf0 ▸ Int.natCast_dvd.mp (mem_divisorPairs_iff.mp hmod_mem))
      rw [hm'1] at hstep
      exact ⟨0, fun _ ↦ q, fun _ _ ↦ hq1, by simpa [altStepSeq_succ] using hstep⟩
    · obtain ⟨k', α', hα', hk'⟩ := ih r' (by omega) m' hmod_mem hr'_pos hr'_lt
      let α : ℕ → ℕ := fun t ↦ if t = k' + 2 then q else α' t
      refine ⟨k' + 1, α, fun j hj ↦ ?_, ?_⟩
      · dsimp [α]; split_ifs; exacts [hq1, hα' j (by omega)]
      · rw [altStepSeq_succ]
        have heq : altStepSeq f α (k' + 1) = altStepSeq f α' (k' + 1) :=
          altStepSeq_congr fun j _ hjt ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        rw [heq, hk', show α (k' + 2) = q from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hstep]

/-- **Alternating rational product representation for $\mathcal{P}(f)$** (`main.tex`,
lines 1287--1291): for every enumerable polynomial `f` and every `p ∈ primeDivisors f`, there exist
`k : ℕ` and natural numbers `1 ≤ n 0 < n 1 < ⋯ < n k < p` such that
`p = ∏_{i=0}^k |f(n_{k - i})|^{(-1)^i}` in `ℚ`. -/
theorem exists_strictMono_rat_prod_of_mem_primeDivisors {f : ℤ[X]} (hf : IsEnumerable f)
    {p : ℕ} (hp : p ∈ primeDivisors f) :
    ∃ (k : ℕ) (n : ℕ → ℕ), (∀ i < k, n i < n (i + 1)) ∧ 1 ≤ n 0 ∧ n k < p ∧
      (p : ℚ) = ∏ i ∈ Finset.range (k + 1),
        (((f.eval (n (k - i) : ℤ)).natAbs : ℚ) ^ ((-1 : ℤ) ^ i)) := by
  have hf_ne := hf.eval_ne_zero; have hf0 := hf.natAbs_eval_zero
  obtain ⟨hp_prime, n₀, hn₀⟩ := mem_primeDivisors_iff.mp hp
  have hmod_mem := mod_mem_divisorPairs p n₀ (mem_divisorPairs_iff.mpr hn₀)
  set r := n₀ % p
  have hr_lt : r < p := Nat.mod_lt n₀ hp_prime.pos
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hpos
    · rw [hr0, mem_divisorPairs_iff, Nat.cast_zero] at hmod_mem
      exact False.elim (hp_prime.ne_one (Nat.dvd_one.mp (hf0 ▸ Int.natCast_dvd.mp hmod_mem)))
    · exact hpos
  obtain ⟨k, α, hα, hk⟩ := exists_altStepSeq_of_lt_fst hf r p hmod_mem hr_pos hr_lt
  let n : ℕ → ℕ := fun j ↦ (altStepSeq f α (j + 1)).2
  refine ⟨k, n, fun i hik ↦ ?_, ?_, by dsimp [n]; rw [hk]; exact hr_lt, ?_⟩
  · dsimp [n]; rw [altStepSeq_snd_succ f α (i + 1)]
    have := Nat.mul_pos (hα (i + 1) (by omega)) (altStepSeq_mem_and_fst_pos hf_ne α (i + 1)).2
    omega
  · dsimp [n]; rw [altStepSeq_snd_succ]; have := hα 0 (Nat.zero_le k); simp; omega
  · have hprod := altStepSeq_fst_rat_prod hf_ne hf0 α (k + 1)
    rw [hk, Finset.prod_range_succ] at hprod
    simp only [Nat.sub_self, altStepSeq_zero, Nat.cast_zero, hf0, Nat.cast_one, one_zpow,
      mul_one] at hprod
    refine hprod.trans (Finset.prod_congr rfl fun i hi ↦ ?_)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show k + 1 - i = k - i + 1 by omega]

/-- Specialization to primes `p ≡ 1 (mod 4)` (`main.tex`, lines 1292--1295): for every prime `p`
with `p % 4 = 1`, there exist `k : ℕ` and natural numbers `1 ≤ n 0 < n 1 < ⋯ < n k < p` such that
`p = ∏_{i=0}^k (n_{k - i}^2 + 1)^{(-1)^i}` in `ℚ`. -/
theorem exists_strictMono_rat_prod_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ (k : ℕ) (n : ℕ → ℕ), (∀ i < k, n i < n (i + 1)) ∧ 1 ≤ n 0 ∧ n k < p ∧
      (p : ℚ) = ∏ i ∈ Finset.range (k + 1), (((n (k - i) : ℚ) ^ 2 + 1) ^ ((-1 : ℤ) ^ i)) := by
  have hmem : p ∈ primeDivisors (phiPoly 0) := by
    rw [primeDivisors_phiPoly_zero]; exact ⟨hp, Or.inl hp4⟩
  obtain ⟨k, n, hmono, hn0, hnk, hprod⟩ :=
    exists_strictMono_rat_prod_of_mem_primeDivisors isEnumerable_phiPoly_zero hmem
  refine ⟨k, n, hmono, hn0, hnk, hprod.trans (Finset.prod_congr rfl fun i _ ↦ ?_)⟩
  rw [natAbs_eval_phi0]; push_cast; rfl

/-- **Example `\label{fraction}`** (`main.tex:1304--1342`): reduction chains and alternating
rational product representations of `p = 113 ≡ 1 (mod 4)` from `n = 15` and `n = 98`. -/
theorem example_fraction_113 :
    Nat.Prime 113 ∧ 113 % 4 = 1 ∧
      (113, 15) ∈ divisorPairs (phiPoly 0) ∧ (113, 98) ∈ divisorPairs (phiPoly 0) ∧
      cBar (phiPoly 0) (113, 15) = (2, 15) ∧ sBarInv^[7] (2, 15) = (2, 1) ∧
      cBar (phiPoly 0) (2, 1) = (1, 1) ∧ sBarInv (1, 1) = (1, 0) ∧
      cBar (phiPoly 0) (113, 98) = (85, 98) ∧ sBarInv (85, 98) = (85, 13) ∧
      cBar (phiPoly 0) (85, 13) = (2, 13) ∧ sBarInv^[6] (2, 13) = (2, 1) ∧
      (113 : ℚ) = (15 ^ 2 + 1) / (1 ^ 2 + 1) ∧
      (113 : ℚ) = (98 ^ 2 + 1) * (1 ^ 2 + 1) / (13 ^ 2 + 1) :=
  ⟨by decide, by decide, by rw [mem_divisorPairs_iff, eval_phiPoly]; decide,
    by rw [mem_divisorPairs_iff, eval_phiPoly]; decide,
    by ext <;> simp, by ext <;> simp, by ext <;> simp, by ext <;> simp,
    by ext <;> simp, by ext <;> simp, by ext <;> simp, by ext <;> simp,
    by norm_num, by norm_num⟩

end PrimeDivisorsAndAlternatingProducts

end Papers.arxiv_2405_03552
