module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, "Some new
   classes of permutation polynomials and their compositional inverses", arXiv:2407.12688,
   https://arxiv.org/abs/2407.12688, DOI: https://doi.org/10.1016/j.ffa.2025.102685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12688.KnownClassProp46

/-!
# Inequivalence with Known Classes: Proposition 4.7 (Table 3, Row 6)

This module formalizes Proposition 4.7 (`\label{P4}`, Table 3 Row 6 `[TW]`) of
`main.tex` (Section 4.2.3, lines 747–752):

1. `exists_counterexample_prop47_cube_eq_one`: literal linear- and QM-equivalence counterexample
   over $\mathbb{F}_{7^3}$ ($p = 7, m = 1, s = 5, a = 2 \in \mu_3 \setminus \{1\}$) when
   $a \in \mathbb{F}_q$.
2. `exists_counterexample_prop47_linearlyEquivalent_ne_baseField`: literal linear-equivalence
   counterexample over $\mathbb{F}_{5^3}$ ($p = 5, m = 1, s = 3$) even when $a \notin \mathbb{F}_q$
   and $x \mapsto x^s$ is non-additive, comparing `permPolyF5 5 1 3 a` with
   `table3Row6Poly 5 1 3 (X ^ 5 - X)`.
3. `exists_counterexample_prop47_dvd`: QM-equivalence counterexample over $\mathbb{F}_{3^3}$
   ($p = 3, m = 1, s = 3$, so $(q - 1) \mid (s - 1)$) even when $a \notin \mathbb{F}_q$, witnessing
   the sharpness of the non-additivity hypothesis $(q - 1) \nmid (s - 1)$.
4. `not_isQMEquivalent_cubicTrace_table3Row6`: sharp repaired QM-inequivalence against Table 3
   Row 6 (`table3Row6Poly p m s' φ`) whenever $a \in \mu_{q^2 + q + 1} \setminus \mathbb{F}_q$,
   $(q - 1) \nmid (s - 1)$, $(q - 1) \nmid (s' - 1)$, and $\phi \in \mathbb{F}_q[X]$ is
   $q$-linearized of degree $\le q^2$.

## Source correspondence

* `main.tex` (`\label{S4}`, Section 4.2.3, Table 3 Row 6):
  * Proposition 4.7: `exists_counterexample_prop47_cube_eq_one`,
    `exists_counterexample_prop47_linearlyEquivalent_ne_baseField`,
    `exists_counterexample_prop47_dvd`,
    `not_isQMEquivalent_cubicTrace_table3Row6`.

## Formalization Notes

* Proposition 4.7 (`\label{P4}`, `main.tex` lines 747–752) claims linear inequivalence against
  Row 6 `[TW]` without assuming $a \notin \mathbb{F}_q$ (allowing $a \in \mu_3 \setminus \{1\}
  \subseteq \mathbb{F}_q$ over $\mathbb{F}_{7^3}$, where `permPolyF5 7 1 5 2` literally equals
  Row 6) and even for $a \notin \mathbb{F}_q$ admits linear equivalences such as
  `permPolyF5 5 1 3 a` $\sim_L$ `table3Row6Poly 5 1 3 (X ^ 5 - X)` over $\mathbb{F}_{5^3}$;
  `not_isQMEquivalent_cubicTrace_table3Row6` gives the sharp repaired QM-inequivalence under
  $a \notin \mathbb{F}_q$ and $(q - 1) \nmid (s - 1), (s' - 1)$ (whose sharpness is witnessed by
  `exists_counterexample_prop47_dvd`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

/-! ### Proposition 4.7 (`\label{P4}`, Table 3 Row 6 `[TW]`) -/

section Proposition47

private theorem exists_counterexample_prop47_cube_eq_one_aux (hp7 : Fact (Nat.Prime 7)) :
    let E := GaloisField 7 (3 * 1)
    (2 : E) ∈ unitCircle E ((7 ^ 1) ^ 2 + 7 ^ 1 + 1) ∧
      (2 : E) ≠ 1 ∧
      Nat.Coprime 5 (7 ^ 1 - 1) ∧
      (∃ u v : baseField 7 1 (3 * 1), (u + v) ^ 5 ≠ u ^ 5 + v ^ 5) ∧
      (permPolyF5 7 1 5 (2 : E)).IsPermutation ∧
      (table3Row6Poly 7 1 5 (linPartF5 7 1 (2 : E))).IsPermutation ∧
      (linPartF5 7 1 (2 : E)).IsQLinearized (7 ^ 1) ∧
      (∀ i, ((linPartF5 7 1 (2 : E)).coeff i) ^ (7 ^ 1) = (linPartF5 7 1 (2 : E)).coeff i) ∧
      FiniteField.IsLinearlyEquivalent
        (permPolyF5 7 1 5 (2 : E)) (table3Row6Poly 7 1 5 (linPartF5 7 1 (2 : E))) ∧
      FiniteField.IsQMEquivalent
        (permPolyF5 7 1 5 (2 : E)) (table3Row6Poly 7 1 5 (linPartF5 7 1 (2 : E))) := by
  let _ := hp7
  let E := GaloisField 7 (3 * 1)
  have hchar7 : (7 : E) = 0 := CharP.cast_eq_zero E 7
  have h2_cube : (2 : E) ^ 3 = 1 := by
    have : (2 : E) ^ 3 = 7 + 1 := by norm_num
    rw [this, hchar7, zero_add]
  have h2_mem : (2 : E) ∈ unitCircle E ((7 ^ 1) ^ 2 + 7 ^ 1 + 1) := by
    rw [mem_unitCircle, show (7 ^ 1) ^ 2 + 7 ^ 1 + 1 = 3 * 19 by decide, pow_mul, h2_cube, one_pow]
  have h2_ne1 : (2 : E) ≠ 1 := by
    intro h; have : (1 : E) = 0 := by linear_combination h
    exact one_ne_zero this
  have hpow : ∃ u v : baseField 7 1 (3 * 1), (u + v) ^ 5 ≠ u ^ 5 + v ^ 5 := by
    refine ⟨1, 1, fun h ↦ ?_⟩
    have hval := congrArg (algebraMap (baseField 7 1 (3 * 1)) E) h
    simp only [map_pow, map_add, map_one] at hval
    have h30 : ((30 : ℕ) : E) = 0 := by
      have : (30 : E) = (1 + 1 : E) ^ 5 - (1 ^ 5 + 1 ^ 5) := by norm_num
      simpa [this] using sub_eq_zero.mpr hval
    rw [CharP.cast_eq_zero_iff E 7 30] at h30
    norm_num at h30
  have hf5_perm : (permPolyF5 7 1 5 (2 : E)).IsPermutation :=
    (isPermutation_permPolyF5_iff (by decide) (by decide) h2_mem).mpr ⟨h2_ne1, by decide⟩
  have heq : permPolyF5 7 1 5 (2 : E) = table3Row6Poly 7 1 5 (linPartF5 7 1 (2 : E)) := by
    rw [permPolyF5_def, table3Row6Poly_def]
  have h2_pow7 : (2 : E) ^ 7 = 2 := by
    calc (2 : E) ^ 7 = ((2 : E) ^ 3) ^ 2 * 2 := by ring
      _ = 2 := by rw [h2_cube, one_pow, one_mul]
  have hcoeff_base : ∀ i,
      ((linPartF5 7 1 (2 : E)).coeff i) ^ (7 ^ 1) = (linPartF5 7 1 (2 : E)).coeff i := by
    intro i
    rw [pow_one, linPartF5_def]
    simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X]
    have hfix_pow : ∀ n : ℕ, ((2 : E) ^ n) ^ 7 = (2 : E) ^ n := fun n ↦ by
      rw [← pow_mul, mul_comm n 7, pow_mul, h2_pow7]
    split_ifs <;>
      simp only [zero_pow (by decide : 7 ≠ 0), add_zero, zero_add, mul_zero, mul_one,
        add_pow_char, h2_pow7, hfix_pow]
  have hcardE : 3 ≤ Nat.card E := by
    rw [GaloisField.card 7 (3 * 1) (by decide)]; decide
  refine ⟨h2_mem, h2_ne1, by decide, hpow, hf5_perm, heq ▸ hf5_perm,
    isQLinearized_linPartF5 7 1 (2 : E), hcoeff_base,
    heq ▸ FiniteField.IsLinearlyEquivalent.refl _,
    heq ▸ FiniteField.IsQMEquivalent.refl hcardE _⟩

/-- **Counterexample to literal Proposition 4.7 at $a \in \mu_3 \setminus \{1\} \subseteq
\mathbb{F}_q$**: over $\mathbb{F}_{7^3}$ ($p = 7, m = 1, s = 5, a = 2$), $x \mapsto x^5$ is
non-additive on $\mathbb{F}_7$, `permPolyF5 7 1 5 2` is a Table 2 permutation polynomial, every
coefficient of `linPartF5 7 1 2` lies in `baseField 7 1 3`, and `permPolyF5 7 1 5 2` equals
`table3Row6Poly 7 1 5 (linPartF5 7 1 2)` — hence is both linearly and QM-equivalent to Row 6. -/
theorem exists_counterexample_prop47_cube_eq_one :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let E := GaloisField 7 (3 * 1)
    (2 : E) ∈ unitCircle E ((7 ^ 1) ^ 2 + 7 ^ 1 + 1) ∧
      (2 : E) ≠ 1 ∧
      Nat.Coprime 5 (7 ^ 1 - 1) ∧
      (∃ u v : baseField 7 1 (3 * 1), (u + v) ^ 5 ≠ u ^ 5 + v ^ 5) ∧
      (permPolyF5 7 1 5 (2 : E)).IsPermutation ∧
      (table3Row6Poly 7 1 5 (linPartF5 7 1 (2 : E))).IsPermutation ∧
      (linPartF5 7 1 (2 : E)).IsQLinearized (7 ^ 1) ∧
      (∀ i, ((linPartF5 7 1 (2 : E)).coeff i) ^ (7 ^ 1) = (linPartF5 7 1 (2 : E)).coeff i) ∧
      FiniteField.IsLinearlyEquivalent
        (permPolyF5 7 1 5 (2 : E)) (table3Row6Poly 7 1 5 (linPartF5 7 1 (2 : E))) ∧
      FiniteField.IsQMEquivalent
        (permPolyF5 7 1 5 (2 : E)) (table3Row6Poly 7 1 5 (linPartF5 7 1 (2 : E))) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact exists_counterexample_prop47_cube_eq_one_aux ⟨by decide⟩

private theorem exists_counterexample_prop47_linearlyEquivalent_ne_baseField_aux
    (hp5 : Fact (Nat.Prime 5)) :
    let E := GaloisField 5 (3 * 1)
    let φ : E[X] := X ^ 5 - X
    ∃ a ∈ unitCircle E ((5 ^ 1) ^ 2 + 5 ^ 1 + 1),
      a ^ 5 ≠ a ∧
      Nat.Coprime 3 (5 ^ 1 - 1) ∧
      (∃ u v : baseField 5 1 (3 * 1), (u + v) ^ 3 ≠ u ^ 3 + v ^ 3) ∧
      (permPolyF5 5 1 3 a).IsPermutation ∧
      (table3Row6Poly 5 1 3 φ).IsPermutation ∧
      φ.IsQLinearized (5 ^ 1) ∧
      (∀ i, (φ.coeff i) ^ (5 ^ 1) = φ.coeff i) ∧
      FiniteField.IsLinearlyEquivalent (permPolyF5 5 1 3 a) (table3Row6Poly 5 1 3 φ) := by
  let _ := hp5
  let E := GaloisField 5 (3 * 1)
  let F := baseField 5 1 (3 * 1)
  let Tr := relTracePoly E 5 1 (3 * 1)
  let φ : E[X] := X ^ 5 - X
  have hcardF : Nat.card F = 5 := natCard_baseField_three_mul (by decide)
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 5 (by decide : 0 < 1)
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have ha5 : a ^ 5 ≠ a := by
    intro h5
    have ha4 : a ^ 4 = 1 := mul_right_cancel₀ ha0 (by rw [← pow_succ, h5, one_mul])
    have ha31 : a ^ 31 = 1 := by
      simpa only [show (5 ^ 1) ^ 2 + 5 ^ 1 + 1 = 31 by decide] using mem_unitCircle.mp ha
    have ha3 : a ^ 3 = 1 := by
      have h1 : a ^ 31 = (a ^ 4) ^ 7 * a ^ 3 := by rw [← pow_mul, ← pow_add]
      rw [ha31, ha4, one_pow, one_mul] at h1
      exact h1.symm
    have ha3_1 : a ^ 3 * a = 1 := by rw [← pow_succ, ha4]
    rw [ha3, one_mul] at ha3_1
    exact ha1 ha3_1
  have hpow : ∃ u v : F, (u + v) ^ 3 ≠ u ^ 3 + v ^ 3 := by
    refine ⟨1, 1, fun h ↦ ?_⟩
    have hval := congrArg (algebraMap F E) h
    simp only [map_pow, map_add, map_one] at hval
    have h6 : ((6 : ℕ) : E) = 0 := by
      have : (6 : E) = (1 + 1 : E) ^ 3 - (1 ^ 3 + 1 ^ 3) := by norm_num
      simpa [this] using sub_eq_zero.mpr hval
    rw [CharP.cast_eq_zero_iff E 5 6] at h6
    norm_num at h6
  have hf5_perm : (permPolyF5 5 1 3 a).IsPermutation :=
    (isPermutation_permPolyF5_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩
  have h3_ne0 : (3 : E) ≠ 0 := by
    intro h3
    have hcast : ((3 : ℕ) : E) = 0 := by simpa using h3
    rw [CharP.cast_eq_zero_iff E 5 3] at hcast
    norm_num at hcast
  have hTr_one : Tr.eval 1 = 3 := by
    rw [show Tr = relTracePoly E 5 1 (3 * 1) from rfl, relTracePoly_three_mul E 5 (by decide)]
    simp; norm_num
  have hTr_φ : ∀ x : E, Tr.eval (φ.eval x) = 0 := fun x ↦ by
    have hx125 : x ^ 125 = x := by
      simpa only [show 5 ^ (3 * 1) = 125 by decide] using
        pow_card_galoisField_three_mul (p := 5) (m := 1) (by decide) x
    rw [show Tr = relTracePoly E 5 1 (3 * 1) from rfl, relTracePoly_three_mul E 5 (by decide)]
    simp only [φ, eval_add, eval_sub, eval_X, eval_X_pow, pow_one, sub_pow_char,
      sub_pow_char_pow]
    rw [show (x ^ 5) ^ 5 = x ^ 25 by ring, show (x ^ 5) ^ 5 ^ 2 = x ^ 125 by ring, hx125]
    ring
  have hTr_base : ∀ t : E, t ^ 5 = t → Tr.eval t = 3 * t := fun t ht ↦ by
    rw [show Tr = relTracePoly E 5 1 (3 * 1) from rfl, relTracePoly_three_mul E 5 (by decide)]
    simp only [eval_add, eval_X, eval_X_pow, pow_one]
    have ht25 : t ^ (5 ^ 2) = t := by rw [pow_two, pow_mul, ht, ht]
    rw [ht, ht25]; ring
  have hTr_pow5 : ∀ x : E, (Tr.eval x) ^ 5 = Tr.eval x := fun x ↦ by
    rw [eval_relTracePoly_eq_algebraTrace (by decide) (by decide) (dvd_mul_left 1 3) x]
    exact mem_baseField_iff.mp (Algebra.trace F E x).2
  have hφ_perm : (table3Row6Poly 5 1 3 φ).IsPermutation := by
    rw [Polynomial.isPermutation_iff]
    refine (Finite.injective_iff_bijective).mp fun x y hxy ↦ ?_
    rw [eval_table3Row6Poly, eval_table3Row6Poly] at hxy
    have hTr_lin : Tr.IsQLinearized (5 ^ 1) := isQLinearized_relTracePoly E 5 1 (3 * 1)
    have hTr_add : ∀ u v : E, Tr.eval (u + v) = Tr.eval u + Tr.eval v :=
      FiniteField.eval_add_of_isQLinearized_ringChar
        (by rw [ringChar_galoisField_three_mul]; exact isQLinearized_of_isQLinearized_pow hTr_lin)
    have hTr_eq : Tr.eval x = Tr.eval y := by
      have h1 := congrArg (fun z : E ↦ Tr.eval z) hxy
      have hx3 : Tr.eval (Tr.eval x ^ 3) = 3 * Tr.eval x ^ 3 :=
        hTr_base _ (by rw [← pow_mul, mul_comm 3 5, pow_mul, hTr_pow5])
      have hy3 : Tr.eval (Tr.eval y ^ 3) = 3 * Tr.eval y ^ 3 :=
        hTr_base _ (by rw [← pow_mul, mul_comm 3 5, pow_mul, hTr_pow5])
      rw [hTr_add, hTr_add, hTr_φ x, hTr_φ y, zero_add, zero_add, hx3, hy3] at h1
      have hcube : (Tr.eval x) ^ 3 = (Tr.eval y) ^ 3 := mul_left_cancel₀ h3_ne0 h1
      have h9 : ∀ z : E, z ^ 5 = z → (z ^ 3) ^ 3 = z := fun z hz ↦ by
        rw [← pow_mul, show 3 * 3 = 5 + 4 by decide, pow_add, hz, ← pow_succ', hz]
      have hcube3 := congrArg (· ^ 3) hcube
      rwa [h9 _ (hTr_pow5 x), h9 _ (hTr_pow5 y)] at hcube3
    have hφ_eq : φ.eval x = φ.eval y := by
      rw [hTr_eq] at hxy; exact add_right_cancel hxy
    have hd5 : (x - y) ^ 5 = x - y := by
      simp only [φ, eval_sub, eval_X_pow, eval_X] at hφ_eq
      rw [sub_pow_char]
      linear_combination hφ_eq
    have hTr_diff : Tr.eval (x - y) = 0 := by
      have h0 : Tr.eval ((x - y) + y) = Tr.eval (x - y) + Tr.eval y := hTr_add (x - y) y
      rw [sub_add_cancel, hTr_eq] at h0
      linear_combination -h0
    rw [hTr_base (x - y) hd5] at hTr_diff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hTr_diff).resolve_left h3_ne0)
  have hφ_lin : φ.IsQLinearized (5 ^ 1) := by
    rw [pow_one]
    have hX5 : (X ^ 5 : E[X]).IsQLinearized 5 := by
      simpa only [pow_one] using Polynomial.IsQLinearized.X_pow 5 1
    exact hX5.sub (Polynomial.IsQLinearized.X 5)
  have hφ_coeff : ∀ i, (φ.coeff i) ^ (5 ^ 1) = φ.coeff i := fun i ↦ by
    dsimp only [φ]
    rw [pow_one, coeff_sub, coeff_X_pow, coeff_X]
    split_ifs <;> norm_num
  -- Build F-linear equivalences A₁, A₂ with permPolyF5 5 1 3 a = A₂ ∘ (φ + Tr^3) ∘ A₁.
  let L : E[X] := linPartF5 5 1 a
  have hL_lin : L.IsQLinearized (Nat.card F) := hcardF.symm ▸ isQLinearized_linPartF5 5 1 a
  have hφ_linF : φ.IsQLinearized (Nat.card F) := hcardF.symm ▸ hφ_lin
  let fL : E →ₗ[F] E := hL_lin.evalLinearMap
  let fφ : E →ₗ[F] E := hφ_linF.evalLinearMap
  let K : Submodule F E := LinearMap.ker (Algebra.trace F E)
  have hmemK : ∀ x : E, x ∈ K ↔ Tr.eval x = 0 := fun x ↦ by
    rw [LinearMap.mem_ker, eval_relTracePoly_eq_algebraTrace (by decide) (by decide)
      (dvd_mul_left 1 3) x, ← map_zero (algebraMap F E), (algebraMap F E).injective.eq_iff]
  -- Check that 1 ∉ LinearMap.range fL by showing im(fL) ⊆ {y | y^5 = a^5 y} + {y | y^5 = a^10 y}.
  have h1_not_mem_range : (1 : E) ∉ LinearMap.range fL := by
    rintro ⟨x, hx⟩
    let Aa : E := x ^ 25 + a * x ^ 5 + a ^ 26 * x
    let Aa2 : E := x ^ 25 + a ^ 2 * x ^ 5 + (a ^ 2) ^ 26 * x
    have hx125 : x ^ 125 = x := by
      simpa only [show 5 ^ (3 * 1) = 125 by decide] using
        pow_card_galoisField_three_mul (p := 5) (m := 1) (by decide) x
    have ha31 : a ^ 31 = 1 := by
      simpa only [show (5 ^ 1) ^ 2 + 5 ^ 1 + 1 = 31 by decide] using mem_unitCircle.mp ha
    have hAa_sum : Aa + Aa2 = 1 := by
      have hL_eq : fL x =
          2 * x ^ 25 + (a + a ^ 2) * x ^ 5 + (a ^ 26 + (a ^ 2) ^ 26) * x := by
        dsimp only [fL, L]
        rw [Polynomial.IsQLinearized.evalLinearMap_apply, eval_linPartF5]
        simp only [pow_one, show (5 : ℕ) ^ 2 = 25 by decide, show 1 + 25 = 26 by decide, pow_mul]
      rw [← hx, hL_eq]
      dsimp only [Aa, Aa2]; ring
    have hAa_pow5 : Aa ^ 5 = a ^ 5 * Aa := by
      dsimp only [Aa]
      rw [add_pow_char, add_pow_char, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        show 25 * 5 = 125 by decide, show 5 * 5 = 25 by decide, show 26 * 5 = 31 * 4 + 6 by decide,
        hx125, pow_add, pow_mul, ha31, one_pow, one_mul]
      have ha31' : a ^ 5 * a ^ 26 = 1 := by rw [← pow_add, show 5 + 26 = 31 by decide, ha31]
      linear_combination -x * ha31'
    have hAa2_pow5 : Aa2 ^ 5 = a ^ 10 * Aa2 := by
      dsimp only [Aa2]
      rw [add_pow_char, add_pow_char, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        ← pow_mul, ← pow_mul,
        show 25 * 5 = 125 by decide, show 5 * 5 = 25 by decide,
        show 2 * 5 = 10 by decide, show 2 * 26 * 5 = 31 * 8 + 12 by decide,
        hx125, pow_add, pow_mul, ha31, one_pow, one_mul]
      have ha62 : a ^ 10 * (a ^ 2) ^ 26 = 1 := by
        rw [← pow_mul, ← pow_add, show 10 + 2 * 26 = 31 * 2 by decide, pow_mul, ha31, one_pow]
      have ha12 : a ^ 10 * a ^ 2 = a ^ 12 := by rw [← pow_add]
      linear_combination -x * ha62 - a ^ 2 * x ^ 5 * (sub_eq_zero.mpr ha12)
    have h1_pow5 : (Aa + Aa2) ^ 5 = 1 := by rw [hAa_sum, one_pow]
    rw [add_pow_char, hAa_pow5, hAa2_pow5] at h1_pow5
    have h1_pow25 : (a ^ 5 * Aa + a ^ 10 * Aa2) ^ 5 = 1 := by rw [h1_pow5, one_pow]
    rw [add_pow_char, mul_pow, mul_pow, hAa_pow5, hAa2_pow5,
      ← pow_mul, show 5 * 5 = 25 by decide, ← pow_mul, show 10 * 5 = 50 by decide,
      ← mul_assoc, ← mul_assoc, ← pow_add, show 25 + 5 = 30 by decide,
      ← pow_add, show 50 + 10 = 60 by decide] at h1_pow25
    have h1_mul : a * Aa + Aa2 = a ^ 2 := by
      have ha32 : a ^ 30 * a ^ 2 = a := by
        rw [← pow_add, show 30 + 2 = 31 + 1 by decide, pow_succ, ha31, one_mul]
      have ha62 : a ^ 60 * a ^ 2 = 1 := by
        rw [← pow_add, show 60 + 2 = 31 * 2 by decide, pow_mul, ha31, one_pow]
      have hmul2 := congrArg (· * a ^ 2) h1_pow25
      rw [one_mul] at hmul2
      linear_combination hmul2 - Aa * ha32 - Aa2 * ha62
    have hAa_val : Aa = a + 1 := by
      have hlin : (a - 1) * Aa = (a - 1) * (a + 1) := by linear_combination h1_mul - hAa_sum
      exact mul_left_cancel₀ (sub_ne_zero.mpr ha1) hlin
    have hAa2_val : Aa2 = -a := by linear_combination hAa_sum - hAa_val
    have hvand : (a ^ 5 - 1) * (a ^ 6 - 1) = 0 := by
      have hsub := h1_pow5
      rw [hAa_val, hAa2_val] at hsub
      linear_combination -hsub
    rcases mul_eq_zero.mp hvand with h5 | h6
    · have ha5_1 : a ^ 5 = 1 := sub_eq_zero.mp h5
      have ha_eq1 : a = 1 := by
        have h1 : a ^ 31 = (a ^ 5) ^ 6 * a := by rw [← pow_mul, ← pow_succ]
        rw [ha31, ha5_1, one_pow, one_mul] at h1
        exact h1.symm
      exact ha1 ha_eq1
    · have ha6_1 : a ^ 6 = 1 := sub_eq_zero.mp h6
      have ha_eq1 : a = 1 := by
        have h1 : a ^ 31 = (a ^ 6) ^ 5 * a := by rw [← pow_mul, ← pow_succ]
        rw [ha31, ha6_1, one_pow, one_mul] at h1
        exact h1.symm
      exact ha1 ha_eq1
  -- Next: fL is injective on K (since permPolyF5 is a PP) and fφ maps K bijectively onto K.
  have hfL_injK : ∀ x ∈ K, fL x = 0 → x = 0 := fun x hx h0 ↦ by
    have hTrx : Tr.eval x = 0 := (hmemK x).mp hx
    have heq : (permPolyF5 5 1 3 a).eval x = (permPolyF5 5 1 3 a).eval 0 := by
      rw [permPolyF5_def, eval_add, eval_pow, eval_add, eval_pow, hTrx, zero_pow (by decide),
        add_zero]
      have hLx : L.eval x = 0 := h0
      have hL0 : L.eval 0 = 0 := (isQLinearized_linPartF5 5 1 a).eval_zero (by decide)
      have hTr0 : Tr.eval 0 = 0 :=
        (isQLinearized_relTracePoly E 5 1 (3 * 1)).eval_zero (by decide)
      rw [hLx, hL0, hTr0, zero_pow (by decide), add_zero]
    exact hf5_perm.1 heq
  have hfinE : Module.finrank F E = 3 := finrank_baseField_three_mul (by decide)
  have hfinK : Module.finrank F K = 2 := by
    have hcardK : Nat.card K = 5 ^ 2 := by
      rw [FiniteField.natCard_ker_trace, hfinE, hcardF]
    let _ : Fintype F := Fintype.ofFinite F
    let _ : Fintype K := Fintype.ofFinite K
    have h1 := Module.card_eq_pow_finrank (K := F) (V := K)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardK, hcardF] at h1
    exact Nat.pow_right_injective (by decide : 2 ≤ 5) h1.symm
  let _ : Module.Finite F E := Module.Finite.of_finite
  have hdim_imK : Module.finrank F (K.map fL) = 2 := by
    have hinj : Function.Injective (fL.domRestrict K) := fun x y hxy ↦
      Subtype.ext (sub_eq_zero.mp (hfL_injK (x.1 - y.1) (K.sub_mem x.2 y.2) (by
        rw [map_sub]; exact sub_eq_zero.mpr hxy)))
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj, hfinK]
  have hdim_range_le : Module.finrank F (LinearMap.range fL) ≤ 2 := by
    by_contra hgt
    have htop : LinearMap.range fL = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have := Submodule.finrank_le (LinearMap.range fL); omega)
    exact h1_not_mem_range (htop.symm ▸ Submodule.mem_top)
  have hmap_le : K.map fL ≤ LinearMap.range fL := fun _ hy ↦ by
    rcases Submodule.mem_map.mp hy with ⟨x, _, rfl⟩
    exact LinearMap.mem_range_self fL x
  have hrange_eq : K.map fL = LinearMap.range fL :=
    Submodule.eq_of_le_of_finrank_eq hmap_le (by
      have := Submodule.finrank_mono hmap_le; omega)
  obtain ⟨k₀, hk₀K, hk₀_eq⟩ : ∃ k₀ ∈ K, fL k₀ = fL 1 := by
    have hmem : fL 1 ∈ K.map fL := hrange_eq.symm ▸ LinearMap.mem_range_self fL 1
    exact Submodule.mem_map.mp hmem
  let u₀ : E := 1 - k₀
  have hu₀_ker : fL u₀ = 0 := by dsimp only [u₀]; rw [map_sub, hk₀_eq, sub_self]
  have hu₀_Tr : Tr.eval u₀ = 3 := by
    have hTr_add : ∀ u v : E, Tr.eval (u + v) = Tr.eval u + Tr.eval v :=
      FiniteField.eval_add_of_isQLinearized_ringChar (by
        rw [ringChar_galoisField_three_mul]
        exact isQLinearized_of_isQLinearized_pow (isQLinearized_relTracePoly E 5 1 (3 * 1)))
    have h1 : Tr.eval (u₀ + k₀) = Tr.eval u₀ + Tr.eval k₀ := hTr_add u₀ k₀
    rw [show u₀ + k₀ = 1 by dsimp only [u₀]; ring, hTr_one, (hmemK k₀).mp hk₀K, add_zero] at h1
    exact h1.symm
  -- Direct sum decomposition x = k + c • 1 with c = 2 * Algebra.trace F E x.
  let cMap : E →ₗ[F] F := (2 : F) • Algebra.trace F E
  have hc_one : cMap 1 = 1 := by
    apply (algebraMap F E).injective
    simp only [cMap, LinearMap.smul_apply, smul_eq_mul, map_mul, map_ofNat, map_one]
    rw [← eval_relTracePoly_eq_algebraTrace (by decide) (by decide) (dvd_mul_left 1 3) 1, hTr_one]
    have h5 : (5 : E) = 0 := CharP.cast_eq_zero E 5
    linear_combination h5
  have hc_u0 : cMap u₀ = 1 := by
    apply (algebraMap F E).injective
    simp only [cMap, LinearMap.smul_apply, smul_eq_mul, map_mul, map_ofNat, map_one]
    rw [← eval_relTracePoly_eq_algebraTrace (by decide) (by decide) (dvd_mul_left 1 3) u₀, hu₀_Tr]
    have h5 : (5 : E) = 0 := CharP.cast_eq_zero E 5
    linear_combination h5
  -- Define A₁_lin(x) = x + cMap(x) • k₀ (so A₁_lin(k) = k on K and A₁_lin(u₀) = 1).
  let A₁_lin : E →ₗ[F] E := LinearMap.id + cMap.smulRight k₀
  have hA₁_inj : Function.Injective A₁_lin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hTr_k0 : Algebra.trace F E k₀ = 0 := LinearMap.mem_ker.mp hk₀K
    have hc_eq : cMap x = 0 := by
      have h1 := congrArg cMap hx
      simp only [A₁_lin, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
        map_add, map_smul, map_zero, cMap, LinearMap.smul_apply, hTr_k0, smul_zero,
        add_zero] at h1
      exact h1
    simpa [A₁_lin, hc_eq] using hx
  let A₁_equiv : E ≃ₗ[F] E := LinearEquiv.ofBijective A₁_lin
    ⟨hA₁_inj, (Finite.injective_iff_surjective).mp hA₁_inj⟩
  have hfφ_mapsK : ∀ x : E, fφ x ∈ K := fun x ↦ (hmemK _).mpr (hTr_φ x)
  have hfφ_injK : ∀ x ∈ K, fφ x = 0 → x = 0 := fun x hx h0 ↦ by
    have hTrx : Tr.eval x = 0 := (hmemK x).mp hx
    have heq : (table3Row6Poly 5 1 3 φ).eval x = (table3Row6Poly 5 1 3 φ).eval 0 := by
      rw [eval_table3Row6Poly, eval_table3Row6Poly, hTrx, zero_pow (by decide), add_zero]
      have hφx : φ.eval x = 0 := h0
      have hφ0 : φ.eval 0 = 0 := hφ_lin.eval_zero (by decide)
      have hTr0 : Tr.eval 0 = 0 :=
        (isQLinearized_relTracePoly E 5 1 (3 * 1)).eval_zero (by decide)
      rw [hφx, hφ0, hTr0, zero_pow (by decide), add_zero]
    exact hφ_perm.1 heq
  let fφK : K →ₗ[F] K :=
    { toFun := fun x ↦ ⟨fφ x.1, hfφ_mapsK x.1⟩
      map_add' := fun x y ↦ Subtype.ext (map_add fφ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul fφ c x.1) }
  have hfφK_inj : Function.Injective fφK := fun x y hxy ↦
    Subtype.ext (sub_eq_zero.mp (hfφ_injK (x.1 - y.1) (K.sub_mem x.2 y.2) (by
      rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hxy))))
  let eφK : K ≃ₗ[F] K := LinearEquiv.ofBijective fφK
    ⟨hfφK_inj, (Finite.injective_iff_surjective).mp hfφK_inj⟩
  let projK : E →ₗ[F] K :=
    { toFun := fun y ↦ ⟨y - cMap y • (1 : E), by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
        have h1 : (2 : F) * Algebra.trace F E (1 : E) = 1 := hc_one
        have h2 : (2 : F) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
        apply mul_left_cancel₀ h2
        rw [mul_zero, mul_sub, mul_left_comm (2 : F) (cMap y) _, h1]
        simp only [mul_one, cMap, LinearMap.smul_apply, smul_eq_mul, sub_self]⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [add_smul]; abel)
      map_smul' := fun c x ↦ Subtype.ext (by simp [mul_smul, smul_sub]) }
  let A₂_lin : E →ₗ[F] E :=
    (fL.comp (K.subtype.comp (eφK.symm.toLinearMap.comp projK))) + cMap.smulRight (1 : E)
  have hA₂_inj : Function.Injective A₂_lin := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hmem_range : fL (eφK.symm (projK y)).1 ∈ LinearMap.range fL :=
      LinearMap.mem_range_self fL _
    have hc0 : cMap y = 0 := by
      by_contra hne
      have h1_mem : (1 : E) ∈ LinearMap.range fL := by
        have hcomb : (cMap y)⁻¹ • (-fL (eφK.symm (projK y)).1) = (1 : E) := by
          have hy' : fL (eφK.symm (projK y)).1 + cMap y • (1 : E) = 0 := hy
          have hneg : cMap y • (1 : E) = -fL (eφK.symm (projK y)).1 :=
            eq_neg_of_add_eq_zero_right hy'
          rw [← hneg, inv_smul_smul₀ hne]
        rw [← hcomb]
        exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hmem_range)
      exact h1_not_mem_range h1_mem
    have hfL0 : fL (eφK.symm (projK y)).1 = 0 := by
      simpa [A₂_lin, hc0] using hy
    have hsymm0 : eφK.symm (projK y) = 0 :=
      Subtype.ext (hfL_injK _ (eφK.symm (projK y)).2 hfL0)
    have hproj0 : projK y = 0 := eφK.symm.injective (hsymm0.trans (map_zero _).symm)
    have hy0 : y - cMap y • (1 : E) = 0 := congrArg Subtype.val hproj0
    simpa [hc0] using hy0
  let A₂_equiv : E ≃ₗ[F] E := LinearEquiv.ofBijective A₂_lin
    ⟨hA₂_inj, (Finite.injective_iff_surjective).mp hA₂_inj⟩
  have hcomp : ∀ x : E,
      (permPolyF5 5 1 3 a).eval x =
        A₂_equiv ((table3Row6Poly 5 1 3 φ).eval (A₁_equiv x)) := by
    intro x
    have hTrA1 : Tr.eval (A₁_equiv x) = Tr.eval x := by
      have hTr_add : ∀ u v : E, Tr.eval (u + v) = Tr.eval u + Tr.eval v :=
        FiniteField.eval_add_of_isQLinearized_ringChar (by
          rw [ringChar_galoisField_three_mul]
          exact isQLinearized_of_isQLinearized_pow (isQLinearized_relTracePoly E 5 1 (3 * 1)))
      have hTr_linF : Tr.IsQLinearized (Nat.card F) := by
        rw [hcardF]; simpa only [pow_one] using isQLinearized_relTracePoly E 5 1 (3 * 1)
      have hTr_smul : ∀ (c : F) (z : E), Tr.eval (c • z) = c • Tr.eval z := hTr_linF.eval_smul
      change Tr.eval (x + cMap x • k₀) = Tr.eval x
      rw [hTr_add, hTr_smul, (hmemK k₀).mp hk₀K, smul_zero, add_zero]
    let c : F := cMap x
    let k : E := x - c • u₀
    have hkK : k ∈ K := by
      rw [LinearMap.mem_ker]
      have h2 : (2 : F) ≠ 0 := by
        intro h0
        have h1 : (2 : F) * Algebra.trace F E (1 : E) = 1 := hc_one
        rw [h0, zero_mul] at h1; exact zero_ne_one h1
      apply mul_left_cancel₀ h2
      rw [mul_zero]
      change cMap (x - c • u₀) = 0
      rw [map_sub, map_smul, hc_u0, smul_eq_mul]
      simp only [mul_one]
      dsimp only [c]; exact sub_self _
    have hx_decomp : x = k + c • u₀ := by dsimp only [k]; abel
    have hA1_x : A₁_equiv x = k + c • (1 : E) := by
      change x + c • k₀ = k + c • (1 : E)
      dsimp only [k, u₀]
      rw [smul_sub]; abel
    have hφ_one : fφ 1 = 0 := by
      dsimp only [fφ]; rw [Polynomial.IsQLinearized.evalLinearMap_apply]; simp [φ]
    have hφ_A1 : φ.eval (A₁_equiv x) = fφ k := by
      change fφ (A₁_equiv x) = fφ k
      rw [hA1_x, map_add, map_smul, hφ_one, smul_zero, add_zero]
    let t : F := (Algebra.trace F E x) ^ 3
    have hTr3_eq : (Tr.eval x) ^ 3 = t • (1 : E) := by
      rw [eval_relTracePoly_eq_algebraTrace (by decide) (by decide) (dvd_mul_left 1 3) x,
        ← map_pow]
      change algebraMap F E t = t • (1 : E)
      rw [Algebra.smul_def]; simp only [mul_one]
    have hc_φk : cMap (fφ k) = 0 := by
      dsimp only [cMap]; rw [LinearMap.smul_apply, LinearMap.mem_ker.mp (hfφ_mapsK k), smul_zero]
    have hproj_val : projK (fφ k + t • (1 : E)) = fφK ⟨k, hkK⟩ := by
      apply Subtype.ext
      change (fφ k + t • (1 : E)) - cMap (fφ k + t • (1 : E)) • (1 : E) = fφ k
      rw [map_add, hc_φk, zero_add, map_smul, hc_one, smul_eq_mul]; simp only [mul_one]; abel
    have hc_val : cMap (fφ k + t • (1 : E)) = t := by
      rw [map_add, hc_φk, zero_add, map_smul, hc_one, smul_eq_mul]; simp only [mul_one]
    rw [eval_table3Row6Poly, hTrA1, hφ_A1, hTr3_eq]
    change (permPolyF5 5 1 3 a).eval x =
      fL (eφK.symm (projK (fφ k + t • (1 : E)))).1 +
        cMap (fφ k + t • (1 : E)) • (1 : E)
    rw [hproj_val, hc_val]
    have hsymm_k : eφK.symm (fφK ⟨k, hkK⟩) = ⟨k, hkK⟩ := eφK.symm_apply_apply ⟨k, hkK⟩
    rw [hsymm_k, ← hTr3_eq, permPolyF5_def, eval_add, eval_pow]
    congr 1
    change fL x = fL k
    rw [hx_decomp, map_add, map_smul, hu₀_ker, smul_zero, add_zero]
  obtain ⟨P₁, hP₁_lin, hP₁_perm, hP₁_eval⟩ :=
    exists_isQLinearized_eval_eq_of_linearEquiv (by decide) A₁_equiv
  obtain ⟨P₂, hP₂_lin, hP₂_perm, hP₂_eval⟩ :=
    exists_isQLinearized_eval_eq_of_linearEquiv (by decide) A₂_equiv
  have hlin_eqv : FiniteField.IsLinearlyEquivalent (permPolyF5 5 1 3 a)
      (table3Row6Poly 5 1 3 φ) := by
    rw [FiniteField.isLinearlyEquivalent_iff]
    refine ⟨P₁, P₂, ?_, ?_, hP₁_perm, hP₂_perm, fun x ↦ by rw [hP₁_eval, hP₂_eval, hcomp x]⟩
    · rw [ringChar_galoisField_three_mul]; simpa only [pow_one] using hP₁_lin
    · rw [ringChar_galoisField_three_mul]; simpa only [pow_one] using hP₂_lin
  exact ⟨a, ha, ha5, by decide, hpow, hf5_perm, hφ_perm, hφ_lin, hφ_coeff, hlin_eqv⟩

/-- **Counterexample to literal Proposition 4.7 linear inequivalence even when
$a \notin \mathbb{F}_q$ and $s$ is non-additive**: over $\mathbb{F}_{5^3}$ ($p = 5, m = 1, s = 3$),
there exists $a \in \mu_{31} \setminus \mathbb{F}_5$ such that `permPolyF5 5 1 3 a` and
`table3Row6Poly 5 1 3 (X ^ 5 - X)` are both permutation polynomials, `X ^ 5 - X` has all
coefficients in `baseField 5 1 3`, yet `permPolyF5 5 1 3 a` is linearly equivalent to
`table3Row6Poly 5 1 3 (X ^ 5 - X)`. -/
theorem exists_counterexample_prop47_linearlyEquivalent_ne_baseField :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let E := GaloisField 5 (3 * 1)
    let φ : E[X] := X ^ 5 - X
    ∃ a ∈ unitCircle E ((5 ^ 1) ^ 2 + 5 ^ 1 + 1),
      a ^ 5 ≠ a ∧
      Nat.Coprime 3 (5 ^ 1 - 1) ∧
      (∃ u v : baseField 5 1 (3 * 1), (u + v) ^ 3 ≠ u ^ 3 + v ^ 3) ∧
      (permPolyF5 5 1 3 a).IsPermutation ∧
      (table3Row6Poly 5 1 3 φ).IsPermutation ∧
      φ.IsQLinearized (5 ^ 1) ∧
      (∀ i, (φ.coeff i) ^ (5 ^ 1) = φ.coeff i) ∧
      FiniteField.IsLinearlyEquivalent (permPolyF5 5 1 3 a) (table3Row6Poly 5 1 3 φ) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact exists_counterexample_prop47_linearlyEquivalent_ne_baseField_aux ⟨by decide⟩

/-- **Counterexample to Proposition 4.7 when $(q - 1) \mid (s - 1)$**: over $\mathbb{F}_{3^3}$
($p = 3, m = 1, s = 3$, so $q - 1 = 2 \mid 2 = s - 1$), there exists
$a \in \mu_{13} \setminus \mathbb{F}_3$ such that `permPolyF5 3 1 3 a` and
`table3Row6Poly 3 1 3 (2 * X ^ 9)` are both permutation polynomials, `2 * X ^ 9` is
$3$-linearized over $\mathbb{F}_3$, and `permPolyF5 3 1 3 a` is QM-equivalent to
`table3Row6Poly 3 1 3 (2 * X ^ 9)`, showing the necessity of $(p^m - 1) \nmid (s - 1)$. -/
theorem exists_counterexample_prop47_dvd :
    let E := GaloisField 3 (3 * 1)
    let φ : E[X] := 2 * X ^ (3 ^ 1) ^ 2
    ∃ a ∈ unitCircle E ((3 ^ 1) ^ 2 + 3 ^ 1 + 1),
      a ^ (3 ^ 1) ≠ a ∧
      (permPolyF5 3 1 3 a).IsPermutation ∧
      (table3Row6Poly 3 1 3 φ).IsPermutation ∧
      φ.IsQLinearized (3 ^ 1) ∧
      (∀ i, (φ.coeff i) ^ (3 ^ 1) = φ.coeff i) ∧
      FiniteField.IsQMEquivalent (permPolyF5 3 1 3 a) (table3Row6Poly 3 1 3 φ) := by
  let E := GaloisField 3 (3 * 1)
  let φ : E[X] := 2 * X ^ (3 ^ 1) ^ 2
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 3 zero_lt_one
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have ha13 : a ^ 13 = 1 := by
    simpa only [show (3 ^ 1) ^ 2 + 3 ^ 1 + 1 = 13 by decide] using mem_unitCircle.mp ha
  have ha3_ne : a ^ (3 ^ 1) ≠ a := by
    intro h3
    have ha2 : a ^ 2 = 1 := mul_right_cancel₀ ha0 (by
      rw [← pow_succ, show 2 + 1 = 3 by rfl]; simpa using h3)
    have ha_eq1 : a = 1 := by
      have h1 : a ^ 13 = (a ^ 2) ^ 6 * a := by rw [← pow_mul, ← pow_succ]
      rw [ha13, ha2, one_pow, one_mul] at h1
      exact h1.symm
    exact ha1 ha_eq1
  have hf5_perm : (permPolyF5 3 1 3 a).IsPermutation :=
    (isPermutation_permPolyF5_iff zero_lt_one (by decide) ha).mpr ⟨ha1, by decide⟩
  have hchar3 : (3 : E) = 0 := CharP.cast_eq_zero E 3
  let Tr := relTracePoly E 3 1 (3 * 1)
  have hTr_eq : Tr = X + X ^ 3 + X ^ 9 := by
    simpa [Tr, show (3 ^ 1) ^ 2 = 9 by decide] using relTracePoly_three_mul E 3 zero_lt_one
  have hx27 : ∀ x : E, x ^ 27 = x := fun x ↦ by
    simpa only [show 3 ^ (3 * 1) = 27 by decide] using
      pow_card_galoisField_three_mul (p := 3) (m := 1) zero_lt_one x
  have hTr_pow3 : ∀ x : E, (Tr.eval x) ^ 3 = Tr.eval x := fun x ↦ by
    rw [hTr_eq]
    simp only [eval_add, eval_X, eval_X_pow, add_pow_char, ← pow_mul, hx27 x]
    ring
  have hrow6_eval : ∀ x : E, (table3Row6Poly 3 1 3 φ).eval x = x + x ^ 3 := fun x ↦ by
    rw [eval_table3Row6Poly, hTr_pow3 x, hTr_eq]
    simp only [φ, eval_mul, eval_ofNat, eval_add, eval_X, eval_X_pow, pow_one,
      show (3 : ℕ) ^ 2 = 9 by decide]
    linear_combination x ^ 9 * hchar3
  have hφ_perm : (table3Row6Poly 3 1 3 φ).IsPermutation := by
    rw [Polynomial.isPermutation_iff]
    refine (Finite.injective_iff_bijective).mp fun x y hxy ↦ ?_
    rw [hrow6_eval x, hrow6_eval y] at hxy
    set d := x - y
    have hd : d + d ^ 3 = 0 := by
      dsimp only [d]; rw [sub_pow_char]; linear_combination hxy
    have hd3 : d ^ 3 = -d := eq_neg_of_add_eq_zero_right hd
    have hd9 : d ^ 9 = d := by
      calc d ^ 9 = (d ^ 3) ^ 3 := by ring
        _ = (-d) ^ 3 := by rw [hd3]
        _ = -(d ^ 3) := Odd.neg_pow (by decide : Odd 3) d
        _ = d := by rw [hd3, neg_neg]
    have hd27 : d ^ 27 = -d := by
      calc d ^ 27 = (d ^ 9) ^ 3 := by ring
        _ = -d := by rw [hd9, hd3]
    rw [hx27 d] at hd27
    have h2d : (2 : E) * d = 0 := by linear_combination hd27
    have h2ne0 : (2 : E) ≠ 0 := by
      intro h2
      have hcast : ((2 : ℕ) : E) = 0 := by simpa using h2
      rw [CharP.cast_eq_zero_iff E 3 2] at hcast
      norm_num at hcast
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2d).resolve_left h2ne0)
  have hφ_lin : φ.IsQLinearized (3 ^ 1) := by
    dsimp only [φ]
    simpa only [map_ofNat] using Polynomial.IsQLinearized.C_mul_X_pow (3 ^ 1) 2 (2 : E)
  have hφ_coeff : ∀ i, (φ.coeff i) ^ (3 ^ 1) = φ.coeff i := fun i ↦ by
    dsimp only [φ]
    rw [pow_one, ← map_ofNat C 2, coeff_C_mul_X_pow]
    split_ifs
    · have h8 : (2 : E) ^ 3 = 3 * 2 + 2 := by norm_num
      rw [h8, hchar3, zero_mul, zero_add]
    · exact zero_pow (by decide)
  let c₁ : E := a + a ^ 2 + 1
  let c₀ : E := a ^ 10 + a ^ 20 + 1
  have hf5_eval : ∀ x : E, (permPolyF5 3 1 3 a).eval x = c₀ * x + c₁ * x ^ 3 := fun x ↦ by
    rw [eval_permPolyF5, eval_linPartF5, hTr_pow3 x, hTr_eq]
    simp only [eval_add, eval_X, eval_X_pow, pow_one, show (3 : ℕ) ^ 2 = 9 by decide,
      show 1 + 9 = 10 by decide, show 2 * (1 + 9) = 20 by decide]
    dsimp only [c₀, c₁]
    linear_combination x ^ 9 * hchar3
  have hc₁ : c₁ ≠ 0 := by
    intro h0
    have ha3_1 : a ^ 3 = 1 := by
      have h1 : a ^ 3 - 1 = (a - 1) * c₁ := by dsimp only [c₁]; ring
      rw [h0, mul_zero] at h1
      exact sub_eq_zero.mp h1
    have ha_eq1 : a = 1 := by
      have h1 : a ^ 13 = (a ^ 3) ^ 4 * a := by rw [← pow_mul, ← pow_succ]
      rw [ha13, ha3_1, one_pow, one_mul] at h1
      exact h1.symm
    exact ha1 ha_eq1
  have ha20 : a ^ 20 = a ^ 7 := by
    rw [show 20 = 13 + 7 by decide, pow_add, ha13, one_mul]
  have hc₀_eq : c₀ = a ^ 7 * c₁ ^ 3 := by
    have hc₁_3 : c₁ ^ 3 = a ^ 3 + a ^ 6 + 1 := by
      dsimp only [c₁]
      rw [add_pow_char, add_pow_char, ← pow_mul, one_pow]
    rw [hc₁_3]
    dsimp only [c₀]
    calc a ^ 10 + a ^ 20 + 1
        = a ^ (7 + 3) + a ^ 7 + a ^ (7 + 6) := by
            conv_lhs => rw [ha20, ← ha13]
      _ = a ^ 7 * a ^ 3 + a ^ 7 * 1 + a ^ 7 * a ^ 6 := by
            rw [pow_add, pow_add, mul_one (a ^ 7)]
      _ = a ^ 7 * (a ^ 3 + a ^ 6 + 1) := by ring
  have hc₀ : c₀ ≠ 0 := by
    rw [hc₀_eq]; exact mul_ne_zero (pow_ne_zero 7 ha0) (pow_ne_zero 3 hc₁)
  let β : E := a ^ 10 * c₁
  have hβ : β ≠ 0 := mul_ne_zero (pow_ne_zero 10 ha0) hc₁
  let α : E := c₀ * β
  have hα : α ≠ 0 := mul_ne_zero hc₀ hβ
  let β' : E := β⁻¹
  have hβ' : β' ≠ 0 := inv_ne_zero hβ
  have h1 : α * β' = c₀ := by
    dsimp only [α, β']; rw [mul_assoc, mul_inv_cancel₀ hβ, mul_one]
  have h2 : α * β' ^ 3 = c₁ := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hβ)
    calc (α * β' ^ 3) * β ^ 2 = c₀ * (β * β') ^ 3 := by dsimp only [α]; ring
      _ = c₀ := by dsimp only [β']; rw [mul_inv_cancel₀ hβ, one_pow, mul_one]
      _ = a ^ 7 * c₁ ^ 3 := hc₀_eq
      _ = a ^ 20 * c₁ ^ 3 := by rw [ha20]
      _ = c₁ * β ^ 2 := by dsimp only [β]; ring
  have hqm : FiniteField.IsQMEquivalent (permPolyF5 3 1 3 a) (table3Row6Poly 3 1 3 φ) := by
    rw [FiniteField.isQMEquivalent_iff]
    have hcardE : Nat.card E = 27 := by rw [GaloisField.card 3 (3 * 1) (by decide)]; norm_num
    refine ⟨1, le_rfl, by rw [hcardE]; omega, Nat.coprime_one_left _, α, hα, β', hβ', fun x ↦ ?_⟩
    rw [hf5_eval x, hrow6_eval (β' * x ^ 1), pow_one, ← h1, ← h2, mul_pow]
    ring
  exact ⟨a, ha, ha3_ne, hf5_perm, hφ_perm, hφ_lin, hφ_coeff, hqm⟩

private lemma exists_eval_relTracePoly_eq_one {p m : ℕ} [Fact p.Prime] (hm : 0 < m) :
    ∃ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 1 := by
  obtain ⟨x, hx⟩ :=
    FiniteField.trace_surjective (K := baseField p m (3 * m)) (L := GaloisField p (3 * m)) 1
  exact ⟨x, by rw [eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) x, hx,
    map_one]⟩

/-- **Sharp Repaired Proposition 4.7 (QM-inequivalence against Table 3, Row 6 `[TW]`)**:
for any $0 < m, s, s'$ with $(p^m - 1) \nmid (s - 1)$ and $(p^m - 1) \nmid (s' - 1)$,
$a, b \in \mu_{q^2 + q + 1}$ with $a \notin \mathbb{F}_q$ ($a^{p^m} \neq a$), such that the cubic
local-method polynomial is a permutation polynomial, and any $(p^m)$-linearized $\phi \in
\mathbb{F}_q[X]$ of degree $\le (p^m)^2$ such that `table3Row6Poly p m s' φ` is a permutation
polynomial, the cubic local-method polynomial is QM-inequivalent to `table3Row6Poly p m s' φ`. -/
theorem not_isQMEquivalent_cubicTrace_table3Row6 {p m s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hndvd : ¬ (p ^ m - 1) ∣ (s - 1)) (hndvd' : ¬ (p ^ m - 1) ∣ (s' - 1))
    {a b : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (haq : a ^ (p ^ m) ≠ a)
    (hf : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation)
    {φ : (GaloisField p (3 * m))[X]}
    (hφ_lin : φ.IsQLinearized (p ^ m)) (hφ_deg : φ.natDegree ≤ (p ^ m) ^ 2)
    (hφ_base : ∀ i, (φ.coeff i) ^ (p ^ m) = φ.coeff i)
    (hg : (table3Row6Poly p m s' φ).IsPermutation) :
    ¬ FiniteField.IsQMEquivalent
      (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
      (table3Row6Poly p m s' φ) := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m)
  set q := p ^ m
  have hp : p.Prime := Fact.out
  have hq : 1 < q := one_lt_pow₀ hp.one_lt hm.ne'
  have hq_sq : q ^ 2 = q * q := sq q
  have hq_cu : q ^ 3 = q * q ^ 2 := by ring
  have hq_lt_q2 : q < q ^ 2 := by nlinarith
  have hq2_lt_q3 : q ^ 2 + 1 < q ^ 3 := by nlinarith
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm
  have hcardE : Nat.card E = q ^ 3 := by
    rw [GaloisField.card p (3 * m) (by positivity), show q = p ^ m from rfl, ← pow_mul,
      mul_comm m 3]
  have hq3_eq : p ^ (3 * m) = q ^ 3 := by
    rw [show q = p ^ m from rfl, ← pow_mul, mul_comm m 3]
  let L_t : E[X] := 2 * X ^ (q ^ 2) + C (a + b) * X ^ q +
    C (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) * X
  have hLt_lin : L_t.IsQLinearized q := by
    refine ((?_ : (2 * X ^ (q ^ 2) : E[X]).IsQLinearized q).add ?_).add
      (Polynomial.IsQLinearized.C_mul_X q _)
    · simpa only [map_ofNat] using Polynomial.IsQLinearized.C_mul_X_pow q 2 (2 : E)
    · simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X_pow q 1 (a + b)
  have hLt_deg : L_t.natDegree ≤ q ^ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans ?_) ?_)
    · refine max_le ?_ ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
      rw [← map_ofNat C 2]; exact natDegree_C_mul_X_pow_le _ _
    · exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by omega)
  have hLHS_eq : FiniteField.localMethodPoly q 3 ![a, b, 1] 1 ![1, 1, s] = L_t + Tr ^ s := by
    rw [localMethodPoly_cubic_eq, ← relTracePoly_three_mul_eq_localTracePoly_one _ p hm]
  have hRHS_eq : table3Row6Poly p m s' φ = φ + Tr ^ s' := table3Row6Poly_def p m s' φ
  have hLt_inj := cubicLocalMethod_linPart_inj_ker_trace hm hs hf
  obtain ⟨hab_ne, hab2_ne⟩ := cubicLocalMethod_add_ne_zero hm hs ha hb hf
  rw [hLHS_eq, hRHS_eq]
  rintro ⟨d, hd1, hd2, hcop, α, hα, β, hβ, heval⟩
  rw [hcardE, ← hq3_eq] at hd2 hcop
  rcases isQMEquivalent_cubicTrace_decompose hm hs hs' hndvd' hLt_lin hφ_lin
      (isQLinearized_relTracePoly E p m (3 * m)) hLt_inj hd1 hcop hα heval with
      ⟨hmod, hTr_ker⟩ | ⟨_, hφ_zero⟩
  · -- Branch 1: d ≡ 1 [MOD q - 1], Tr(β x^d) = 0 on ker(Tr).
    obtain ⟨_, hL_eq, hTr_eq⟩ := isQMEquivalent_cubicTrace_eq_of_modEq hm hs hndvd hLt_lin hφ_lin
      (isQLinearized_relTracePoly E p m (3 * m)) hd1 hmod heval
    have hM_pos : 0 < q ^ 3 - 1 := by omega
    have hcop_q : q.Coprime (q ^ 3 - 1) := by
      have h1 : q ^ 3 - 1 + 1 = q ^ 3 := by omega
      refine Nat.coprime_of_dvd fun r hr hr1 hr2 ↦ ?_
      exact hr.not_dvd_one ((Nat.dvd_add_right hr2).mp
        (h1 ▸ dvd_pow hr1 (by decide : 3 ≠ 0)))
    have hmod_ne0 : ∀ i : ℕ, (q ^ i * d) % (q ^ 3 - 1) ≠ 0 := fun i h0 ↦ by
      have hdvd : (q ^ 3 - 1) ∣ d :=
        (hcop_q.pow_left i).symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)
      have hle := Nat.le_of_dvd hd1 hdvd
      omega
    let R : E[X] := ∑ i ∈ Finset.range 3,
      C (α * φ.coeff (q ^ i) * β ^ (q ^ i)) * X ^ ((q ^ i * d) % (q ^ 3 - 1))
    have hR_deg : R.natDegree < q ^ 3 := by
      refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by positivity, fun i _ ↦ (natDegree_C_mul_X_pow_le _ _).trans_lt
        ((Nat.mod_lt _ hM_pos).trans_le (Nat.sub_le _ 1))⟩
    have hR_eval : ∀ x : E, R.eval x = α * φ.eval (β * x ^ d) := fun x ↦ by
      have hφ_exp := eval_qLinearized_pow_q_three_eq hm hφ_lin hφ_deg
      dsimp only [R]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      conv_rhs => rw [hφ_exp]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_X_pow, pow_zero, pow_one, mul_pow]
      have hexp : ∀ i : ℕ, x ^ (d * q ^ i) = x ^ ((q ^ i * d) % (q ^ 3 - 1)) := fun i ↦ by
        rw [mul_comm d (q ^ i)]
        by_cases hx : x = 0
        · subst hx; rw [zero_pow (Nat.mul_pos (pow_pos (by omega) i) hd1).ne',
            zero_pow (hmod_ne0 i)]
        · let _ : Fintype E := Fintype.ofFinite E
          have hx1 : x ^ (q ^ 3 - 1) = 1 := by
            rw [← hcardE, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one x hx
          conv_lhs => rw [← Nat.div_add_mod (q ^ i * d) (q ^ 3 - 1)]
          rw [pow_add, pow_mul, hx1, one_pow, one_mul]
      have h0 : x ^ d = x ^ (1 * d % (q ^ 3 - 1)) := by simpa using hexp 0
      have h1 : (x ^ d) ^ q = x ^ (q * d % (q ^ 3 - 1)) := by
        rw [← pow_mul]; simpa using hexp 1
      have h2 : (x ^ d) ^ (q ^ 2) = x ^ (q ^ 2 * d % (q ^ 3 - 1)) := by
        rw [← pow_mul]; exact hexp 2
      change α * φ.coeff 1 * β * x ^ (1 * d % (q ^ 3 - 1)) +
          α * φ.coeff q * β ^ q * x ^ (q * d % (q ^ 3 - 1)) +
          α * φ.coeff (q ^ 2) * β ^ (q ^ 2) * x ^ (q ^ 2 * d % (q ^ 3 - 1)) =
        α * (φ.coeff 1 * (β * x ^ d) + φ.coeff q * (β ^ q * (x ^ d) ^ q) +
          φ.coeff (q ^ 2) * (β ^ (q ^ 2) * (x ^ d) ^ (q ^ 2)))
      rw [h1, h2, h0]
      ring
    have hLt_R : L_t = R := by
      let _ : Fintype E := Fintype.ofFinite E
      apply sub_eq_zero.mp
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (L_t - R) Function.injective_id
      · intro x; simp only [id_eq, eval_sub, hL_eq x, hR_eval x, sub_self]
      · rw [← Nat.card_eq_fintype_card, hcardE]
        exact (natDegree_sub_le L_t R).trans_lt (max_lt (hLt_deg.trans_lt (by omega)) hR_deg)
    -- Step 3: L_t.coeff 1 ≠ 0 forces (q^i * d) % (q^3 - 1) = 1 for some i < 3, so d ∈ {1, q, q^2}.
    have hLt_c1 : L_t.coeff 1 = a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2) := by
      have h1q : (1 : ℕ) ≠ q := by omega
      have h1q2 : (1 : ℕ) ≠ q ^ 2 := by omega
      dsimp only [L_t]
      rw [coeff_add, coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1q2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1q),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      ring
    have hLt_cq : L_t.coeff q = a + b := by
      have hq1 : q ≠ 1 := by omega
      have hqq2 : q ≠ q ^ 2 := by omega
      dsimp only [L_t]
      rw [coeff_add, coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hqq2),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hq1)]
      ring
    have hd_cases : d = 1 ∨ d = q ∨ d = q ^ 2 := by
      have hR1 : R.coeff 1 ≠ 0 := by rw [← hLt_R, hLt_c1]; exact hab2_ne
      dsimp only [R] at hR1
      rw [finsetSum_coeff] at hR1
      obtain ⟨i, hi_mem, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR1
      rw [coeff_C_mul_X_pow] at hi_ne
      have hmatch : (q ^ i * d) % (q ^ 3 - 1) = 1 := by
        by_contra hne; exact hi_ne (ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
      have hmodeq : q ^ i * d ≡ 1 [MOD q ^ 3 - 1] := by
        change (q ^ i * d) % (q ^ 3 - 1) = 1 % (q ^ 3 - 1)
        rw [hmatch, Nat.mod_eq_of_lt (by omega)]
      have hq3_mod : q ^ 3 ≡ 1 [MOD q ^ 3 - 1] := by
        change q ^ 3 % (q ^ 3 - 1) = 1 % (q ^ 3 - 1)
        have : q ^ 3 = (q ^ 3 - 1) + 1 := by omega
        conv_lhs => arg 1; rw [this]
        rw [Nat.add_mod_left]
      have hd_lt : d < q ^ 3 - 1 := by omega
      have hi3 : i < 3 := Finset.mem_range.mp hi_mem
      interval_cases i
      · rw [pow_zero, one_mul] at hmodeq
        left; rw [← Nat.mod_eq_of_lt hd_lt, hmodeq, Nat.mod_eq_of_lt (by omega)]
      · have hm2 : d ≡ q ^ 2 [MOD q ^ 3 - 1] := by
          have h1 := hmodeq.mul_left (q ^ 2)
          rw [← mul_assoc, ← pow_add, show 2 + 1 = 3 by rfl, mul_one] at h1
          exact by simpa only [one_mul] using (hq3_mod.mul_right d).symm.trans h1
        right; right
        rw [← Nat.mod_eq_of_lt hd_lt, hm2, Nat.mod_eq_of_lt (by omega)]
      · have hm1 : d ≡ q [MOD q ^ 3 - 1] := by
          have h1 := hmodeq.mul_left q
          rw [← mul_assoc, ← pow_succ', show 2 + 1 = 3 by rfl, mul_one] at h1
          exact by simpa only [one_mul] using (hq3_mod.mul_right d).symm.trans h1
        right; left
        rw [← Nat.mod_eq_of_lt hd_lt, hm1, Nat.mod_eq_of_lt (by omega)]
    -- Step 4: d ∈ {1, q, q^2} and Tr(β x^d) = 0 on ker(Tr) force β^q = β.
    have hx_q3 : ∀ x : E, x ^ (q ^ 3) = x := fun x ↦ by
      rw [← hq3_eq]; exact pow_card_galoisField_three_mul hm x
    have hTr_powq : ∀ x : E, Tr.eval (x ^ q) = Tr.eval x := fun x ↦ by
      dsimp only [Tr]
      rw [relTracePoly_three_mul E p hm]
      simp only [eval_add, eval_X, eval_X_pow]
      rw [← pow_mul, ← pow_mul, ← sq, ← pow_succ', hx_q3 x]; ring
    have hTr_xd : ∀ x : E, Tr.eval (x ^ d) = Tr.eval x := fun x ↦ by
      rcases hd_cases with hd1' | hdq | hdq2
      · rw [hd1', pow_one]
      · rw [hdq]; exact hTr_powq x
      · rw [hdq2, sq, pow_mul, hTr_powq, hTr_powq]
    have hβ_ker : ∀ y : E, Tr.eval y = 0 → Tr.eval (β * y) = 0 := fun y hy ↦ by
      rcases hd_cases with hd1' | hdq | hdq2
      · have h1 := hTr_ker y hy; rwa [hd1', pow_one] at h1
      · have h1 := hTr_ker (y ^ (q ^ 2)) (by rw [sq, pow_mul, hTr_powq, hTr_powq]; exact hy)
        rwa [hdq, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hx_q3 y] at h1
      · have h1 := hTr_ker (y ^ q) (by rw [hTr_powq]; exact hy)
        rwa [hdq2, ← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hx_q3 y] at h1
    obtain ⟨x₀, hTr0⟩ := exists_eval_relTracePoly_eq_one (p := p) hm
    have hTr_linF : Tr.IsQLinearized (Nat.card F) := by
      rw [hcardF]; exact isQLinearized_relTracePoly E p m (3 * m)
    have hβq : β ^ q = β := by
      have hTr_zero_all : ∀ z : E, Tr.eval ((β ^ (q ^ 2) - β) * z) = 0 := fun z ↦ by
        have hzq_ker : Tr.eval (z ^ q - z) = 0 := by
          have hsub := hTr_linF.eval_sub (z ^ q) z
          rw [hsub, hTr_powq z, sub_self]
        have h1 := hβ_ker (z ^ q - z) hzq_ker
        have h2 : Tr.eval (β * (z ^ q - z)) = Tr.eval ((β ^ (q ^ 2) - β) * z) := by
          dsimp only [Tr]
          rw [relTracePoly_three_mul E p hm]
          simp only [eval_add, eval_X, eval_X_pow, mul_sub, sub_pow_char_pow, mul_pow,
            ← pow_mul]
          rw [show p ^ m = q from rfl, show p ^ (m * 2) = q ^ 2 by rw [pow_mul]]
          have hq_q2 : q ^ 2 * q = q ^ 3 := by ring
          have hq_q2' : q * q ^ 2 = q ^ 3 := by ring
          have hq2_q2 : q ^ 2 * q ^ 2 = q ^ 3 * q := by ring
          rw [hq_q2, hq_q2', hq2_q2, pow_mul β (q ^ 3) q, hx_q3 β, hx_q3 z]
          have hmul_q : ∀ u : E, u ^ (q * q) = u ^ (q ^ 2) := fun u ↦ by rw [sq]
          rw [hmul_q z]; ring
        rwa [← h2]
      have hβq2 : β ^ (q ^ 2) = β := by
        by_contra hne
        have h0 := hTr_zero_all ((β ^ (q ^ 2) - β)⁻¹ * x₀)
        rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul, hTr0] at h0
        exact one_ne_zero h0
      have h1 := congrArg (· ^ q) hβq2
      rw [← pow_mul, ← pow_succ, hx_q3 β] at h1
      exact h1.symm
    -- Step 5: α^q = α, so every coefficient of R (= L_t) is fixed by (· ^ q).
    have hαq : α ^ q = α := by
      have hβ_mem : β ∈ F := mem_baseField_iff.mpr hβq
      have hTr_β : Tr.eval (β * x₀ ^ d) = β := by
        have hsm := hTr_linF.eval_smul ⟨β, hβ_mem⟩ (x₀ ^ d)
        rw [Algebra.smul_def] at hsm
        change Tr.eval (β * x₀ ^ d) = β * Tr.eval (x₀ ^ d) at hsm
        rw [hsm, hTr_xd x₀, hTr0, mul_one]
      have h1 := hTr_eq x₀
      rw [hTr0, one_pow, hTr_β] at h1
      have hα_eq : α = (β ^ s')⁻¹ :=
        mul_right_cancel₀ (pow_ne_zero s' hβ) (by rw [← h1, inv_mul_cancel₀ (pow_ne_zero s' hβ)])
      rw [hα_eq, inv_pow, ← pow_mul, mul_comm s' q, pow_mul, hβq]
    have hR_coeff_fix : ∀ k : ℕ, (R.coeff k) ^ q = R.coeff k := fun k ↦ by
      dsimp only [R]
      rw [finsetSum_coeff]
      have hsum_pow : ∀ (s : Finset ℕ) (f : ℕ → E),
          (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, (f i) ^ q := fun s f ↦ by
        classical
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty, zero_pow (show q ≠ 0 from pow_ne_zero m hp.ne_zero)]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            show q = p ^ m from rfl, add_pow_char_pow, ih]
      rw [hsum_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeff_C_mul_X_pow]
      split_ifs
      · rw [mul_pow, mul_pow, hαq, hφ_base (q ^ i), pow_right_comm β (q ^ i) q, hβq]
      · exact zero_pow (pow_ne_zero m hp.ne_zero)
    -- Step 6–8: (a + b)^q = a + b and (a^(1+q^2) + b^(1+q^2))^q = a^(1+q^2) + b^(1+q^2)
    -- force a^q = a.
    have hab_fix : (a + b) ^ q = a + b := by
      have h := hR_coeff_fix q; rwa [← hLt_R, hLt_cq] at h
    have hab2_fix : (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) ^ q =
        a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2) := by
      have h := hR_coeff_fix 1; rwa [← hLt_R, hLt_c1] at h
    have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
    have hb0 : b ≠ 0 := ne_zero_of_mem_cubicUnitCircle hb
    have hinv_fix : (a⁻¹ + b⁻¹) ^ q = a⁻¹ + b⁻¹ := by
      have h1 : a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2) = (a⁻¹ + b⁻¹) ^ q := by
        rw [pow_one_add_sq_eq_inv_pow ha, pow_one_add_sq_eq_inv_pow hb,
          show q = p ^ m from rfl, add_pow_char_pow, inv_pow, inv_pow]
      rw [h1] at hab2_fix
      have h2 := congrArg (· ^ q) hab2_fix
      rw [← pow_mul, ← pow_mul, show q * (q * q) = q ^ 3 by ring, hx_q3, hab2_fix] at h2
      exact h2.symm
    have hprod_fix : (a * b) ^ q = a * b := by
      have hsum_div : a⁻¹ + b⁻¹ = (a + b) / (a * b) := by field_simp [ha0, hb0]; ring
      rw [hsum_div, div_pow, hab_fix] at hinv_fix
      have hmul := congrArg (· * ((a * b) ^ q * (a * b))) hinv_fix
      have habp0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
      have hmul' : (a + b) * (a * b) = (a + b) * (a * b) ^ q := by
        have h1 : (a + b) / (a * b) ^ q * ((a * b) ^ q * (a * b)) = (a + b) * (a * b) := by
          field_simp [pow_ne_zero q habp0]
        have h2 :
            (a + b) / (a * b) * ((a * b) ^ q * (a * b)) = (a + b) * (a * b) ^ q := by
          field_simp [habp0]
        rwa [h1, h2] at hmul
      exact (mul_left_cancel₀ hab_ne hmul').symm
    have hquad : (a ^ q - a) * (a ^ q - b) = 0 := by
      have hsum_q : a ^ q + b ^ q = a + b := by
        rwa [show q = p ^ m from rfl, add_pow_char_pow] at hab_fix
      have hprod_q : a ^ q * b ^ q = a * b := by rwa [mul_pow] at hprod_fix
      linear_combination (a ^ q) * hsum_q - hprod_q
    rcases mul_eq_zero.mp hquad with h1 | h2
    · exact haq (sub_eq_zero.mp h1)
    · have haqb : a ^ q = b := sub_eq_zero.mp h2
      have hsum_q : a ^ q + b ^ q = a + b := by
        rwa [show q = p ^ m from rfl, add_pow_char_pow] at hab_fix
      have hbqa : b ^ q = a := by linear_combination hsum_q - haqb
      have haq2 : a ^ (q ^ 2) = a := by rw [sq, pow_mul, haqb, hbqa]
      have haq_eq : a ^ q = a := by
        have h3 := congrArg (· ^ q) haq2
        rw [← pow_mul, ← pow_succ, hx_q3 a] at h3
        exact h3.symm
      exact haq haq_eq
  · -- Branch 2: φ(β x^d) = 0 for all x ∈ ker(Tr), contradicting IsPermutation (φ + Tr^s').
    let V₁ : Submodule F E := (hcardF.symm ▸ hφ_lin).rootSubmodule
    let V₂ : Submodule F E := LinearMap.ker (Algebra.trace F E)
    have hdisj : V₁ ⊓ V₂ = ⊥ := by
      rw [eq_bot_iff]
      intro y ⟨hy1, hy2⟩
      rw [Submodule.mem_bot]
      have hφy : φ.eval y = 0 := (Polynomial.IsQLinearized.mem_rootSubmodule _).mp hy1
      have hTry : Tr.eval y = 0 := by
        rw [eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) y,
          LinearMap.mem_ker.mp hy2, map_zero]
      have heq : (table3Row6Poly p m s' φ).eval y = (table3Row6Poly p m s' φ).eval 0 := by
        rw [eval_table3Row6Poly, eval_table3Row6Poly, hφy, hTry, zero_pow hs'.ne', add_zero,
          hφ_lin.eval_zero hq, (isQLinearized_relTracePoly E p m (3 * m)).eval_zero hq,
          zero_pow hs'.ne', add_zero]
      exact hg.1 heq
    let _ : Module.Finite F E := Module.Finite.of_finite
    let _ : Fintype F := Fintype.ofFinite F
    let _ : Fintype V₁ := Fintype.ofFinite V₁
    let _ : Fintype V₂ := Fintype.ofFinite V₂
    have hfinE : Module.finrank F E = 3 := finrank_baseField_three_mul hm
    have hfinV₂ : Module.finrank F V₂ = 2 := by
      have hcardV₂ : Nat.card V₂ = q ^ 2 := by
        rw [FiniteField.natCard_ker_trace, hfinE, hcardF]
      have h1 := Module.card_eq_pow_finrank (K := F) (V := V₂)
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardV₂, hcardF] at h1
      exact Nat.pow_right_injective (by omega : 2 ≤ q) h1.symm
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [hdisj, finrank_bot, add_zero, hfinV₂] at hadd
    have hfinV₁ : Module.finrank F V₁ ≤ 1 := by
      have := Submodule.finrank_le (V₁ ⊔ V₂); omega
    have hcardV₁ : Nat.card V₁ ≤ q := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := V₁),
        ← Nat.card_eq_fintype_card, hcardF]
      calc q ^ Module.finrank F V₁ ≤ q ^ 1 := Nat.pow_le_pow_right (by omega) hfinV₁
        _ = q := pow_one q
    have hinj : Function.Injective
        (fun x : {x : E | Tr.eval x = 0} ↦
          (⟨β * x.1 ^ d, (Polynomial.IsQLinearized.mem_rootSubmodule _).mpr
            (hφ_zero x.1 x.2)⟩ : V₁)) :=
      fun x y hxy ↦ Subtype.ext
        (injective_mul_pow_coprime hm hcop hβ (congrArg Subtype.val hxy))
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [natCard_ker_relTracePoly hm] at hle
    rw [show p ^ m = q from rfl] at hle
    omega

end Proposition47

end Papers.arxiv_2407_12688
