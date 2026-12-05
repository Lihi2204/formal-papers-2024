module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Hercher and Karl Fegert, "Triangular Numbers With a Single Repeated Digit",
arXiv:2407.21487v2 (submitted 2024-11-04, updated 2025-06-03), https://arxiv.org/abs/2407.21487,
published in Journal of Integer Sequences, Article 25.2.1, 2025. Original paper copyright (c) 2024
Christian Hercher and Karl Fegert, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or publisher is implied.
See README.md. -/

public import PaperLib.NumberTheory.Zsqrtd.GeneralizedPell
public import Papers.arxiv_2407_21487.Defs

/-!
# Triangular Numbers with a Single Repeated Digit: Pell Equation Cases (`d ∈ {1, 5, 6}`)

This module formalizes Section 3 of Christian Hercher and Karl Fegert,
"Triangular Numbers With a Single Repeated Digit" (`arXiv:2407.21487v2`), eliminating all remaining
repdigits for `d = 1`, `d = 5`, and `d = 6` via generalized Pell equations, fundamental-domain
descent, and modular periodicity.

## Main declarations

* Case `d = 1`:
  * `Papers.arxiv_2407_21487.sq_eq_triangularRepdigitD_one_iff`
  * `Papers.arxiv_2407_21487.genPell_two_one_pos_classification`
  * `Papers.arxiv_2407_21487.genPell_two_one_mod_five_iff_mod_seven`
  * `Papers.arxiv_2407_21487.no_triangular_repdigit_d_one_even`
  * `Papers.arxiv_2407_21487.genPell_twenty_one_pos_classification`
  * `Papers.arxiv_2407_21487.genPell_twenty_one_mod_five_iff_mod_eleven`
  * `Papers.arxiv_2407_21487.no_triangular_repdigit_d_one_odd`
  * `Papers.arxiv_2407_21487.triangular_repdigit_d_one_iff`
* Case `d = 5`:
  * `Papers.arxiv_2407_21487.sq_eq_triangularRepdigitD_five_even_iff`
  * `Papers.arxiv_2407_21487.genPell_ten_neg31_pos_classification`
  * `Papers.arxiv_2407_21487.genPell_ten_neg31_mod_eight_iff_mod_seven`
  * `Papers.arxiv_2407_21487.no_triangular_repdigit_d_five_even_ge_four`
  * `Papers.arxiv_2407_21487.triangularRepdigitD_five_odd_modEq_eleven`
  * `Papers.arxiv_2407_21487.zmod_eleven_sq_ne_eight`
  * `Papers.arxiv_2407_21487.no_triangular_repdigit_d_five_odd`
  * `Papers.arxiv_2407_21487.triangular_repdigit_d_five_iff`
* Case `d = 6`:
  * `Papers.arxiv_2407_21487.sq_eq_triangularRepdigitD_six_even_iff`
  * `Papers.arxiv_2407_21487.not_isGenPellSolution_three_13_at_twentyThree`
  * `Papers.arxiv_2407_21487.genPell_three_13_pos_classification`
  * `Papers.arxiv_2407_21487.genPell_three_13_mod_50_iff_mod_241`
  * `Papers.arxiv_2407_21487.ten_pow_mod_241_ne_144`
  * `Papers.arxiv_2407_21487.no_triangular_repdigit_d_six_even_ge_four`
  * `Papers.arxiv_2407_21487.sq_eq_triangularRepdigitD_six_odd_iff`
  * `Papers.arxiv_2407_21487.genPell_thirty_neg39_pos_classification`
  * `Papers.arxiv_2407_21487.genPell_thirty_neg39_mod_31_of_mod_64`
  * `Papers.arxiv_2407_21487.genPell_thirty_neg39_mod_31_not_mod_64_at_three`
  * `Papers.arxiv_2407_21487.ten_pow_mod_31_ne_24`
  * `Papers.arxiv_2407_21487.genPell_thirty_neg39_y_three_gt_4000`
  * `Papers.arxiv_2407_21487.no_triangular_repdigit_d_six_odd_ge_five`
  * `Papers.arxiv_2407_21487.triangular_repdigit_d_six_iff`

## Source correspondence

* Section 3 ("A proof using Pell equations") of `main.tex`:
  * Subsection "The case `d = 1`": `Papers.arxiv_2407_21487.sq_eq_triangularRepdigitD_one_iff`
    through `Papers.arxiv_2407_21487.triangular_repdigit_d_one_iff` (Cases A and B, Table 1).
  * Subsection "The case `d = 5`":
    `Papers.arxiv_2407_21487.sq_eq_triangularRepdigitD_five_even_iff` through
    `Papers.arxiv_2407_21487.triangular_repdigit_d_five_iff` (Cases A and B).
  * Subsection "The case `d = 6`":
    `Papers.arxiv_2407_21487.sq_eq_triangularRepdigitD_six_even_iff` through
    `Papers.arxiv_2407_21487.triangular_repdigit_d_six_iff` (Cases A and B).
-/

@[expose] public section

namespace Papers.arxiv_2407_21487

/-! ### Private Finite-Search and Modular-Periodicity Helpers -/

private def sqrtStep (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let mid := (p.1 + p.2 + 1) / 2
  if mid * mid ≤ n then (mid, p.2) else (p.1, mid - 1)

private def sqrtSearch (n : ℕ) : ℕ × ℕ :=
  (sqrtStep n)^[16] (0, n)

private lemma sqrtStep_bounds {n x : ℕ} (hx : x ^ 2 = n) :
    ∀ m : ℕ, ∀ p : ℕ × ℕ, p.1 ≤ x → x ≤ p.2 →
      ((sqrtStep n)^[m] p).1 ≤ x ∧ x ≤ ((sqrtStep n)^[m] p).2
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | m + 1, p, h1, h2 => by
    rw [Function.iterate_succ_apply]
    apply sqrtStep_bounds hx m
    · dsimp [sqrtStep]
      split_ifs with hmid
      · nlinarith
      · exact h1
    · dsimp [sqrtStep]
      split_ifs with hmid
      · exact h2
      · have hlt : x < (p.1 + p.2 + 1) / 2 := by
          by_contra! hle
          rw [← hx, sq] at hmid
          exact hmid (Nat.mul_le_mul hle hle)
        omega

private lemma sqrtSearch_eq_of_sq {n x : ℕ} (hx : x ^ 2 = n)
    (heq : (sqrtSearch n).1 = (sqrtSearch n).2) : x = (sqrtSearch n).1 := by
  have hle : x ≤ n := by nlinarith
  have hbd := sqrtStep_bounds hx 16 (0, n) (Nat.zero_le x) hle
  change (sqrtSearch n).1 ≤ x ∧ x ≤ (sqrtSearch n).2 at hbd
  omega

private def checkPosSeed (d c B : ℕ) (S : List (ℕ × ℕ)) (k : Fin (B + 1)) : Bool :=
  if 1 ≤ k.val then
    let n := c + d * k.val ^ 2
    let st := sqrtSearch n
    st.1 == st.2 && (!(st.1 ^ 2 == n) || decide ((st.1, k.val) ∈ S))
  else true

private def checkNegSeed (d c B : ℕ) (S : List (ℕ × ℕ)) (k : Fin (B + 1)) : Bool :=
  if 1 ≤ k.val ∧ c ≤ d * k.val ^ 2 then
    let n := d * k.val ^ 2 - c
    let st := sqrtSearch n
    st.1 == st.2 && (!(st.1 ^ 2 == n) || decide ((st.1, k.val) ∈ S))
  else true

private lemma genPell_pos_seed_mem {d c B : ℕ} {x y : ℤ} {S : List (ℕ × ℕ)}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hyB : y ≤ B)
    (hsol : Pell.IsGenPellSolution d (c : ℤ) x y)
    (hcheck : ∀ k : Fin (B + 1), checkPosSeed d c B S k = true) :
    ∃ p ∈ S, x = (p.1 : ℤ) ∧ y = (p.2 : ℤ) := by
  lift x to ℕ using by omega with xn
  lift y to ℕ using by omega with yn
  have hy1_nat : 1 ≤ yn := by exact_mod_cast hy
  have hyB_nat : yn ≤ B := by exact_mod_cast hyB
  have hyn_lt : yn < B + 1 := Nat.lt_succ_of_le hyB_nat
  have hsol_nat : xn ^ 2 = c + d * yn ^ 2 := by
    rw [Pell.isGenPellSolution_iff] at hsol
    exact_mod_cast (by linarith : ((xn : ℤ) ^ 2) = (c : ℤ) + (d : ℤ) * (yn : ℤ) ^ 2)
  have hchk := hcheck ⟨yn, hyn_lt⟩
  simp only [checkPosSeed, hy1_nat, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq] at hchk
  have hxeq := sqrtSearch_eq_of_sq hsol_nat hchk.1
  have hsq : (sqrtSearch (c + d * yn ^ 2)).1 ^ 2 = c + d * yn ^ 2 := by rw [← hxeq, hsol_nat]
  rcases hchk.2 with hne | hmem
  · exact absurd hsq hne
  · refine ⟨((sqrtSearch (c + d * yn ^ 2)).1, yn), hmem, ?_, rfl⟩
    exact_mod_cast hxeq

private lemma genPell_neg_seed_mem {d c B : ℕ} {x y : ℤ} {S : List (ℕ × ℕ)}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hyB : y ≤ B)
    (hsol : Pell.IsGenPellSolution d (-(c : ℤ)) x y)
    (hcheck : ∀ k : Fin (B + 1), checkNegSeed d c B S k = true) :
    ∃ p ∈ S, x = (p.1 : ℤ) ∧ y = (p.2 : ℤ) := by
  lift x to ℕ using by omega with xn
  lift y to ℕ using by omega with yn
  have hy1_nat : 1 ≤ yn := by exact_mod_cast hy
  have hyB_nat : yn ≤ B := by exact_mod_cast hyB
  have hyn_lt : yn < B + 1 := Nat.lt_succ_of_le hyB_nat
  have hadd_nat : xn ^ 2 + c = d * yn ^ 2 := by
    rw [Pell.isGenPellSolution_iff] at hsol
    exact_mod_cast (by linarith : ((xn : ℤ) ^ 2) + (c : ℤ) = (d : ℤ) * (yn : ℤ) ^ 2)
  have hc_le : c ≤ d * yn ^ 2 := by omega
  have hsol_nat : xn ^ 2 = d * yn ^ 2 - c := by omega
  have hchk := hcheck ⟨yn, hyn_lt⟩
  simp only [checkNegSeed, hy1_nat, hc_le, and_self, ↓reduceIte, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, ne_eq,
    decide_eq_true_eq] at hchk
  have hxeq := sqrtSearch_eq_of_sq hsol_nat hchk.1
  have hsq : (sqrtSearch (d * yn ^ 2 - c)).1 ^ 2 = d * yn ^ 2 - c := by rw [← hxeq, hsol_nat]
  rcases hchk.2 with hne | hmem
  · exact absurd hsq hne
  · refine ⟨((sqrtSearch (d * yn ^ 2 - c)).1, yn), hmem, ?_, rfl⟩
    exact_mod_cast hxeq

private lemma genPell_two_seeds_mpr {d C u v x₁ y₁ x₂ y₂ x y : ℤ}
    (hd : 0 ≤ d) (hu : 1 ≤ u) (hv : 0 ≤ v) (huv : u ^ 2 - d * v ^ 2 = 1)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hsol₁ : Pell.IsGenPellSolution d C x₁ y₁)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (hsol₂ : Pell.IsGenPellSolution d C x₂ y₂)
    (h : ∃ n : ℕ, (x = Pell.genPellX d u v x₁ y₁ n ∧ y = Pell.genPellY d u v x₁ y₁ n) ∨
      (x = Pell.genPellX d u v x₂ y₂ n ∧ y = Pell.genPellY d u v x₂ y₂ n)) :
    1 ≤ x ∧ 1 ≤ y ∧ Pell.IsGenPellSolution d C x y := by
  rcases h with ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨Pell.one_le_genPellX hd hu hv hx₁ hy₁ n,
      Pell.one_le_genPellY hd hu hv hx₁ hy₁ n,
      Pell.isGenPellSolution_genPell huv hsol₁ n⟩
  · exact ⟨Pell.one_le_genPellX hd hu hv hx₂ hy₂ n,
      Pell.one_le_genPellY hd hu hv hx₂ hy₂ n,
      Pell.isGenPellSolution_genPell huv hsol₂ n⟩

private lemma genPell_two_seeds_mem_split {d u v : ℤ} {x₁ y₁ x₂ y₂ : ℕ}
    {x₀ y₀ x y : ℤ} {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ [(x₁, y₁), (x₂, y₂)]) (hx₀ : x₀ = (p.1 : ℤ)) (hy₀ : y₀ = (p.2 : ℤ))
    (hx : x = Pell.genPellX d u v x₀ y₀ n) (hy : y = Pell.genPellY d u v x₀ y₀ n) :
    ∃ m : ℕ,
      (x = Pell.genPellX d u v x₁ y₁ m ∧ y = Pell.genPellY d u v x₁ y₁ m) ∨
        (x = Pell.genPellX d u v x₂ y₂ m ∧ y = Pell.genPellY d u v x₂ y₂ m) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨n, Or.inl ⟨hx₀ ▸ hy₀ ▸ hx, hx₀ ▸ hy₀ ▸ hy⟩⟩
  · exact ⟨n, Or.inr ⟨hx₀ ▸ hy₀ ▸ hx, hx₀ ▸ hy₀ ▸ hy⟩⟩

private def stepMod (d u v : ℤ) (m : ℕ) (st : ZMod m × ZMod m) : ZMod m × ZMod m :=
  ((u : ZMod m) * st.1 + (d : ZMod m) * (v : ZMod m) * st.2,
    (v : ZMod m) * st.1 + (u : ZMod m) * st.2)

private lemma genPell_zmod_eq_iterate (d u v x₀ y₀ : ℤ) (m n : ℕ) :
    ((Pell.genPellX d u v x₀ y₀ n : ZMod m), (Pell.genPellY d u v x₀ y₀ n : ZMod m)) =
      (stepMod d u v m)^[n] ((x₀ : ZMod m), (y₀ : ZMod m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, stepMod, Pell.genPellX_succ, Pell.genPellY_succ]
    push_cast
    rfl

private lemma genPell_zmod_eq_mod {d u v x₀ y₀ : ℤ} {m P : ℕ} (hP : 0 < P)
    (hper : (stepMod d u v m)^[P] ((x₀ : ZMod m), (y₀ : ZMod m)) =
      ((x₀ : ZMod m), (y₀ : ZMod m)))
    (n : ℕ) :
    ((Pell.genPellX d u v x₀ y₀ n : ZMod m), (Pell.genPellY d u v x₀ y₀ n : ZMod m)) =
      (stepMod d u v m)^[n % P] ((x₀ : ZMod m), (y₀ : ZMod m)) := by
  have hP_eq := (genPell_zmod_eq_iterate d u v x₀ y₀ m P).trans hper
  have hX : Pell.genPellX d u v x₀ y₀ P ≡ x₀ [ZMOD m] :=
    (ZMod.intCast_eq_intCast_iff _ _ m).mp (congrArg Prod.fst hP_eq)
  have hY : Pell.genPellY d u v x₀ y₀ P ≡ y₀ [ZMOD m] :=
    (ZMod.intCast_eq_intCast_iff _ _ m).mp (congrArg Prod.snd hP_eq)
  obtain ⟨hmodX, hmodY⟩ := Pell.genPell_modEq_mod hP hX hY n
  rw [← genPell_zmod_eq_iterate]
  exact Prod.ext
    ((ZMod.intCast_eq_intCast_iff _ _ m).mpr hmodX)
    ((ZMod.intCast_eq_intCast_iff _ _ m).mpr hmodY)

private lemma modEq_iff_zmod_val_eq {x c : ℤ} {m M : ℕ} [NeZero M] (hm : m ∣ M)
    {a : ZMod M} (hx : (x : ZMod M) = a) :
    x ≡ c [ZMOD m] ↔ (a.val : ZMod m) = (c : ZMod m) := by
  have hxa : (x : ZMod M) = ((a.val : ℤ) : ZMod M) := by
    simpa [ZMod.natCast_zmod_val] using hx
  have hmodM : x ≡ (a.val : ℤ) [ZMOD M] := (ZMod.intCast_eq_intCast_iff x (a.val : ℤ) M).mp hxa
  have hmodm : x ≡ (a.val : ℤ) [ZMOD m] := hmodM.of_dvd (Int.natCast_dvd_natCast.mpr hm)
  constructor
  · intro hxc
    simpa using (ZMod.intCast_eq_intCast_iff (a.val : ℤ) c m).mpr (hmodm.symm.trans hxc)
  · intro hzc
    have hzc' : ((a.val : ℤ) : ZMod m) = (c : ZMod m) := by simpa using hzc
    exact hmodm.trans ((ZMod.intCast_eq_intCast_iff (a.val : ℤ) c m).mp hzc')

private lemma genPellX_modEq_iff {d u v x₀ y₀ c₁ c₂ : ℤ} {m₁ m₂ M P : ℕ} [NeZero M]
    (hP : 0 < P) (hm₁ : m₁ ∣ M) (hm₂ : m₂ ∣ M)
    (hper : (stepMod d u v M)^[P] ((x₀ : ZMod M), (y₀ : ZMod M)) =
      ((x₀ : ZMod M), (y₀ : ZMod M)))
    (hscan : ∀ k : Fin P,
      let st := (stepMod d u v M)^[k.val] ((x₀ : ZMod M), (y₀ : ZMod M))
      (st.1.val : ZMod m₁) = (c₁ : ZMod m₁) ↔ (st.1.val : ZMod m₂) = (c₂ : ZMod m₂))
    (n : ℕ) :
    Pell.genPellX d u v x₀ y₀ n ≡ c₁ [ZMOD m₁] ↔
      Pell.genPellX d u v x₀ y₀ n ≡ c₂ [ZMOD m₂] := by
  have hst := congrArg Prod.fst (genPell_zmod_eq_mod hP hper n)
  dsimp at hst
  rw [modEq_iff_zmod_val_eq hm₁ hst, modEq_iff_zmod_val_eq hm₂ hst]
  exact hscan ⟨n % P, Nat.mod_lt n hP⟩

private lemma genPellY_modEq_iff {d u v x₀ y₀ c₁ c₂ : ℤ} {m₁ m₂ M P : ℕ} [NeZero M]
    (hP : 0 < P) (hm₁ : m₁ ∣ M) (hm₂ : m₂ ∣ M)
    (hper : (stepMod d u v M)^[P] ((x₀ : ZMod M), (y₀ : ZMod M)) =
      ((x₀ : ZMod M), (y₀ : ZMod M)))
    (hscan : ∀ k : Fin P,
      let st := (stepMod d u v M)^[k.val] ((x₀ : ZMod M), (y₀ : ZMod M))
      (st.2.val : ZMod m₁) = (c₁ : ZMod m₁) ↔ (st.2.val : ZMod m₂) = (c₂ : ZMod m₂))
    (n : ℕ) :
    Pell.genPellY d u v x₀ y₀ n ≡ c₁ [ZMOD m₁] ↔
      Pell.genPellY d u v x₀ y₀ n ≡ c₂ [ZMOD m₂] := by
  have hst := congrArg Prod.snd (genPell_zmod_eq_mod hP hper n)
  dsimp at hst
  rw [modEq_iff_zmod_val_eq hm₁ hst, modEq_iff_zmod_val_eq hm₂ hst]
  exact hscan ⟨n % P, Nat.mod_lt n hP⟩

private lemma genPellY_modEq_imp {d u v x₀ y₀ c₁ c₂ : ℤ} {m₁ m₂ M P : ℕ} [NeZero M]
    (hP : 0 < P) (hm₁ : m₁ ∣ M) (hm₂ : m₂ ∣ M)
    (hper : (stepMod d u v M)^[P] ((x₀ : ZMod M), (y₀ : ZMod M)) =
      ((x₀ : ZMod M), (y₀ : ZMod M)))
    (hscan : ∀ k : Fin P,
      let st := (stepMod d u v M)^[k.val] ((x₀ : ZMod M), (y₀ : ZMod M))
      (st.2.val : ZMod m₁) = (c₁ : ZMod m₁) → (st.2.val : ZMod m₂) = (c₂ : ZMod m₂))
    (n : ℕ) :
    Pell.genPellY d u v x₀ y₀ n ≡ c₁ [ZMOD m₁] →
      Pell.genPellY d u v x₀ y₀ n ≡ c₂ [ZMOD m₂] := by
  have hst := congrArg Prod.snd (genPell_zmod_eq_mod hP hper n)
  dsimp at hst
  rw [modEq_iff_zmod_val_eq hm₁ hst, modEq_iff_zmod_val_eq hm₂ hst]
  exact hscan ⟨n % P, Nat.mod_lt n hP⟩

private lemma two_mul_ten_pow_mod_seven_ne_zero (r : ℕ) : (2 : ZMod 7) * 10 ^ r ≠ 0 := by
  have hpow6 : (10 : ZMod 7) ^ 6 = 1 := by decide
  have hred : (10 : ZMod 7) ^ r = (10 : ZMod 7) ^ (r % 6) := by
    conv_lhs => rw [← Nat.div_add_mod r 6, pow_add, pow_mul, hpow6, one_pow, one_mul]
  rw [hred]
  have hfin : ∀ k : Fin 6, (2 : ZMod 7) * 10 ^ k.val ≠ 0 := by decide
  exact hfin ⟨r % 6, Nat.mod_lt r (by decide)⟩

private lemma two_mul_ten_pow_mod_eleven_ne_zero (r : ℕ) : (2 : ZMod 11) * 10 ^ r ≠ 0 := by
  have hpow2 : (10 : ZMod 11) ^ 2 = 1 := by decide
  have hred : (10 : ZMod 11) ^ r = (10 : ZMod 11) ^ (r % 2) := by
    conv_lhs => rw [← Nat.div_add_mod r 2, pow_add, pow_mul, hpow2, one_pow, one_mul]
  rw [hred]
  have hfin : ∀ k : Fin 2, (2 : ZMod 11) * 10 ^ k.val ≠ 0 := by decide
  exact hfin ⟨r % 2, Nat.mod_lt r (by decide)⟩

/-! ### The Case `d = 1` -/

/-- Square-completion reformulation for `d = 1`: `p^2 = D(1, i)` iff `(3p)^2 - 8 * 10^i = 1`. -/
theorem sq_eq_triangularRepdigitD_one_iff (p i : ℕ) :
    (p : ℤ) ^ 2 = (triangularRepdigitD 1 i : ℤ) ↔ (3 * (p : ℤ)) ^ 2 - 8 * 10 ^ i = 1 := by
  have hnine : 9 * (triangularRepdigitD 1 i : ℤ) + 8 = 8 * (10 : ℤ) ^ i + 9 := by
    exact_mod_cast nine_mul_triangularRepdigitD 1 i
  constructor
  · intro hp
    linear_combination 9 * hp + hnine
  · intro h
    have h9 : 9 * (p : ℤ) ^ 2 = 9 * (triangularRepdigitD 1 i : ℤ) := by
      linear_combination h - hnine
    omega

/-- Every positive integer solution to `x^2 - 2 y^2 = 1` lies on the orbit generated from `(3, 2)`
via step `(3, 2)`. -/
theorem genPell_two_one_pos_classification {x y : ℤ} :
    (1 ≤ x ∧ 1 ≤ y ∧ Pell.IsGenPellSolution 2 1 x y) ↔
      ∃ n : ℕ, x = Pell.genPellX 2 3 2 3 2 n ∧ y = Pell.genPellY 2 3 2 3 2 n := by
  constructor
  · rintro ⟨hx, hy, hsol⟩
    obtain ⟨x₀, y₀, n, hx₀, hy₀, hsol₀, hbd, rfl, rfl⟩ :=
      Pell.exists_minimal_genPell_of_pos_of_pos (d := 2) (u := 3) (v := 2) (C := 1)
        (by decide) (by decide) (by decide) (by decide) hx hy hsol (by decide)
    have hy2 : y₀ ≤ 2 := by nlinarith
    obtain ⟨p, hpS, rfl, rfl⟩ := genPell_pos_seed_mem (d := 2) (c := 1) (B := 2)
      hx₀ hy₀ hy2 hsol₀ (S := [(3, 2)]) (by decide)
    simp only [List.mem_singleton] at hpS
    subst hpS
    exact ⟨n, rfl, rfl⟩
  · rintro ⟨n, rfl, rfl⟩
    exact ⟨Pell.one_le_genPellX (by decide) (by decide) (by decide) (by decide) (by decide) n,
      Pell.one_le_genPellY (by decide) (by decide) (by decide) (by decide) (by decide) n,
      Pell.isGenPellSolution_genPell (by decide) (by rw [Pell.isGenPellSolution_iff]; decide) n⟩

/-- Modular periodicity of period `6` along the orbit of `(3, 2)` for `x^2 - 2 y^2 = 1`:
`Y_n ≡ 0 (mod 5)` iff `Y_n ≡ 0 (mod 7)`. -/
theorem genPell_two_one_mod_five_iff_mod_seven (n : ℕ) :
    Pell.genPellY 2 3 2 3 2 n ≡ 0 [ZMOD 5] ↔ Pell.genPellY 2 3 2 3 2 n ≡ 0 [ZMOD 7] :=
  genPellY_modEq_iff (d := 2) (u := 3) (v := 2) (x₀ := 3) (y₀ := 2) (c₁ := 0) (c₂ := 0)
    (m₁ := 5) (m₂ := 7) (M := 35) (P := 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) n

/-- No `D(1, i)` with even `i ≥ 2` is a perfect square. -/
theorem no_triangular_repdigit_d_one_even {i : ℕ} (hi : 2 ≤ i) (heven : Even i) :
    ¬ IsSquare (triangularRepdigitD 1 i) := by
  rintro ⟨p, hp⟩
  have hp_sq : (p : ℤ) ^ 2 = (triangularRepdigitD 1 i : ℤ) := by
    exact_mod_cast (by rw [sq, ← hp] : p ^ 2 = triangularRepdigitD 1 i)
  have h1 := (sq_eq_triangularRepdigitD_one_iff p i).mp hp_sq
  rcases heven with ⟨r, rfl⟩
  have h2r : r + r = 2 * r := by omega
  have hr1 : 1 ≤ r := by omega
  have hsol : Pell.IsGenPellSolution 2 1 (3 * (p : ℤ)) (2 * 10 ^ r) := by
    rw [Pell.isGenPellSolution_iff]
    rw [h2r, mul_comm 2 r, pow_mul] at h1
    linear_combination h1
  have hp1 : 1 ≤ (p : ℤ) := by
    have hD9 : (9 : ℤ) ≤ (triangularRepdigitD 1 (r + r) : ℤ) := by
      exact_mod_cast nine_le_triangularRepdigitD (by decide) (by omega)
    nlinarith
  have hy1 : 1 ≤ 2 * (10 : ℤ) ^ r := by
    have hpow : (1 : ℤ) ≤ (10 : ℤ) ^ r := by exact_mod_cast Nat.one_le_pow r 10 (by decide)
    omega
  obtain ⟨n, -, hyn⟩ := (genPell_two_one_pos_classification).mp ⟨by omega, hy1, hsol⟩
  have hmod5 : Pell.genPellY 2 3 2 3 2 n ≡ 0 [ZMOD 5] := by
    rw [← hyn]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr1
    rw [Int.modEq_zero_iff_dvd]
    refine ⟨2 * 2 * (10 : ℤ) ^ m, ?_⟩
    rw [add_comm, pow_succ]
    ring
  have hmod7 := (genPell_two_one_mod_five_iff_mod_seven n).mp hmod5
  rw [← hyn] at hmod7
  have hz : (2 : ZMod 7) * 10 ^ r = 0 := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff (2 * (10 : ℤ) ^ r) 0 7).mpr hmod7
  exact two_mul_ten_pow_mod_seven_ne_zero r hz

/-- Every positive integer solution to `x^2 - 20 y^2 = 1` lies on the orbit generated from `(9, 2)`
via step `(9, 2)`. -/
theorem genPell_twenty_one_pos_classification {x y : ℤ} :
    (1 ≤ x ∧ 1 ≤ y ∧ Pell.IsGenPellSolution 20 1 x y) ↔
      ∃ n : ℕ, x = Pell.genPellX 20 9 2 9 2 n ∧ y = Pell.genPellY 20 9 2 9 2 n := by
  constructor
  · rintro ⟨hx, hy, hsol⟩
    obtain ⟨x₀, y₀, n, hx₀, hy₀, hsol₀, hbd, rfl, rfl⟩ :=
      Pell.exists_minimal_genPell_of_pos_of_pos (d := 20) (u := 9) (v := 2) (C := 1)
        (by decide) (by decide) (by decide) (by decide) hx hy hsol (by decide)
    have hy2 : y₀ ≤ 2 := by nlinarith
    obtain ⟨p, hpS, rfl, rfl⟩ := genPell_pos_seed_mem (d := 20) (c := 1) (B := 2)
      hx₀ hy₀ hy2 hsol₀ (S := [(9, 2)]) (by decide)
    simp only [List.mem_singleton] at hpS
    subst hpS
    exact ⟨n, rfl, rfl⟩
  · rintro ⟨n, rfl, rfl⟩
    exact ⟨Pell.one_le_genPellX (by decide) (by decide) (by decide) (by decide) (by decide) n,
      Pell.one_le_genPellY (by decide) (by decide) (by decide) (by decide) (by decide) n,
      Pell.isGenPellSolution_genPell (by decide) (by rw [Pell.isGenPellSolution_iff]; decide) n⟩

/-- Modular periodicity of period `10` along the orbit of `(9, 2)` for `x^2 - 20 y^2 = 1`:
`Y_n ≡ 0 (mod 5)` iff `Y_n ≡ 0 (mod 11)`. -/
theorem genPell_twenty_one_mod_five_iff_mod_eleven (n : ℕ) :
    Pell.genPellY 20 9 2 9 2 n ≡ 0 [ZMOD 5] ↔ Pell.genPellY 20 9 2 9 2 n ≡ 0 [ZMOD 11] :=
  genPellY_modEq_iff (d := 20) (u := 9) (v := 2) (x₀ := 9) (y₀ := 2) (c₁ := 0) (c₂ := 0)
    (m₁ := 5) (m₂ := 11) (M := 55) (P := 10) (by decide) (by decide) (by decide)
    (by decide) (by decide) n

/-- No `D(1, i)` with odd `i ≥ 2` is a perfect square. -/
theorem no_triangular_repdigit_d_one_odd {i : ℕ} (hi : 2 ≤ i) (hodd : Odd i) :
    ¬ IsSquare (triangularRepdigitD 1 i) := by
  rintro ⟨p, hp⟩
  have hp_sq : (p : ℤ) ^ 2 = (triangularRepdigitD 1 i : ℤ) := by
    exact_mod_cast (by rw [sq, ← hp] : p ^ 2 = triangularRepdigitD 1 i)
  have h1 := (sq_eq_triangularRepdigitD_one_iff p i).mp hp_sq
  rcases hodd with ⟨r, rfl⟩
  have hr1 : 1 ≤ r := by omega
  have hsol : Pell.IsGenPellSolution 20 1 (3 * (p : ℤ)) (2 * 10 ^ r) := by
    rw [Pell.isGenPellSolution_iff]
    rw [pow_add, pow_one, mul_comm 2 r, pow_mul] at h1
    linear_combination h1
  have hp1 : 1 ≤ (p : ℤ) := by
    have hD9 : (9 : ℤ) ≤ (triangularRepdigitD 1 (2 * r + 1) : ℤ) := by
      exact_mod_cast nine_le_triangularRepdigitD (by decide) (by omega)
    nlinarith
  have hy1 : 1 ≤ 2 * (10 : ℤ) ^ r := by
    have hpow : (1 : ℤ) ≤ (10 : ℤ) ^ r := by exact_mod_cast Nat.one_le_pow r 10 (by decide)
    omega
  obtain ⟨n, -, hyn⟩ := (genPell_twenty_one_pos_classification).mp ⟨by omega, hy1, hsol⟩
  have hmod5 : Pell.genPellY 20 9 2 9 2 n ≡ 0 [ZMOD 5] := by
    rw [← hyn]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr1
    rw [Int.modEq_zero_iff_dvd]
    refine ⟨2 * 2 * (10 : ℤ) ^ m, ?_⟩
    rw [add_comm, pow_succ]
    ring
  have hmod11 := (genPell_twenty_one_mod_five_iff_mod_eleven n).mp hmod5
  rw [← hyn] at hmod11
  have hz : (2 : ZMod 11) * 10 ^ r = 0 := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff (2 * (10 : ℤ) ^ r) 0 11).mpr hmod11
  exact two_mul_ten_pow_mod_eleven_ne_zero r hz

/-- Complete classification for digit `d = 1`: `T_1 = 1` is the only triangular repdigit of `1`s. -/
theorem triangular_repdigit_d_one_iff {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    polygonalNumber 3 k = 1 * Nat.repunit 10 i ↔ k = 1 ∧ i = 1 := by
  rcases k with _ | m
  · exact absurd hk (by decide)
  · constructor
    · intro h
      have hsq := (polygonalNumber_three_eq_mul_repunit_iff_sq (m + 1) 1 i).mp h
      have hisq : IsSquare (triangularRepdigitD 1 i) := ⟨2 * (m + 1) + 1, by rw [← sq, hsq]⟩
      rcases eq_or_lt_of_le hi with rfl | hi2
      · rw [triangularRepdigitD_one] at hsq
        have hm0 : m = 0 := by nlinarith
        exact ⟨by omega, rfl⟩
      · rcases Nat.even_or_odd i with heven | hodd
        · exact absurd hisq (no_triangular_repdigit_d_one_even hi2 heven)
        · exact absurd hisq (no_triangular_repdigit_d_one_odd hi2 hodd)
    · rintro ⟨hk1, rfl⟩
      obtain rfl : m = 0 := by omega
      rw [polygonalNumber_three_one, Nat.repunit_one, Nat.mul_one]

/-! ### The Case `d = 5` -/

/-- Square-completion reformulation for `d = 5`, even `i = 2r`:
`p^2 = D(5, 2r)` iff `(3p, 2 * 10^r)` solves `x^2 - 10 y^2 = -31`. -/
theorem sq_eq_triangularRepdigitD_five_even_iff (p r : ℕ) :
    (p : ℤ) ^ 2 = (triangularRepdigitD 5 (2 * r) : ℤ) ↔
      Pell.IsGenPellSolution 10 (-31) (3 * p) (2 * 10 ^ r) := by
  have hnine : 9 * (triangularRepdigitD 5 (2 * r) : ℤ) + 40 = 40 * (10 : ℤ) ^ (2 * r) + 9 := by
    exact_mod_cast nine_mul_triangularRepdigitD 5 (2 * r)
  have hpow : (40 : ℤ) * (10 : ℤ) ^ (2 * r) = 10 * (2 * (10 : ℤ) ^ r) ^ 2 := by
    rw [mul_comm 2 r, pow_mul]
    ring
  rw [Pell.isGenPellSolution_iff]
  constructor
  · intro hp
    linear_combination 9 * hp + hnine + hpow
  · intro h
    have h9 : 9 * (p : ℤ) ^ 2 = 9 * (triangularRepdigitD 5 (2 * r) : ℤ) := by
      linear_combination h - hnine - hpow
    omega

/-- Every positive integer solution to `x^2 - 10 y^2 = -31` lies on the orbit of `(3, 2)` or
`(63, 20)` via step `(19, 6)`. -/
theorem genPell_ten_neg31_pos_classification {x y : ℤ} :
    (1 ≤ x ∧ 1 ≤ y ∧ Pell.IsGenPellSolution 10 (-31) x y) ↔
      ∃ n : ℕ, (x = Pell.genPellX 10 19 6 3 2 n ∧ y = Pell.genPellY 10 19 6 3 2 n) ∨
        (x = Pell.genPellX 10 19 6 63 20 n ∧ y = Pell.genPellY 10 19 6 63 20 n) := by
  constructor
  · rintro ⟨hx, hy, hsol⟩
    obtain ⟨x₀, y₀, n, hx₀, hy₀, hsol₀, hbd, hxeq, hyeq⟩ :=
      Pell.exists_minimal_genPell_of_pos_of_neg (d := 10) (u := 19) (v := 6) (C := -31)
        (by decide) (by decide) (by decide) (by decide) hx hy hsol (by decide)
    have hy33 : y₀ ≤ 33 := by nlinarith
    obtain ⟨p, hpS, hx₀p, hy₀p⟩ := genPell_neg_seed_mem (d := 10) (c := 31) (B := 33)
      hx₀ hy₀ hy33 hsol₀ (S := [(3, 2), (63, 20)]) (by decide)
    exact genPell_two_seeds_mem_split hpS hx₀p hy₀p hxeq hyeq
  · exact genPell_two_seeds_mpr (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by rw [Pell.isGenPellSolution_iff]; decide)
      (by decide) (by decide) (by rw [Pell.isGenPellSolution_iff]; decide)

/-- Modular periodicity of period `8` along both orbits `(3, 2)` and `(63, 20)` for
`x^2 - 10 y^2 = -31`: `Y_n ≡ 0 (mod 8)` iff `Y_n ≡ 0 (mod 7)`. -/
theorem genPell_ten_neg31_mod_eight_iff_mod_seven {x₀ y₀ : ℤ}
    (hseed : (x₀ = 3 ∧ y₀ = 2) ∨ (x₀ = 63 ∧ y₀ = 20)) (n : ℕ) :
    Pell.genPellY 10 19 6 x₀ y₀ n ≡ 0 [ZMOD 8] ↔
      Pell.genPellY 10 19 6 x₀ y₀ n ≡ 0 [ZMOD 7] := by
  rcases hseed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact genPellY_modEq_iff (d := 10) (u := 19) (v := 6) (x₀ := 3) (y₀ := 2) (c₁ := 0) (c₂ := 0)
      (m₁ := 8) (m₂ := 7) (M := 56) (P := 8) (by decide) (by decide) (by decide)
      (by decide) (by decide) n
  · exact genPellY_modEq_iff (d := 10) (u := 19) (v := 6) (x₀ := 63) (y₀ := 20)
      (c₁ := 0) (c₂ := 0) (m₁ := 8) (m₂ := 7) (M := 56) (P := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) n

/-- No `D(5, 2r)` with `r ≥ 2` is a perfect square. -/
theorem no_triangular_repdigit_d_five_even_ge_four {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsSquare (triangularRepdigitD 5 (2 * r)) := by
  rintro ⟨p, hp⟩
  have hp_sq : (p : ℤ) ^ 2 = (triangularRepdigitD 5 (2 * r) : ℤ) := by
    exact_mod_cast (by rw [sq, ← hp] : p ^ 2 = triangularRepdigitD 5 (2 * r))
  have hsol := (sq_eq_triangularRepdigitD_five_even_iff p r).mp hp_sq
  have hp1 : 1 ≤ (p : ℤ) := by
    have hD9 : (9 : ℤ) ≤ (triangularRepdigitD 5 (2 * r) : ℤ) := by
      exact_mod_cast nine_le_triangularRepdigitD (by decide) (by omega)
    nlinarith
  have hy1 : 1 ≤ 2 * (10 : ℤ) ^ r := by
    have hpow : (1 : ℤ) ≤ (10 : ℤ) ^ r := by exact_mod_cast Nat.one_le_pow r 10 (by decide)
    omega
  obtain ⟨n, hn⟩ := (genPell_ten_neg31_pos_classification).mp ⟨by omega, hy1, hsol⟩
  have hmod8 : 2 * (10 : ℤ) ^ r ≡ 0 [ZMOD 8] := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Int.modEq_zero_iff_dvd]
    refine ⟨25 * (10 : ℤ) ^ m, ?_⟩
    rw [add_comm, pow_add]
    ring
  have hmod7 : 2 * (10 : ℤ) ^ r ≡ 0 [ZMOD 7] := by
    rcases hn with ⟨-, hyn⟩ | ⟨-, hyn⟩
    · rw [hyn]
      exact (genPell_ten_neg31_mod_eight_iff_mod_seven (Or.inl ⟨rfl, rfl⟩) n).mp (hyn ▸ hmod8)
    · rw [hyn]
      exact (genPell_ten_neg31_mod_eight_iff_mod_seven (Or.inr ⟨rfl, rfl⟩) n).mp (hyn ▸ hmod8)
  have hz : (2 : ZMod 7) * 10 ^ r = 0 := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff (2 * (10 : ℤ) ^ r) 0 7).mpr hmod7
  exact two_mul_ten_pow_mod_seven_ne_zero r hz

/-- For odd `i`, `D(5, i) ≡ 8 (mod 11)`. -/
theorem triangularRepdigitD_five_odd_modEq_eleven {i : ℕ} (hodd : Odd i) :
    triangularRepdigitD 5 i ≡ 8 [MOD 11] := by
  rcases hodd with ⟨k, rfl⟩
  rw [triangularRepdigitD_def]
  have hrep : Nat.repunit 10 (2 * k + 1) ≡ 1 [MOD 11] := Nat.repunit_two_mul_add_one_modEq_one 10 k
  have hmul : 1 + 8 * 5 * Nat.repunit 10 (2 * k + 1) ≡ 1 + 8 * 5 * 1 [MOD 11] :=
    (hrep.mul_left (8 * 5)).add_left 1
  exact hmul.trans (by decide : 1 + 8 * 5 * 1 ≡ 8 [MOD 11])

/-- `8` is not a square in `ZMod 11`. -/
theorem zmod_eleven_sq_ne_eight (x : ZMod 11) : x ^ 2 ≠ 8 :=
  (by decide : ∀ y : ZMod 11, y ^ 2 ≠ 8) x

/-- No `D(5, i)` with odd `i` is a perfect square. -/
theorem no_triangular_repdigit_d_five_odd {i : ℕ} (hodd : Odd i) :
    ¬ IsSquare (triangularRepdigitD 5 i) := by
  rintro ⟨p, hp⟩
  have hsq : p ^ 2 = triangularRepdigitD 5 i := by rw [sq, ← hp]
  have hmod := triangularRepdigitD_five_odd_modEq_eleven hodd
  have hz : (p : ZMod 11) ^ 2 = 8 := by
    have hz' : ((p ^ 2 : ℕ) : ZMod 11) = (8 : ZMod 11) := by
      rw [hsq]
      exact (ZMod.natCast_eq_natCast_iff _ _ 11).mpr hmod
    simpa using hz'
  exact zmod_eleven_sq_ne_eight (p : ZMod 11) hz

/-- Complete classification for digit `d = 5`: `T_10 = 55` is the only triangular repdigit of
`5`s. -/
theorem triangular_repdigit_d_five_iff {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    polygonalNumber 3 k = 5 * Nat.repunit 10 i ↔ k = 10 ∧ i = 2 := by
  rcases k with _ | m
  · exact absurd hk (by decide)
  · constructor
    · intro h
      have hsq := (polygonalNumber_three_eq_mul_repunit_iff_sq (m + 1) 5 i).mp h
      have hisq : IsSquare (triangularRepdigitD 5 i) := ⟨2 * (m + 1) + 1, by rw [← sq, hsq]⟩
      rcases Nat.even_or_odd i with ⟨r, rfl⟩ | hodd
      · have h2r : r + r = 2 * r := by omega
        rw [h2r] at hsq hisq
        rcases eq_or_lt_of_le (by omega : 1 ≤ r) with rfl | hr2
        · have h441 : triangularRepdigitD 5 (2 * 1) = 441 := by
            rw [triangularRepdigitD_def]
            decide
          rw [h441] at hsq
          have hm9 : m = 9 := by nlinarith
          exact ⟨by omega, rfl⟩
        · exact absurd hisq (no_triangular_repdigit_d_five_even_ge_four hr2)
      · exact absurd hisq (no_triangular_repdigit_d_five_odd hodd)
    · rintro ⟨hk10, rfl⟩
      obtain rfl : m = 9 := by omega
      rw [polygonalNumber_three_ten, Nat.repunit_succ', Nat.repunit_one]

/-! ### The Case `d = 6` -/

/-- Square-completion reformulation for `d = 6`, even `i = 2r`:
`p^2 = D(6, 2r)` iff `(4 * 10^r, p)` solves `x^2 - 3 y^2 = 13`. -/
theorem sq_eq_triangularRepdigitD_six_even_iff (p r : ℕ) :
    (p : ℤ) ^ 2 = (triangularRepdigitD 6 (2 * r) : ℤ) ↔
      Pell.IsGenPellSolution 3 13 (4 * 10 ^ r) p := by
  have hnine : 9 * (triangularRepdigitD 6 (2 * r) : ℤ) + 48 = 48 * (10 : ℤ) ^ (2 * r) + 9 := by
    exact_mod_cast nine_mul_triangularRepdigitD 6 (2 * r)
  have h3 : 3 * (triangularRepdigitD 6 (2 * r) : ℤ) + 16 = 16 * (10 : ℤ) ^ (2 * r) + 3 := by
    omega
  have hpow : (16 : ℤ) * (10 : ℤ) ^ (2 * r) = (4 * (10 : ℤ) ^ r) ^ 2 := by
    rw [mul_comm 2 r, pow_mul]
    ring
  rw [Pell.isGenPellSolution_iff]
  constructor
  · intro hp
    linear_combination -3 * hp - h3 + hpow
  · intro h
    have h3p : 3 * (p : ℤ) ^ 2 = 3 * (triangularRepdigitD 6 (2 * r) : ℤ) := by
      linear_combination -h - h3 + hpow
    omega

/-- Counterexample showing `y = p` (rather than `y = 3p`) in `d = 6`, Case A: at `r = 1` and
`p = 23`, `23^2 = D(6, 2) = 529` and `(40, 23)` solves `x^2 - 3 y^2 = 13`, whereas `(40, 69)`
does not. -/
theorem not_isGenPellSolution_three_13_at_twentyThree :
    (23 : ℤ) ^ 2 = (triangularRepdigitD 6 (2 * 1) : ℤ) ∧
      Pell.IsGenPellSolution 3 13 (4 * 10 ^ 1) 23 ∧
      ¬ Pell.IsGenPellSolution 3 13 (4 * 10 ^ 1) (3 * 23) := by
  refine ⟨?_, by rw [Pell.isGenPellSolution_iff]; decide,
    by rw [Pell.isGenPellSolution_iff]; decide⟩
  rw [triangularRepdigitD_def]
  decide

/-- Every positive integer solution to `x^2 - 3 y^2 = 13` lies on the orbit of `(4, 1)` or
`(5, 2)` via step `(2, 1)`. -/
theorem genPell_three_13_pos_classification {x y : ℤ} :
    (1 ≤ x ∧ 1 ≤ y ∧ Pell.IsGenPellSolution 3 13 x y) ↔
      ∃ n : ℕ, (x = Pell.genPellX 3 2 1 4 1 n ∧ y = Pell.genPellY 3 2 1 4 1 n) ∨
        (x = Pell.genPellX 3 2 1 5 2 n ∧ y = Pell.genPellY 3 2 1 5 2 n) := by
  constructor
  · rintro ⟨hx, hy, hsol⟩
    obtain ⟨x₀, y₀, n, hx₀, hy₀, hsol₀, hbd, hxeq, hyeq⟩ :=
      Pell.exists_minimal_genPell_of_pos_of_pos (d := 3) (u := 2) (v := 1) (C := 13)
        (by decide) (by decide) (by decide) (by decide) hx hy hsol (by decide)
    have hy3 : y₀ ≤ 3 := by nlinarith
    obtain ⟨p, hpS, hx₀p, hy₀p⟩ := genPell_pos_seed_mem (d := 3) (c := 13) (B := 3)
      hx₀ hy₀ hy3 hsol₀ (S := [(4, 1), (5, 2)]) (by decide)
    exact genPell_two_seeds_mem_split hpS hx₀p hy₀p hxeq hyeq
  · exact genPell_two_seeds_mpr (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by rw [Pell.isGenPellSolution_iff]; decide)
      (by decide) (by decide) (by rw [Pell.isGenPellSolution_iff]; decide)

/-- Modular periodicity of period `30` along both orbits `(4, 1)` and `(5, 2)` for
`x^2 - 3 y^2 = 13`: `X_n ≡ 0 (mod 50)` iff `X_n ≡ 94 (mod 241)`. -/
theorem genPell_three_13_mod_50_iff_mod_241 {x₀ y₀ : ℤ}
    (hseed : (x₀ = 4 ∧ y₀ = 1) ∨ (x₀ = 5 ∧ y₀ = 2)) (n : ℕ) :
    Pell.genPellX 3 2 1 x₀ y₀ n ≡ 0 [ZMOD 50] ↔
      Pell.genPellX 3 2 1 x₀ y₀ n ≡ 94 [ZMOD 241] := by
  rcases hseed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact genPellX_modEq_iff (d := 3) (u := 2) (v := 1) (x₀ := 4) (y₀ := 1) (c₁ := 0) (c₂ := 94)
      (m₁ := 50) (m₂ := 241) (M := 12050) (P := 30) (by decide) (by decide) (by decide)
      (by decide) (by decide) n
  · exact genPellX_modEq_iff (d := 3) (u := 2) (v := 1) (x₀ := 5) (y₀ := 2) (c₁ := 0) (c₂ := 94)
      (m₁ := 50) (m₂ := 241) (M := 12050) (P := 30) (by decide) (by decide) (by decide)
      (by decide) (by decide) n

/-- For every positive integer `r`, `10^r ≠ 144` in `ZMod 241`. -/
theorem ten_pow_mod_241_ne_144 (r : ℕ) (hr : 1 ≤ r) : (10 : ZMod 241) ^ r ≠ 144 := by
  rcases r with _ | m
  · exact absurd hr (by decide)
  · have hpow30 : (10 : ZMod 241) ^ 30 = 1 := by decide
    have hred : (10 : ZMod 241) ^ (m + 1) = (10 : ZMod 241) ^ ((m + 1) % 30) := by
      conv_lhs => rw [← Nat.div_add_mod (m + 1) 30, pow_add, pow_mul, hpow30, one_pow, one_mul]
    rw [hred]
    have hfin : ∀ k : Fin 30, (10 : ZMod 241) ^ k.val ≠ 144 := by decide
    exact hfin ⟨(m + 1) % 30, Nat.mod_lt (m + 1) (by decide)⟩

/-- No `D(6, 2r)` with `r ≥ 2` is a perfect square. -/
theorem no_triangular_repdigit_d_six_even_ge_four {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsSquare (triangularRepdigitD 6 (2 * r)) := by
  rintro ⟨p, hp⟩
  have hp_sq : (p : ℤ) ^ 2 = (triangularRepdigitD 6 (2 * r) : ℤ) := by
    exact_mod_cast (by rw [sq, ← hp] : p ^ 2 = triangularRepdigitD 6 (2 * r))
  have hsol := (sq_eq_triangularRepdigitD_six_even_iff p r).mp hp_sq
  have hp1 : 1 ≤ (p : ℤ) := by
    have hD9 : (9 : ℤ) ≤ (triangularRepdigitD 6 (2 * r) : ℤ) := by
      exact_mod_cast nine_le_triangularRepdigitD (by decide) (by omega)
    nlinarith
  have hx1 : 1 ≤ 4 * (10 : ℤ) ^ r := by
    have hpow : (1 : ℤ) ≤ (10 : ℤ) ^ r := by exact_mod_cast Nat.one_le_pow r 10 (by decide)
    omega
  obtain ⟨n, hn⟩ := (genPell_three_13_pos_classification).mp ⟨hx1, hp1, hsol⟩
  have hmod50 : 4 * (10 : ℤ) ^ r ≡ 0 [ZMOD 50] := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Int.modEq_zero_iff_dvd]
    refine ⟨8 * (10 : ℤ) ^ m, ?_⟩
    rw [add_comm, pow_add]
    ring
  have hmod241 : 4 * (10 : ℤ) ^ r ≡ 94 [ZMOD 241] := by
    rcases hn with ⟨hxn, -⟩ | ⟨hxn, -⟩
    · rw [hxn]
      exact (genPell_three_13_mod_50_iff_mod_241 (Or.inl ⟨rfl, rfl⟩) n).mp (hxn ▸ hmod50)
    · rw [hxn]
      exact (genPell_three_13_mod_50_iff_mod_241 (Or.inr ⟨rfl, rfl⟩) n).mp (hxn ▸ hmod50)
  have hz : (4 : ZMod 241) * (10 : ZMod 241) ^ r = 94 := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff (4 * (10 : ℤ) ^ r) 94 241).mpr hmod241
  have hinv : (181 : ZMod 241) * 4 = 1 := by decide
  have hmul : (181 : ZMod 241) * 94 = 144 := by decide
  have hz144 : (10 : ZMod 241) ^ r = 144 := by
    calc
      (10 : ZMod 241) ^ r = ((181 : ZMod 241) * 4) * (10 : ZMod 241) ^ r := by
        rw [hinv, one_mul]
      _ = 181 * ((4 : ZMod 241) * (10 : ZMod 241) ^ r) := by rw [mul_assoc]
      _ = 181 * 94 := by rw [hz]
      _ = 144 := hmul
  exact ten_pow_mod_241_ne_144 r (by omega) hz144

/-- Square-completion reformulation for `d = 6`, odd `i = 2r + 1`:
`p^2 = D(6, 2r + 1)` iff `(3p, 4 * 10^r)` solves `x^2 - 30 y^2 = -39`. -/
theorem sq_eq_triangularRepdigitD_six_odd_iff (p r : ℕ) :
    (p : ℤ) ^ 2 = (triangularRepdigitD 6 (2 * r + 1) : ℤ) ↔
      Pell.IsGenPellSolution 30 (-39) (3 * p) (4 * 10 ^ r) := by
  have hnine :
      9 * (triangularRepdigitD 6 (2 * r + 1) : ℤ) + 48 = 48 * (10 : ℤ) ^ (2 * r + 1) + 9 := by
    exact_mod_cast nine_mul_triangularRepdigitD 6 (2 * r + 1)
  have hpow : (48 : ℤ) * (10 : ℤ) ^ (2 * r + 1) = 30 * (4 * (10 : ℤ) ^ r) ^ 2 := by
    rw [pow_add, pow_one, mul_comm 2 r, pow_mul]
    ring
  rw [Pell.isGenPellSolution_iff]
  constructor
  · intro hp
    linear_combination 9 * hp + hnine + hpow
  · intro h
    have h9 : 9 * (p : ℤ) ^ 2 = 9 * (triangularRepdigitD 6 (2 * r + 1) : ℤ) := by
      linear_combination h - hnine - hpow
    omega

/-- Every positive integer solution to `x^2 - 30 y^2 = -39` lies on the orbit of `(9, 2)` or
`(21, 4)` via step `(11, 2)`. -/
theorem genPell_thirty_neg39_pos_classification {x y : ℤ} :
    (1 ≤ x ∧ 1 ≤ y ∧ Pell.IsGenPellSolution 30 (-39) x y) ↔
      ∃ n : ℕ, (x = Pell.genPellX 30 11 2 9 2 n ∧ y = Pell.genPellY 30 11 2 9 2 n) ∨
        (x = Pell.genPellX 30 11 2 21 4 n ∧ y = Pell.genPellY 30 11 2 21 4 n) := by
  constructor
  · rintro ⟨hx, hy, hsol⟩
    obtain ⟨x₀, y₀, n, hx₀, hy₀, hsol₀, hbd, hxeq, hyeq⟩ :=
      Pell.exists_minimal_genPell_of_pos_of_neg (d := 30) (u := 11) (v := 2) (C := -39)
        (by decide) (by decide) (by decide) (by decide) hx hy hsol (by decide)
    have hy12 : y₀ ≤ 12 := by nlinarith
    obtain ⟨p, hpS, hx₀p, hy₀p⟩ := genPell_neg_seed_mem (d := 30) (c := 39) (B := 12)
      hx₀ hy₀ hy12 hsol₀ (S := [(9, 2), (21, 4)]) (by decide)
    exact genPell_two_seeds_mem_split hpS hx₀p hy₀p hxeq hyeq
  · exact genPell_two_seeds_mpr (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by rw [Pell.isGenPellSolution_iff]; decide)
      (by decide) (by decide) (by rw [Pell.isGenPellSolution_iff]; decide)

/-- Modular periodicity of period `32` along both orbits `(9, 2)` and `(21, 4)` for
`x^2 - 30 y^2 = -39`: `Y_n ≡ 0 (mod 64)` implies `Y_n ≡ 3 (mod 31)`. -/
theorem genPell_thirty_neg39_mod_31_of_mod_64 {x₀ y₀ : ℤ}
    (hseed : (x₀ = 9 ∧ y₀ = 2) ∨ (x₀ = 21 ∧ y₀ = 4)) (n : ℕ) :
    Pell.genPellY 30 11 2 x₀ y₀ n ≡ 0 [ZMOD 64] →
      Pell.genPellY 30 11 2 x₀ y₀ n ≡ 3 [ZMOD 31] := by
  rcases hseed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact genPellY_modEq_imp (d := 30) (u := 11) (v := 2) (x₀ := 9) (y₀ := 2) (c₁ := 0) (c₂ := 3)
      (m₁ := 64) (m₂ := 31) (M := 1984) (P := 32) (by decide) (by decide) (by decide)
      (by decide) (by decide) n
  · exact genPellY_modEq_imp (d := 30) (u := 11) (v := 2) (x₀ := 21) (y₀ := 4)
      (c₁ := 0) (c₂ := 3) (m₁ := 64) (m₂ := 31) (M := 1984) (P := 32)
      (by decide) (by decide) (by decide) (by decide) (by decide) n

/-- Converse counterexample for `d = 6`, Case B: on the `(21, 4)` orbit of `x^2 - 30 y^2 = -39`,
`Y_3 = 41450` satisfies `Y_3 ≡ 3 (mod 31)` while `Y_3 ≡ 42 ≢ 0 (mod 64)`. -/
theorem genPell_thirty_neg39_mod_31_not_mod_64_at_three :
    Pell.genPellY 30 11 2 21 4 3 ≡ 3 [ZMOD 31] ∧
      ¬ (Pell.genPellY 30 11 2 21 4 3 ≡ 0 [ZMOD 64]) := by
  have hy3 : Pell.genPellY 30 11 2 21 4 3 = 41450 := by
    norm_num [Pell.genPellY_succ, Pell.genPellX_succ]
  rw [hy3]
  exact ⟨by decide, by decide⟩

/-- For every positive integer `r`, `10^r ≠ 24` in `ZMod 31`. -/
theorem ten_pow_mod_31_ne_24 (r : ℕ) (hr : 1 ≤ r) : (10 : ZMod 31) ^ r ≠ 24 := by
  rcases r with _ | m
  · exact absurd hr (by decide)
  · have hpow15 : (10 : ZMod 31) ^ 15 = 1 := by decide
    have hred : (10 : ZMod 31) ^ (m + 1) = (10 : ZMod 31) ^ ((m + 1) % 15) := by
      conv_lhs => rw [← Nat.div_add_mod (m + 1) 15, pow_add, pow_mul, hpow15, one_pow, one_mul]
    rw [hred]
    have hfin : ∀ k : Fin 15, (10 : ZMod 31) ^ k.val ≠ 24 := by decide
    exact hfin ⟨(m + 1) % 15, Nat.mod_lt (m + 1) (by decide)⟩

/-- Along both orbits `(9, 2)` and `(21, 4)` of `x^2 - 30 y^2 = -39`, `Y_3 > 4000`. -/
theorem genPell_thirty_neg39_y_three_gt_4000 {x₀ y₀ : ℤ}
    (hseed : (x₀ = 9 ∧ y₀ = 2) ∨ (x₀ = 21 ∧ y₀ = 4)) :
    4000 < Pell.genPellY 30 11 2 x₀ y₀ 3 := by
  rcases hseed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · norm_num [Pell.genPellY_succ, Pell.genPellX_succ]

private lemma genPell_thirty_neg39_small_ne {x₀ y₀ y : ℤ}
    (hseed : (x₀ = 9 ∧ y₀ = 2) ∨ (x₀ = 21 ∧ y₀ = 4)) (hx₀ : 1 ≤ x₀) (hy₀ : 1 ≤ y₀)
    (hy_range : y = 400 ∨ y = 4000) (n : ℕ) :
    y ≠ Pell.genPellY 30 11 2 x₀ y₀ n := by
  intro heq
  rcases n with _ | _ | _ | k
  · rcases hseed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [Pell.genPellY_zero] at heq; omega
  · rcases hseed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · norm_num [Pell.genPellY_succ, Pell.genPellX_succ] at heq; omega
  · rcases hseed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · norm_num [Pell.genPellY_succ, Pell.genPellX_succ] at heq; omega
  · have hmono : StrictMono (Pell.genPellY 30 11 2 x₀ y₀) :=
      Pell.genPellY_strictMono (by decide) (by decide) (by decide) hx₀ hy₀
    have hle : Pell.genPellY 30 11 2 x₀ y₀ 3 ≤ Pell.genPellY 30 11 2 x₀ y₀ (k + 1 + 1 + 1) :=
      hmono.monotone (by omega)
    rw [← heq] at hle
    have hgt := genPell_thirty_neg39_y_three_gt_4000 hseed
    omega

/-- No `D(6, 2r + 1)` with `r ≥ 2` is a perfect square. -/
theorem no_triangular_repdigit_d_six_odd_ge_five {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsSquare (triangularRepdigitD 6 (2 * r + 1)) := by
  rintro ⟨p, hp⟩
  have hp_sq : (p : ℤ) ^ 2 = (triangularRepdigitD 6 (2 * r + 1) : ℤ) := by
    exact_mod_cast (by rw [sq, ← hp] : p ^ 2 = triangularRepdigitD 6 (2 * r + 1))
  have hsol := (sq_eq_triangularRepdigitD_six_odd_iff p r).mp hp_sq
  have hp1 : 1 ≤ (p : ℤ) := by
    have hD9 : (9 : ℤ) ≤ (triangularRepdigitD 6 (2 * r + 1) : ℤ) := by
      exact_mod_cast nine_le_triangularRepdigitD (by decide) (by omega)
    nlinarith
  have hy1 : 1 ≤ 4 * (10 : ℤ) ^ r := by
    have hpow : (1 : ℤ) ≤ (10 : ℤ) ^ r := by exact_mod_cast Nat.one_le_pow r 10 (by decide)
    omega
  obtain ⟨n, hn⟩ := (genPell_thirty_neg39_pos_classification).mp ⟨by omega, hy1, hsol⟩
  rcases lt_or_ge r 4 with hr4 | hr4
  · have hy_range : 4 * (10 : ℤ) ^ r = 400 ∨ 4 * (10 : ℤ) ^ r = 4000 := by
      interval_cases r <;> simp
    rcases hn with ⟨-, hyn⟩ | ⟨-, hyn⟩
    · exact genPell_thirty_neg39_small_ne (Or.inl ⟨rfl, rfl⟩)
        (by decide) (by decide) hy_range n hyn
    · exact genPell_thirty_neg39_small_ne (Or.inr ⟨rfl, rfl⟩)
        (by decide) (by decide) hy_range n hyn
  · have hmod64 : 4 * (10 : ℤ) ^ r ≡ 0 [ZMOD 64] := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr4
      rw [Int.modEq_zero_iff_dvd]
      refine ⟨625 * (10 : ℤ) ^ m, ?_⟩
      rw [add_comm, pow_add]
      ring
    have hmod31 : 4 * (10 : ℤ) ^ r ≡ 3 [ZMOD 31] := by
      rcases hn with ⟨-, hyn⟩ | ⟨-, hyn⟩
      · rw [hyn]
        exact genPell_thirty_neg39_mod_31_of_mod_64 (Or.inl ⟨rfl, rfl⟩) n (hyn ▸ hmod64)
      · rw [hyn]
        exact genPell_thirty_neg39_mod_31_of_mod_64 (Or.inr ⟨rfl, rfl⟩) n (hyn ▸ hmod64)
    have hz : (4 : ZMod 31) * (10 : ZMod 31) ^ r = 3 := by
      exact_mod_cast (ZMod.intCast_eq_intCast_iff (4 * (10 : ℤ) ^ r) 3 31).mpr hmod31
    have hinv : (8 : ZMod 31) * 4 = 1 := by decide
    have hmul : (8 : ZMod 31) * 3 = 24 := by decide
    have hz24 : (10 : ZMod 31) ^ r = 24 := by
      calc
        (10 : ZMod 31) ^ r = ((8 : ZMod 31) * 4) * (10 : ZMod 31) ^ r := by
          rw [hinv, one_mul]
        _ = 8 * ((4 : ZMod 31) * (10 : ZMod 31) ^ r) := by rw [mul_assoc]
        _ = 8 * 3 := by rw [hz]
        _ = 24 := hmul
    exact ten_pow_mod_31_ne_24 r (by omega) hz24

/-- Complete classification for digit `d = 6`: `T_3 = 6`, `T_11 = 66`, and `T_36 = 666` are the
only triangular repdigits of `6`s. -/
theorem triangular_repdigit_d_six_iff {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    polygonalNumber 3 k = 6 * Nat.repunit 10 i ↔
      (k = 3 ∧ i = 1) ∨ (k = 11 ∧ i = 2) ∨ (k = 36 ∧ i = 3) := by
  rcases k with _ | m
  · exact absurd hk (by decide)
  · constructor
    · intro h
      have hsq := (polygonalNumber_three_eq_mul_repunit_iff_sq (m + 1) 6 i).mp h
      have hisq : IsSquare (triangularRepdigitD 6 i) := ⟨2 * (m + 1) + 1, by rw [← sq, hsq]⟩
      rcases Nat.even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have h2r : r + r = 2 * r := by omega
        rw [h2r] at hsq hisq
        rcases eq_or_lt_of_le (by omega : 1 ≤ r) with rfl | hr2
        · have h529 : triangularRepdigitD 6 (2 * 1) = 529 := by
            rw [triangularRepdigitD_def]
            decide
          rw [h529] at hsq
          have hm10 : m = 10 := by nlinarith
          exact Or.inr (Or.inl ⟨by omega, rfl⟩)
        · exact absurd hisq (no_triangular_repdigit_d_six_even_ge_four hr2)
      · rcases lt_or_ge r 2 with hr2 | hr2
        · interval_cases r
          · rw [Nat.mul_zero, Nat.zero_add, triangularRepdigitD_one] at hsq
            have hm2 : m = 2 := by nlinarith
            exact Or.inl ⟨by omega, rfl⟩
          · have h5329 : triangularRepdigitD 6 (2 * 1 + 1) = 5329 := by
              rw [triangularRepdigitD_def]
              decide
            rw [h5329] at hsq
            have hm35 : m = 35 := by nlinarith
            exact Or.inr (Or.inr ⟨by omega, rfl⟩)
        · exact absurd hisq (no_triangular_repdigit_d_six_odd_ge_five hr2)
    · rintro (⟨hk3, rfl⟩ | ⟨hk11, rfl⟩ | ⟨hk36, rfl⟩)
      · obtain rfl : m = 2 := by omega
        rw [polygonalNumber_three_three, Nat.repunit_one]
      · obtain rfl : m = 10 := by omega
        rw [polygonalNumber_three_eleven, Nat.repunit_succ', Nat.repunit_one]
      · obtain rfl : m = 35 := by omega
        rw [polygonalNumber_three_thirtySix, Nat.repunit_succ', Nat.repunit_succ',
          Nat.repunit_one]

end Papers.arxiv_2407_21487
