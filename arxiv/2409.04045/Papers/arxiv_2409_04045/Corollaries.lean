module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bence Csajbók, "Extending a result of
   Carlitz and McConnel to polynomials which are not permutations", arXiv:2409.04045 (v1),
   https://arxiv.org/abs/2409.04045v1. Original paper copyright (c) 2024 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/
public import Papers.arxiv_2409_04045.MainTheorems
public import Papers.arxiv_2409_04045.Prelims

/-!
# Permutation Corollaries, Sziklai's Conjecture, and Extension of Yip's Theorem

This module formalizes the corollaries of Section 2 (`\label{cor1}`, `\label{conj}`, `\label{cor2}`)
and the additive special case in Section 1 (`\label{res3}`) of Bence Csajbók, *"Extending a result
of Carlitz and McConnel to polynomials which are not permutations"* (`arXiv:2409.04045v1`,
`main.tex`), together with concrete finite-field non-vacuity and
sharpness witnesses.

Let $F$ be a finite field of cardinality $q = |F|$ and characteristic $p = \mathrm{char}(F)$, and
let $D_f$ denote `FiniteField.directionSet f`:
1. **Half-cardinality ratio permutation criterion (`\label{cor1}`)**: any non-constant function
   $f : F \to F$ with $|D_f^{-1} D_f| \le (q + 1) / 2$ permutes $F$.
2. **Sziklai's Conjecture (`\label{conj}`)**: for any divisor $d > 1$ of $q - 1$, if
   $D_f \subseteq M_d \cup \{0\}$, then $f(x) = a x^{p^k} + b$ (and as an exact identity
   $f = a X^{p^k} + b$ in $F[X]$ with $p^k < q$ whenever $\deg f < q$).
3. **McGuire--Göloğlu additive direction theorem (`\label{res3}`)**: for odd $q$, any additive
   function $f : F \to F$ with $D_f \subseteq M_2 \cup \{0\}$ has the form $f(x) = a x^{p^k}$.
4. **Unconditional extension of Yip's rigidity theorem (`\label{cor2}`)**: any function
   $f : F \to F$ (not assumed to be a permutation) with $|D_f^{-1} D_f D_f^{-1}| \le (q + 1) / 2$
   has the form $f(x) = a x^{p^k} + b$.
5. **Intended-domain witnesses**: sharpness of `\label{main}` for $X^2 \in \mathbb{F}_5[X]$,
   non-vacuity of `\label{main2}` for $X^4 \in \mathbb{F}_{16}[X]$, and odd-index
   even-characteristic non-vacuity of `\label{conj}` on $\mathbb{F}_{16}$ with $d = 3$.

## Main declarations

* `Papers.arxiv_2409_04045.bijective_of_ncard_directionSet_ratio_le_half`,
  `Papers.arxiv_2409_04045.isPermutation_of_ncard_directionSet_ratio_le_half`:
  bijectivity and `Polynomial.IsPermutation` for non-constant functions/polynomials satisfying
  `|(D_f)⁻¹ D_f| ≤ (Nat.card F + 1) / 2`.
* `Papers.arxiv_2409_04045.sziklai_conjecture`,
  `Papers.arxiv_2409_04045.sziklai_conjecture_poly`:
  resolution of Sziklai's Conjecture for functions and reduced polynomials with
  `D_f ⊆ insert 0 (powSet F d)`.
* `Papers.arxiv_2409_04045.mcguire_gologlu`:
  McGuire--Göloğlu theorem for additive functions over odd-order finite fields with
  `D_f ⊆ insert 0 (powSet F 2)`.
* `Papers.arxiv_2409_04045.exists_mul_pow_char_add_const_of_ncard_triple_ratio_le_half`,
  `Papers.arxiv_2409_04045.exists_poly_eq_mul_X_pow_char_add_C_of_ncard_triple_ratio_le_half`:
  extension of Yip's theorem removing the permutation hypothesis when
  `|(D_f)⁻¹ D_f (D_f)⁻¹| ≤ (Nat.card F + 1) / 2`.
* `Papers.arxiv_2409_04045.witness_main_theorem_quad_zmod_five`,
  `Papers.arxiv_2409_04045.witness_main2_frobenius_galoisField_two_four`,
  `Papers.arxiv_2409_04045.witness_sziklai_odd_index_galoisField_two_four`:
  concrete non-vacuity and sharpness witnesses over `ZMod 5` and `GaloisField 2 4`.

## Source correspondence

* `main.tex` (`arXiv:2409.04045v1`):
  * `\label{res3}` (`Section 1`, lines 151–154):
    `Papers.arxiv_2409_04045.mcguire_gologlu`.
  * `\label{cor1}` (`Section 2`, lines 225–234):
    `Papers.arxiv_2409_04045.bijective_of_ncard_directionSet_ratio_le_half`,
    `Papers.arxiv_2409_04045.isPermutation_of_ncard_directionSet_ratio_le_half`.
  * `\label{conj}` (`Section 2`, lines 238–244):
    `Papers.arxiv_2409_04045.sziklai_conjecture`,
    `Papers.arxiv_2409_04045.sziklai_conjecture_poly`,
    `Papers.arxiv_2409_04045.witness_sziklai_odd_index_galoisField_two_four`.
  * `\label{cor2}` (`Section 2`, lines 248–254):
    `Papers.arxiv_2409_04045.exists_mul_pow_char_add_const_of_ncard_triple_ratio_le_half`,
    `Papers.arxiv_2409_04045.exists_poly_eq_mul_X_pow_char_add_C_of_ncard_triple_ratio_le_half`.
  * Sharpness / non-vacuity witnesses for `\label{main}` and `\label{main2}`:
    `Papers.arxiv_2409_04045.witness_main_theorem_quad_zmod_five`,
    `Papers.arxiv_2409_04045.witness_main2_frobenius_galoisField_two_four`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2409_04045

/-! ### 1. Half-Cardinality Direction-Ratio Permutation Criterion -/

section HalfCardPermutation

/-- Over a finite field `F`, if `f : F → F` is non-constant (`∃ x y, f x ≠ f y`) and its direction
set `D = FiniteField.directionSet f` satisfies
`(FiniteField.nonzeroInvSet D * D).ncard ≤ (Nat.card F + 1) / 2`, then `f` is bijective. -/
theorem bijective_of_ncard_directionSet_ratio_le_half
    {F : Type*} [Field F] [Finite F] {f : F → F}
    (hnc : ∃ x y : F, f x ≠ f y)
    (hle :
      (FiniteField.nonzeroInvSet (FiniteField.directionSet f) *
        FiniteField.directionSet f).ncard ≤ (Nat.card F + 1) / 2) :
    Function.Bijective f := by
  obtain ⟨x, y, hfx⟩ := hnc
  have hxy : x ≠ y := fun h ↦ hfx (congrArg f h)
  have hd_mem : (f x - f y) / (x - y) ∈ FiniteField.directionSet f :=
    FiniteField.mem_directionSet.mpr ⟨x, y, hxy, rfl⟩
  have hd_ne : (f x - f y) / (x - y) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hfx) (sub_ne_zero.mpr hxy)
  have hD_le : (FiniteField.directionSet f).ncard ≤ (Nat.card F + 1) / 2 :=
    (FiniteField.ncard_le_ncard_nonzeroInvSet_mul ⟨_, hd_mem, hd_ne⟩).trans hle
  obtain ⟨P, b, _, hPdeg, hfP⟩ := bbbssz_ball_affine_poly hD_le
  let Q : Polynomial F := P + Polynomial.C b
  have hQ_eval : (fun z : F ↦ Q.eval z) = f := by
    ext z
    simp [Q, hfP z]
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hQ_deg_p : Q.natDegree ≤ Nat.card F / ringChar F :=
    (Polynomial.natDegree_add_le P (Polynomial.C b)).trans
      (by simpa [Polynomial.natDegree_C] using hPdeg)
  have hQ_deg_half : Q.natDegree ≤ Nat.card F / 2 :=
    hQ_deg_p.trans (Nat.div_le_div_left hp.two_le Nat.two_pos)
  have hQ_pos : 0 < Q.natDegree := by
    by_contra h0
    have hdeg0 : Q.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    let c := Q.coeff 0
    have hQC : Q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have heqx : f x = c := (congrFun hQ_eval x).symm.trans (by rw [hQC, Polynomial.eval_C])
    have heqy : f y = c := (congrFun hQ_eval y).symm.trans (by rw [hQC, Polynomial.eval_C])
    exact hfx (heqx.trans heqy.symm)
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hbijQ : Function.Bijective (fun z : F ↦ Q.eval z) :=
    bijective_eval_of_ncard_directionSet_ratio_lt rfl hQ_pos (by omega)
      (by rw [hQ_eval]; omega)
  rwa [hQ_eval] at hbijQ

/-- Polynomial form of
`Papers.arxiv_2409_04045.bijective_of_ncard_directionSet_ratio_le_half`: over a finite
field `F`, any polynomial `f : Polynomial F` taking at least two distinct values on `F` and
satisfying `(nonzeroInvSet D * D).ncard ≤ (Nat.card F + 1) / 2` for
`D = directionSet (fun x ↦ f.eval x)` is a permutation polynomial. -/
theorem isPermutation_of_ncard_directionSet_ratio_le_half
    {F : Type*} [Field F] [Finite F] {f : Polynomial F}
    (hnc : ∃ x y : F, f.eval x ≠ f.eval y)
    (hle :
      (FiniteField.nonzeroInvSet (FiniteField.directionSet (fun x ↦ f.eval x)) *
        FiniteField.directionSet (fun x ↦ f.eval x)).ncard ≤ (Nat.card F + 1) / 2) :
    f.IsPermutation :=
  Polynomial.isPermutation_iff.mpr (bijective_of_ncard_directionSet_ratio_le_half hnc hle)

end HalfCardPermutation

/-! ### 2. Sziklai's Conjecture and McGuire--Göloğlu Theorem -/

section SziklaiAndMcGuireGologlu

private lemma exists_poly_eq_C_mul_X_pow_char_add_C
    {F : Type*} [Field F] [Finite F] {f : Polynomial F}
    (hdeg : f.natDegree < Nat.card F)
    (hf : ∃ (k : ℕ) (a b : F), ∀ x : F, f.eval x = a * x ^ (ringChar F ^ k) + b) :
    ∃ (k : ℕ) (a b : F),
      ringChar F ^ k < Nat.card F ∧
        f = Polynomial.C a * Polynomial.X ^ (ringChar F ^ k) + Polynomial.C b := by
  classical
  obtain ⟨k, a, b, hfeval⟩ := hf
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩
  let _ := ZMod.algebra F p
  let _ := Fintype.ofFinite F
  set n := Module.finrank (ZMod p) F
  have hn_pos : 0 < n := Module.finrank_pos
  have hcard : Nat.card F = p ^ n := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
  have hx_pn : ∀ x : F, x ^ (p ^ n) = x := fun x ↦ by
    rw [← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hpow_period : ∀ (q r : ℕ) (x : F), x ^ (p ^ (r + n * q)) = x ^ (p ^ r) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro r x
      have hexp : r + n * (q + 1) = (r + n * q) + n := by
        rw [Nat.mul_succ, Nat.add_assoc]
      rw [hexp, pow_add, mul_comm, pow_mul, hx_pn, ih]
  let k' := k % n
  have hk'_lt : k' < n := Nat.mod_lt k hn_pos
  have hpk'_lt : p ^ k' < Nat.card F := by
    rw [hcard]
    exact Nat.pow_lt_pow_right hp.one_lt hk'_lt
  have hpow_mod : ∀ x : F, x ^ (p ^ k) = x ^ (p ^ k') := fun x ↦ by
    conv_lhs => rw [← Nat.mod_add_div k n]
    exact hpow_period (k / n) k' x
  let P : Polynomial F := Polynomial.C a * Polynomial.X ^ (p ^ k') + Polynomial.C b
  have hP_deg : P.natDegree < Nat.card F := by
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_X_pow_le a (p ^ k')).trans_lt hpk'_lt
    · rw [Polynomial.natDegree_C]
      exact Nat.card_pos
  have hP_eval : ∀ x : F, P.eval x = f.eval x := fun x ↦ by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← hpow_mod x, hfeval x]
  have hfP : f = P :=
    (existsUnique_poly_natDegree_lt_eval_eq (fun x ↦ f.eval x)).unique
      ⟨hdeg, fun _ ↦ rfl⟩ ⟨hP_deg, hP_eval⟩
  exact ⟨k', a, b, hpk'_lt, hfP⟩

/-- **Sziklai's Conjecture**: over a finite field `F` of characteristic `p = ringChar F`, if
`1 < d` divides `Nat.card F - 1` and `f : F → F` satisfies
`FiniteField.directionSet f ⊆ insert 0 (FiniteField.powSet F d)`, then
`f x = a * x ^ (p ^ k) + b` for some `k : ℕ` and `a, b : F`. -/
theorem sziklai_conjecture
    {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd1 : 1 < d) (hdvd : d ∣ Nat.card F - 1) {f : F → F}
    (hsub : FiniteField.directionSet f ⊆ insert 0 (FiniteField.powSet F d)) :
    ∃ (k : ℕ) (a b : F), ∀ x : F, f x = a * x ^ (ringChar F ^ k) + b := by
  have hprod_sub :
      FiniteField.nonzeroInvSet (FiniteField.directionSet f) * FiniteField.directionSet f ⊆
        insert 0 (FiniteField.powSet F d) := by
    calc FiniteField.nonzeroInvSet (FiniteField.directionSet f) * FiniteField.directionSet f
        ⊆ FiniteField.nonzeroInvSet (insert 0 (FiniteField.powSet F d)) *
            insert 0 (FiniteField.powSet F d) :=
          Set.mul_subset_mul (FiniteField.nonzeroInvSet_mono hsub) hsub
      _ = insert 0 (FiniteField.powSet F d) :=
          FiniteField.nonzeroInvSet_insert_zero_powSet_mul F d
  have hprod_le :
      (FiniteField.nonzeroInvSet (FiniteField.directionSet f) *
        FiniteField.directionSet f).ncard ≤ (Nat.card F + 1) / 2 := by
    have hle1 :
        (FiniteField.nonzeroInvSet (FiniteField.directionSet f) *
          FiniteField.directionSet f).ncard ≤ (insert 0 (FiniteField.powSet F d)).ncard :=
      Set.ncard_le_ncard hprod_sub (Set.toFinite _)
    have hle2 := FiniteField.ncard_insert_zero_powSet_le hd1 hdvd
    omega
  by_cases hnc : ∃ x y : F, f x ≠ f y
  · have hbij : Function.Bijective f :=
      bijective_of_ncard_directionSet_ratio_le_half hnc hprod_le
    have h0_notMem : (0 : F) ∉ FiniteField.directionSet f := by
      rw [FiniteField.notMem_directionSet_iff_injective]
      simpa only [zero_mul, sub_zero] using hbij.1
    have hsub_pow : FiniteField.directionSet f ⊆ FiniteField.powSet F d := fun z hz ↦ by
      rcases hsub hz with rfl | hz_pow
      · exact absurd hz h0_notMem
      · exact hz_pow
    obtain ⟨k, b, a, hf⟩ := carlitz_mcconnel hd1 hdvd hsub_pow
    exact ⟨k, a, b, fun x ↦ by rw [hf x, add_comm]⟩
  · push Not at hnc
    exact ⟨0, 0, f 0, fun x ↦ by rw [hnc x 0, zero_mul, zero_add]⟩

/-- Reduced-polynomial form of **Sziklai's Conjecture**: over a finite field `F` of characteristic
`p = ringChar F`, if `1 < d` divides `Nat.card F - 1` and `f : Polynomial F` has degree
`f.natDegree < Nat.card F` with
`FiniteField.directionSet (fun x ↦ f.eval x) ⊆ insert 0 (FiniteField.powSet F d)`, then
`f = C a * X ^ (p ^ k) + C b` in `Polynomial F` for some `k : ℕ` with `p ^ k < Nat.card F` and
`a, b : F`. -/
theorem sziklai_conjecture_poly
    {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd1 : 1 < d) (hdvd : d ∣ Nat.card F - 1) {f : Polynomial F}
    (hdeg : f.natDegree < Nat.card F)
    (hsub : FiniteField.directionSet (fun x ↦ f.eval x) ⊆ insert 0 (FiniteField.powSet F d)) :
    ∃ (k : ℕ) (a b : F),
      ringChar F ^ k < Nat.card F ∧
        f = Polynomial.C a * Polynomial.X ^ (ringChar F ^ k) + Polynomial.C b :=
  exists_poly_eq_C_mul_X_pow_char_add_C hdeg (sziklai_conjecture hd1 hdvd hsub)

/-- **McGuire and Göloğlu (2014) Additive Direction Theorem**: over a finite field `F` of odd
cardinality `Nat.card F` and characteristic `p = ringChar F`, any additive function `f : F → F`
satisfying `FiniteField.directionSet f ⊆ insert 0 (FiniteField.powSet F 2)` has the form
`f x = a * x ^ (p ^ k)` for some `k : ℕ` and `a : F`. -/
theorem mcguire_gologlu
    {F : Type*} [Field F] [Finite F]
    (hodd : Odd (Nat.card F)) {f : F → F}
    (hadd : IsAdditiveFun f)
    (hsub : FiniteField.directionSet f ⊆ insert 0 (FiniteField.powSet F 2)) :
    ∃ (k : ℕ) (a : F), ∀ x : F, f x = a * x ^ (ringChar F ^ k) := by
  obtain ⟨m, hm⟩ := hodd
  have hdvd : 2 ∣ Nat.card F - 1 := ⟨m, by rw [hm, Nat.add_sub_cancel]⟩
  obtain ⟨k, a, b, hf⟩ := sziklai_conjecture (by decide : 1 < 2) hdvd hsub
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hb : b = 0 := by
    have h0 := hf 0
    rw [hadd.map_zero, zero_pow (pow_ne_zero k hp.ne_zero), mul_zero, zero_add] at h0
    exact h0.symm
  exact ⟨k, a, fun x ↦ by rw [hf x, hb, add_zero]⟩

end SziklaiAndMcGuireGologlu

/-! ### 3. Extension of Yip's Rigidity Theorem Without Permutation Hypothesis -/

section ExtendingYip

/-- Over a finite field `F` of characteristic `p = ringChar F`, if a function `f : F → F` (not
assumed to be bijective) has direction set `D = FiniteField.directionSet f` satisfying
`(nonzeroInvSet D * D * nonzeroInvSet D).ncard ≤ (Nat.card F + 1) / 2`, then
`f x = a * x ^ (p ^ k) + b` for some `k : ℕ` and `a, b : F`. -/
theorem exists_mul_pow_char_add_const_of_ncard_triple_ratio_le_half
    {F : Type*} [Field F] [Finite F] {f : F → F}
    (hle :
      (FiniteField.nonzeroInvSet (FiniteField.directionSet f) *
        FiniteField.directionSet f *
        FiniteField.nonzeroInvSet (FiniteField.directionSet f)).ncard ≤
          (Nat.card F + 1) / 2) :
    ∃ (k : ℕ) (a b : F), ∀ x : F, f x = a * x ^ (ringChar F ^ k) + b := by
  by_cases hnc : ∃ x y : F, f x ≠ f y
  · have hle_pair :
        (FiniteField.nonzeroInvSet (FiniteField.directionSet f) *
          FiniteField.directionSet f).ncard ≤ (Nat.card F + 1) / 2 :=
      (FiniteField.ncard_mul_le_ncard_mul_nonzeroInvSet (FiniteField.directionSet f)).trans hle
    have hbij : Function.Bijective f :=
      bijective_of_ncard_directionSet_ratio_le_half hnc hle_pair
    have hunion_eq :
        FiniteField.nonzeroInvSet (FiniteField.directionSet f) ∪
          FiniteField.nonzeroInvSet (FiniteField.directionSet f) *
            FiniteField.directionSet f *
            FiniteField.nonzeroInvSet (FiniteField.directionSet f) =
          FiniteField.nonzeroInvSet (FiniteField.directionSet f) *
            FiniteField.directionSet f *
            FiniteField.nonzeroInvSet (FiniteField.directionSet f) :=
      Set.union_eq_self_of_subset_left
        (FiniteField.nonzeroInvSet_subset_nonzeroInvSet_mul_self (FiniteField.directionSet f))
    refine FiniteField.exists_const_add_mul_pow_char_of_bijective hbij ?_
    rwa [hunion_eq]
  · push Not at hnc
    exact ⟨0, 0, f 0, fun x ↦ by rw [hnc x 0, zero_mul, zero_add]⟩

/-- Reduced-polynomial form of
`Papers.arxiv_2409_04045.exists_mul_pow_char_add_const_of_ncard_triple_ratio_le_half`:
over a finite field `F` of characteristic `p = ringChar F`, if `f : Polynomial F` has degree
`f.natDegree < Nat.card F` and `D = FiniteField.directionSet (fun x ↦ f.eval x)` satisfies
`(nonzeroInvSet D * D * nonzeroInvSet D).ncard ≤ (Nat.card F + 1) / 2`, then
`f = C a * X ^ (p ^ k) + C b` in `Polynomial F` for some `k : ℕ` with `p ^ k < Nat.card F` and
`a, b : F`. -/
theorem exists_poly_eq_mul_X_pow_char_add_C_of_ncard_triple_ratio_le_half
    {F : Type*} [Field F] [Finite F] {f : Polynomial F}
    (hdeg : f.natDegree < Nat.card F)
    (hle :
      (FiniteField.nonzeroInvSet (FiniteField.directionSet (fun x ↦ f.eval x)) *
        FiniteField.directionSet (fun x ↦ f.eval x) *
        FiniteField.nonzeroInvSet (FiniteField.directionSet (fun x ↦ f.eval x))).ncard ≤
          (Nat.card F + 1) / 2) :
    ∃ (k : ℕ) (a b : F),
      ringChar F ^ k < Nat.card F ∧
        f = Polynomial.C a * Polynomial.X ^ (ringChar F ^ k) + Polynomial.C b :=
  exists_poly_eq_C_mul_X_pow_char_add_C hdeg
    (exists_mul_pow_char_add_const_of_ncard_triple_ratio_le_half hle)

end ExtendingYip

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma directionSet_pow_four_galoisField_two_four :
    FiniteField.directionSet (fun x : GaloisField 2 4 ↦ x ^ 4) =
      FiniteField.powSet (GaloisField 2 4) 3 := by
  ext d
  rw [FiniteField.mem_directionSet, FiniteField.mem_powSet]
  have hsub4 : ∀ x y : GaloisField 2 4, x ^ 4 - y ^ 4 = (x - y) ^ 4 := fun x y ↦ by
    have hadd : ((x - y) + y) ^ (2 ^ 2) = (x - y) ^ (2 ^ 2) + y ^ (2 ^ 2) :=
      add_pow_char_pow (x - y) y 2 2
    rw [sub_add_cancel] at hadd
    exact sub_eq_of_eq_add hadd
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    refine ⟨x - y, hne, ?_⟩
    rw [hsub4 x y, pow_succ (x - y) 3, mul_div_cancel_right₀ _ hne]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, 0, hu, ?_⟩
    rw [zero_pow (by decide : 4 ≠ 0), sub_zero, sub_zero, pow_succ u 3,
      mul_div_cancel_right₀ _ hu]

/-- Sharpness and non-vacuity witness for
`Papers.arxiv_2409_04045.ncard_directionSet_sub_ratio_ge_of_lineIntersectionCount` over
`ZMod 5`: the horizontal line `y = 0 * x + 1` intersects the graph of `X ^ 2 : Polynomial (ZMod 5)`
in `k = 2` points (`1 < 2 < 5`), and the direction-ratio set achieves the exact lower bound
`Nat.card (ZMod 5) - 2 + 2 = 5`. -/
theorem witness_main_theorem_quad_zmod_five :
    1 < 2 ∧ 2 < Nat.card (ZMod 5) ∧
      FiniteField.lineIntersectionCount
        (fun x : ZMod 5 ↦ (Polynomial.X ^ 2 : Polynomial (ZMod 5)).eval x) 0 1 = 2 ∧
      (FiniteField.nonzeroInvSet
          ((fun d : ZMod 5 ↦ d - 0) ''
            FiniteField.directionSet
              (fun x : ZMod 5 ↦ (Polynomial.X ^ 2 : Polynomial (ZMod 5)).eval x)) *
        ((fun d : ZMod 5 ↦ d - 0) ''
          FiniteField.directionSet
            (fun x : ZMod 5 ↦ (Polynomial.X ^ 2 : Polynomial (ZMod 5)).eval x))).ncard =
        Nat.card (ZMod 5) - 2 + 2 := by
  have hcard5 : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  have hset :
      {x : ZMod 5 | (Polynomial.X ^ 2 : Polynomial (ZMod 5)).eval x - 0 * x = 1} = {1, 4} := by
    ext x
    simp only [Polynomial.eval_pow, Polynomial.eval_X, zero_mul, sub_zero, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide
  have hline :
      FiniteField.lineIntersectionCount
        (fun x : ZMod 5 ↦ (Polynomial.X ^ 2 : Polynomial (ZMod 5)).eval x) 0 1 = 2 := by
    rw [FiniteField.lineIntersectionCount_def, hset]
    exact Set.ncard_pair (by decide)
  have hge := ncard_directionSet_sub_ratio_ge_of_lineIntersectionCount
    (Polynomial.X ^ 2 : Polynomial (ZMod 5)) 0 1 (by decide : 1 < 2) (by omega) hline
  have hle :
      (FiniteField.nonzeroInvSet
          ((fun d : ZMod 5 ↦ d - 0) ''
            FiniteField.directionSet
              (fun x : ZMod 5 ↦ (Polynomial.X ^ 2 : Polynomial (ZMod 5)).eval x)) *
        ((fun d : ZMod 5 ↦ d - 0) ''
          FiniteField.directionSet
            (fun x : ZMod 5 ↦ (Polynomial.X ^ 2 : Polynomial (ZMod 5)).eval x))).ncard ≤ 5 := by
    refine (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans ?_
    rw [Set.ncard_univ, hcard5]
  refine ⟨by decide, by omega, hline, ?_⟩
  omega

/-- Concrete non-vacuity witness for
`Papers.arxiv_2409_04045.isPermutation_of_ncard_directionSet_ratio_lt` over
`GaloisField 2 4` (`q = 16`): the Frobenius polynomial `f = X ^ 4` has degree `4` (`0 < 4 < 16`)
and exact direction-ratio cardinality `5 < 16 - 4 + 2 = 14`, directly certifying
`(X ^ 4 : Polynomial (GaloisField 2 4)).IsPermutation`. -/
theorem witness_main2_frobenius_galoisField_two_four :
    (Polynomial.X ^ 4 : Polynomial (GaloisField 2 4)).natDegree = 4 ∧
      0 < 4 ∧ 4 < Nat.card (GaloisField 2 4) ∧
      (FiniteField.nonzeroInvSet
          (FiniteField.directionSet
            (fun x : GaloisField 2 4 ↦
              (Polynomial.X ^ 4 : Polynomial (GaloisField 2 4)).eval x)) *
        FiniteField.directionSet
          (fun x : GaloisField 2 4 ↦
            (Polynomial.X ^ 4 : Polynomial (GaloisField 2 4)).eval x)).ncard = 5 ∧
      (FiniteField.nonzeroInvSet
          (FiniteField.directionSet
            (fun x : GaloisField 2 4 ↦
              (Polynomial.X ^ 4 : Polynomial (GaloisField 2 4)).eval x)) *
        FiniteField.directionSet
          (fun x : GaloisField 2 4 ↦
            (Polynomial.X ^ 4 : Polynomial (GaloisField 2 4)).eval x)).ncard <
          Nat.card (GaloisField 2 4) - 4 + 2 ∧
      (Polynomial.X ^ 4 : Polynomial (GaloisField 2 4)).IsPermutation := by
  have hcard : Nat.card (GaloisField 2 4) = 16 := by
    simpa using GaloisField.card 2 4 (by decide)
  have hdeg : (Polynomial.X ^ 4 : Polynomial (GaloisField 2 4)).natDegree = 4 :=
    Polynomial.natDegree_X_pow 4
  have hfeval :
      (fun x : GaloisField 2 4 ↦ (Polynomial.X ^ 4 : Polynomial (GaloisField 2 4)).eval x) =
        fun x ↦ x ^ 4 := by
    ext x
    simp
  have hncard_ratio :
      (FiniteField.nonzeroInvSet
          (FiniteField.directionSet
            (fun x : GaloisField 2 4 ↦
              (Polynomial.X ^ 4 : Polynomial (GaloisField 2 4)).eval x)) *
        FiniteField.directionSet
          (fun x : GaloisField 2 4 ↦
            (Polynomial.X ^ 4 : Polynomial (GaloisField 2 4)).eval x)).ncard = 5 := by
    rw [hfeval, directionSet_pow_four_galoisField_two_four, FiniteField.nonzeroInvSet_powSet,
      FiniteField.powSet_mul_powSet,
      FiniteField.ncard_powSet (by decide : 0 < 3) (by rw [hcard]; decide)]
    rw [hcard]
  have hlt :
      (FiniteField.nonzeroInvSet
          (FiniteField.directionSet
            (fun x : GaloisField 2 4 ↦
              (Polynomial.X ^ 4 : Polynomial (GaloisField 2 4)).eval x)) *
        FiniteField.directionSet
          (fun x : GaloisField 2 4 ↦
            (Polynomial.X ^ 4 : Polynomial (GaloisField 2 4)).eval x)).ncard <
          Nat.card (GaloisField 2 4) - 4 + 2 := by
    omega
  refine ⟨hdeg, by decide, by omega, hncard_ratio, hlt, ?_⟩
  exact isPermutation_of_ncard_directionSet_ratio_lt hdeg (by decide) (by omega) hlt

/-- Concrete non-vacuity witness for `Papers.arxiv_2409_04045.sziklai_conjecture` over
`GaloisField 2 4` (`q = 16`, even field order) at odd index `d = 3` (`3 ∣ 16 - 1`), outside the
odd-`q`, even-`d` regime of prior Kloosterman-sum methods: both the non-affine-linear Frobenius map
`x ↦ x ^ 4` and the non-bijective constant map `x ↦ 1` satisfy
`directionSet f ⊆ insert 0 (powSet (GaloisField 2 4) 3)`. -/
theorem witness_sziklai_odd_index_galoisField_two_four :
    ¬ Odd (Nat.card (GaloisField 2 4)) ∧ Odd 3 ∧ 1 < 3 ∧
      3 ∣ Nat.card (GaloisField 2 4) - 1 ∧
      FiniteField.directionSet (fun x : GaloisField 2 4 ↦ x ^ 4) ⊆
        insert 0 (FiniteField.powSet (GaloisField 2 4) 3) ∧
      (¬ ∃ a b : GaloisField 2 4, ∀ x : GaloisField 2 4, x ^ 4 = a * x + b) ∧
      FiniteField.directionSet (fun _ : GaloisField 2 4 ↦ (1 : GaloisField 2 4)) ⊆
        insert 0 (FiniteField.powSet (GaloisField 2 4) 3) ∧
      ¬ Function.Bijective (fun _ : GaloisField 2 4 ↦ (1 : GaloisField 2 4)) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 4)
  have hcard : Nat.card (GaloisField 2 4) = 16 := by
    simpa using GaloisField.card 2 4 (by decide)
  have hnot_even_odd : ¬ Odd (Nat.card (GaloisField 2 4)) := by
    rw [hcard]
    decide
  have hdvd : 3 ∣ Nat.card (GaloisField 2 4) - 1 := by
    rw [hcard]
    decide
  have hsub1 :
      FiniteField.directionSet (fun x : GaloisField 2 4 ↦ x ^ 4) ⊆
        insert 0 (FiniteField.powSet (GaloisField 2 4) 3) := by
    rw [directionSet_pow_four_galoisField_two_four]
    exact Set.subset_insert 0 _
  have hnot_aff : ¬ ∃ a b : GaloisField 2 4, ∀ x : GaloisField 2 4, x ^ 4 = a * x + b := by
    rintro ⟨a, b, hab⟩
    let P : Polynomial (GaloisField 2 4) :=
      Polynomial.X ^ 4 - (Polynomial.C a * Polynomial.X + Polynomial.C b)
    have hlin_deg :
        (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      simpa using Polynomial.natDegree_C_mul_X_pow_le a 1
    have hP_c4 : P.coeff 4 = 1 := by
      simp [P]
    have hP_ne : P ≠ 0 := fun h0 ↦ one_ne_zero (hP_c4.symm.trans (by simp [h0]))
    have hP_deg : P.natDegree ≤ 4 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (hlin_deg.trans (by decide)))
    have hsub_roots :
        (Finset.univ : Finset (GaloisField 2 4)).val ⊆ P.roots := fun x _ ↦ by
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, hab x]
    have hcard_le : Nat.card (GaloisField 2 4) ≤ P.roots.card := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      exact Multiset.card_le_card
        ((Multiset.le_iff_subset Finset.univ.nodup).mpr hsub_roots)
    have hroots_deg := Polynomial.card_roots' P
    omega
  have hsub2 :
      FiniteField.directionSet (fun _ : GaloisField 2 4 ↦ (1 : GaloisField 2 4)) ⊆
        insert 0 (FiniteField.powSet (GaloisField 2 4) 3) := by
    rw [FiniteField.directionSet_const]
    exact Set.singleton_subset_iff.mpr (Set.mem_insert 0 _)
  have hnot_bij : ¬ Function.Bijective (fun _ : GaloisField 2 4 ↦ (1 : GaloisField 2 4)) := by
    intro hbij
    exact one_ne_zero (hbij.1 (rfl : (1 : GaloisField 2 4) = 1))
  exact ⟨hnot_even_odd, by decide, by decide, hdvd, hsub1, hnot_aff, hsub2, hnot_bij⟩

end Witnesses

end Papers.arxiv_2409_04045
