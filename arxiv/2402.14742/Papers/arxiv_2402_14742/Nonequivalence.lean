module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentino Smaldore, Corrado Zanella,
   Ferdinando Zullo, "New scattered linearized quadrinomials", arXiv:2402.14742,
   https://arxiv.org/abs/2402.14742, DOI: https://doi.org/10.1016/j.laa.2024.08.012. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14742.Defs

import all Papers.arxiv_2402_14742.Defs

/-!
# Section 4: $\mathrm{\Gamma L}$-Nonequivalence with Families $(i)$, $(ii)$, and $(iii)$

This module formalizes Section 4 (`main.tex`, lines 627–773) of Smaldore, Zanella, and Zullo,
*"New scattered linearized quadrinomials"* (`arXiv:2402.14742v5`), together with the full
family-$(iii)$ norm criterion used unconditionally in the proof of the main theorem.

## Main declarations

* `Papers.arxiv_2402_14742.not_gammaLEquiv_pseudoregulus`,
  `Papers.arxiv_2402_14742.not_gammaLEquiv_of_isPseudoregulusMap`:
  **Proposition 4.1** — for $t \ge 3$ and $m \ne 0$,
  $\varphi_{m, q}$ is never $\mathrm{\Gamma L}$-equivalent to a pseudoregulus map $(i)$.
* `Papers.arxiv_2402_14742.not_gammaLEquiv_lunardonPolverino`,
  `Papers.arxiv_2402_14742.not_gammaLEquiv_of_isLunardonPolverinoMap`:
  **Proposition 4.2** — for $t > 4$ and $q$ odd, $\varphi_{m, q}$ is never
  $\mathrm{\Gamma L}$-equivalent to a Lunardon–Polverino map $(ii)$.
* `Papers.arxiv_2402_14742.norm_midField_eq_one_of_gammaLEquiv_one`:
  **Proposition 4.3** — for $t > 4$, $q$ odd, and $\gcd(J, 2t) = 1$,
  if $\varphi_{m, q}$ is $\mathrm{\Gamma L}$-equivalent to $\varphi_{1, q^J}$, then
  $\mathrm{N}_{\mathbb{F}_{q^t} / \mathbb{F}_q}(m) = 1$.
* `Papers.arxiv_2402_14742.norm_midField_eq_one_of_gammaLEquiv_knownQuadrinomial`,
  `Papers.arxiv_2402_14742.norm_midField_eq_one_of_gammaLEquiv_knownFamilyIII`:
  full family-$(iii)$ generalization — for $t > 4$ and $g$ in family $(iii)$ (`IsKnownFamilyIII`),
  $\varphi_{m, q}$ is $\mathrm{\Gamma L}$-equivalent to $g$ only if
  $\mathrm{N}_{\mathbb{F}_{q^t} / \mathbb{F}_q}(m) = 1$.
-/

public section

namespace Papers.arxiv_2402_14742

/-! ### 1. Frobenius Polynomial Coefficient Extraction and Relative Norm Helpers -/

section Helpers

private lemma add_mod_eq_ite {a k m : ℕ} (hk : k < m) :
    (a + k) % m = if a % m + k < m then a % m + k else a % m + k - m := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt hk]; split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have := Nat.mod_lt a (by omega : 0 < m)
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma mod_add_eq_iff {n a k i : ℕ} (ha : a < n) (hk : k < n) (hi : i < n) :
    (a + k) % n = i ↔ a + k = i ∨ a + k = n + i := by
  rw [add_mod_eq_ite hk, Nat.mod_eq_of_lt ha]; split_ifs <;> omega

private lemma mod_eq_of_eq_mul_add {a q m r : ℕ} (hr : r < m) (h : a = m * q + r) :
    a % m = r := by rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma coprime_two_mul_bounds {s t : ℕ} (ht : 2 ≤ t) (hs : Nat.Coprime s (2 * t)) :
    1 ≤ s % (2 * t) ∧ s % (2 * t) < 2 * t ∧ s % (2 * t) ≠ t ∧
      Nat.Coprime (s % (2 * t)) (2 * t) := by
  have hcop : Nat.Coprime (s % (2 * t)) (2 * t) := by
    rwa [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
  have hpos : 1 ≤ s % (2 * t) := by
    by_contra h0; rw [show s % (2 * t) = 0 by omega, Nat.coprime_zero_left] at hcop; omega
  refine ⟨hpos, Nat.mod_lt s (by omega), fun heq ↦ ?_, hcop⟩
  rw [heq] at hcop; have hd := Nat.dvd_gcd (dvd_refl t) (dvd_mul_left t 2)
  rw [hcop.gcd_eq_one] at hd; have := Nat.le_of_dvd (by omega) hd; omega

private lemma pow_natCard_mul {E : Type*} [Monoid E] (x : E) (q a b : ℕ) :
    (x ^ (q ^ a)) ^ (q ^ b) = x ^ (q ^ (a + b)) := by rw [← pow_mul, ← pow_add]

private lemma pow_natCard_succ {E : Type*} [Monoid E] (x : E) (q n : ℕ) :
    (x ^ q) ^ (q ^ n) = x ^ (q ^ (n + 1)) := by rw [← pow_mul, mul_comm q, ← pow_succ]

private lemma pow_natCard_pow_one {E : Type*} [Monoid E] (x : E) (q n : ℕ) :
    (x ^ (q ^ n)) ^ q = x ^ (q ^ (n + 1)) := by rw [← pow_mul, ← pow_succ]

private lemma neg_pow_odd {E : Type*} [CommRing E] {k : ℕ} (hk : Odd k) (x : E) :
    (-x) ^ k = -(x ^ k) := by rw [neg_eq_neg_one_mul, mul_pow, hk.neg_one_pow, neg_one_mul]

private def evalCoeff {E : Type*} [Ring E] (n : ℕ) (terms : List (ℕ × E)) (i : ℕ) : E :=
  (terms.map fun p ↦ if p.1 % n = i % n then p.2 else 0).sum

private lemma evalCoeff_append {E : Type*} [Ring E] (n : ℕ) (xs ys : List (ℕ × E)) (i : ℕ) :
    evalCoeff n (xs ++ ys) i = evalCoeff n xs i + evalCoeff n ys i := by simp [evalCoeff]

private def rhsTerms {E : Type*} [Ring E] (t : ℕ) (c d e : E) : List (ℕ × E) :=
  [(0, c), (t - 1, d), (2 * t - 1, d), (1, d * e), (t + 1, -(d * e))]

private lemma evalCoeff_rhs_eqs {E : Type*} [Ring E] {t : ℕ} (ht : 3 ≤ t) (c d e : E) :
    evalCoeff (2 * t) (rhsTerms t c d e) 0 = c ∧
    evalCoeff (2 * t) (rhsTerms t c d e) 1 = d * e ∧
    evalCoeff (2 * t) (rhsTerms t c d e) (t - 1) = d ∧
    evalCoeff (2 * t) (rhsTerms t c d e) (t + 1) = -(d * e) ∧
    evalCoeff (2 * t) (rhsTerms t c d e) (2 * t - 1) = d ∧
    evalCoeff (2 * t) (rhsTerms t c d e) t = 0 ∧
    ∀ i < 2 * t, i ∉ ({0, 1, t - 1, t + 1, 2 * t - 1} : Set ℕ) →
      evalCoeff (2 * t) (rhsTerms t c d e) i = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i hi hnot ↦ ?_⟩
  all_goals try simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  all_goals simp (disch := omega) only [evalCoeff, rhsTerms, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, zero_add, Nat.mod_eq_of_lt, ite_true, ite_eq_right]

private lemma prod_range_sub_two_add {M : Type*} [CommMonoid M] (f : ℕ → M) {t : ℕ} (ht : 2 ≤ t) :
    ∏ i ∈ Finset.range t, f i = (∏ i ∈ Finset.range (t - 2), f i) * (f (t - 2) * f (t - 1)) := by
  conv_lhs => rw [show t = (t - 2) + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ]
  rw [mul_assoc, show t - 2 + 1 = t - 1 by omega]

private lemma prod_range_two_add {M : Type*} [CommMonoid M] (f : ℕ → M) {t : ℕ} (ht : 2 ≤ t) :
    ∏ i ∈ Finset.range t, f i = (f 0 * f 1) * ∏ i ∈ Finset.range (t - 2), f (i + 2) := by
  nth_rw 1 [show t = 2 + (t - 2) by omega]
  rw [Finset.prod_range_add, Finset.prod_range_succ, Finset.prod_range_one]
  exact congrArg ((f 0 * f 1) * ·) (Finset.prod_congr rfl fun i _ ↦ congrArg f (add_comm 2 i))

private noncomputable def blockTerms (F : Type*) {E : Type*} [Field E]
    (t E₀ : ℕ) (w a b e : E) : List (ℕ × E) :=
  [(E₀, w * a ^ (Nat.card F ^ E₀)), (E₀ + (t - 1), w * b ^ (Nat.card F ^ E₀)),
   (E₀ + (2 * t - 1), w * b ^ (Nat.card F ^ E₀)), (E₀ + 1, w * (b * e) ^ (Nat.card F ^ E₀)),
   (E₀ + (t + 1), -(w * (b * e) ^ (Nat.card F ^ E₀)))]

section
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma pow_natCard_pow_eq_of_modEq {t i j : ℕ} (hn : Module.finrank F E = 2 * t)
    (hmod : i % (2 * t) = j % (2 * t)) (x : E) : x ^ (Nat.card F ^ i) = x ^ (Nat.card F ^ j) := by
  rw [FiniteField.pow_natCard_pow_mod_finrank i x, FiniteField.pow_natCard_pow_mod_finrank j x, hn,
    hmod]

private lemma sum_evalCoeff_mul_pow (terms : List (ℕ × E)) (z : E) :
    ∑ i : Fin (Module.finrank F E), evalCoeff (Module.finrank F E) terms i.1 *
      z ^ (Nat.card F ^ i.1) = (terms.map fun p ↦ p.2 * z ^ (Nat.card F ^ p.1)).sum := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  induction terms with
  | nil => simp [evalCoeff]
  | cons p ps ih =>
    simp only [evalCoeff, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib] at ih ⊢
    rw [ih]; congr 1
    let idx : Fin (Module.finrank F E) := ⟨p.1 % _, Nat.mod_lt _ Module.finrank_pos⟩
    refine (Finset.sum_eq_single idx (fun i _ hi ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ idx) h)).trans
      (by simp [idx, FiniteField.pow_natCard_pow_mod_finrank p.1 z])
    simp [show p.1 % Module.finrank F E ≠ i.1 % Module.finrank F E from fun h ↦
      hi (Fin.ext (by rw [Nat.mod_eq_of_lt i.2] at h; exact h.symm))]

private lemma evalCoeff_eq_of_forall_sum_eq {t : ℕ} (hn : Module.finrank F E = 2 * t)
    (lhs rhs : List (ℕ × E)) (h : ∀ z : E, (lhs.map fun p ↦ p.2 * z ^ (Nat.card F ^ p.1)).sum =
      (rhs.map fun p ↦ p.2 * z ^ (Nat.card F ^ p.1)).sum) (i : ℕ) :
    evalCoeff (2 * t) lhs i = evalCoeff (2 * t) rhs i := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hc := FiniteField.eq_zero_of_forall_sum_frobeniusIter_eq_zero (F := F) (E := E)
    (Nat.coprime_one_left _) (fun j : Fin (Module.finrank F E) ↦
      evalCoeff (Module.finrank F E) lhs j.1 - evalCoeff (Module.finrank F E) rhs j.1) fun z ↦ by
      simp only [one_mul, sub_mul, Finset.sum_sub_distrib, sum_evalCoeff_mul_pow, h z, sub_self]
  simpa only [evalCoeff, hn, Nat.mod_mod] using
    sub_eq_zero.mp (congrFun hc ⟨i % Module.finrank F E, Nat.mod_lt i Module.finrank_pos⟩)

private lemma blockTerms_sum_eq (t E₀ : ℕ) (w a b e z : E) :
    w * (a * z + b * quadrinomialMap F E t 1 e z) ^ (Nat.card F ^ E₀) =
      ((blockTerms F t E₀ w a b e).map fun p ↦ p.2 * z ^ (Nat.card F ^ p.1)).sum := by
  have hf := map_add (FiniteField.frobeniusIterLinearMap F E E₀)
  have hs := map_sub (FiniteField.frobeniusIterLinearMap F E E₀)
  simp only [FiniteField.frobeniusIterLinearMap_apply] at hf hs
  rw [quadrinomialMap_apply, one_mul, hf, mul_pow, mul_pow, hf, hf, mul_pow, hs]
  simp only [blockTerms, mul_pow, ← pow_mul, ← pow_add, one_mul, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [add_comm (t - 1) E₀, add_comm (2 * t - 1) E₀, add_comm 1 E₀, add_comm (t + 1) E₀]; ring

private lemma evalCoeff_blockTerms_b_zero (t E₀ n : ℕ) (w a e : E) (i : ℕ) :
    evalCoeff n (blockTerms F t E₀ w a 0 e) i =
      if E₀ % n = i % n then w * a ^ (Nat.card F ^ E₀) else 0 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  simp [evalCoeff, blockTerms, zero_pow (pow_ne_zero _ Nat.card_pos.ne'), zero_mul]

omit [Field F] [Algebra F E] [Finite E] in
private lemma evalCoeff_blockTerms_expand {t E₀ i : ℕ} (hE : E₀ < 2 * t) (hi : i < 2 * t)
    (ht : 2 ≤ t) (w a b e : E) :
    evalCoeff (2 * t) (blockTerms F t E₀ w a b e) i =
      (if E₀ = i then w * a ^ (Nat.card F ^ E₀) else 0) +
      ((if E₀ + (t - 1) = i ∨ E₀ + (t - 1) = 2 * t + i then w * b ^ (Nat.card F ^ E₀) else 0) +
      ((if E₀ + (2 * t - 1) = i ∨ E₀ + (2 * t - 1) = 2 * t + i then
        w * b ^ (Nat.card F ^ E₀) else 0) +
      ((if E₀ + 1 = i ∨ E₀ + 1 = 2 * t + i then w * (b * e) ^ (Nat.card F ^ E₀) else 0) +
      if E₀ + (t + 1) = i ∨ E₀ + (t + 1) = 2 * t + i then
        -(w * (b * e) ^ (Nat.card F ^ E₀)) else 0))) := by
  simp only [evalCoeff, blockTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Nat.mod_eq_of_lt hE, Nat.mod_eq_of_lt hi,
    mod_add_eq_iff hE (by omega : t - 1 < 2 * t) hi,
    mod_add_eq_iff hE (by omega : 2 * t - 1 < 2 * t) hi,
    mod_add_eq_iff hE (by omega : 1 < 2 * t) hi,
    mod_add_eq_iff hE (by omega : t + 1 < 2 * t) hi]

private lemma rhsTerms_sum_eq (t : ℕ) (c d e z : E) :
    c * z + d * quadrinomialMap F E t 1 e z =
      ((rhsTerms t c d e).map fun p ↦ p.2 * z ^ (Nat.card F ^ p.1)).sum := by
  simp only [rhsTerms, quadrinomialMap_apply, one_mul, pow_zero, pow_one, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ring

omit [Field F] [Algebra F E] [Finite E] in
private lemma evalCoeff_blockTerms_off {t E₀ : ℕ} (ht : 3 ≤ t) (hE : E₀ < 2 * t)
    (hnot : E₀ ∉ ({0, 1, t - 1, t, t + 1, 2 * t - 1} : Set ℕ)) (w a b e : E) :
    evalCoeff (2 * t) (blockTerms F t E₀ w a b e) 0 = 0 ∧
    evalCoeff (2 * t) (blockTerms F t E₀ w a b e) (t - 1) +
      evalCoeff (2 * t) (blockTerms F t E₀ w a b e) (2 * t - 1) = 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  rcases hnot with ⟨h0, h1, ht1, ht0, htp, h2t⟩; refine ⟨?_, ?_⟩
  · simp (disch := omega) only [evalCoeff_blockTerms_expand hE (by omega : 0 < 2 * t) (by omega),
      ite_eq_right, add_zero]
  · rw [evalCoeff_blockTerms_expand hE (by omega : t - 1 < 2 * t) (by omega),
      evalCoeff_blockTerms_expand hE (by omega : 2 * t - 1 < 2 * t) (by omega)]
    simp (disch := omega) only [ite_eq_right, zero_add]; split_ifs <;> (try omega) <;> ring

private lemma exists_tau_quad_eq_of_gammaLEquiv {t : ℕ} {m : E} {g : E →ₗ[F] E}
    (heq : (quadrinomialMap F E t 1 m).GammaLEquiv g) :
    ∃ a b c d e : E, a * d - b * c ≠ 0 ∧ (∃ τ : RingAut E, τ m = e) ∧
      ∀ z : E, g (a * z + b * quadrinomialMap F E t 1 e z) =
        c * z + d * quadrinomialMap F E t 1 e z := by
  rw [LinearMap.gammaLEquiv_iff_forall] at heq; obtain ⟨M, τ, hforall⟩ := heq
  refine ⟨M.1 0 0, M.1 0 1, M.1 1 0, M.1 1 1, τ m, ?_, ⟨τ, rfl⟩, fun z ↦ ?_⟩
  · rw [← Matrix.det_fin_two M.1]; exact Units.ne_zero (Matrix.GeneralLinearGroup.det M)
  · have hτ : τ (quadrinomialMap F E t 1 m (τ.symm z)) = quadrinomialMap F E t 1 (τ m) z := by
      simp [quadrinomialMap_apply]
    simpa only [τ.apply_symm_apply, hτ] using hforall (τ.symm z)

private lemma pow_natCard_inj {x y : E} (hxy : x ^ Nat.card F = y ^ Nat.card F) : x = y := by
  have hsub := map_sub (FiniteField.frobeniusIterLinearMap F E 1) x y
  simp only [FiniteField.frobeniusIterLinearMap_apply, pow_one] at hsub
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by rw [hsub, hxy, sub_self]))

private lemma norm_midField_eq_one_of_prod_eq_one {t : ℕ} (hn : Module.finrank F E = 2 * t)
    (τ : RingAut E) (m : midField F E t)
    (hprod : ∏ i ∈ Finset.range t, (τ (m : E)) ^ (Nat.card F ^ i) = 1) : Algebra.norm F m = 1 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hsum : (∑ i ∈ Finset.range t, Nat.card F ^ i) * (Nat.card F - 1) = Nat.card F ^ t - 1 := by
    zify [Finite.one_lt_card.le, Nat.one_le_pow t (Nat.card F) Finite.card_pos]
    exact geom_sum_mul (Nat.card F : ℤ) t
  have hpow_m : (m : E) ^ ((Nat.card F ^ t - 1) / (Nat.card F - 1)) = 1 := by
    rw [← hsum, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt Finite.one_lt_card),
      ← Finset.prod_pow_eq_pow_sum]
    exact τ.injective (by simpa only [map_prod, map_pow, map_one] using hprod)
  have hnorm_E : algebraMap F E (Algebra.norm F m) =
      (m : E) ^ ((Nat.card (midField F E t) - 1) / (Nat.card F - 1)) :=
    congrArg Subtype.val (FiniteField.algebraMap_norm_eq_pow (K := F) (x := m))
  rw [natCard_midField hn, hpow_m, ← map_one (algebraMap F E)] at hnorm_E
  exact (algebraMap F E).injective hnorm_E

end

end Helpers

/-! ### 2. Proposition 4.1: Nonequivalence with Family $(i)$ -/

section Pseudoregulus

/-- **Proposition 4.1** (`main.tex`, lines 634–636): for
$t \ge 3$ and $m \ne 0$, $\varphi_{m, q}$ is never $\mathrm{\Gamma L}$-equivalent to the
pseudoregulus polynomial $X^{q^s}$ with $\gcd(s, 2t) = 1$. -/
theorem not_gammaLEquiv_pseudoregulus {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t s : ℕ} (hn : Module.finrank F E = 2 * t) (ht : 3 ≤ t) {m : E} (hm0 : m ≠ 0)
    (hs : Nat.Coprime s (2 * t)) :
    ¬ (quadrinomialMap F E t 1 m).GammaLEquiv (FiniteField.pseudoregulusLinearMap F E s) := by
  intro heq
  obtain ⟨a, b, c, d, _, hdet, ⟨τ, rfl⟩, hforall⟩ := exists_tau_quad_eq_of_gammaLEquiv heq
  set s₀ := s % (2 * t)
  obtain ⟨hs₀_pos, hs₀_lt, _, hs₀_cop⟩ := coprime_two_mul_bounds (by omega : 2 ≤ t) hs
  have hsodd : s₀ % 2 = 1 := Nat.odd_iff.mp (odd_of_coprime_two_mul hs₀_cop)
  have hcoeff (i : ℕ) : evalCoeff (2 * t) (blockTerms F t s₀ 1 a b (τ m)) i =
      evalCoeff (2 * t) (rhsTerms t c d (τ m)) i := by
    refine evalCoeff_eq_of_forall_sum_eq hn _ _ (fun z ↦ ?_) i
    rw [← blockTerms_sum_eq, ← rhsTerms_sum_eq, one_mul,
      ← pow_natCard_pow_eq_of_modEq hn (Nat.mod_mod s (2 * t)).symm]
    simpa only [FiniteField.pseudoregulusLinearMap_apply] using hforall z
  obtain ⟨_, _, hrt1, hrtp, hr2t1, _, hroff⟩ := evalCoeff_rhs_eqs ht c d (τ m)
  by_cases hb : b = 0
  · have hd0 : d ≠ 0 := fun hd ↦ hdet (by rw [hb, hd]; ring)
    have h1 := hcoeff (if s₀ = t - 1 then 2 * t - 1 else t - 1)
    split_ifs at h1 <;> [rw [hr2t1] at h1; rw [hrt1] at h1] <;>
      · simp (disch := omega) only [hb, evalCoeff_blockTerms_b_zero, Nat.mod_eq_of_lt,
          ite_eq_right] at h1
        exact hd0 h1.symm
  · have he0 : τ m ≠ 0 := fun h0 ↦ hm0 (τ.injective (h0.trans (map_zero τ).symm))
    have hkill_even (hev : ∀ x < 2 * t, x % 2 = 0 → x ≠ 0 →
        evalCoeff (2 * t) (rhsTerms t c d (τ m)) x = 0) : False := by
      by_cases h1 : s₀ = 2 * t - 1
      · have h := hcoeff (s₀ - 1)
        rw [evalCoeff_blockTerms_expand hs₀_lt (by omega : s₀ - 1 < 2 * t) (by omega),
          hev (s₀ - 1) (by omega) (by omega) (by omega)] at h
        simp (disch := omega) only [ite_eq_left, ite_eq_right, zero_add, add_zero, one_mul] at h
        exact hb (eq_zero_of_pow_eq_zero h)
      · have h := hcoeff (s₀ + 1)
        rw [evalCoeff_blockTerms_expand hs₀_lt (by omega : s₀ + 1 < 2 * t) (by omega),
          hev (s₀ + 1) (by omega) (by omega) (by omega)] at h
        simp (disch := omega) only [ite_eq_right, zero_add, add_zero, one_mul] at h
        rw [ite_eq_left (Or.inl rfl)] at h
        exact mul_ne_zero hb he0 (eq_zero_of_pow_eq_zero h)
    rcases Nat.even_or_odd t with ⟨_, _⟩ | ht_odd
    · exact hkill_even fun x hx hx2 hx0 ↦ hroff x hx (by simp; omega)
    · by_cases hd : d = 0
      · exact hkill_even fun x hx _ hx0 ↦ by
          simp [evalCoeff, rhsTerms, hd, Nat.zero_mod, Nat.mod_eq_of_lt hx, Ne.symm hx0]
      · have htodd : t % 2 = 1 := Nat.odd_iff.mp ht_odd
        have hmem (i : ℕ) (hi : i < 2 * t) (hi2 : i % 2 = 0)
            (hne : evalCoeff (2 * t) (rhsTerms t c d (τ m)) i ≠ 0) :
            i = (s₀ + 1) % (2 * t) ∨ i = (s₀ + (2 * t - 1)) % (2 * t) := by
          by_contra! hnot; apply hne
          rw [← hcoeff i, evalCoeff_blockTerms_expand hs₀_lt hi (by omega)]
          have hm2 {x y : ℕ} (hxy : x = y % (2 * t)) : x % 2 = y % 2 := by
            rw [hxy, Nat.mod_mod_of_dvd y ⟨t, by ring⟩]
          rw [ite_eq_right (by omega),
            ite_eq_right ((mod_add_eq_iff hs₀_lt (by omega : t - 1 < 2 * t) hi).not.mp
              fun h ↦ by have := hm2 h.symm; omega),
            ite_eq_right ((mod_add_eq_iff hs₀_lt (by omega : 2 * t - 1 < 2 * t) hi).not.mp
              hnot.2.symm),
            ite_eq_right ((mod_add_eq_iff hs₀_lt (by omega : 1 < 2 * t) hi).not.mp hnot.1.symm),
            ite_eq_right ((mod_add_eq_iff hs₀_lt (by omega : t + 1 < 2 * t) hi).not.mp
              fun h ↦ by have := hm2 h.symm; omega)]; ring
        have hmem1 := hmem (t - 1) (by omega) (by omega) (by rw [hrt1]; exact hd)
        have hmem2 := hmem (t + 1) (by omega) (by omega)
          (by rw [hrtp]; exact neg_ne_zero.mpr (mul_ne_zero hd he0))
        rw [add_mod_eq_ite (by omega : 1 < 2 * t), add_mod_eq_ite (by omega : 2 * t - 1 < 2 * t),
          Nat.mod_eq_of_lt hs₀_lt] at hmem1 hmem2
        rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2 <;> split_ifs at h1 h2 <;> omega

/-- **Proposition 4.1** (predicate form using
`IsPseudoregulusMap`). -/
theorem not_gammaLEquiv_of_isPseudoregulusMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t : ℕ} (hn : Module.finrank F E = 2 * t) (ht : 3 ≤ t) {m : E} (hm0 : m ≠ 0)
    {f : E →ₗ[F] E} (hf : IsPseudoregulusMap F E f) :
    ¬ (quadrinomialMap F E t 1 m).GammaLEquiv f := by
  rw [isPseudoregulusMap_def] at hf; obtain ⟨s, hs, rfl⟩ := hf
  exact not_gammaLEquiv_pseudoregulus hn ht hm0 (hn ▸ hs)

end Pseudoregulus

/-! ### 3. Proposition 4.2: Nonequivalence with Family $(ii)$ -/

section LunardonPolverino

/-- **Proposition 4.2** (`main.tex`, lines 640–697): for $t > 4$ and $q$
odd, $\varphi_{m, q}$ is never $\mathrm{\Gamma L}$-equivalent to a Lunardon–Polverino map
$X^{q^{2t - s}} + \delta X^{q^s}$ with $\gcd(s, 2t) = 1$. -/
theorem not_gammaLEquiv_lunardonPolverino {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t s : ℕ} (hchar : ringChar F ≠ 2) (hn : Module.finrank F E = 2 * t)
    (ht : 4 < t) (m : E) (hs : Nat.Coprime s (2 * t)) (δ : E) :
    ¬ (quadrinomialMap F E t 1 m).GammaLEquiv (FiniteField.lunardonPolverinoLinearMap F E s δ) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  intro heq; obtain ⟨a, b, c, d, e, hdet, _, hforall⟩ := exists_tau_quad_eq_of_gammaLEquiv heq
  set s₀ := s % (2 * t)
  obtain ⟨hs₀_pos, hs₀_lt, hs₀_ne_t, _⟩ := coprime_two_mul_bounds (by omega : 2 ≤ t) hs
  set r := 2 * t - s₀; have hr_lt : r < 2 * t := by omega
  let lhs : List (ℕ × E) := blockTerms F t r 1 a b e ++ blockTerms F t s₀ δ a b e
  have hcoeff (i : ℕ) : evalCoeff (2 * t) lhs i = evalCoeff (2 * t) (rhsTerms t c d e) i := by
    refine evalCoeff_eq_of_forall_sum_eq hn _ _ (fun z ↦ ?_) i
    rw [List.map_append, List.sum_append, ← blockTerms_sum_eq, ← blockTerms_sum_eq,
      ← rhsTerms_sum_eq, one_mul]
    simpa only [FiniteField.lunardonPolverinoLinearMap_apply, hn,
      pow_natCard_pow_eq_of_modEq hn (Nat.mod_mod s (2 * t)).symm] using hforall z
  obtain ⟨hr0, _, hrt1, _, hr2t1, _, hroff⟩ := evalCoeff_rhs_eqs (by omega : 3 ≤ t) c d e
  have hrhs_off (i : ℕ) (hi : i ∈ ({2, t - 2, t, t + 2, 2 * t - 2} : Set ℕ)) :
      evalCoeff (2 * t) (rhsTerms t c d e) i = 0 := by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact hroff _ (by omega) (by simp; omega)
  have hkill_b0 (hb0 : b = 0) (hd0 : d = 0) : False := by
    have h0 := hcoeff 0
    simp (disch := omega) only [lhs, evalCoeff_append, hb0, evalCoeff_blockTerms_b_zero,
      Nat.mod_eq_of_lt, ite_eq_right, add_zero, hr0] at h0; exact hdet (by rw [← h0, hd0]; ring)
  by_cases hs1 : s₀ = 1
  · have h1 := hcoeff (t - 1); have h2 := hcoeff (t - 2)
    simp (disch := omega) only [lhs, evalCoeff_append, hs1, show r = 2 * t - 1 by omega,
      evalCoeff_blockTerms_expand, hrt1, hrhs_off (t - 2) (by simp), ite_eq_left, ite_eq_right,
      add_zero, zero_add, one_mul] at h1 h2; exact hkill_b0 (eq_zero_of_pow_eq_zero h2) h1.symm
  · by_cases hs2 : s₀ = 2 * t - 1
    · have h1 := hcoeff (t - 1); have h2 := hcoeff 2; have h3 := hcoeff t
      simp (disch := omega) only [lhs, evalCoeff_append, hs2, show r = 1 by omega,
        evalCoeff_blockTerms_expand, hrt1, hrhs_off 2 (by simp), hrhs_off t (by simp), true_or,
        ite_true, ite_eq_left, ite_eq_right, add_zero, zero_add, one_mul] at h1 h2 h3
      rw [eq_zero_of_pow_eq_zero h2, zero_pow (pow_ne_zero _ Nat.card_pos.ne'), mul_zero,
        neg_zero, add_zero] at h3; exact hkill_b0 (eq_zero_of_pow_eq_zero h3) h1.symm
    · by_cases hst1 : s₀ = t - 1
      · have h1 := hcoeff (2 * t - 1); have h2 := hcoeff 2; have h3 := hcoeff t
        simp (disch := omega) only [lhs, evalCoeff_append, hst1, show r = t + 1 by omega,
          evalCoeff_blockTerms_expand, hr2t1, hrhs_off 2 (by simp), hrhs_off t (by simp),
          ite_eq_left, ite_eq_right, add_zero, zero_add, one_mul] at h1 h2 h3
        rw [eq_zero_of_pow_eq_zero (neg_eq_zero.mp h2),
          zero_pow (pow_ne_zero _ Nat.card_pos.ne'), mul_zero, add_zero] at h3
        exact hkill_b0 (eq_zero_of_pow_eq_zero h3) h1.symm
      · by_cases hst2 : s₀ = t + 1
        · have h1 := hcoeff (2 * t - 1); have h2 := hcoeff (2 * t - 2)
          simp (disch := omega) only [lhs, evalCoeff_append, hst2, show r = t - 1 by omega,
            evalCoeff_blockTerms_expand, hr2t1, hrhs_off (2 * t - 2) (by simp), ite_eq_left,
            ite_eq_right, add_zero, zero_add, one_mul] at h1 h2
          exact hkill_b0 (eq_zero_of_pow_eq_zero h2) h1.symm
        · have hs_not : s₀ ∉ ({0, 1, t - 1, t, t + 1, 2 * t - 1} : Set ℕ) := by simp; omega
          have hr_not : r ∉ ({0, 1, t - 1, t, t + 1, 2 * t - 1} : Set ℕ) := by simp; omega
          have hc0 : c = 0 := by
            have h0 := hcoeff 0
            rw [evalCoeff_append, (evalCoeff_blockTerms_off (by omega) hr_lt hr_not 1 a b e).1,
              (evalCoeff_blockTerms_off (by omega) hs₀_lt hs_not δ a b e).1, zero_add, hr0] at h0
            exact h0.symm
          have hd0 : d = 0 := by
            have hadd := congrArg₂ (· + ·) (hcoeff (t - 1)) (hcoeff (2 * t - 1))
            simp only [lhs, evalCoeff_append] at hadd
            exact (mul_eq_zero.mp (by
              linear_combination -hadd - hrt1 - hr2t1 +
                (evalCoeff_blockTerms_off (F := F) (by omega) hr_lt hr_not 1 a b e).2 +
                (evalCoeff_blockTerms_off (F := F) (by omega) hs₀_lt hs_not δ a b e).2 :
              2 * d = 0)).resolve_left (two_ne_zero_ext hchar)
          exact hdet (by rw [hc0, hd0]; ring)

/-- **Proposition 4.2** (predicate form using `IsLunardonPolverinoMap`). -/
theorem not_gammaLEquiv_of_isLunardonPolverinoMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t : ℕ} (hchar : ringChar F ≠ 2) (hn : Module.finrank F E = 2 * t) (ht : 4 < t)
    (m : E) {f : E →ₗ[F] E} (hf : IsLunardonPolverinoMap F E f) :
    ¬ (quadrinomialMap F E t 1 m).GammaLEquiv f := by
  rw [isLunardonPolverinoMap_def] at hf; obtain ⟨s, δ, hs, _, _, rfl⟩ := hf
  exact not_gammaLEquiv_lunardonPolverino hchar hn ht m (hn ▸ hs) δ

end LunardonPolverino

/-! ### 4. Proposition 4.3 and Family $(iii)$ Norm Criterion -/

section FamilyIII

private abbrev ProdAGoal (F : Type*) {E : Type*} [Field E] (t : ℕ) (a k₁ k₂ : E) : Prop :=
  (∏ i ∈ Finset.range t, (k₁ * k₂⁻¹) ^ (Nat.card F ^ i)) *
    (∏ i ∈ Finset.range (t - 2), (a ^ (Nat.card F ^ t) * a⁻¹) ^ (Nat.card F ^ (i + 1)))⁻¹ = 1

private abbrev ProdBGoal (F : Type*) {E : Type*} [Field E] (t : ℕ) (b k₁ k₂ : E) : Prop :=
  ((-1 : E) ^ t) * (∏ i ∈ Finset.range t, (k₁ * k₂⁻¹) ^ (Nat.card F ^ (i + 1))) *
    ((b ^ (Nat.card F ^ t) * b⁻¹) * (b ^ (Nat.card F ^ t) * b⁻¹) ^ (Nat.card F ^ 1)) *
    (∏ i ∈ Finset.range t, (b ^ (Nat.card F ^ t) * b⁻¹) ^ (Nat.card F ^ i))⁻¹ = 1

private lemma prod_range_ratio_div {E : Type*} [Field E] (f : ℕ → E) (hf : ∀ i, f i ≠ 0)
    (n : ℕ) : ∏ i ∈ Finset.range n, f (i + 1) * (f i)⁻¹ = f n * (f 0)⁻¹ := by
  induction n with
  | zero => simp [mul_inv_cancel₀ (hf 0)]
  | succ n ih => rw [Finset.prod_range_succ, ih]; field_simp [hf n]

private lemma odd_mul_special_mod {t J₀ : ℕ} (ht : 4 < t) (hJ₀_pos : 1 ≤ J₀)
    (hJ₀_lt : J₀ < 2 * t) (hJ₀_ne_t : J₀ ≠ t) (hJ₀_odd : Odd J₀) :
    ((J₀ * (t - 1)) % (2 * t) = if J₀ < t then t - J₀ else 3 * t - J₀) ∧
    ((J₀ * (t + 1)) % (2 * t) = if J₀ < t then t + J₀ else J₀ - t) ∧
    ((J₀ * (2 * t - 1)) % (2 * t) = 2 * t - J₀) := by
  rcases hJ₀_odd with ⟨a₀, rfl⟩
  have h1 : (2 * a₀ + 1) * (t - 1) = (2 * t) * (if 2 * a₀ + 1 < t then a₀ else a₀ - 1) +
      if 2 * a₀ + 1 < t then t - (2 * a₀ + 1) else 3 * t - (2 * a₀ + 1) := by
    split_ifs <;> [zify [show 1 ≤ t by omega, show 2 * a₀ + 1 ≤ t by omega];
      zify [show 1 ≤ t by omega, show 2 * a₀ + 1 ≤ 3 * t by omega, show 1 ≤ a₀ by omega]] <;> ring
  have h2 : (2 * a₀ + 1) * (t + 1) = (2 * t) * (a₀ + if 2 * a₀ + 1 < t then 0 else 1) +
      if 2 * a₀ + 1 < t then t + (2 * a₀ + 1) else (2 * a₀ + 1) - t := by
    split_ifs <;> [ring; (zify [show t ≤ 2 * a₀ + 1 by omega]; ring)]
  have h3 : (2 * a₀ + 1) * (2 * t - 1) = (2 * t) * (2 * a₀) + (2 * t - (2 * a₀ + 1)) := by
    zify [show 1 ≤ 2 * t by omega, show 2 * a₀ + 1 ≤ 2 * t by omega]; ring
  refine ⟨mod_eq_of_eq_mul_add ?_ h1, mod_eq_of_eq_mul_add ?_ h2,
    mod_eq_of_eq_mul_add (by omega) h3⟩ <;> split_ifs <;> omega

private lemma familyIII_exponents_not_mem {t J₀ : ℕ} (ht : 4 < t) (hJ₀_pos : 1 ≤ J₀)
    (hJ₀_lt : J₀ < 2 * t) (hJ₀_ne_t : J₀ ≠ t) (hJ₀_odd : Odd J₀)
    (hnot : J₀ ∉ ({1, t - 1, t + 1, 2 * t - 1} : Set ℕ)) :
    let E₂ := (J₀ * (t - 1)) % (2 * t); let E₃ := (J₀ * (t + 1)) % (2 * t)
    let E₄ := (J₀ * (2 * t - 1)) % (2 * t)
    J₀ ∉ ({0, 1, t - 1, t, t + 1, 2 * t - 1} : Set ℕ) ∧
    E₂ ∉ ({0, 1, t - 1, t, t + 1, 2 * t - 1} : Set ℕ) ∧
    E₃ ∉ ({0, 1, t - 1, t, t + 1, 2 * t - 1} : Set ℕ) ∧
    E₄ ∉ ({0, 1, t - 1, t, t + 1, 2 * t - 1} : Set ℕ) := by
  obtain ⟨hE2, hE3, hE4⟩ := odd_mul_special_mod ht hJ₀_pos hJ₀_lt hJ₀_ne_t hJ₀_odd
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot ⊢
  rcases hnot with ⟨h1, ht1, htp, h2t⟩; rw [hE2, hE3, hE4]
  refine ⟨⟨by omega, h1, ht1, hJ₀_ne_t, htp, h2t⟩, ?_, ?_, by omega⟩ <;> split_ifs <;> omega

private lemma eps_facts {E : Type*} [Field E] {t q : ℕ} (ht : 2 ≤ t) (hq_odd : Odd q) {ε : E}
    (hε : ε = 1 ∨ (ε = -1 ∧ Even t)) :
    ε ≠ 0 ∧ ε⁻¹ = ε ∧ ε * ε = 1 ∧ ε ^ t = 1 ∧ ε ^ (t - 2) = 1 ∧ ∀ k : ℕ, ε ^ (q ^ k) = ε := by
  rcases hε with rfl | ⟨rfl, ⟨r, rfl⟩⟩
  · exact ⟨one_ne_zero, inv_one, one_mul 1, one_pow _, one_pow _, fun _ ↦ one_pow _⟩
  · exact ⟨neg_ne_zero.mpr one_ne_zero, by norm_num, by ring, Even.neg_one_pow ⟨r, by ring⟩,
      Even.neg_one_pow ⟨r - 1, by omega⟩, fun _ ↦ hq_odd.pow.neg_one_pow⟩

private lemma sign_unit_facts {E : Type*} [Field E] {q : ℕ} (hq_odd : Odd q) {u : E}
    (hu : u = 1 ∨ u = -1) : u ≠ 0 ∧ u ^ 2 = 1 ∧ ∀ k : ℕ, u ^ (q ^ k) = u := by
  rcases hu with rfl | rfl
  · exact ⟨one_ne_zero, one_pow 2, fun _ ↦ one_pow _⟩
  · exact ⟨neg_ne_zero.mpr one_ne_zero, by ring, fun _ ↦ hq_odd.pow.neg_one_pow⟩

section
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

omit [Field F] [Algebra F E] [Finite E] in
private lemma familyIII_prod_eq_one_of_a_ne_zero {t : ℕ} (ht : 4 < t) (e a d k₁ k₂ : E)
    (ha0 : a ≠ 0) (hd0 : d ≠ 0) (h1 : d * e = k₁ * a ^ (Nat.card F ^ 1))
    (h2 : d = k₂ * a ^ (Nat.card F ^ (t - 1))) (hprod_k : ProdAGoal F t a k₁ k₂) :
    ∏ i ∈ Finset.range t, e ^ (Nat.card F ^ i) = 1 := by
  set q := Nat.card F; have hpow_ne (r : ℕ) : a ^ (q ^ r) ≠ 0 := pow_ne_zero _ ha0
  have he_eq : e = (k₁ * k₂⁻¹) * a ^ (q ^ 1) * (a ^ (q ^ (t - 1)))⁻¹ := by
    rw [← inv_mul_cancel_left₀ hd0 e, h1, h2, mul_inv]; ring
  have hsplit : ∏ i ∈ Finset.range t, e ^ (q ^ i) = (∏ i ∈ Finset.range t, (k₁ * k₂⁻¹) ^ (q ^ i)) *
      ((∏ i ∈ Finset.range t, a ^ (q ^ (i + 1))) *
        (∏ i ∈ Finset.range t, a ^ (q ^ (i + (t - 1))))⁻¹) := by
    rw [Finset.prod_congr rfl fun i _ ↦ by
      rw [he_eq, mul_pow, mul_pow, inv_pow, pow_natCard_mul, pow_natCard_mul, add_comm 1 i,
        add_comm (t - 1) i], Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, mul_assoc]
  have hnum : ∏ i ∈ Finset.range t, a ^ (q ^ (i + 1)) =
      (∏ i ∈ Finset.range (t - 2), a ^ (q ^ (i + 1))) * (a ^ (q ^ (t - 1)) * a ^ (q ^ t)) := by
    rw [prod_range_sub_two_add _ (by omega : 2 ≤ t), show t - 2 + 1 = t - 1 by omega,
      show t - 1 + 1 = t by omega]
  have hden : ∏ i ∈ Finset.range t, a ^ (q ^ (i + (t - 1))) = (a ^ (q ^ (t - 1)) * a ^ (q ^ t)) *
      ((∏ i ∈ Finset.range (t - 2), (a ^ (q ^ t) * a⁻¹) ^ (q ^ (i + 1))) *
        ∏ i ∈ Finset.range (t - 2), a ^ (q ^ (i + 1))) := by
    rw [prod_range_two_add _ (by omega : 2 ≤ t), zero_add, show 1 + (t - 1) = t by omega,
      ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [mul_pow, inv_pow, pow_natCard_mul, show t + (i + 1) = i + 2 + (t - 1) by omega,
      mul_assoc, inv_mul_cancel₀ (hpow_ne _), mul_one]
  have hP : ∏ i ∈ Finset.range (t - 2), a ^ (q ^ (i + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hpow_ne _
  have hA : ∏ i ∈ Finset.range (t - 2), (a ^ (q ^ t) * a⁻¹) ^ (q ^ (i + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (mul_ne_zero (hpow_ne _) (inv_ne_zero ha0))
  rw [hsplit, hnum, hden]; refine Eq.trans ?_ hprod_k; dsimp only [q] at hP hA ⊢
  field_simp [hP, hpow_ne (t - 1), hpow_ne t, hA]

omit [Field F] [Algebra F E] [Finite E] in
private lemma familyIII_prod_eq_one_of_a_zero {t : ℕ} (ht : 4 < t) (hq_odd : Odd (Nat.card F))
    (e b k₁ k₂ : E) (he_mid : e ^ (Nat.card F ^ t) = e) (hb0 : b ≠ 0)
    (he_tm1 : e ^ (Nat.card F ^ (t - 1)) =
      -(k₁ * k₂⁻¹) * b ^ (Nat.card F ^ 1) * (b ^ (Nat.card F ^ (t - 1)))⁻¹)
    (hprod_k : ProdBGoal F t b k₁ k₂) : ∏ i ∈ Finset.range t, e ^ (Nat.card F ^ i) = 1 := by
  set q := Nat.card F; have hpow_ne (r : ℕ) : b ^ (q ^ r) ≠ 0 := pow_ne_zero _ hb0
  have he_eq : e = -(k₁ * k₂⁻¹) ^ (q ^ 1) * b ^ (q ^ 2) * (b ^ (q ^ t))⁻¹ := by
    have hp := congrArg (· ^ (q ^ 1)) he_tm1
    rwa [pow_natCard_mul, show t - 1 + 1 = t by omega, he_mid, mul_pow, mul_pow, inv_pow,
      neg_pow_odd hq_odd.pow, pow_natCard_mul, pow_natCard_mul, show 1 + 1 = 2 by omega,
      show t - 1 + 1 = t by omega] at hp
  have hsplit : ∏ i ∈ Finset.range t, e ^ (q ^ i) =
      (-1 : E) ^ t * (∏ i ∈ Finset.range t, (k₁ * k₂⁻¹) ^ (q ^ (i + 1))) *
        ((∏ i ∈ Finset.range t, b ^ (q ^ (i + 2))) *
          (∏ i ∈ Finset.range t, b ^ (q ^ (t + i)))⁻¹) := by
    rw [Finset.prod_congr rfl fun i _ ↦ by
        rw [he_eq, mul_pow, mul_pow, inv_pow, neg_pow_odd hq_odd.pow, neg_eq_neg_one_mul,
          pow_natCard_mul, pow_natCard_mul, pow_natCard_mul, add_comm 1 i, add_comm 2 i],
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, Finset.prod_inv_distrib]; ring
  have hnum : ∏ i ∈ Finset.range t, b ^ (q ^ (i + 2)) =
      (((b ^ (q ^ t) * b⁻¹) * (b ^ (q ^ t) * b⁻¹) ^ (q ^ 1)) * (b ^ (q ^ 0) * b ^ (q ^ 1))) *
        ∏ i ∈ Finset.range (t - 2), b ^ (q ^ (i + 2)) := by
    rw [prod_range_sub_two_add _ (by omega : 2 ≤ t), show t - 2 + 2 = t by omega,
      show t - 1 + 2 = t + 1 by omega,
      show b ^ (q ^ t) * b ^ (q ^ (t + 1)) = ((b ^ (q ^ t) * b⁻¹) * (b ^ (q ^ t) * b⁻¹) ^ (q ^ 1)) *
        (b ^ (q ^ 0) * b ^ (q ^ 1)) by
          rw [mul_pow, inv_pow, pow_natCard_mul, pow_zero, pow_one, pow_one]; field_simp [hb0]]
    ring
  have hden : ∏ i ∈ Finset.range t, b ^ (q ^ (t + i)) =
      (∏ k ∈ Finset.range t, (b ^ (q ^ t) * b⁻¹) ^ (q ^ k)) *
        ((b ^ (q ^ 0) * b ^ (q ^ 1)) * ∏ i ∈ Finset.range (t - 2), b ^ (q ^ (i + 2))) := by
    rw [← prod_range_two_add (fun i ↦ b ^ (q ^ i)) (by omega : 2 ≤ t), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [mul_pow, inv_pow, pow_natCard_mul, pow_add, mul_assoc, inv_mul_cancel₀ (hpow_ne k), mul_one]
  have hP0 : ∏ i ∈ Finset.range (t - 2), b ^ (q ^ (i + 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hpow_ne _
  rw [hsplit, hnum, hden]; refine Eq.trans ?_ hprod_k; dsimp only [q] at hP0 ⊢
  field_simp [hpow_ne 0, hpow_ne 1, hP0]

omit [Finite E] in
private lemma evalCoeff_quad_sum_off (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t)
    {E₁ E₂ E₃ E₄ : ℕ} (hE₁ : E₁ < 2 * t) (hE₂ : E₂ < 2 * t) (hE₃ : E₃ < 2 * t)
    (hE₄ : E₄ < 2 * t) (w₃ w₄ a b c d e : E)
    (h1 : E₁ ∉ ({0, 1, t - 1, t, t + 1, 2 * t - 1} : Set ℕ))
    (h2 : E₂ ∉ ({0, 1, t - 1, t, t + 1, 2 * t - 1} : Set ℕ))
    (h3 : E₃ ∉ ({0, 1, t - 1, t, t + 1, 2 * t - 1} : Set ℕ))
    (h4 : E₄ ∉ ({0, 1, t - 1, t, t + 1, 2 * t - 1} : Set ℕ))
    (hcoeff : ∀ i : ℕ, evalCoeff (2 * t) (blockTerms F t E₁ 1 a b e ++
        blockTerms F t E₂ 1 a b e ++ blockTerms F t E₃ w₃ a b e ++
        blockTerms F t E₄ w₄ a b e) i = evalCoeff (2 * t) (rhsTerms t c d e) i) :
    c = 0 ∧ d = 0 := by
  have ht3 : 3 ≤ t := by omega
  obtain ⟨hr0, _, hrt1, _, hr2t1, _⟩ := evalCoeff_rhs_eqs ht3 c d e
  refine ⟨?_, ?_⟩
  · have h0 := hcoeff 0
    simp only [evalCoeff_append, (evalCoeff_blockTerms_off ht3 hE₁ h1 1 a b e).1,
      (evalCoeff_blockTerms_off ht3 hE₂ h2 1 a b e).1,
      (evalCoeff_blockTerms_off ht3 hE₃ h3 w₃ a b e).1,
      (evalCoeff_blockTerms_off ht3 hE₄ h4 w₄ a b e).1, add_zero, hr0] at h0; exact h0.symm
  · have hadd := congrArg₂ (· + ·) (hcoeff (t - 1)) (hcoeff (2 * t - 1))
    simp only [evalCoeff_append] at hadd
    exact (mul_eq_zero.mp (by
      linear_combination -hadd - hrt1 - hr2t1 +
        (evalCoeff_blockTerms_off (F := F) ht3 hE₁ h1 (1 : E) a b e).2 +
        (evalCoeff_blockTerms_off (F := F) ht3 hE₂ h2 (1 : E) a b e).2 +
        (evalCoeff_blockTerms_off (F := F) ht3 hE₃ h3 w₃ a b e).2 +
        (evalCoeff_blockTerms_off (F := F) ht3 hE₄ h4 w₄ a b e).2 :
      2 * d = 0)).resolve_left (two_ne_zero_ext hchar)

private lemma prod_eq_one_of_quad_four_blocks {t : ℕ} (hchar : ringChar F ≠ 2)
    (hn : Module.finrank F E = 2 * t) (ht : 4 < t) {e a b c d : E}
    (he_mid : e ^ (Nat.card F ^ t) = e) (hdet : a * d - b * c ≠ 0) (k₁ k₂ k₃ k₄ : E)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hkill_e0 : ∀ w₀ ∈ skewSubspace F E t, e = 0 → a = 0 → d = 0 → c * w₀ = 0)
    (hcoeff : ∀ i : ℕ, evalCoeff (2 * t) (blockTerms F t 1 k₁ a b e ++
        blockTerms F t (t - 1) k₂ a b e ++ blockTerms F t (t + 1) k₃ a b e ++
        blockTerms F t (2 * t - 1) k₄ a b e) i = evalCoeff (2 * t) (rhsTerms t c d e) i)
    (hprod_a : a ≠ 0 → d ≠ 0 → d * e = k₁ * a ^ (Nat.card F ^ 1) →
      d = k₂ * a ^ (Nat.card F ^ (t - 1)) → -(d * e) = k₃ * a ^ (Nat.card F ^ (t + 1)) →
      d = k₄ * a ^ (Nat.card F ^ (2 * t - 1)) → ProdAGoal F t a k₁ k₂)
    (hprod_b : e ^ (Nat.card F ^ t) = e → b ≠ 0 →
      k₃ * b ^ (Nat.card F ^ (t + 1)) = k₁ * b ^ (Nat.card F ^ 1) →
      k₂ * b ^ (Nat.card F ^ (t - 1)) + k₄ * b ^ (Nat.card F ^ (2 * t - 1)) = 0 →
      e ^ (Nat.card F ^ (t - 1)) =
        -(k₁ * k₂⁻¹) * b ^ (Nat.card F ^ 1) * (b ^ (Nat.card F ^ (t - 1)))⁻¹ →
      ProdBGoal F t b k₁ k₂) : ∏ i ∈ Finset.range t, e ^ (Nat.card F ^ i) = 1 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F; have hq_odd : Odd q := (odd_and_three_le_natCard (F := F) (E := E) hchar).1
  obtain ⟨_, hr1, hrt1, hrtp, hr2t1, hrt, hroff⟩ := evalCoeff_rhs_eqs (by omega : 3 ≤ t) c d e
  have hc_at (i : ℕ) := hcoeff i; simp only [evalCoeff_append] at hc_at
  have h1' : k₁ * a ^ (q ^ 1) = d * e := by
    simpa (disch := omega) only [evalCoeff_blockTerms_expand, hr1, ite_true, ite_eq_right,
      add_zero] using hc_at 1
  have ht1' : k₂ * a ^ (q ^ (t - 1)) = d := by
    simpa (disch := omega) only [evalCoeff_blockTerms_expand, hrt1, ite_true, ite_eq_right,
      add_zero, zero_add] using hc_at (t - 1)
  have htp' : k₃ * a ^ (q ^ (t + 1)) = -(d * e) := by
    simpa (disch := omega) only [evalCoeff_blockTerms_expand, hrtp, ite_true, ite_eq_right,
      add_zero, zero_add] using hc_at (t + 1)
  have h2t1' : k₄ * a ^ (q ^ (2 * t - 1)) = d := by
    simpa (disch := omega) only [evalCoeff_blockTerms_expand, hr2t1, ite_true, ite_eq_right,
      add_zero, zero_add] using hc_at (2 * t - 1)
  have h2' : k₁ * b ^ (q ^ 1) * e ^ (q ^ 1) - k₃ * b ^ (q ^ (t + 1)) * e ^ (q ^ (t + 1)) = 0 := by
    have h := hc_at 2
    simp (disch := omega) only [evalCoeff_blockTerms_expand, hroff 2 (by omega) (by simp; omega),
      true_or, ite_true, ite_eq_left, ite_eq_right, add_zero, zero_add, mul_pow] at h
    linear_combination h
  have htm2' : k₂ * b ^ (q ^ (t - 1)) + k₄ * b ^ (q ^ (2 * t - 1)) = 0 := by
    have h := hc_at (t - 2)
    simp (disch := omega) only [evalCoeff_blockTerms_expand,
      hroff (t - 2) (by omega) (by simp; omega), ite_eq_left, ite_eq_right, add_zero, zero_add]
      at h; linear_combination h
  have ht0' : k₁ * b ^ (q ^ 1) + k₃ * b ^ (q ^ (t + 1)) + (k₂ * b ^ (q ^ (t - 1)) *
      e ^ (q ^ (t - 1)) - k₄ * b ^ (q ^ (2 * t - 1)) * e ^ (q ^ (2 * t - 1))) = 0 := by
    have h := hc_at t
    simp (disch := omega) only [evalCoeff_blockTerms_expand, hrt, ite_eq_left, ite_eq_right,
      add_zero, zero_add, mul_pow] at h; linear_combination h
  have he0 : e ≠ 0 := fun hez ↦ by
    have ha0 : a = 0 := by
      rw [hez, mul_zero] at h1'
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1').resolve_left hk₁)
    have hd0 : d = 0 := by
      rw [ha0, zero_pow (pow_ne_zero _ Nat.card_pos.ne'), mul_zero] at ht1'; exact ht1'.symm
    obtain ⟨w₀, hw₀_mem, hw₀_ne, _⟩ := exists_skewSubspace_basis_elem hchar (by omega : 1 ≤ t) hn
    have hc0 : c = 0 :=
      (mul_eq_zero.mp (hkill_e0 w₀ hw₀_mem hez ha0 hd0)).resolve_right hw₀_ne
    exact hdet (by rw [ha0, hc0]; ring)
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := fun hb ↦ hdet (by rw [ha0, hb]; ring)
    have he_t1 : e ^ (q ^ (t + 1)) = e ^ (q ^ 1) := by
      rw [show t + 1 = 1 + t by omega, pow_add, mul_comm (q ^ 1), pow_mul, he_mid]
    have he_2t1 : e ^ (q ^ (2 * t - 1)) = e ^ (q ^ (t - 1)) := by
      rw [show 2 * t - 1 = (t - 1) + t by omega, pow_add, mul_comm (q ^ (t - 1)), pow_mul, he_mid]
    have hkb1 : k₃ * b ^ (q ^ (t + 1)) = k₁ * b ^ (q ^ 1) := by
      rw [he_t1] at h2'
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (by rw [← h2']; ring :
        (k₁ * b ^ (q ^ 1) - k₃ * b ^ (q ^ (t + 1))) * e ^ (q ^ 1) = 0)).resolve_right
          (pow_ne_zero _ he0))).symm
    have he_tm1 : e ^ (q ^ (t - 1)) = -(k₁ * k₂⁻¹) * b ^ (q ^ 1) * (b ^ (q ^ (t - 1)))⁻¹ := by
      have ht0'' := ht0'; rw [he_2t1, hkb1] at ht0''
      have hz := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp (by
        linear_combination ht0'' + e ^ (q ^ (t - 1)) * htm2' :
        2 * (k₁ * b ^ (q ^ 1) + k₂ * b ^ (q ^ (t - 1)) * e ^ (q ^ (t - 1))) = 0)).resolve_left
          (two_ne_zero_ext hchar))
      field_simp [hk₂, pow_ne_zero (q ^ (t - 1)) hb0]; linear_combination hz
    exact familyIII_prod_eq_one_of_a_zero ht hq_odd e b k₁ k₂ he_mid hb0 he_tm1
      (hprod_b he_mid hb0 hkb1 htm2' he_tm1)
  · have hd0 : d ≠ 0 := fun hdz ↦ by
      rw [hdz] at ht1'; exact ha0 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ht1').resolve_left hk₂))
    exact familyIII_prod_eq_one_of_a_ne_zero ht e a d k₁ k₂ ha0 hd0 h1'.symm ht1'.symm
      (hprod_a ha0 hd0 h1'.symm ht1'.symm htp'.symm h2t1'.symm)

private lemma hh_pow_facts (hchar : ringChar F ≠ 2) {t : ℕ} (hn : Module.finrank F E = 2 * t)
    {h : E} (hh : h ^ (Nat.card F ^ t + 1) = -1) :
    h ≠ 0 ∧ Odd (Nat.card F) ∧ h ^ (Nat.card F ^ t) = -h⁻¹ ∧
      h ^ (Nat.card F ^ (t + 1)) = -(h ^ Nat.card F)⁻¹ ∧
      h ^ (Nat.card F ^ (2 * t - 1)) = -(h ^ (Nat.card F ^ (t - 1)))⁻¹ := by
  have hh0 : h ≠ 0 := (ne_zero_and_zpow_of_pow_add_one_eq_neg_one hh 0).1
  have hq_odd : Odd (Nat.card F) := (odd_and_three_le_natCard (F := F) (E := E) hchar).1
  have hht : h ^ (Nat.card F ^ t) = -h⁻¹ := by
    have hm : h ^ (Nat.card F ^ t) * h = -1 := by simpa only [pow_succ] using hh
    rw [← mul_inv_cancel_right₀ hh0 (h ^ (Nat.card F ^ t)), hm, neg_one_mul]
  refine ⟨hh0, hq_odd, hht, ?_, ?_⟩
  · have hp := congrArg (· ^ Nat.card F) hht
    rwa [pow_natCard_pow_one, neg_pow_odd hq_odd, inv_pow] at hp
  · rw [pow_natCard_pow_eq_of_modEq hn (by rw [show 2 * t - 1 = t + (t - 1) by omega]),
      ← pow_natCard_mul, hht, neg_pow_odd hq_odd.pow, inv_pow]

private lemma h_tm1_eq_q {t : ℕ} (ht : 1 ≤ t) {h : E} (hht : h ^ (Nat.card F ^ t) = -h⁻¹)
    (hq2 : h ^ (Nat.card F ^ 2) = -h⁻¹) : h ^ (Nat.card F ^ (t - 1)) = h ^ Nat.card F :=
  pow_natCard_inj (by
    rw [pow_natCard_pow_one, show t - 1 + 1 = t by omega, hht, ← hq2, ← pow_mul, ← sq])

private lemma prod_range_h_inv_hq_inv (hchar : ringChar F ≠ 2) {t : ℕ} (ht : 4 < t) {h : E}
    (hh0 : h ≠ 0) (hht : h ^ (Nat.card F ^ t) = -h⁻¹) (hq2 : h ^ (Nat.card F ^ 2) = -h⁻¹) :
    ∏ i ∈ Finset.range (t - 2), (h⁻¹ * (h ^ Nat.card F)⁻¹) ^ (Nat.card F ^ (i + 1)) =
      (-1 : E) ^ t := by
  set q := Nat.card F; have hq_odd : Odd q := (odd_and_three_le_natCard (F := F) (E := E) hchar).1
  have hneg_pow (k : ℕ) : (-1 : E) ^ (q ^ k) = -1 := hq_odd.pow.neg_one_pow
  have hq3 : h ^ (q ^ 3) = -(h ^ q)⁻¹ := by
    have hp := congrArg (· ^ q) hq2; rwa [pow_natCard_pow_one, neg_pow_odd hq_odd, inv_pow] at hp
  have hq4 : h ^ (q ^ 4) = h := by
    have hp := congrArg (· ^ (q ^ 2)) hq2
    rwa [pow_natCard_mul, neg_pow_odd hq_odd.pow, inv_pow, hq2, inv_neg, inv_inv, neg_neg] at hp
  have hmod4 (k : ℕ) : h ^ (q ^ (k % 4)) = h ^ (q ^ k) := by
    rw [show k = k % 4 + 4 * (k / 4) by omega]
    induction (k / 4) with
    | zero => simp
    | succ r ih =>
      rw [mul_add, mul_one, ← add_assoc, add_comm _ 4, ← pow_natCard_mul, hq4, Nat.add_mod_left, ih]
  have hsq (hu : h = -h⁻¹) : h ^ 2 = -1 := by
    rw [sq]; nth_rw 2 [hu]; rw [mul_neg, mul_inv_cancel₀ hh0]
  have hpair_eq (k : ℕ) : h ^ (q ^ k) * h ^ (q ^ (k + 2)) = -1 := by
    have hp := congrArg (· ^ (q ^ k))
      (by rw [hq2, mul_neg, mul_inv_cancel₀ hh0] : h * h ^ (q ^ 2) = -1)
    rwa [mul_pow, pow_natCard_mul, add_comm 2 k, hneg_pow] at hp
  let u : ℕ → E := fun i ↦ (h⁻¹ * (h ^ q)⁻¹) ^ (q ^ i)
  have hu_eq (i : ℕ) : u i = (h ^ (q ^ i))⁻¹ * (h ^ (q ^ (i + 1)))⁻¹ := by
    dsimp [u]; rw [mul_pow, inv_pow, inv_pow, pow_natCard_succ]
  have hpair2 (a : ℕ) : u a * u (a + 2) = 1 := by
    rw [hu_eq, hu_eq, show (h ^ (q ^ a))⁻¹ * (h ^ (q ^ (a + 1)))⁻¹ *
        ((h ^ (q ^ (a + 2)))⁻¹ * (h ^ (q ^ (a + 3)))⁻¹) =
      (h ^ (q ^ a) * h ^ (q ^ (a + 2)))⁻¹ * (h ^ (q ^ (a + 1)) * h ^ (q ^ (a + 3)))⁻¹ by
        rw [mul_inv, mul_inv]; ring, hpair_eq, hpair_eq]; norm_num
  have hfour (s b : ℕ) : ∏ i ∈ Finset.range (4 * b), u (i + s) = 1 := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [mul_add, mul_one, Finset.prod_range_add, ih, one_mul, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, add_zero]
      calc _ = (u (4 * b + s) * u (4 * b + s + 2)) *
          (u (4 * b + 1 + s) * u (4 * b + 1 + s + 2)) := by
            rw [show 4 * b + s + 2 = 4 * b + 2 + s by omega,
              show 4 * b + 1 + s + 2 = 4 * b + 3 + s by omega]; ring
        _ = 1 := by rw [hpair2, hpair2, one_mul]
  have hodd_case (hto : Odd t) (hhq : h ^ q = h) (hh2 : h ^ 2 = -1) :
      ∏ i ∈ Finset.range (t - 2), u (i + 1) = (-1 : E) ^ t := by
    have hu_neg (i : ℕ) : u i = -1 := by
      dsimp [u]; rw [hhq, ← mul_inv, ← sq, hh2]; simp [hneg_pow]
    rw [Finset.prod_congr rfl fun i _ ↦ hu_neg (i + 1), Finset.prod_const, Finset.card_range,
      Odd.neg_one_pow (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hto; omega)), hto.neg_one_pow]
  change ∏ i ∈ Finset.range (t - 2), u (i + 1) = (-1 : E) ^ t
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with hm | hm | hm | hm
  · have hh2 : h ^ 2 = -1 := hsq (by simpa [← hmod4 t, hm] using hht)
    rw [show t - 2 = 2 + 4 * ((t - 4) / 4) by omega, Finset.prod_range_add,
      show ∏ i ∈ Finset.range (4 * ((t - 4) / 4)), u (2 + i + 1) = 1 from by
        simpa only [show ∀ i, 2 + i + 1 = i + 3 by intro i; omega] using hfour 3 ((t - 4) / 4),
      mul_one, Finset.prod_range_succ, Finset.prod_range_one, zero_add, show (1 : ℕ) + 1 = 2 by rfl,
      hu_eq 1, hu_eq 2,
      show (h ^ (q ^ 1))⁻¹ * (h ^ (q ^ 2))⁻¹ * ((h ^ (q ^ 2))⁻¹ * (h ^ (q ^ 3))⁻¹) =
        (h ^ (q ^ 1) * h ^ (q ^ (1 + 2)))⁻¹ * ((h ^ (q ^ 2)) ^ 2)⁻¹ by
          field_simp [pow_ne_zero _ hh0],
      hpair_eq 1, show (h ^ (q ^ 2)) ^ 2 = -1 by
        rw [← pow_mul, mul_comm (q ^ 2) 2, pow_mul, hh2, hneg_pow],
      Even.neg_one_pow ⟨t / 2, by omega⟩]; norm_num
  · have hqt : h ^ q = -h⁻¹ := by simpa [← hmod4 t, hm] using hht
    have hhq : h ^ q = h := (pow_natCard_inj (by rw [← pow_mul, ← sq, hq2, ← hqt])).symm
    exact hodd_case ⟨t / 2, by omega⟩ hhq (hsq (hhq.symm.trans hqt))
  · rw [show t - 2 = 4 * ((t - 2) / 4) by omega, hfour 1 ((t - 2) / 4),
      Even.neg_one_pow ⟨t / 2, by omega⟩]
  · have hhq : h ^ q = h := by
      have h1 := hht; rw [← hmod4 t, hm, hq3] at h1; exact inv_inj.mp (neg_inj.mp h1)
    exact hodd_case ⟨t / 2, by omega⟩ hhq (hsq (by rw [← hq2, sq q, pow_mul, hhq, hhq]))

private lemma ratio_pow_tm1_eq {t : ℕ} (hn : Module.finrank F E = 2 * t) (ht : 4 < t)
    {a d k₂ k₄ : E} (hd0 : d ≠ 0) (hk₂ : k₂ ≠ 0) (hk₄ : k₄ ≠ 0)
    (h2 : d = k₂ * a ^ (Nat.card F ^ (t - 1))) (h4 : d = k₄ * a ^ (Nat.card F ^ (2 * t - 1))) :
    (a ^ (Nat.card F ^ t) * a⁻¹) = (k₂ * k₄⁻¹) ^ (Nat.card F ^ (t + 1)) := by
  set q := Nat.card F; set α := a ^ (q ^ t) * a⁻¹
  have h1 : α ^ (q ^ (t - 1)) = k₂ * k₄⁻¹ := by
    rw [mul_pow, inv_pow, pow_natCard_mul, show t + (t - 1) = 2 * t - 1 by omega,
      show a ^ (q ^ (2 * t - 1)) = d * k₄⁻¹ by rw [h4]; field_simp [hk₄],
      show a ^ (q ^ (t - 1)) = d * k₂⁻¹ by rw [h2]; field_simp [hk₂]]
    field_simp [hd0, hk₂, hk₄]
  have h2t : α ^ (q ^ (2 * t)) = α := by
    simpa [q] using pow_natCard_pow_eq_of_modEq hn (by simp : (2 * t) % (2 * t) = 0 % (2 * t)) α
  have hp := congrArg (· ^ (q ^ (t + 1))) h1
  rwa [pow_natCard_mul, show t - 1 + (t + 1) = 2 * t by omega, h2t] at hp

private lemma lam_pow_facts {t : ℕ} (hn : Module.finrank F E = 2 * t) {b k₁ k₃ : E} (hb0 : b ≠ 0)
    (hk₃ : k₃ ≠ 0) (hkb1 : k₃ * b ^ (Nat.card F ^ (t + 1)) = k₁ * b ^ (Nat.card F ^ 1)) :
    (b ^ (Nat.card F ^ t) * b⁻¹) ^ (Nat.card F ^ (2 * t)) = b ^ (Nat.card F ^ t) * b⁻¹ ∧
    (∀ k : ℕ, b ^ (Nat.card F ^ (t + k)) =
      (b ^ (Nat.card F ^ t) * b⁻¹) ^ (Nat.card F ^ k) * b ^ (Nat.card F ^ k)) ∧
    (b ^ (Nat.card F ^ t) * b⁻¹) ^ (Nat.card F ^ 1) = k₁ * k₃⁻¹ := by
  set q := Nat.card F; set lam := b ^ (q ^ t) * b⁻¹
  have hbk (k : ℕ) : b ^ (q ^ (t + k)) = lam ^ (q ^ k) * b ^ (q ^ k) := by
    rw [mul_pow, inv_pow, pow_natCard_mul, pow_add, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hb0), mul_one]
  refine ⟨by simpa [q] using
    pow_natCard_pow_eq_of_modEq hn (by simp : (2 * t) % (2 * t) = 0 % (2 * t)) lam, hbk, ?_⟩
  have hm : k₃ * lam ^ (q ^ 1) = k₁ :=
    mul_right_cancel₀ (pow_ne_zero _ hb0) (by rw [mul_assoc, ← hbk 1]; exact hkb1)
  rw [← inv_mul_cancel_left₀ hk₃ (lam ^ (q ^ 1)), hm, mul_comm]

private lemma quad_general_prod_a (hchar : ringChar F ≠ 2) {t : ℕ}
    (hn : Module.finrank F E = 2 * t) (ht : 4 < t)
    {a d e k₁ k₂ k₃ k₄ h ε : E} (hh : h ^ (Nat.card F ^ t + 1) = -1)
    (hε : ε = 1 ∨ (ε = -1 ∧ Even t))
    (hspec : (k₁ = 1 ∧ k₂ = 1 ∧ k₃ = ε * h * h ^ Nat.card F ∧
        k₄ = -(ε * h * h ^ (Nat.card F ^ (t - 1)))) ∨
      (k₁ = ε * h * (h ^ Nat.card F)⁻¹ ∧ k₂ = -(ε * h * (h ^ (Nat.card F ^ (t - 1)))⁻¹) ∧
        k₃ = 1 ∧ k₄ = 1))
    (ha0 : a ≠ 0) (hd0 : d ≠ 0) (h1 : d * e = k₁ * a ^ (Nat.card F ^ 1))
    (h2 : d = k₂ * a ^ (Nat.card F ^ (t - 1))) (h3 : -(d * e) = k₃ * a ^ (Nat.card F ^ (t + 1)))
    (h4 : d = k₄ * a ^ (Nat.card F ^ (2 * t - 1))) : ProdAGoal F t a k₁ k₂ := by
  dsimp only [ProdAGoal]; set q := Nat.card F
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  obtain ⟨hh0, hq_odd, hht, hht1, _⟩ := hh_pow_facts hchar hn hh
  have hpow_ne (r : ℕ) : h ^ r ≠ 0 := pow_ne_zero r hh0
  obtain ⟨hε0, hε_inv, hε_sq, _, hε_tm2, hε_pow⟩ := eps_facts (by omega : 2 ≤ t) hq_odd hε
  obtain ⟨hk1, hk2, hk3, hk4⟩ : k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₃ ≠ 0 ∧ k₄ ≠ 0 := by
    rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [hh0, hpow_ne, hε0]
  have he0 : e ≠ 0 := fun hez ↦ by
    rw [hez, mul_zero] at h1; exact mul_ne_zero hk1 (pow_ne_zero _ ha0) h1.symm
  set α := a ^ (q ^ t) * a⁻¹
  have hα_eq : α = (k₂ * k₄⁻¹) ^ (q ^ (t + 1)) := ratio_pow_tm1_eq hn ht hd0 hk2 hk4 h2 h4
  have hα_1 : α ^ (q ^ 1) = -(k₁ * k₃⁻¹) := by
    rw [mul_pow, inv_pow, pow_natCard_mul,
      show a ^ (q ^ (t + 1)) = -(d * e) * k₃⁻¹ by rw [h3]; field_simp [hk3],
      show a ^ (q ^ 1) = d * e * k₁⁻¹ by rw [h1]; field_simp [hk1]]; field_simp [hd0, he0, hk1, hk3]
  have h2t0 := pow_natCard_pow_eq_of_modEq hn (by simp : (2 * t) % (2 * t) = 0 % (2 * t)) h
  rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have hα_val : α = ε * h ^ q * h⁻¹ := by
      rw [hα_eq, one_mul, inv_neg, neg_pow_odd hq_odd.pow, inv_pow, mul_pow, mul_pow, hε_pow,
        hht1, pow_natCard_mul, show t - 1 + (t + 1) = 2 * t by omega, h2t0, pow_zero, pow_one,
        mul_inv, mul_inv, neg_inv, inv_inv, hε_inv]; ring
    have hq2 : h ^ (q ^ 2) = -h⁻¹ := by
      have hp : (ε * h ^ q * h⁻¹) ^ (q ^ 1) = ε * h ^ (q ^ 2) * (h ^ q)⁻¹ := by
        rw [mul_pow, mul_pow, inv_pow, hε_pow, pow_natCard_succ, pow_one]
      rw [← hα_val, hα_1, one_mul] at hp; have hm := congrArg (· * (ε * h * h ^ q)) hp
      field_simp [mul_ne_zero hε0 hh0, hpow_ne q] at hm
      rw [show ε ^ 2 = 1 by rw [sq, hε_sq], one_mul] at hm
      rw [← mul_inv_cancel_right₀ hh0 (h ^ (q ^ 2)), mul_comm _ h, ← hm, neg_one_mul]
    have hprod_rng : ∏ i ∈ Finset.range (t - 2), α ^ (q ^ (i + 1)) = 1 := by
      rw [Finset.prod_congr rfl fun i _ ↦ by
            rw [hα_val, mul_pow, mul_pow, inv_pow, hε_pow, pow_natCard_succ,
              show i + 1 + 1 = i + 2 by omega, mul_assoc],
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hε_tm2, one_mul,
        prod_range_ratio_div (fun k ↦ h ^ (q ^ (k + 1))) (fun _ ↦ hpow_ne _) (t - 2),
        show t - 2 + 1 = t - 1 by omega, show (0 : ℕ) + 1 = 1 by omega, pow_one,
        h_tm1_eq_q (by omega) hht hq2, mul_inv_cancel₀ (hpow_ne q)]
    simp [hprod_rng]
  · have hα_val : α = ε * h⁻¹ * (h ^ q)⁻¹ := by
      rw [hα_eq, inv_one, mul_one, neg_pow_odd hq_odd.pow, mul_pow, mul_pow, hε_pow, hht1, inv_pow,
        pow_natCard_mul, show t - 1 + (t + 1) = 2 * t by omega, h2t0, pow_zero, pow_one]; ring
    have hq2 : h ^ (q ^ 2) = -h⁻¹ := by
      have hp : (ε * h⁻¹ * (h ^ q)⁻¹) ^ (q ^ 1) = ε * (h ^ q)⁻¹ * (h ^ (q ^ 2))⁻¹ := by
        rw [mul_pow, mul_pow, inv_pow, inv_pow, hε_pow, pow_natCard_succ, pow_one]
      rw [← hα_val, hα_1, inv_one, mul_one] at hp
      have hm := congrArg (· * (ε * h ^ q)) hp; field_simp [hpow_ne q] at hm
      dsimp only [q] at hm ⊢
      rw [← mul_inv_cancel_right₀ hh0 (h ^ (q ^ 2)),
        show h ^ (q ^ 2) * h = -1 by linear_combination -hm, neg_one_mul]
    have hk12 : ε * h * (h ^ q)⁻¹ * (-(ε * h * (h ^ (q ^ (t - 1)))⁻¹))⁻¹ = -1 := by
      dsimp only [q]; rw [h_tm1_eq_q (by omega) hht hq2]; field_simp [hε0, hh0, hpow_ne q]
    have hprod_rng : ∏ i ∈ Finset.range (t - 2), α ^ (q ^ (i + 1)) = (-1 : E) ^ t := by
      rw [Finset.prod_congr rfl fun i _ ↦ by rw [hα_val, mul_assoc, mul_pow, hε_pow],
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hε_tm2, one_mul,
        prod_range_h_inv_hq_inv hchar ht hh0 hht hq2]
    rw [Finset.prod_congr rfl fun _ _ ↦ by rw [hk12, hq_odd.pow.neg_one_pow], Finset.prod_const,
      Finset.card_range, hprod_rng, mul_inv_cancel₀ (pow_ne_zero t (neg_ne_zero.mpr one_ne_zero))]

private lemma quad_general_prod_b (hchar : ringChar F ≠ 2) {t : ℕ}
    (hn : Module.finrank F E = 2 * t) (ht : 4 < t)
    {e b k₁ k₂ k₃ k₄ h ε : E} (hh : h ^ (Nat.card F ^ t + 1) = -1)
    (hε : ε = 1 ∨ (ε = -1 ∧ Even t))
    (hspec : (k₁ = 1 ∧ k₂ = 1 ∧ k₃ = ε * h * h ^ Nat.card F ∧
        k₄ = -(ε * h * h ^ (Nat.card F ^ (t - 1)))) ∨
      (k₁ = ε * h * (h ^ Nat.card F)⁻¹ ∧ k₂ = -(ε * h * (h ^ (Nat.card F ^ (t - 1)))⁻¹) ∧
        k₃ = 1 ∧ k₄ = 1))
    (he_mid : e ^ (Nat.card F ^ t) = e) (hb0 : b ≠ 0)
    (hkb1 : k₃ * b ^ (Nat.card F ^ (t + 1)) = k₁ * b ^ (Nat.card F ^ 1))
    (ht2 : k₂ * b ^ (Nat.card F ^ (t - 1)) + k₄ * b ^ (Nat.card F ^ (2 * t - 1)) = 0)
    (he_tm1 : e ^ (Nat.card F ^ (t - 1)) =
      -(k₁ * k₂⁻¹) * b ^ (Nat.card F ^ 1) * (b ^ (Nat.card F ^ (t - 1)))⁻¹) :
    ProdBGoal F t b k₁ k₂ := by
  dsimp only [ProdBGoal]; let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F; obtain ⟨hh0, hq_odd, hht, hht1, hht1'⟩ := hh_pow_facts hchar hn hh
  have hpow_ne (r : ℕ) : h ^ r ≠ 0 := pow_ne_zero r hh0
  have hb_ne (r : ℕ) : b ^ (q ^ r) ≠ 0 := pow_ne_zero _ hb0
  obtain ⟨hε0, hε_inv, hε_sq, hε_t, _, hε_pow⟩ := eps_facts (by omega : 2 ≤ t) hq_odd hε
  obtain ⟨hk1, hk2, hk3, hk4⟩ : k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₃ ≠ 0 ∧ k₄ ≠ 0 := by
    rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [hh0, hpow_ne, hε0]
  set lam := b ^ (q ^ t) * b⁻¹; obtain ⟨hlam2t, hbk, hlam_q⟩ := lam_pow_facts hn hb0 hk3 hkb1
  have hb_2t1 := hbk (t - 1); rw [show t + (t - 1) = 2 * t - 1 by omega] at hb_2t1
  have hlam_tm1 : lam ^ (q ^ (t - 1)) = -(k₂ * k₄⁻¹) := by
    have hm : k₂ + k₄ * lam ^ (q ^ (t - 1)) = 0 := mul_right_cancel₀ (hb_ne (t - 1))
      (by rw [add_mul, mul_assoc, ← hb_2t1, zero_mul]; exact ht2)
    rw [← inv_mul_cancel_left₀ hk4 (lam ^ (q ^ (t - 1))), eq_neg_of_add_eq_zero_right hm]; ring
  have he_rel : (k₁ * k₂⁻¹) ^ (q ^ t) * (k₁ * k₃⁻¹) * (-(k₂ * k₄⁻¹))⁻¹ = k₁ * k₂⁻¹ := by
    have he_pow := congrArg (· ^ (q ^ t)) he_tm1
    rw [← pow_mul, mul_comm (q ^ (t - 1)), pow_mul, he_mid, mul_pow, mul_pow, inv_pow,
      neg_pow_odd hq_odd.pow, pow_natCard_mul, pow_natCard_mul, show 1 + t = t + 1 by omega,
      show t - 1 + t = 2 * t - 1 by omega, hbk 1, hb_2t1, hlam_q, hlam_tm1, mul_inv,
      he_tm1] at he_pow
    exact neg_inj.mp (mul_right_cancel₀ (mul_ne_zero (hb_ne 1) (inv_ne_zero (hb_ne (t - 1))))
      (by linear_combination he_pow.symm))
  have hq2_of (htm1 : h ^ (q ^ (t - 1)) = h ^ q) : h ^ (q ^ 2) = -h⁻¹ := by
    have hp := congrArg (· ^ q) htm1
    rwa [pow_natCard_pow_one, show t - 1 + 1 = t by omega, hht, ← pow_mul, ← sq, eq_comm] at hp
  have h2t0 := pow_natCard_pow_eq_of_modEq hn (by simp : (2 * t) % (2 * t) = 0 % (2 * t)) h
  rcases hspec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have htm1_eq : h ^ (q ^ (t - 1)) = h ^ q := by
      simp only [inv_one, one_mul, one_pow, neg_inv, inv_inv, neg_neg] at he_rel
      have hm := congrArg ((ε * h * h ^ q) * ·) he_rel
      rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hε0 hh0) (hpow_ne q)),
        one_mul, mul_one] at hm; exact mul_left_cancel₀ (mul_ne_zero hε0 hh0) hm
    have hq2 := hq2_of htm1_eq
    have hlam_val : lam = (-ε) * h ^ q * h⁻¹ := by
      have hp := congrArg (· ^ (q ^ (t + 1))) hlam_tm1
      rw [pow_natCard_mul, show t - 1 + (t + 1) = 2 * t by omega, hlam2t, one_mul, inv_neg,
        neg_neg, inv_pow, mul_pow, mul_pow, hε_pow, hht1, pow_natCard_mul,
        show t - 1 + (t + 1) = 2 * t by omega, h2t0, pow_zero, pow_one, mul_inv, mul_inv, neg_inv,
        inv_inv, hε_inv] at hp; dsimp only [lam]; rw [hp]; ring
    have hlam_qq : lam * lam ^ (q ^ 1) = -(h ^ 2)⁻¹ := by
      have hlam1 : lam ^ (q ^ 1) = -ε * h ^ (q ^ 2) * (h ^ q)⁻¹ := by
        rw [hlam_val, mul_pow, mul_pow, inv_pow, neg_pow_odd hq_odd.pow, hε_pow,
          pow_natCard_succ, pow_one]
      rw [hlam1, hlam_val, hq2, sq,
        show (-ε * h ^ q * h⁻¹) * (-ε * -h⁻¹ * (h ^ q)⁻¹) =
          (ε * ε) * (h ^ q * (h ^ q)⁻¹) * -(h * h)⁻¹ by rw [mul_inv]; ring,
        hε_sq, mul_inv_cancel₀ (hpow_ne q), one_mul, one_mul]
    have hprod_lam : ∏ i ∈ Finset.range t, lam ^ (q ^ i) = (-1 : E) ^ t * -(h ^ 2)⁻¹ := by
      rw [Finset.prod_congr rfl fun i _ ↦ by
            rw [hlam_val, mul_pow, mul_pow, inv_pow, neg_pow_odd hq_odd.pow, hε_pow,
              pow_natCard_succ, mul_assoc],
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, neg_eq_neg_one_mul ε,
        mul_pow, hε_t, mul_one,
        prod_range_ratio_div (fun k ↦ h ^ (q ^ k)) (fun _ ↦ hpow_ne _) t, pow_zero, pow_one,
        hht, sq, mul_inv]; ring
    rw [inv_one, mul_one, Finset.prod_congr rfl fun _ _ ↦ one_pow _, Finset.prod_const_one,
      mul_one, hlam_qq, hprod_lam, mul_inv_cancel₀ (mul_ne_zero
        (pow_ne_zero t (neg_ne_zero.mpr one_ne_zero)) (neg_ne_zero.mpr (inv_ne_zero (hpow_ne 2))))]
  · let r := (ε * h * (h ^ q)⁻¹) * (-(ε * h * (h ^ (q ^ (t - 1)))⁻¹))⁻¹
    have hr_eq : r = -((h ^ q)⁻¹ * h ^ (q ^ (t - 1))) := by
      dsimp [r]; field_simp [hε0, hh0, hpow_ne q, hpow_ne (q ^ (t - 1))]
    have hr_qt : r ^ (q ^ t) = r⁻¹ := by
      rw [hr_eq, neg_pow_odd hq_odd.pow, mul_pow, inv_pow, pow_natCard_succ, pow_natCard_mul,
        show t - 1 + t = 2 * t - 1 by omega, hht1, hht1', neg_inv, inv_inv, inv_neg, mul_inv,
        inv_inv]; ring
    have hk12 : (ε * h * (h ^ q)⁻¹) * (-(ε * h * (h ^ (q ^ (t - 1)))⁻¹))⁻¹ = -1 := by
      have h2 : r ^ (q ^ t) * (ε * h * (h ^ q)⁻¹ * 1⁻¹) *
          (-(-(ε * h * (h ^ (q ^ (t - 1)))⁻¹) * 1⁻¹))⁻¹ = -(r ^ (q ^ t) * r) := by
        dsimp [r]; field_simp [hε0, hh0, hpow_ne q, hpow_ne (q ^ (t - 1))]
      have he' : -(r ^ (q ^ t) * r) = r := h2.symm.trans he_rel
      rwa [hr_qt, inv_mul_cancel₀ (hr_eq ▸ neg_ne_zero.mpr
        (mul_ne_zero (inv_ne_zero (hpow_ne q)) (hpow_ne _))), eq_comm] at he'
    have htm1_eq : h ^ (q ^ (t - 1)) = h ^ q :=
      ((inv_mul_eq_one₀ (hpow_ne q)).mp (neg_inj.mp (hr_eq.symm.trans hk12))).symm
    have hq2 := hq2_of htm1_eq
    have hlam_val : lam = (-ε) * (h⁻¹ * (h ^ q)⁻¹) := by
      have hp := congrArg (· ^ (q ^ (2 * t - 1))) hlam_q
      rw [pow_natCard_mul, show 1 + (2 * t - 1) = 2 * t by omega, hlam2t, inv_one, mul_one,
        mul_pow, mul_pow, inv_pow, hε_pow, hht1', htm1_eq, pow_natCard_succ,
        show 2 * t - 1 + 1 = 2 * t by omega, h2t0, pow_zero, pow_one] at hp
      dsimp only [lam]; rw [hp]; ring
    let u : ℕ → E := fun i ↦ (h⁻¹ * (h ^ q)⁻¹) ^ (q ^ i)
    have hlam_u (i : ℕ) : lam ^ (q ^ i) = (-ε) * u i := by
      dsimp [u]; rw [hlam_val, mul_pow, neg_pow_odd hq_odd.pow, hε_pow]
    have hu01 : u 0 * u 1 = lam * lam ^ (q ^ 1) := by
      have h0 : lam = (-ε) * u 0 := by simpa using hlam_u 0
      rw [hlam_u 1, h0]; linear_combination -(u 0 * u 1) * hε_sq
    have hprod_u2 : ∏ i ∈ Finset.range (t - 2), u (i + 2) = (-1 : E) ^ t := by
      have hpow : ∏ i ∈ Finset.range (t - 2), u (i + 2) =
          (∏ i ∈ Finset.range (t - 2), u (i + 1)) ^ q := by
        rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ ↦ by
          dsimp [u]; rw [pow_natCard_pow_one, show i + 1 + 1 = i + 2 by omega]
      dsimp only [q] at hpow ⊢
      rw [hpow, prod_range_h_inv_hq_inv hchar ht hh0 hht hq2, ← pow_mul, mul_comm t (Nat.card F),
        pow_mul, hq_odd.neg_one_pow]
    have hprod_lam : ∏ i ∈ Finset.range t, lam ^ (q ^ i) = lam * lam ^ (q ^ 1) := by
      rw [Finset.prod_congr rfl fun i _ ↦ hlam_u i, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, prod_range_two_add u (by omega : 2 ≤ t), hu01, hprod_u2,
        neg_eq_neg_one_mul ε, mul_pow, hε_t, mul_one, ← mul_assoc]
      linear_combination (lam * lam ^ (q ^ 1)) * (by
        rw [← pow_mul, mul_comm t 2, pow_mul, neg_one_sq, one_pow] : ((-1 : E) ^ t) ^ 2 = 1)
    have hlam0 : lam ≠ 0 := by
      rw [hlam_val]
      exact mul_ne_zero (neg_ne_zero.mpr hε0)
        (mul_ne_zero (inv_ne_zero hh0) (inv_ne_zero (hpow_ne q)))
    rw [Finset.prod_congr rfl fun _ _ ↦ by rw [hk12, hq_odd.pow.neg_one_pow], Finset.prod_const,
      Finset.card_range, hprod_lam, mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero hlam0 (pow_ne_zero _ hlam0)), mul_one, ← mul_pow,
      show (-1 : E) * -1 = 1 by ring, one_pow]

end

private lemma sign_div_mem {E : Type*} [Field E] {x y : E}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y⁻¹ = 1 ∨ x * y⁻¹ = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private lemma quad_sign_prod_a {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (hchar : ringChar F ≠ 2) {t : ℕ} (hn : Module.finrank F E = 2 * t) (ht : 4 < t)
    {a d k₁ k₂ k₄ : E} (hd0 : d ≠ 0) (hk₂ : d = k₂ * a ^ (Nat.card F ^ (t - 1)))
    (hk₄ : d = k₄ * a ^ (Nat.card F ^ (2 * t - 1))) (hs₁ : k₁ = 1 ∨ k₁ = -1)
    (hs₂ : k₂ = 1 ∨ k₂ = -1) (hs₄ : k₄ = 1 ∨ k₄ = -1)
    (hrel : k₁ * k₂⁻¹ = k₂ * k₄⁻¹ ∨ Even t) : ProdAGoal F t a k₁ k₂ := by
  dsimp only [ProdAGoal]
  have hq_odd : Odd (Nat.card F) := (odd_and_three_le_natCard (F := F) (E := E) hchar).1
  obtain ⟨_, hu2, hup⟩ := sign_unit_facts hq_odd (sign_div_mem hs₁ hs₂)
  obtain ⟨hv0, hv2, hvp⟩ := sign_unit_facts hq_odd (sign_div_mem hs₂ hs₄)
  have hα := ratio_pow_tm1_eq hn ht hd0 (sign_unit_facts hq_odd hs₂).1
    (sign_unit_facts hq_odd hs₄).1 hk₂ hk₄
  rw [Finset.prod_congr rfl fun i _ ↦ hup i, Finset.prod_const, Finset.card_range,
    Finset.prod_congr rfl fun i _ ↦ by rw [hα, hvp, hvp], Finset.prod_const, Finset.card_range,
    show (k₂ * k₄⁻¹) ^ (t - 2) = (k₂ * k₄⁻¹) ^ t by
      rw [← mul_one ((k₂ * k₄⁻¹) ^ (t - 2)), ← hv2, ← pow_add, show t - 2 + 2 = t by omega]]
  rcases hrel with h | ⟨r, rfl⟩
  · rw [h, mul_inv_cancel₀ (pow_ne_zero t hv0)]
  · rw [← two_mul, pow_mul, hu2, pow_mul, hv2, one_pow, inv_one, mul_one]

private lemma quad_sign_prod_b {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (hchar : ringChar F ≠ 2) {t : ℕ} (hn : Module.finrank F E = 2 * t) (ht : 4 < t)
    {b k₁ k₂ k₃ : E} (hb0 : b ≠ 0)
    (hkb1 : k₃ * b ^ (Nat.card F ^ (t + 1)) = k₁ * b ^ (Nat.card F ^ 1))
    (hs₁ : k₁ = 1 ∨ k₁ = -1) (hs₂ : k₂ = 1 ∨ k₂ = -1) (hs₃ : k₃ = 1 ∨ k₃ = -1)
    (hrel : -(k₃ * k₂⁻¹) = 1 ∨ Even t) : ProdBGoal F t b k₁ k₂ := by
  dsimp only [ProdBGoal]; set q := Nat.card F
  have hq_odd : Odd q := (odd_and_three_le_natCard (F := F) (E := E) hchar).1
  obtain ⟨_, _, hup⟩ := sign_unit_facts hq_odd (sign_div_mem hs₁ hs₂)
  obtain ⟨_, hw2, hwp⟩ := sign_unit_facts hq_odd (sign_div_mem hs₁ hs₃)
  have hk1 := (sign_unit_facts hq_odd hs₁).1; have hk2 := (sign_unit_facts hq_odd hs₂).1
  have hk3 := (sign_unit_facts hq_odd hs₃).1
  set lam := b ^ (q ^ t) * b⁻¹; obtain ⟨hlam2t, _, hlam_q⟩ := lam_pow_facts hn hb0 hk3 hkb1
  have hlam_eq : lam = k₁ * k₃⁻¹ := by
    have hp := congrArg (· ^ (q ^ (2 * t - 1))) hlam_q
    rwa [pow_natCard_mul, show 1 + (2 * t - 1) = 2 * t by omega, hlam2t, hwp] at hp
  rw [Finset.prod_congr rfl fun i _ ↦ hup _, Finset.prod_const, Finset.card_range,
    show lam * lam ^ (q ^ 1) = 1 by rw [hlam_q, hlam_eq, ← sq, hw2], mul_one,
    Finset.prod_congr rfl fun _ _ ↦ by rw [hlam_eq, hwp], Finset.prod_const, Finset.card_range,
    ← inv_pow, ← mul_pow, ← mul_pow,
    show (-1 : E) * (k₁ * k₂⁻¹) * (k₁ * k₃⁻¹)⁻¹ = -(k₃ * k₂⁻¹) by field_simp [hk1, hk2, hk3]]
  rcases hrel with h | ⟨r, rfl⟩
  · rw [h, one_pow]
  · have hsq : (-(k₃ * k₂⁻¹)) ^ 2 = 1 := by
      rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;> ring
    rw [← two_mul, pow_mul, hsq, one_pow]

private abbrev FourTermSpec {E : Type*} [Ring E] (t J : ℕ) (w₃ w₄ k₁ k₂ k₃ k₄ : E) : Prop :=
  (J % (2 * t) = 1 ∧ k₁ = 1 ∧ k₂ = 1 ∧ k₃ = w₃ ∧ k₄ = w₄) ∨
  (J % (2 * t) = 2 * t - 1 ∧ k₁ = w₄ ∧ k₂ = w₃ ∧ k₃ = 1 ∧ k₄ = 1) ∨
  (J % (2 * t) = t - 1 ∧ Even t ∧ k₁ = 1 ∧ k₂ = 1 ∧ k₃ = w₄ ∧ k₄ = w₃) ∨
  (J % (2 * t) = t + 1 ∧ Even t ∧ k₁ = w₃ ∧ k₂ = w₄ ∧ k₃ = 1 ∧ k₄ = 1)

private lemma norm_midField_eq_one_of_gammaLEquiv_four_terms {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hchar : ringChar F ≠ 2) {t J : ℕ} (hn : Module.finrank F E = 2 * t)
    (ht : 4 < t) (hJ : Nat.Coprime J (2 * t)) (m : midField F E t) {g : E →ₗ[F] E}
    (w₃ w₄ : E) (hw₃ : w₃ ≠ 0) (hw₄ : w₄ ≠ 0)
    (hg : ∀ y : E, g y = y ^ (Nat.card F ^ J) + y ^ (Nat.card F ^ (J * (t - 1))) +
      w₃ * y ^ (Nat.card F ^ (J * (t + 1))) + w₄ * y ^ (Nat.card F ^ (J * (2 * t - 1))))
    (heq : (quadrinomialMap F E t 1 (m : E)).GammaLEquiv g)
    (hprod_a : ∀ {a d e k₁ k₂ k₃ k₄ : E}, FourTermSpec t J w₃ w₄ k₁ k₂ k₃ k₄ →
      a ≠ 0 → d ≠ 0 → d * e = k₁ * a ^ (Nat.card F ^ 1) → d = k₂ * a ^ (Nat.card F ^ (t - 1)) →
      -(d * e) = k₃ * a ^ (Nat.card F ^ (t + 1)) → d = k₄ * a ^ (Nat.card F ^ (2 * t - 1)) →
      ProdAGoal F t a k₁ k₂)
    (hprod_b : ∀ {e b k₁ k₂ k₃ k₄ : E}, FourTermSpec t J w₃ w₄ k₁ k₂ k₃ k₄ →
      e ^ (Nat.card F ^ t) = e → b ≠ 0 →
      k₃ * b ^ (Nat.card F ^ (t + 1)) = k₁ * b ^ (Nat.card F ^ 1) →
      k₂ * b ^ (Nat.card F ^ (t - 1)) + k₄ * b ^ (Nat.card F ^ (2 * t - 1)) = 0 →
      e ^ (Nat.card F ^ (t - 1)) =
        -(k₁ * k₂⁻¹) * b ^ (Nat.card F ^ 1) * (b ^ (Nat.card F ^ (t - 1)))⁻¹ →
      ProdBGoal F t b k₁ k₂) : Algebra.norm F m = 1 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  obtain ⟨a, b, c, d, e, hdet, ⟨τ, hτm⟩, hforall⟩ := exists_tau_quad_eq_of_gammaLEquiv heq
  set J₀ := J % (2 * t)
  obtain ⟨hJ₀_pos, hJ₀_lt, hJ₀_ne_t, hJ₀_cop⟩ := coprime_two_mul_bounds (by omega : 2 ≤ t) hJ
  have hJ₀_odd : Odd J₀ := odd_of_coprime_two_mul hJ₀_cop
  set E₂ := (J₀ * (t - 1)) % (2 * t); set E₃ := (J₀ * (t + 1)) % (2 * t)
  set E₄ := (J₀ * (2 * t - 1)) % (2 * t)
  let lhs : List (ℕ × E) := blockTerms F t J₀ 1 a b e ++ blockTerms F t E₂ 1 a b e ++
    blockTerms F t E₃ w₃ a b e ++ blockTerms F t E₄ w₄ a b e
  have hmod_pow (k : ℕ) (w : E) :
      w ^ (Nat.card F ^ (J * k)) = w ^ (Nat.card F ^ ((J₀ * k) % (2 * t))) :=
    pow_natCard_pow_eq_of_modEq hn
      (by rw [← Nat.mod_mod (J * k) (2 * t), Nat.mul_mod J k, Nat.mul_mod J₀ k, Nat.mod_mod J]) w
  have hcoeff (i : ℕ) : evalCoeff (2 * t) lhs i = evalCoeff (2 * t) (rhsTerms t c d e) i := by
    refine evalCoeff_eq_of_forall_sum_eq hn _ _ (fun z ↦ ?_) i
    simp only [lhs, List.map_append, List.sum_append, ← blockTerms_sum_eq, ← rhsTerms_sum_eq]
    have hfz := hforall z
    rw [hg, pow_natCard_pow_eq_of_modEq hn (Nat.mod_mod J (2 * t)).symm, hmod_pow (t - 1),
      hmod_pow (t + 1), hmod_pow (2 * t - 1)] at hfz
    simpa only [one_mul] using hfz
  have he_mid : e ^ (Nat.card F ^ t) = e := by rw [← hτm, ← map_pow, mem_midField.mp m.2]
  have hq_odd : Odd (Nat.card F) := (odd_and_three_le_natCard (F := F) (E := E) hchar).1
  have hkill_e0 (w₀ : E) (hw₀ : w₀ ∈ skewSubspace F E t) (hez : e = 0) (ha0 : a = 0)
      (hd0 : d = 0) : c * w₀ = 0 := by
    have hwpow : w₀ ^ (Nat.card F ^ (2 * t - 1)) = -(w₀ ^ (Nat.card F ^ (t - 1))) := by
      rw [show 2 * t - 1 = (t - 1) + t by omega, pow_add, mul_comm (Nat.card F ^ (t - 1)),
        pow_mul, mem_skewSubspace_iff_pow_eq_neg.mp hw₀, neg_pow_odd hq_odd.pow]
    have hz := hforall w₀
    simp only [quadrinomialMap_apply, Nat.one_mul, hez, ha0, hd0, zero_mul, mul_zero, add_zero,
      hwpow, add_neg_cancel, map_zero] at hz; exact hz.symm
  have hstep (r₁ r₂ r₃ r₄ : ℕ) {k₁ k₂ k₃ k₄ : E} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
      (hspec : FourTermSpec t J w₃ w₄ k₁ k₂ k₃ k₄) (hr1 : J₀ = r₁) (hr2 : E₂ = r₂)
      (hr3 : E₃ = r₃) (hr4 : E₄ = r₄)
      (hsw : ∀ i : ℕ, evalCoeff (2 * t) (blockTerms F t 1 k₁ a b e ++
          blockTerms F t (t - 1) k₂ a b e ++ blockTerms F t (t + 1) k₃ a b e ++
          blockTerms F t (2 * t - 1) k₄ a b e) i =
        evalCoeff (2 * t) (blockTerms F t r₁ 1 a b e ++ blockTerms F t r₂ 1 a b e ++
          blockTerms F t r₃ w₃ a b e ++ blockTerms F t r₄ w₄ a b e) i) : Algebra.norm F m = 1 := by
    subst hr1 hr2 hr3 hr4
    exact norm_midField_eq_one_of_prod_eq_one hn τ m (hτm ▸ prod_eq_one_of_quad_four_blocks hchar hn
      ht he_mid hdet k₁ k₂ k₃ k₄ hk₁ hk₂ hkill_e0 (fun i ↦ (hsw i).trans (hcoeff i))
      (hprod_a hspec) (hprod_b hspec))
  obtain ⟨hE2, hE3, hE4⟩ := odd_mul_special_mod ht hJ₀_pos hJ₀_lt hJ₀_ne_t hJ₀_odd
  rw [show J % (2 * t) = J₀ from rfl] at hE2 hE3 hE4
  change E₂ = _ at hE2; change E₃ = _ at hE3; change E₄ = _ at hE4
  by_cases hJ1 : J₀ = 1
  · exact hstep 1 (t - 1) (t + 1) (2 * t - 1) one_ne_zero one_ne_zero
      (Or.inl ⟨hJ1, rfl, rfl, rfl, rfl⟩) hJ1 (by rw [hE2, hJ1, ite_eq_left (by omega)])
      (by rw [hE3, hJ1, ite_eq_left (by omega)]) (by rw [hE4, hJ1]) fun _ ↦ by
        simp only [evalCoeff_append]
  · by_cases hJ2 : J₀ = 2 * t - 1
    · exact hstep (2 * t - 1) (t + 1) (t - 1) 1 hw₄ hw₃ (Or.inr (Or.inl ⟨hJ2, rfl, rfl, rfl, rfl⟩))
        hJ2 (by rw [hE2, hJ2, ite_eq_right (by omega)]; omega)
        (by rw [hE3, hJ2, ite_eq_right (by omega)]; omega) (by rw [hE4, hJ2]; omega) fun _ ↦ by
          simp only [evalCoeff_append]; ring
    · by_cases hJt1 : J₀ = t - 1
      · have hte : Even t := by rcases hJ₀_odd with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
        exact hstep (t - 1) 1 (2 * t - 1) (t + 1) one_ne_zero one_ne_zero
          (Or.inr (Or.inr (Or.inl ⟨hJt1, hte, rfl, rfl, rfl, rfl⟩))) hJt1
          (by rw [hE2, hJt1, ite_eq_left (by omega)]; omega)
          (by rw [hE3, hJt1, ite_eq_left (by omega)]; omega) (by rw [hE4, hJt1]; omega) fun _ ↦ by
            simp only [evalCoeff_append]; ring
      · by_cases hJt2 : J₀ = t + 1
        · have hte : Even t := by rcases hJ₀_odd with ⟨r, hr⟩; exact ⟨r, by omega⟩
          exact hstep (t + 1) (2 * t - 1) 1 (t - 1) hw₃ hw₄
            (Or.inr (Or.inr (Or.inr ⟨hJt2, hte, rfl, rfl, rfl, rfl⟩))) hJt2
            (by rw [hE2, hJt2, ite_eq_right (by omega)]; omega)
            (by rw [hE3, hJt2, ite_eq_right (by omega)]; omega) (by rw [hE4, hJt2]; omega)
            fun _ ↦ by simp only [evalCoeff_append]; ring
        · obtain ⟨h1, h2, h3, h4⟩ := familyIII_exponents_not_mem ht hJ₀_pos hJ₀_lt hJ₀_ne_t hJ₀_odd
            (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                exact ⟨hJ1, hJt1, hJt2, hJ2⟩)
          obtain ⟨hc0, hd0⟩ := evalCoeff_quad_sum_off hchar ht hJ₀_lt (Nat.mod_lt _ (by omega))
            (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) w₃ w₄ a b c d e h1 h2 h3 h4
            hcoeff
          exact absurd (by rw [hc0, hd0]; ring) hdet

/-- **Proposition 4.3** (`main.tex`, lines 704–773): for $t > 4$, $q$
odd, and $\gcd(J, 2t) = 1$, if $\varphi_{m, q}$ is $\mathrm{\Gamma L}$-equivalent to
$\varphi_{1, q^J}$, then $\mathrm{N}_{\mathbb{F}_{q^t} / \mathbb{F}_q}(m) = 1$. -/
theorem norm_midField_eq_one_of_gammaLEquiv_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t J : ℕ} (hn : Module.finrank F E = 2 * t)
    (ht : 4 < t) (hJ : Nat.Coprime J (2 * t)) (m : midField F E t)
    (heq : (quadrinomialMap F E t 1 (m : E)).GammaLEquiv (quadrinomialMap F E t J 1)) :
    Algebra.norm F m = 1 := by
  refine norm_midField_eq_one_of_gammaLEquiv_four_terms hchar hn ht hJ m (-1 : E) (1 : E)
    (neg_ne_zero.mpr one_ne_zero) one_ne_zero (fun y ↦ by rw [quadrinomialMap_apply]; ring)
    heq ?_ ?_
  · rintro a d e k₁ k₂ k₃ k₄ (⟨_, rfl, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl⟩ |
      ⟨_, hte, rfl, rfl, rfl, rfl⟩ | ⟨_, hte, rfl, rfl, rfl, rfl⟩) _ hd0 _ hk₂ _ hk₄
    · exact quad_sign_prod_a hchar hn ht hd0 hk₂ hk₄ (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl)
    · exact quad_sign_prod_a hchar hn ht hd0 hk₂ hk₄ (.inl rfl) (.inr rfl) (.inl rfl)
        (.inl (by ring))
    · exact quad_sign_prod_a hchar hn ht hd0 hk₂ hk₄ (.inl rfl) (.inl rfl) (.inr rfl) (.inr hte)
    · exact quad_sign_prod_a hchar hn ht hd0 hk₂ hk₄ (.inr rfl) (.inl rfl) (.inl rfl) (.inr hte)
  · rintro e b k₁ k₂ k₃ k₄ (⟨_, rfl, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl⟩ |
      ⟨_, hte, rfl, rfl, rfl, rfl⟩ | ⟨_, hte, rfl, rfl, rfl, rfl⟩) _ hb0 hkb1 _ _
    · exact quad_sign_prod_b hchar hn ht hb0 hkb1 (.inl rfl) (.inl rfl) (.inr rfl)
        (.inl (by ring))
    · exact quad_sign_prod_b hchar hn ht hb0 hkb1 (.inl rfl) (.inr rfl) (.inl rfl)
        (.inl (by ring))
    · exact quad_sign_prod_b hchar hn ht hb0 hkb1 (.inl rfl) (.inl rfl) (.inl rfl) (.inr hte)
    · exact quad_sign_prod_b hchar hn ht hb0 hkb1 (.inr rfl) (.inl rfl) (.inl rfl) (.inr hte)

/-- **Full family-$(iii)$ norm criterion**: for $t > 4$, $q$ odd, $\gcd(s, 2t) = 1$, and
$h^{q^t + 1} = -1$, if $\varphi_{m, q}$ is $\mathrm{\Gamma L}$-equivalent to the known
quadrinomial $\psi_{s, h}$, then $\mathrm{N}_{\mathbb{F}_{q^t} / \mathbb{F}_q}(m) = 1$. -/
theorem norm_midField_eq_one_of_gammaLEquiv_knownQuadrinomial {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hchar : ringChar F ≠ 2) {t s : ℕ} (hn : Module.finrank F E = 2 * t)
    (ht : 4 < t) (hs : Nat.Coprime s (2 * t)) {h : E} (hh : h ^ (Nat.card F ^ t + 1) = -1)
    (m : midField F E t)
    (heq : (quadrinomialMap F E t 1 (m : E)).GammaLEquiv (knownQuadrinomialMap F E t s h)) :
    Algebra.norm F m = 1 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective; set q := Nat.card F
  obtain ⟨hh0, _, _, hht1, hht1'⟩ := hh_pow_facts hchar hn hh
  have hpow_ne (r : ℕ) : h ^ r ≠ 0 := pow_ne_zero r hh0
  have hqmod (i j : ℕ) (hij : i % (2 * t) = j % (2 * t)) : h ^ (q ^ i) = h ^ (q ^ j) :=
    pow_natCard_pow_eq_of_modEq hn hij h
  set w₃ := h ^ (1 + q ^ s); set w₄ := h * (h ^ (q ^ (s * (2 * t - 1))))⁻¹
  have hw3 : w₃ = h * h ^ (q ^ (s % (2 * t))) := by
    dsimp [w₃]; rw [pow_add, pow_one, hqmod s (s % (2 * t)) (Nat.mod_mod _ _).symm]
  have hw4 (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < 2 * t) (hsr : s % (2 * t) = r) :
      w₄ = h * (h ^ (q ^ (2 * t - r)))⁻¹ := by
    dsimp [w₄]; congr 2; apply hqmod
    rw [Nat.mul_mod s, hsr, Nat.mod_eq_of_lt (by omega : 2 * t - 1 < 2 * t),
      Nat.mod_eq_of_lt (by omega : 2 * t - r < 2 * t),
      mod_eq_of_eq_mul_add (q := r - 1) (r := 2 * t - r) (by omega)
        (by zify [hr1, show 1 ≤ 2 * t by omega, hr2.le]; ring)]
  have hw_cases {k₁ k₂ k₃ k₄ : E} (hspec : FourTermSpec t s w₃ w₄ k₁ k₂ k₃ k₄) :
      ∃ ε : E, (ε = 1 ∨ (ε = -1 ∧ Even t)) ∧
        ((k₁ = 1 ∧ k₂ = 1 ∧ k₃ = ε * h * h ^ q ∧ k₄ = -(ε * h * h ^ (q ^ (t - 1)))) ∨
         (k₁ = ε * h * (h ^ q)⁻¹ ∧ k₂ = -(ε * h * (h ^ (q ^ (t - 1)))⁻¹) ∧
          k₃ = 1 ∧ k₄ = 1)) := by
    rcases hspec with ⟨hs1, rfl, rfl, rfl, rfl⟩ | ⟨hs2, rfl, rfl, rfl, rfl⟩ |
      ⟨hst1, hte, rfl, rfl, rfl, rfl⟩ | ⟨hst2, hte, rfl, rfl, rfl, rfl⟩
    · exact ⟨1, Or.inl rfl, Or.inl ⟨rfl, rfl, by rw [hw3, hs1, pow_one, one_mul],
        by rw [hw4 1 (by omega) (by omega) hs1, hht1', inv_neg, inv_inv, mul_neg, one_mul]⟩⟩
    · exact ⟨1, Or.inl rfl, Or.inr ⟨by rw [hw4 (2 * t - 1) (by omega) (by omega) hs2,
        show 2 * t - (2 * t - 1) = 1 by omega, pow_one, one_mul],
        by rw [hw3, hs2, hht1', one_mul, mul_neg], rfl, rfl⟩⟩
    · exact ⟨-1, Or.inr ⟨rfl, hte⟩, Or.inl ⟨rfl, rfl, by rw [hw4 (t - 1) (by omega) (by omega) hst1,
        show 2 * t - (t - 1) = t + 1 by omega, hht1, inv_neg, inv_inv]; ring,
        by rw [hw3, hst1]; ring⟩⟩
    · exact ⟨-1, Or.inr ⟨rfl, hte⟩, Or.inr ⟨by rw [hw3, hst2, hht1]; ring,
        by rw [hw4 (t + 1) (by omega) (by omega) hst2, show 2 * t - (t + 1) = t - 1 by omega]; ring,
        rfl, rfl⟩⟩
  refine norm_midField_eq_one_of_gammaLEquiv_four_terms hchar hn ht hs m w₃ w₄ (hpow_ne _)
    (mul_ne_zero hh0 (inv_ne_zero (hpow_ne _))) (fun y ↦ by rw [knownQuadrinomialMap_apply])
    heq (fun hs' ↦ let ⟨ε, hε, hs''⟩ := hw_cases hs'; quad_general_prod_a hchar hn ht hh hε hs'')
    (fun hs' ↦ let ⟨ε, hε, hs''⟩ := hw_cases hs'; quad_general_prod_b hchar hn ht hh hε hs'')

/-- **Full family-$(iii)$ norm criterion** (predicate form using `IsKnownFamilyIII`): if $t > 4$,
$g$ belongs to family $(iii)$, and $\varphi_{m, q}$ is $\mathrm{\Gamma L}$-equivalent to $g$,
then $\mathrm{N}_{\mathbb{F}_{q^t} / \mathbb{F}_q}(m) = 1$. -/
theorem norm_midField_eq_one_of_gammaLEquiv_knownFamilyIII {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {t : ℕ} (ht : 4 < t) (m : midField F E t) {g : E →ₗ[F] E}
    (hg : IsKnownFamilyIII F E t g)
    (heq : (quadrinomialMap F E t 1 (m : E)).GammaLEquiv g) :
    Algebra.norm F m = 1 := by
  obtain ⟨hchar, hn, s, h, hs, hh, rfl⟩ := hg
  exact norm_midField_eq_one_of_gammaLEquiv_knownQuadrinomial hchar hn ht hs hh m heq

end FamilyIII

end Papers.arxiv_2402_14742
