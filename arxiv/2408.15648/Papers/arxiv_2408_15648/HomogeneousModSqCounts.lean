module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v5), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2408_15648.RationalMapModels
import Mathlib.Data.ZMod.Units

/-!
# Projective Mod-`p^2` Nonvanishing Counts for Homogeneous Polynomials

Formalizes the well-definedness of homogeneous polynomial congruences on `ℙ^m(ℤ/p^nℤ)` and the
projective mod-`p^2` nonvanishing count formula for homogeneous integer polynomials of degree
`D ≥ 2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.aeval_castHom_eq_zero_iff_of_ringProjMk_eq`: well-definedness of
  `R(P) = 0 mod p^i` for `P ∈ ℙ^m(ℤ/p^nℤ)` (`i ≤ n`).
* `Papers.arxiv_2408_15648.barAp`, `Papers.arxiv_2408_15648.barBp`,
  `Papers.arxiv_2408_15648.barSpProj`, `Papers.arxiv_2408_15648.natCard_barSpProj_mul_eq_exact`,
  `Papers.arxiv_2408_15648.natCard_barSpProj_mul_eq`: mod-`p` nonvanishing and smooth zero loci
  and projective mod-`p^2` counting formula.
* `Papers.arxiv_2408_15648.barSpProj_formula_counterexample`: counterexample on
  `R(X₀, X₁) = X₀^2 - 3 X₁^2` at `p = 3` when singular mod-`p` zeros have nonzero mod-`p^2` lifts.

## Source correspondence

* `arXiv:2408.15648v5`, Section 5 (`v5_Submitted.tex:1041-1062`):
  well-definedness of `R(P) = 0 mod p^i` on `ℙ^m(ℤ/p^nℤ)` and cardinality of `S̄_p`.

## Formalization Notes

* `v5_Submitted.tex:1044-1062`: for an arbitrary homogeneous polynomial
  `R ∈ ℤ[X₀, …, X_m]` of degree `D ≥ 2`, a mod-`p` singular zero `P ∈ (ℤ/pℤ)^{m+1}` (`R(P) = 0` and
  `∂R/∂X_i(P) = 0` for all `i`) need not satisfy `R(P') ≡ 0 (mod p^2)` on its lifts `P'`, as shown
  by `barSpProj_formula_counterexample` (`m = 1`, `R = X₀^2 - 3 X₁^2`, `p = 3`). Unconditionally,
  `Nat.card (barSpProj R p) * (p * (p - 1))` equals
  `p^(m+1) |Ā_p| + (p^(m+1) - p^m) |B̄_p| + p^(m+1) |barSingNonzeroLift R p|`
  (`le_natCard_barSpProj_mul`), and equality holds whenever mod-`p` singular zeros lift to mod-`p^2`
  zeros (`natCard_barSpProj_mul_eq`), which holds unconditionally for `quadResultant` at all primes.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

/-! ### Homogeneous mod-`p^2` projective counts (`v5_Submitted.tex:1041-1062`) -/

/-- For a homogeneous integer polynomial `R` of degree `D` and `i ≤ n`, vanishing of `R(P) mod p^i`
is independent of the unit-entry representative of `P ∈ ℙ^m(ℤ/p^nℤ)`
(`v5_Submitted.tex:1041-1042`). -/
theorem aeval_castHom_eq_zero_iff_of_ringProjMk_eq {m p n i D : ℕ} (hi : i ≤ n)
    {R : MvPolynomial (Fin (m + 1)) ℤ} (hR : R.IsHomogeneous D)
    {x y : Fin (m + 1) → ZMod (p ^ n)} (hx : HasUnitCoord x) (hy : HasUnitCoord y)
    (heq : ringProjMk x hx = ringProjMk y hy) :
    ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i)) (MvPolynomial.aeval x R) = 0 ↔
      ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i)) (MvPolynomial.aeval y R) = 0 := by
  obtain ⟨c, hc⟩ := (ringProjMk_eq_ringProjMk_iff hx hy).mp heq
  have hx_eq : x = fun j ↦ (c : ZMod (p ^ n)) * y j := funext hc
  rw [hx_eq, isHomogeneous_aeval_smul hR (c : ZMod (p ^ n)) y, map_mul, map_pow]
  let π := ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))
  have hu : IsUnit ((π (c : ZMod (p ^ n))) ^ D) := (c.isUnit.map π).pow D
  exact hu.mul_right_eq_zero

/-- Nonvanishing mod-`p` affine locus `Ā_p = {P ∈ (ℤ/pℤ)^{m+1} : R(P) ≠ 0}`
(`v5_Submitted.tex:1047`). -/
noncomputable def barAp {m : ℕ} (R : MvPolynomial (Fin (m + 1)) ℤ) (p : ℕ) [NeZero p] :
    Finset (Fin (m + 1) → ZMod p) :=
  Finset.univ.filter fun P ↦ MvPolynomial.aeval P R ≠ 0

theorem barAp_def {m : ℕ} (R : MvPolynomial (Fin (m + 1)) ℤ) (p : ℕ) [NeZero p] :
    barAp R p = Finset.univ.filter fun P ↦ MvPolynomial.aeval P R ≠ 0 :=
  rfl

@[simp, grind =]
theorem mem_barAp_iff {m : ℕ} {R : MvPolynomial (Fin (m + 1)) ℤ} {p : ℕ} [NeZero p]
    {P : Fin (m + 1) → ZMod p} :
    P ∈ barAp R p ↔ MvPolynomial.aeval P R ≠ 0 := by
  simp [barAp]

/-- Smooth mod-`p` zero locus `B̄_p = {P ∈ (ℤ/pℤ)^{m+1} : R(P) = 0 ∧ ∃ i, ∂R/∂X_i(P) ≠ 0}`
(`v5_Submitted.tex:1048`). -/
noncomputable def barBp {m : ℕ} (R : MvPolynomial (Fin (m + 1)) ℤ) (p : ℕ) [NeZero p] :
    Finset (Fin (m + 1) → ZMod p) :=
  Finset.univ.filter fun P ↦
    MvPolynomial.aeval P R = 0 ∧
      ∃ i : Fin (m + 1), MvPolynomial.aeval P (MvPolynomial.pderiv i R) ≠ 0

theorem barBp_def {m : ℕ} (R : MvPolynomial (Fin (m + 1)) ℤ) (p : ℕ) [NeZero p] :
    barBp R p = Finset.univ.filter fun P ↦
      MvPolynomial.aeval P R = 0 ∧
        ∃ i : Fin (m + 1), MvPolynomial.aeval P (MvPolynomial.pderiv i R) ≠ 0 :=
  rfl

@[simp, grind =]
theorem mem_barBp_iff {m : ℕ} {R : MvPolynomial (Fin (m + 1)) ℤ} {p : ℕ} [NeZero p]
    {P : Fin (m + 1) → ZMod p} :
    P ∈ barBp R p ↔ MvPolynomial.aeval P R = 0 ∧
      ∃ i : Fin (m + 1), MvPolynomial.aeval P (MvPolynomial.pderiv i R) ≠ 0 := by
  simp [barBp]

/-- Mod-`p` singular zeros of `R` whose canonical lift to `(ℤ/p^2ℤ)^{m+1}` evaluates to a nonzero
residue modulo `p^2`. -/
noncomputable def barSingNonzeroLift {m : ℕ} (R : MvPolynomial (Fin (m + 1)) ℤ) (p : ℕ)
    [NeZero p] : Finset (Fin (m + 1) → ZMod p) :=
  Finset.univ.filter fun P ↦
    MvPolynomial.aeval P R = 0 ∧
      (∀ i : Fin (m + 1), MvPolynomial.aeval P (MvPolynomial.pderiv i R) = 0) ∧
      MvPolynomial.aeval (fun j ↦ ((P j).val : ZMod (p ^ 2))) R ≠ 0

theorem barSingNonzeroLift_def {m : ℕ} (R : MvPolynomial (Fin (m + 1)) ℤ) (p : ℕ) [NeZero p] :
    barSingNonzeroLift R p = Finset.univ.filter fun P ↦
      MvPolynomial.aeval P R = 0 ∧
        (∀ i : Fin (m + 1), MvPolynomial.aeval P (MvPolynomial.pderiv i R) = 0) ∧
        MvPolynomial.aeval (fun j ↦ ((P j).val : ZMod (p ^ 2))) R ≠ 0 :=
  rfl

@[simp, grind =]
theorem mem_barSingNonzeroLift_iff {m : ℕ} {R : MvPolynomial (Fin (m + 1)) ℤ} {p : ℕ} [NeZero p]
    {P : Fin (m + 1) → ZMod p} :
    P ∈ barSingNonzeroLift R p ↔
      MvPolynomial.aeval P R = 0 ∧
        (∀ i : Fin (m + 1), MvPolynomial.aeval P (MvPolynomial.pderiv i R) = 0) ∧
        MvPolynomial.aeval (fun j ↦ ((P j).val : ZMod (p ^ 2))) R ≠ 0 := by
  simp [barSingNonzeroLift]

/-- Projective mod-`p^2` nonvanishing locus `S̄_p = {P ∈ ℙ^m(ℤ/p^2ℤ) : R(P) ≠ 0 mod p^2}`
(`v5_Submitted.tex:1050`). -/
def barSpProj {m : ℕ} (R : MvPolynomial (Fin (m + 1)) ℤ) (p : ℕ) :
    Set (RingProj (ZMod (p ^ 2)) m) :=
  {P | ∃ (x : Fin (m + 1) → ZMod (p ^ 2)) (hx : HasUnitCoord x),
    ringProjMk x hx = P ∧ MvPolynomial.aeval x R ≠ 0}

theorem barSpProj_def {m : ℕ} (R : MvPolynomial (Fin (m + 1)) ℤ) (p : ℕ) :
    barSpProj R p = {P | ∃ (x : Fin (m + 1) → ZMod (p ^ 2)) (hx : HasUnitCoord x),
      ringProjMk x hx = P ∧ MvPolynomial.aeval x R ≠ 0} :=
  rfl

/-- Membership of `[x] ∈ ℙ^m(ℤ/p^2ℤ)` in `barSpProj R p` for homogeneous `R`. -/
theorem mem_barSpProj_ringProjMk_iff {m p D : ℕ} {R : MvPolynomial (Fin (m + 1)) ℤ}
    (hR : R.IsHomogeneous D) {x : Fin (m + 1) → ZMod (p ^ 2)} (hx : HasUnitCoord x) :
    ringProjMk x hx ∈ barSpProj R p ↔ MvPolynomial.aeval x R ≠ 0 := by
  constructor
  · rintro ⟨y, hy, heq, hne⟩ hzero
    obtain ⟨c, hc⟩ := (ringProjMk_eq_ringProjMk_iff hy hx).mp heq
    have hy_eq : y = fun j ↦ (c : ZMod (p ^ 2)) * x j := funext hc
    rw [hy_eq, isHomogeneous_aeval_smul hR (c : ZMod (p ^ 2)) x, hzero, mul_zero] at hne
    exact hne rfl
  · intro hne
    exact ⟨x, hx, rfl, hne⟩

private lemma ringHom_aeval_int {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (x : σ → A) (S : MvPolynomial σ ℤ) :
    φ (MvPolynomial.aeval x S) = MvPolynomial.aeval (φ ∘ x) S := by
  change (φ.toIntAlgHom.comp (MvPolynomial.aeval x)) S = MvPolynomial.aeval (φ ∘ x) S
  congr 1
  ext j
  simp

private lemma aeval_add_eq_of_mul_eq_zero {σ A : Type*} [Fintype σ] [CommRing A]
    (f : MvPolynomial σ ℤ) (x δ : σ → A) (hδ : ∀ i j : σ, δ i * δ j = 0) :
    MvPolynomial.aeval (fun i ↦ x i + δ i) f =
      MvPolynomial.aeval x f + ∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i f) * δ i := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, hp, MvPolynomial.pderiv_mul]
    have hpx : ∀ i : σ, MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial σ ℤ) =
        if j = i then 1 else 0 := fun i ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp only [hpx]
    have hδ_sum : (∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i p) * δ i) * δ j = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [mul_assoc, hδ i j, mul_zero]
    have hmul :
        (MvPolynomial.aeval x p + ∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i p) * δ i) *
          (x j + δ j) =
        MvPolynomial.aeval x p * x j + MvPolynomial.aeval x p * δ j +
          (∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i p) * δ i) * x j := by
      linear_combination hδ_sum
    rw [hmul]
    simp only [map_add, map_mul, MvPolynomial.aeval_X]
    have hsum :
        (∑ i : σ, (MvPolynomial.aeval x (MvPolynomial.pderiv i p) * x j +
          MvPolynomial.aeval x p *
            MvPolynomial.aeval x (if j = i then (1 : MvPolynomial σ ℤ) else 0)) *
            δ i) =
        (∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i p) * δ i) * x j +
          MvPolynomial.aeval x p * δ j := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [hij.symm]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
    rw [hsum]
    ring

private lemma hasUnitCoord_of_aeval_zmod_sq_ne_zero {m p D : ℕ} (hp : p.Prime) (hD : 2 ≤ D)
    {R : MvPolynomial (Fin (m + 1)) ℤ} (hR : R.IsHomogeneous D)
    {Q : Fin (m + 1) → ZMod (p ^ 2)} (hQ : MvPolynomial.aeval Q R ≠ 0) :
    HasUnitCoord Q := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  by_contra hnot
  rw [hasUnitCoord_iff] at hnot
  push Not at hnot
  have hdiv : ∀ j : Fin (m + 1), ∃ t : ZMod (p ^ 2), Q j = (p : ZMod (p ^ 2)) * t := by
    intro j
    have hcop : ¬ Nat.Coprime (Q j).val (p ^ 2) := fun hc ↦ hnot j <| by
      have hu := (ZMod.isUnit_iff_coprime (Q j).val (p ^ 2)).mpr hc
      rwa [ZMod.natCast_zmod_val] at hu
    rw [Nat.coprime_pow_right_iff (by decide : 0 < 2), Nat.coprime_comm,
      hp.coprime_iff_not_dvd, not_not] at hcop
    rcases hcop with ⟨k, hk⟩
    refine ⟨(k : ZMod (p ^ 2)), ?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val (Q j), hk, Nat.cast_mul]
  choose t ht using hdiv
  rw [funext ht, isHomogeneous_aeval_smul hR (p : ZMod (p ^ 2)) t] at hQ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
  rw [pow_add, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, zero_mul] at hQ
  exact hQ rfl

private lemma zmod_castHom_natCast_val {p : ℕ} [NeZero p] (w : ZMod p) :
    ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (w.val : ZMod (p ^ 2)) = w := by
  rw [map_natCast, ZMod.natCast_zmod_val]

private lemma zmod_sq_mul_p_eq {p : ℕ} [NeZero p] (u : ZMod (p ^ 2)) :
    let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
    (p : ZMod (p ^ 2)) * u = (p : ZMod (p ^ 2)) * ((π u).val : ZMod (p ^ 2)) := by
  intro π
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  have hπ : π u = (u.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u]
    dsimp only [π]
    rw [map_natCast]
  rw [hπ, ZMod.val_natCast]
  have hdvd : p ^ 2 ∣ p ^ 2 * (u.val / p) := dvd_mul_right _ _
  have hdecomp : p * u.val = p * (u.val % p) + p ^ 2 * (u.val / p) := by
    calc p * u.val = p * (u.val % p + p * (u.val / p)) := by rw [Nat.mod_add_div]
      _ = p * (u.val % p) + p ^ 2 * (u.val / p) := by ring
  calc (p : ZMod (p ^ 2)) * u
      = ((p * u.val : ℕ) : ZMod (p ^ 2)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val u, ← Nat.cast_mul]
    _ = ((p * (u.val % p) : ℕ) : ZMod (p ^ 2)) +
          ((p ^ 2 * (u.val / p) : ℕ) : ZMod (p ^ 2)) := by
        rw [hdecomp, Nat.cast_add]
    _ = (p : ZMod (p ^ 2)) * ((u.val % p : ℕ) : ZMod (p ^ 2)) := by
        rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, add_zero, Nat.cast_mul]

private lemma zmod_sq_p_mul_val_eq_zero_iff {p : ℕ} [NeZero p] (w : ZMod p) :
    (p : ZMod (p ^ 2)) * (w.val : ZMod (p ^ 2)) = 0 ↔ w = 0 := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hmul : w.val = p * k := Nat.mul_left_cancel hp0 (by linear_combination hk)
    have hk0 : k = 0 := by
      by_contra hkne
      have hge : p ≤ p * k := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hkne)
      have hlt := w.val_lt
      omega
    have hw0 : w.val = 0 := by rw [hmul, hk0, mul_zero]
    rw [← ZMod.natCast_zmod_val w, hw0, Nat.cast_zero]
  · rintro rfl
    simp

/-- Exact unconditional projective mod-`p^2` counting identity for any homogeneous integer
polynomial `R` of degree `D ≥ 2`. -/
theorem natCard_barSpProj_mul_eq_exact {m p D : ℕ} [NeZero p] (hp : p.Prime) (hD : 2 ≤ D)
    {R : MvPolynomial (Fin (m + 1)) ℤ} (hR : R.IsHomogeneous D) :
    Nat.card (barSpProj R p) * (p * (p - 1)) =
      p ^ (m + 1) * (barAp R p).card + (p ^ (m + 1) - p ^ m) * (barBp R p).card +
        p ^ (m + 1) * (barSingNonzeroLift R p).card := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let U : Finset (Fin (m + 1) → ZMod (p ^ 2)) :=
    Finset.univ.filter fun Q ↦ MvPolynomial.aeval Q R ≠ 0
  have hU_unit : ∀ Q ∈ U, HasUnitCoord Q := fun Q hQ ↦
    hasUnitCoord_of_aeval_zmod_sq_ne_zero hp hD hR (Finset.mem_filter.mp hQ).2
  let _ : Fintype (barSpProj R p) := Fintype.ofFinite (barSpProj R p)
  have hcard_units : Fintype.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by decide : 0 < 2), pow_one]
  have hU_eq_orbits : U.card = Nat.card (barSpProj R p) * (p * (p - 1)) := by
    rw [Nat.card_eq_fintype_card, ← hcard_units]
    let projMap : ∀ Q ∈ U, barSpProj R p := fun Q hQ ↦
      ⟨ringProjMk Q (hU_unit Q hQ), (mem_barSpProj_ringProjMk_iff hR (hU_unit Q hQ)).mpr
        (Finset.mem_filter.mp hQ).2⟩
    have hpart : U.card = ∑ P : barSpProj R p,
        (U.attach.filter fun Q ↦ projMap Q.1 Q.2 = P).card := by
      rw [← Finset.card_attach]
      exact Finset.card_eq_sum_card_fiberwise fun Q _ ↦ Finset.mem_univ (projMap Q.1 Q.2)
    rw [hpart]
    have hconst : ∀ P : barSpProj R p,
        (U.attach.filter fun Q ↦ projMap Q.1 Q.2 = P).card = Fintype.card (ZMod (p ^ 2))ˣ := by
      rintro ⟨Pval, hPval⟩
      obtain ⟨x, hx, rfl, hne⟩ := hPval
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun Q hQ ↦ Classical.choose
        ((ringProjMk_eq_ringProjMk_iff (hU_unit Q.1 Q.2) hx).mp
          (Subtype.ext_iff.mp (Finset.mem_filter.mp hQ).2))) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro Q₁ hQ₁ Q₂ hQ₂ heq
        have h1 := Classical.choose_spec ((ringProjMk_eq_ringProjMk_iff (hU_unit Q₁.1 Q₁.2) hx).mp
          (Subtype.ext_iff.mp (Finset.mem_filter.mp hQ₁).2))
        have h2 := Classical.choose_spec ((ringProjMk_eq_ringProjMk_iff (hU_unit Q₂.1 Q₂.2) hx).mp
          (Subtype.ext_iff.mp (Finset.mem_filter.mp hQ₂).2))
        apply Subtype.ext
        ext j
        rw [h1 j, h2 j, heq]
      · intro c _
        let y : Fin (m + 1) → ZMod (p ^ 2) := fun j ↦ (c : ZMod (p ^ 2)) * x j
        have hy_ne : MvPolynomial.aeval y R ≠ 0 := by
          rw [isHomogeneous_aeval_smul hR (c : ZMod (p ^ 2)) x]
          exact fun h0 ↦ hne (((c.isUnit.pow D).mul_right_eq_zero).mp h0)
        have hyU : y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_ne⟩
        have hproj : projMap y hyU = ⟨ringProjMk x hx, ⟨x, hx, rfl, hne⟩⟩ := by
          apply Subtype.ext
          exact (ringProjMk_eq_ringProjMk_iff (hU_unit y hyU) hx).mpr ⟨c, fun _ ↦ rfl⟩
        refine ⟨⟨y, hyU⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hproj⟩, ?_⟩
        have hspec := Classical.choose_spec
          ((ringProjMk_eq_ringProjMk_iff (hU_unit y hyU) hx).mp (Subtype.ext_iff.mp hproj))
        let c' := Classical.choose
          ((ringProjMk_eq_ringProjMk_iff (hU_unit y hyU) hx).mp (Subtype.ext_iff.mp hproj))
        have hsmul : (c'⁻¹ * c) • (⟨x, hx⟩ : {v // HasUnitCoord v}) = ⟨x, hx⟩ := by
          apply Subtype.ext
          ext j
          change ((c'⁻¹ * c : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * x j = x j
          have hj : (c : ZMod (p ^ 2)) * x j = (c' : ZMod (p ^ 2)) * x j := hspec j
          calc ((c'⁻¹ * c : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * x j
              = ((c'⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * ((c : ZMod (p ^ 2)) * x j) := by
                simp [mul_assoc]
            _ = ((c'⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * ((c' : ZMod (p ^ 2)) * x j) := by
                rw [hj]
            _ = x j := by simp [← mul_assoc]
        exact inv_mul_eq_one.mp ((units_smul_eq_self_iff _ _).mp hsmul)
    rw [Finset.sum_congr rfl fun P _ ↦ hconst P, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← hU_eq_orbits]
  let liftPt : (Fin (m + 1) → ZMod p) → (Fin (m + 1) → ZMod p) → (Fin (m + 1) → ZMod (p ^ 2)) :=
    fun P t j ↦ ((P j).val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((t j).val : ZMod (p ^ 2))
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hp0 : π (p : ZMod (p ^ 2)) = 0 := by
    dsimp only [π]
    rw [map_natCast, ZMod.natCast_self]
  let fibCard : (Fin (m + 1) → ZMod p) → ℕ := fun P ↦
    (Finset.univ.filter fun t : Fin (m + 1) → ZMod p ↦ MvPolynomial.aeval (liftPt P t) R ≠ 0).card
  have hbij : U.card = ∑ P : Fin (m + 1) → ZMod p, fibCard P := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun Q : Fin (m + 1) → ZMod (p ^ 2) ↦ fun j ↦ π (Q j))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    refine (Finset.card_bij (fun t _ ↦ liftPt P t) ?_ ?_ ?_).symm
    · intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp ht).2⟩, ?_⟩
      ext j
      dsimp only [liftPt]
      rw [map_add, map_mul, zmod_castHom_natCast_val, hp0, zero_mul, add_zero]
    · intro t₁ _ t₂ _ heq
      ext j
      have hj := congr_fun heq j
      dsimp only [liftPt] at hj
      have hsub : (p : ZMod (p ^ 2)) *
          ((((t₁ j).val : ZMod (p ^ 2)) - ((t₂ j).val : ZMod (p ^ 2)))) = 0 := by
        linear_combination hj
      rw [zmod_sq_mul_p_eq] at hsub
      have hπsub : π (((t₁ j).val : ZMod (p ^ 2)) - ((t₂ j).val : ZMod (p ^ 2))) = t₁ j - t₂ j := by
        dsimp only [π]
        rw [map_sub, zmod_castHom_natCast_val, zmod_castHom_natCast_val]
      rw [hπsub, zmod_sq_p_mul_val_eq_zero_iff] at hsub
      exact sub_eq_zero.mp hsub
    · intro Q hQ
      rcases Finset.mem_filter.mp hQ with ⟨hQU, hπQ⟩
      let t : Fin (m + 1) → ZMod p := fun j ↦ (((Q j).val / p : ℕ) : ZMod p)
      have hlift : liftPt P t = Q := by
        ext j
        have hPj : P j = ((Q j).val : ZMod p) := by
          have hj := (congr_fun hπQ j).symm
          conv_rhs at hj => rw [← ZMod.natCast_zmod_val (Q j)]
          simpa [π] using hj
        have hPval : (P j).val = (Q j).val % p := by rw [hPj, ZMod.val_natCast]
        have hdiv_lt : (Q j).val / p < p :=
          Nat.div_lt_of_lt_mul (by simpa [sq] using (Q j).val_lt)
        have htval : (t j).val = (Q j).val / p := by
          dsimp only [t]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
        dsimp only [liftPt]
        rw [hPval, htval, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hlift]; exact (Finset.mem_filter.mp hQU).2⟩, hlift⟩
  rw [hbij]
  have htaylor : ∀ (P t : Fin (m + 1) → ZMod p),
      MvPolynomial.aeval (liftPt P t) R =
        MvPolynomial.aeval (fun j ↦ ((P j).val : ZMod (p ^ 2))) R +
          (p : ZMod (p ^ 2)) *
            ((∑ i : Fin (m + 1), MvPolynomial.aeval P (MvPolynomial.pderiv i R) * t i).val :
              ZMod (p ^ 2)) := by
    intro P t
    let x : Fin (m + 1) → ZMod (p ^ 2) := fun j ↦ ((P j).val : ZMod (p ^ 2))
    let δ : Fin (m + 1) → ZMod (p ^ 2) := fun j ↦ (p : ZMod (p ^ 2)) * ((t j).val : ZMod (p ^ 2))
    have hδ : ∀ i j, δ i * δ j = 0 := fun i j ↦ by
      dsimp only [δ]
      calc (p : ZMod (p ^ 2)) * ((t i).val : ZMod (p ^ 2)) *
            ((p : ZMod (p ^ 2)) * ((t j).val : ZMod (p ^ 2)))
          = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) *
              (((t i).val : ZMod (p ^ 2)) * ((t j).val : ZMod (p ^ 2))) := by push_cast; ring
        _ = 0 := by rw [ZMod.natCast_self, zero_mul]
    change MvPolynomial.aeval (fun i ↦ x i + δ i) R = _
    rw [aeval_add_eq_of_mul_eq_zero R x δ hδ]
    congr 1
    have hsum : (∑ i : Fin (m + 1), MvPolynomial.aeval x (MvPolynomial.pderiv i R) * δ i) =
        (p : ZMod (p ^ 2)) *
          ∑ i : Fin (m + 1), MvPolynomial.aeval x (MvPolynomial.pderiv i R) *
            ((t i).val : ZMod (p ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [δ]; ring
    rw [hsum, zmod_sq_mul_p_eq]
    congr 1
    apply congr_arg Nat.cast
    apply congr_arg ZMod.val
    have hπx : π ∘ x = P := funext fun j ↦ zmod_castHom_natCast_val (P j)
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ringHom_aeval_int π x (MvPolynomial.pderiv i R), hπx, zmod_castHom_natCast_val]
  have hπ_lift : ∀ P : Fin (m + 1) → ZMod p,
      π (MvPolynomial.aeval (fun j ↦ ((P j).val : ZMod (p ^ 2))) R) = MvPolynomial.aeval P R := by
    intro P
    rw [ringHom_aeval_int]
    have hπx : π ∘ (fun j : Fin (m + 1) ↦ ((P j).val : ZMod (p ^ 2))) = P :=
      funext fun j ↦ zmod_castHom_natCast_val (P j)
    rw [hπx]
  have hfib_Ap : ∀ P ∈ barAp R p, fibCard P = p ^ (m + 1) := by
    intro P hP
    have hPne : MvPolynomial.aeval P R ≠ 0 := mem_barAp_iff.mp hP
    have hall : ∀ t : Fin (m + 1) → ZMod p, MvPolynomial.aeval (liftPt P t) R ≠ 0 := by
      intro t hz
      have h0 : π (MvPolynomial.aeval (liftPt P t) R) = 0 := by rw [hz, map_zero]
      rw [htaylor, map_add, map_mul, hπ_lift, hp0, zero_mul, add_zero] at h0
      exact hPne h0
    dsimp only [fibCard]
    rw [Finset.filter_true_of_mem fun t _ ↦ hall t, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hfib_Bp : ∀ P ∈ barBp R p, fibCard P = p ^ (m + 1) - p ^ m := by
    intro P hP
    rcases mem_barBp_iff.mp hP with ⟨hP0, i₀, hi₀⟩
    let r₀ := MvPolynomial.aeval (fun j ↦ ((P j).val : ZMod (p ^ 2))) R
    have hr₀_div : p ∣ r₀.val := by
      have : (r₀.val : ZMod p) = 0 := by
        have h : π r₀ = 0 := by rw [hπ_lift, hP0]
        conv_lhs at h => rw [← ZMod.natCast_zmod_val r₀]
        simpa [π] using h
      exact (ZMod.natCast_eq_zero_iff r₀.val p).mp this
    let c : ZMod p := ((r₀.val / p : ℕ) : ZMod p)
    have hr₀_eq : r₀ = (p : ZMod (p ^ 2)) * (c.val : ZMod (p ^ 2)) := by
      have hlt : r₀.val / p < p := Nat.div_lt_of_lt_mul (by simpa [sq] using r₀.val_lt)
      have hcval : c.val = r₀.val / p := by
        dsimp only [c]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hcval, ← Nat.cast_mul, Nat.mul_div_cancel' hr₀_div, ZMod.natCast_zmod_val]
    have hiff : ∀ t : Fin (m + 1) → ZMod p,
        MvPolynomial.aeval (liftPt P t) R = 0 ↔
          c + ∑ i : Fin (m + 1), MvPolynomial.aeval P (MvPolynomial.pderiv i R) * t i = 0 := by
      intro t
      rw [htaylor P t]
      change r₀ + _ = 0 ↔ _
      rw [hr₀_eq, ← mul_add, ← Nat.cast_add, zmod_sq_mul_p_eq, zmod_sq_p_mul_val_eq_zero_iff,
        Nat.cast_add, map_add, zmod_castHom_natCast_val, zmod_castHom_natCast_val]
    let zeroSet := Finset.univ.filter fun t : Fin (m + 1) → ZMod p ↦
      MvPolynomial.aeval (liftPt P t) R = 0
    have hcompl : fibCard P = p ^ (m + 1) - zeroSet.card := by
      have hadd := Finset.card_filter_add_card_filter_not
        (fun t : Fin (m + 1) → ZMod p ↦ MvPolynomial.aeval (liftPt P t) R = 0)
        (s := Finset.univ)
      have huniv : (Finset.univ : Finset (Fin (m + 1) → ZMod p)).card = p ^ (m + 1) := by
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hfib_eq : fibCard P = (Finset.univ.filter fun t : Fin (m + 1) → ZMod p ↦
          ¬ MvPolynomial.aeval (liftPt P t) R = 0).card := rfl
      rw [hfib_eq]
      dsimp only [zeroSet]
      omega
    rw [hcompl]
    congr 1
    let a := fun i : Fin (m + 1) ↦ MvPolynomial.aeval P (MvPolynomial.pderiv i R)
    let U0 : Finset (Fin (m + 1) → ZMod p) := Finset.univ.filter fun u ↦ u i₀ = 0
    have hU0_card : U0.card = p ^ m := by
      have hcard_sub : Fintype.card ({j : Fin (m + 1) // j ≠ i₀} → ZMod p) = p ^ m := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique]
        simp
      rw [← hcard_sub, ← Finset.card_univ]
      refine Finset.card_bij (fun u _ (k : {j : Fin (m + 1) // j ≠ i₀}) ↦ u k.1)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro u₁ hu₁ u₂ hu₂ heq
        ext j
        by_cases hj : j = i₀
        · subst hj
          rw [(Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hu₂).2]
        · exact congr_fun heq ⟨j, hj⟩
      · intro v _
        refine ⟨fun j ↦ if hj : j = i₀ then 0 else v ⟨j, hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        ext ⟨j, hj⟩
        simp [hj]
    rw [← hU0_card]
    let solve : (Fin (m + 1) → ZMod p) → (Fin (m + 1) → ZMod p) := fun u j ↦
      if j = i₀ then -(a i₀)⁻¹ * (c + ∑ k ∈ Finset.univ.erase i₀, a k * u k) else u j
    refine (Finset.card_bij (fun u _ ↦ solve u) ?_ ?_ ?_).symm
    · intro u _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hiff (solve u)).mpr ?_⟩
      have hsplit : (∑ i : Fin (m + 1), a i * solve u i) =
          a i₀ * solve u i₀ + ∑ i ∈ Finset.univ.erase i₀, a i * solve u i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have herase : (∑ i ∈ Finset.univ.erase i₀, a i * solve u i) =
          ∑ k ∈ Finset.univ.erase i₀, a k * u k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
        simp [solve, hne]
      have hi₀_val : a i₀ * solve u i₀ = -(c + ∑ k ∈ Finset.univ.erase i₀, a k * u k) := by
        dsimp only [solve]
        simp only [↓reduceIte]
        calc a i₀ * (-(a i₀)⁻¹ * (c + ∑ k ∈ Finset.univ.erase i₀, a k * u k))
            = -(a i₀ * (a i₀)⁻¹) * (c + ∑ k ∈ Finset.univ.erase i₀, a k * u k) := by ring
          _ = -(c + ∑ k ∈ Finset.univ.erase i₀, a k * u k) := by
            rw [mul_inv_cancel₀ hi₀, neg_one_mul]
      change c + ∑ i : Fin (m + 1), a i * solve u i = 0
      rw [hsplit, herase, hi₀_val]
      ring
    · intro u₁ hu₁ u₂ hu₂ heq
      ext j
      by_cases hj : j = i₀
      · subst hj
        rw [(Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hu₂).2]
      · have hj_eq := congr_fun heq j
        simpa [solve, hj] using hj_eq
    · intro t ht
      let u : Fin (m + 1) → ZMod p := fun j ↦ if j = i₀ then 0 else t j
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [u]⟩, ?_⟩
      have ht0 : c + ∑ i : Fin (m + 1), a i * t i = 0 :=
        (hiff t).mp (Finset.mem_filter.mp ht).2
      have herase : (∑ k ∈ Finset.univ.erase i₀, a k * u k) =
          ∑ k ∈ Finset.univ.erase i₀, a k * t k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
        simp [u, hne]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at ht0
      ext j
      by_cases hj : j = i₀
      · subst hj
        dsimp only [solve]
        simp only [↓reduceIte, herase]
        have hlin : a j * t j = -(c + ∑ k ∈ Finset.univ.erase j, a k * t k) := by
          linear_combination ht0
        calc -(a j)⁻¹ * (c + ∑ k ∈ Finset.univ.erase j, a k * t k)
            = (a j)⁻¹ * (a j * t j) := by rw [hlin]; ring
          _ = t j := inv_mul_cancel_left₀ hi₀ (t j)
      · simp [solve, u, hj]
  have hfib_sing1 : ∀ P ∈ barSingNonzeroLift R p, fibCard P = p ^ (m + 1) := by
    intro P hP
    rcases mem_barSingNonzeroLift_iff.mp hP with ⟨_, hgrad, hlift⟩
    have hall : ∀ t : Fin (m + 1) → ZMod p, MvPolynomial.aeval (liftPt P t) R ≠ 0 := by
      intro t
      rw [htaylor P t]
      simpa [hgrad] using hlift
    dsimp only [fibCard]
    rw [Finset.filter_true_of_mem fun t _ ↦ hall t, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hfib_other : ∀ P : Fin (m + 1) → ZMod p,
      P ∉ barAp R p → P ∉ barBp R p → P ∉ barSingNonzeroLift R p → fibCard P = 0 := by
    intro P hnA hnB hnS
    rw [mem_barAp_iff, not_not] at hnA
    rw [mem_barBp_iff, not_and, not_exists] at hnB
    have hgrad : ∀ i : Fin (m + 1), MvPolynomial.aeval P (MvPolynomial.pderiv i R) = 0 :=
      fun i ↦ not_not.mp (hnB hnA i)
    rw [mem_barSingNonzeroLift_iff] at hnS
    have hlift0 : MvPolynomial.aeval (fun j ↦ ((P j).val : ZMod (p ^ 2))) R = 0 := by
      by_contra hne
      exact hnS ⟨hnA, hgrad, hne⟩
    dsimp only [fibCard]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _
    rw [not_not, htaylor P t]
    simpa [hgrad] using hlift0
  have hdisj_AB : Disjoint (barAp R p) (barBp R p) :=
    Finset.disjoint_left.mpr fun P hA hB ↦ (mem_barAp_iff.mp hA) (mem_barBp_iff.mp hB).1
  have hdisj_AS : Disjoint (barAp R p) (barSingNonzeroLift R p) :=
    Finset.disjoint_left.mpr fun P hA hS ↦
      (mem_barAp_iff.mp hA) (mem_barSingNonzeroLift_iff.mp hS).1
  have hdisj_BS : Disjoint (barBp R p) (barSingNonzeroLift R p) :=
    Finset.disjoint_left.mpr fun P hB hS ↦ by
      rcases (mem_barBp_iff.mp hB).2 with ⟨i, hi⟩
      exact hi ((mem_barSingNonzeroLift_iff.mp hS).2.1 i)
  let W := (barAp R p ∪ barBp R p) ∪ barSingNonzeroLift R p
  have hsum_W : (∑ P : Fin (m + 1) → ZMod p, fibCard P) = ∑ P ∈ W, fibCard P := by
    symm
    refine Finset.sum_subset (Finset.subset_univ W) fun P _ hnW ↦ ?_
    simp only [W, Finset.mem_union, not_or] at hnW
    exact hfib_other P hnW.1.1 hnW.1.2 hnW.2
  rw [hsum_W, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_AS, hdisj_BS⟩),
    Finset.sum_union hdisj_AB,
    Finset.sum_congr rfl fun P hP ↦ hfib_Ap P hP,
    Finset.sum_congr rfl fun P hP ↦ hfib_Bp P hP,
    Finset.sum_congr rfl fun P hP ↦ hfib_sing1 P hP]
  simp only [Finset.sum_const, smul_eq_mul]
  ring

/-- Unconditional lower bound for `Nat.card (barSpProj R p) * (p * (p - 1))` for any homogeneous
integer polynomial `R` of degree `D ≥ 2`. -/
theorem le_natCard_barSpProj_mul {m p D : ℕ} [NeZero p] (hp : p.Prime) (hD : 2 ≤ D)
    {R : MvPolynomial (Fin (m + 1)) ℤ} (hR : R.IsHomogeneous D) :
    p ^ (m + 1) * (barAp R p).card + (p ^ (m + 1) - p ^ m) * (barBp R p).card ≤
      Nat.card (barSpProj R p) * (p * (p - 1)) := by
  rw [natCard_barSpProj_mul_eq_exact hp hD hR]
  exact Nat.le_add_right _ _

/-- Projective mod-`p^2` counting equality when every mod-`p` singular zero lifts to a mod-`p^2`
zero (`v5_Submitted.tex:1044-1062`). -/
theorem natCard_barSpProj_mul_eq {m p D : ℕ} [NeZero p] (hp : p.Prime) (hD : 2 ≤ D)
    {R : MvPolynomial (Fin (m + 1)) ℤ} (hR : R.IsHomogeneous D)
    (hsing : ∀ P : Fin (m + 1) → ZMod p, MvPolynomial.aeval P R = 0 →
      (∀ i : Fin (m + 1), MvPolynomial.aeval P (MvPolynomial.pderiv i R) = 0) →
      MvPolynomial.aeval (fun j ↦ ((P j).val : ZMod (p ^ 2))) R = 0) :
    Nat.card (barSpProj R p) * (p * (p - 1)) =
      p ^ (m + 1) * (barAp R p).card + (p ^ (m + 1) - p ^ m) * (barBp R p).card := by
  rw [natCard_barSpProj_mul_eq_exact hp hD hR]
  have hempty : barSingNonzeroLift R p = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    rcases mem_barSingNonzeroLift_iff.mp hP with ⟨h0, hgrad, hne⟩
    exact hne (hsing P h0 hgrad)
  simp [hempty]

/-- Exact division form of `natCard_barSpProj_mul_eq` (`v5_Submitted.tex:1052`). -/
theorem natCard_barSpProj_eq_div {m p D : ℕ} [NeZero p] (hp : p.Prime) (hD : 2 ≤ D)
    {R : MvPolynomial (Fin (m + 1)) ℤ} (hR : R.IsHomogeneous D)
    (hsing : ∀ P : Fin (m + 1) → ZMod p, MvPolynomial.aeval P R = 0 →
      (∀ i : Fin (m + 1), MvPolynomial.aeval P (MvPolynomial.pderiv i R) = 0) →
      MvPolynomial.aeval (fun j ↦ ((P j).val : ZMod (p ^ 2))) R = 0) :
    Nat.card (barSpProj R p) =
      (p ^ (m + 1) * (barAp R p).card + (p ^ (m + 1) - p ^ m) * (barBp R p).card) /
        (p * (p - 1)) := by
  have hpos : 0 < p * (p - 1) := Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)
  rw [← natCard_barSpProj_mul_eq hp hD hR hsing, Nat.mul_div_cancel _ hpos]

private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i <;> assumption

/-- Compiling counterexample for `v5_Submitted.tex:1044-1062`: for `m = 1`, `p = 3`, and the
homogeneous degree-`2` polynomial `R(X₀, X₁) = X₀² - 3 X₁²`, `|Ā₃| = 6` and `|B̄₃| = 0`, so
`(3² |Ā₃| + (3² - 3) |B̄₃|) / (3 · 2) = 9`, whereas `|S̄₃| = 12`. -/
theorem barSpProj_formula_counterexample :
    let R : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 ^ 2 - 3 * MvPolynomial.X 1 ^ 2
    R.IsHomogeneous 2 ∧
      (barAp R 3).card = 6 ∧
      (barBp R 3).card = 0 ∧
      Nat.card (barSpProj R 3) = 12 ∧
      Nat.card (barSpProj R 3) ≠
        (3 ^ 2 * (barAp R 3).card + (3 ^ 2 - 3 ^ 1) * (barBp R 3).card) / (3 * (3 - 1)) := by
  intro R
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hR : R.IsHomogeneous 2 := by
    dsimp only [R]
    have h0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 2 :=
      MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 2
    have h1 : (MvPolynomial.C (-3 : ℤ) * MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 2) ℤ).IsHomogeneous 2 :=
      MvPolynomial.isHomogeneous_C_mul_X_pow (-3 : ℤ) (1 : Fin 2) 2
    have heq : MvPolynomial.X 0 ^ 2 - (3 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 ^ 2 =
        MvPolynomial.X 0 ^ 2 + MvPolynomial.C (-3 : ℤ) * MvPolynomial.X 1 ^ 2 := by
      simp [sub_eq_add_neg]
    rw [heq]
    exact h0.add h1
  have hp0 : MvPolynomial.pderiv (0 : Fin 2) R = 2 * MvPolynomial.X 0 := by
    dsimp only [R]
    have hd1 : MvPolynomial.pderiv (0 : Fin 2)
        ((3 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 ^ 2) = 0 := by
      rw [show (3 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 3 from rfl,
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow]
      simp
    rw [map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, hd1]
    simp only [Nat.cast_ofNat]
    ring
  have hp1 : MvPolynomial.pderiv (1 : Fin 2) R = -6 * MvPolynomial.X 1 := by
    dsimp only [R]
    have hd0 : MvPolynomial.pderiv (1 : Fin 2)
        (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) = 0 := by
      rw [MvPolynomial.pderiv_pow]
      simp
    have hd1 : MvPolynomial.pderiv (1 : Fin 2)
        ((3 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1 ^ 2) = 6 * MvPolynomial.X 1 := by
      rw [show (3 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.C 3 from rfl,
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
      simp only [Nat.cast_ofNat, map_ofNat]
      ring
    rw [map_sub, hd0, hd1]
    ring
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h6 : (6 : ZMod 3) = 0 := by decide
  have hv : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = 2 := by decide
  have hAp : (barAp R 3).card = 6 := by
    have hset : barAp R 3 = Finset.univ.filter fun P : Fin 2 → ZMod 3 ↦ P 0 ≠ 0 := by
      ext P
      simp only [mem_barAp_iff, Finset.mem_filter, Finset.mem_univ, true_and, R, map_sub, map_pow,
        map_mul, map_ofNat, MvPolynomial.aeval_X, h3, zero_mul, sub_zero, ne_eq, sq_eq_zero_iff]
    rw [hset]
    decide
  have hBp : (barBp R 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro P hP
    rcases mem_barBp_iff.mp hP with ⟨h0, i, hi⟩
    have hP0 : P 0 = 0 := by
      simp only [R, map_sub, map_pow, map_mul, map_ofNat, MvPolynomial.aeval_X, h3, zero_mul,
        sub_zero, sq_eq_zero_iff] at h0
      exact h0
    refine fin2_forall (P := fun j ↦ MvPolynomial.aeval P (MvPolynomial.pderiv j R) = 0)
      ?_ ?_ i |> hi
    · rw [hp0]; simp [hP0]
    · rw [hp1]; simp [h6]
  have hSing : (barSingNonzeroLift R 3).card = 2 := by
    have hset : barSingNonzeroLift R 3 =
        Finset.univ.filter fun P : Fin 2 → ZMod 3 ↦ P 0 = 0 ∧ P 1 ≠ 0 := by
      ext P
      simp only [mem_barSingNonzeroLift_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h0, _, hlift⟩
        have hP0 : P 0 = 0 := by
          simp only [R, map_sub, map_pow, map_mul, map_ofNat, MvPolynomial.aeval_X, h3, zero_mul,
            sub_zero, sq_eq_zero_iff] at h0
          exact h0
        refine ⟨hP0, fun hP1 ↦ hlift ?_⟩
        simp [R, hP0, hP1]
      · rintro ⟨hP0, hP1⟩
        refine ⟨?_, fin2_forall ?_ ?_, ?_⟩
        · simp [R, hP0, h3]
        · rw [hp0]; simp [hP0]
        · rw [hp1]; simp [h6]
        · simp only [R, map_sub, map_pow, map_mul, map_ofNat, MvPolynomial.aeval_X, hP0]
          rcases hv (P 1) hP1 with h1 | h2
          · rw [h1]; decide
          · rw [h2]; decide
    rw [hset]
    decide
  have hSp : Nat.card (barSpProj R 3) = 12 := by
    have hex := natCard_barSpProj_mul_eq_exact (p := 3) (by decide) (by decide : 2 ≤ 2) hR
    rw [hAp, hBp, hSing] at hex
    omega
  refine ⟨hR, hAp, hBp, hSp, ?_⟩
  rw [hSp, hAp, hBp]
  decide

end Papers.arxiv_2408_15648
