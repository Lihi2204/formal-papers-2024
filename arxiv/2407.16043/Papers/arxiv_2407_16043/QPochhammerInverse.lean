module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus Albion, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey, "A
   Generalization of Conjugation of Integer Partitions", arXiv:2407.16043,
   https://arxiv.org/abs/2407.16043, DOI: https://doi.org/10.37236/13489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Formal Inverse of $(z; Q)_k$ and Symmetric $q$-Factorial Identity (`arXiv:2407.16043`)

Formal $q$-Pochhammer inverse expansions and symmetric $q$-factorial rewriting supporting the
algebraic proof and symmetric corollary of `rc.tex`:

## Main declarations

- **Formal inverse expansion of $1 / (z; Q)_k$**: `invQPochhammerSeries`,
  `qPochhammer_X_C_mul_invQPochhammerSeries`, `qPochhammer_mul_subst_invQPochhammerSeries`,
  `invOfUnit_qPochhammer_eq_subst`, `coeff_subst_invQPochhammerSeries_C_mul_X`,
  `coeff_invQPochhammer_subst_pow`.
- **Symmetric $q$-factorial identity**: `qBinom_mul_add_pow_mul_qBinom_mul_qFactorial`,
  `qBinom_mul_add_pow_mul_qBinom_eq_div`, `qFactorial_ratFunc_X_pow_ne_zero`,
  `qFactorial_ratFunc_X_ne_zero`, `qBinom_mul_add_pow_mul_qBinom_eq_div_ratFunc`,
  `qBinom_mul_add_pow_mul_qBinom_eq_div_ratFunc_X`.

## Source correspondence

- `rc.tex:1440`: `invQPochhammerSeries`, `qPochhammer_X_C_mul_invQPochhammerSeries`,
  `qPochhammer_mul_subst_invQPochhammerSeries`, `coeff_subst_invQPochhammerSeries_C_mul_X`.
- `Corollary \ref{rem:1a}` / `\eqref{eq:cor}` (`rc.tex:508-516, 1681-1703`):
  `qBinom_mul_add_pow_mul_qBinom_mul_qFactorial`, `qBinom_mul_add_pow_mul_qBinom_eq_div`,
  `qBinom_mul_add_pow_mul_qBinom_eq_div_ratFunc`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_16043

open QAnalogue

/-! ### Formal Inverse Expansion of $1 / (z; Q)_k$ -/

section InvQPochhammer

/-- Formal power series expansion of
$1 / (z; Q)_k = \sum_{l \ge 0} \binom{l + k - 1}{l}_Q z^l$ in `PowerSeries A`. -/
@[expose] noncomputable def invQPochhammerSeries {A : Type*} [CommRing A] (k : ℕ) (Q : A) :
    PowerSeries A := PowerSeries.mk fun l ↦ qBinom Q (l + k - 1) l

/-- Explicit unfolding of `invQPochhammerSeries`. -/
lemma invQPochhammerSeries_def {A : Type*} [CommRing A] (k : ℕ) (Q : A) :
    invQPochhammerSeries k Q = PowerSeries.mk fun l ↦ qBinom Q (l + k - 1) l := rfl

/-- Coefficient formula for `invQPochhammerSeries`. -/
@[simp, grind =] lemma coeff_invQPochhammerSeries {A : Type*} [CommRing A] (k : ℕ) (Q : A)
    (l : ℕ) : PowerSeries.coeff l (invQPochhammerSeries k Q) = qBinom Q (l + k - 1) l := by
  simp [invQPochhammerSeries_def]

/-- At `k = 0`, `invQPochhammerSeries 0 Q = 1`. -/
@[simp, grind =] lemma invQPochhammerSeries_zero {A : Type*} [CommRing A] (Q : A) :
    invQPochhammerSeries 0 Q = 1 := by ext l; cases l <;> simp

/-- At `k = 1`, `invQPochhammerSeries 1 Q = PowerSeries.mk 1`. -/
@[simp, grind =] lemma invQPochhammerSeries_one {A : Type*} [CommRing A] (Q : A) :
    invQPochhammerSeries 1 Q = PowerSeries.mk 1 := by ext l; simp

/-- Constant coefficient of `invQPochhammerSeries k Q` is `1`. -/
@[simp, grind =] lemma constantCoeff_invQPochhammerSeries {A : Type*} [CommRing A] (k : ℕ)
    (Q : A) : PowerSeries.constantCoeff (invQPochhammerSeries k Q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_invQPochhammerSeries, zero_add]; simp

/-- One-step recurrence
`(1 - Q^k X) * invQPochhammerSeries (k + 1) Q = invQPochhammerSeries k Q`. -/
theorem one_sub_C_mul_X_mul_invQPochhammerSeries {A : Type*} [CommRing A] (k : ℕ) (Q : A) :
    (1 - PowerSeries.C (Q ^ k) * PowerSeries.X) * invQPochhammerSeries (k + 1) Q =
      invQPochhammerSeries k Q := by
  ext l; cases l with
  | zero => simp [sub_mul]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_invQPochhammerSeries, coeff_invQPochhammerSeries,
      coeff_invQPochhammerSeries]
    cases k with
    | zero => simp
    | succ k' =>
      rw [show n + 1 + (k' + 1 + 1) - 1 = (n + (k' + 1)) + 1 by omega,
        show n + (k' + 1 + 1) - 1 = n + (k' + 1) by omega,
        show n + 1 + (k' + 1) - 1 = n + (k' + 1) by omega,
        qBinom_succ_succ' Q (n + (k' + 1)) n, Nat.add_sub_cancel_left, add_sub_cancel_right]

/-- Formal inverse identity in `PowerSeries A`:
$(X; C(Q))_k \cdot \mathrm{invQPochhammerSeries}(k, Q) = 1$. -/
theorem qPochhammer_X_C_mul_invQPochhammerSeries {A : Type*} [CommRing A] (k : ℕ) (Q : A) :
    qPochhammer (PowerSeries.X : PowerSeries A) (PowerSeries.C Q) k *
        invQPochhammerSeries k Q = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qPochhammer_succ_right, ← map_pow, mul_comm PowerSeries.X (PowerSeries.C (Q ^ k)),
      mul_assoc, one_sub_C_mul_X_mul_invQPochhammerSeries, ih]

/-- Commuted formal inverse identity in `PowerSeries A`. -/
theorem invQPochhammerSeries_mul_qPochhammer_X_C {A : Type*} [CommRing A] (k : ℕ) (Q : A) :
    invQPochhammerSeries k Q *
        qPochhammer (PowerSeries.X : PowerSeries A) (PowerSeries.C Q) k = 1 := by
  rw [mul_comm, qPochhammer_X_C_mul_invQPochhammerSeries]

/-- Transfer of the formal inverse identity to `MvPowerSeries σ A` for any substitutable `z`. -/
theorem qPochhammer_mul_subst_invQPochhammerSeries_of_hasSubst {σ A : Type*} [CommRing A]
    (Q : A) {z : MvPowerSeries σ A} (hz : PowerSeries.HasSubst z) (k : ℕ) :
    qPochhammer z (MvPowerSeries.C Q) k * PowerSeries.subst z (invQPochhammerSeries k Q) = 1 := by
  have hmap := congrArg (PowerSeries.substAlgHom hz) (qPochhammer_X_C_mul_invQPochhammerSeries k Q)
  have hqp : (PowerSeries.substAlgHom hz)
      (qPochhammer (PowerSeries.X : PowerSeries A) (PowerSeries.C Q) k) =
      qPochhammer z (MvPowerSeries.C Q) k := by
    simp only [qPochhammer_def, map_prod, map_sub, map_one, map_mul, map_pow,
      PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom hz, PowerSeries.subst_C]
  rw [map_mul, map_one, hqp, PowerSeries.coe_substAlgHom hz] at hmap; exact hmap

/-- Transfer of the formal inverse identity to `MvPowerSeries σ A` when `constantCoeff z = 0`. -/
theorem qPochhammer_mul_subst_invQPochhammerSeries {σ A : Type*} [CommRing A] (Q : A)
    {z : MvPowerSeries σ A} (hz : MvPowerSeries.constantCoeff z = 0) (k : ℕ) :
    qPochhammer z (MvPowerSeries.C Q) k * PowerSeries.subst z (invQPochhammerSeries k Q) = 1 :=
  qPochhammer_mul_subst_invQPochhammerSeries_of_hasSubst Q
    (PowerSeries.HasSubst.of_constantCoeff_zero hz) k

/-- Commuted multivariate formal inverse identity in `MvPowerSeries σ A`. -/
theorem subst_invQPochhammerSeries_mul_qPochhammer {σ A : Type*} [CommRing A] (Q : A)
    {z : MvPowerSeries σ A} (hz : MvPowerSeries.constantCoeff z = 0) (k : ℕ) :
    PowerSeries.subst z (invQPochhammerSeries k Q) * qPochhammer z (MvPowerSeries.C Q) k = 1 := by
  rw [mul_comm, qPochhammer_mul_subst_invQPochhammerSeries Q hz k]

/-- Identification of the substituted formal inverse with `MvPowerSeries.invOfUnit`. -/
theorem invOfUnit_qPochhammer_eq_subst {σ A : Type*} [CommRing A] (Q : A)
    {z : MvPowerSeries σ A} (hz : MvPowerSeries.constantCoeff z = 0) (k : ℕ) :
    MvPowerSeries.invOfUnit (qPochhammer z (MvPowerSeries.C Q) k) 1 =
      PowerSeries.subst z (invQPochhammerSeries k Q) := by
  have hcc : MvPowerSeries.constantCoeff (qPochhammer z (MvPowerSeries.C Q) k) = (1 : Aˣ) := by
    induction k with
    | zero => simp
    | succ k ih => simp [qPochhammer_succ_right, ih, hz]
  exact left_inv_eq_right_inv
    (MvPowerSeries.invOfUnit_mul (qPochhammer z (MvPowerSeries.C Q) k) 1 hcc)
    (qPochhammer_mul_subst_invQPochhammerSeries Q hz k)

/-- General multi-index coefficient extraction for
`PowerSeries.subst (MvPowerSeries.C a * MvPowerSeries.X i) (invQPochhammerSeries k Q)`. -/
theorem coeff_subst_invQPochhammerSeries_C_mul_X {σ A : Type*} [DecidableEq σ] [CommRing A]
    (Q a : A) (i : σ) (k : ℕ) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e
      (PowerSeries.subst (MvPowerSeries.C a * MvPowerSeries.X i) (invQPochhammerSeries k Q)) =
      if e = Finsupp.single i (e i) then qBinom Q (e i + k - 1) (e i) * a ^ (e i) else 0 := by
  have hz : PowerSeries.HasSubst (MvPowerSeries.C a * MvPowerSeries.X i) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  rw [PowerSeries.coeff_subst hz]
  have hcoeff (d : ℕ) : MvPowerSeries.coeff e ((MvPowerSeries.C a * MvPowerSeries.X i) ^ d) =
      if e = Finsupp.single i d then a ^ d else 0 := by
    rw [mul_pow, ← map_pow, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hcoeff, smul_eq_mul, coeff_invQPochhammerSeries]
  split_ifs with he
  · rw [finsum_eq_single _ (e i)]; · simp [← he]
    · intro d hd
      have hne : e ≠ Finsupp.single i d := fun h ↦ hd (by
        rw [he] at h; exact (Finsupp.single_injective i h).symm)
      simp [hne]
  · rw [finsum_eq_zero_of_forall_eq_zero]; intro d
    have hne : e ≠ Finsupp.single i d := fun h ↦ he (by rw [h, Finsupp.single_eq_same])
    simp [hne]

/-- Explicit coefficient extraction at `Finsupp.single i l`. -/
theorem coeff_invQPochhammer_subst_pow {σ A : Type*} [CommRing A] (Q a : A) (i : σ) (k l : ℕ) :
    MvPowerSeries.coeff (Finsupp.single i l)
      (PowerSeries.subst (MvPowerSeries.C a * MvPowerSeries.X i) (invQPochhammerSeries k Q)) =
      qBinom Q (l + k - 1) l * a ^ l := by
  classical
  rw [coeff_subst_invQPochhammerSeries_C_mul_X, Finsupp.single_eq_same]; simp

/-- Univariate coefficient extraction for `PowerSeries.subst (PowerSeries.C a * PowerSeries.X)`. -/
theorem coeff_invQPochhammerSeries_subst_C_mul_X {A : Type*} [CommRing A] (Q a : A) (k l : ℕ) :
    PowerSeries.coeff l
      (PowerSeries.subst (PowerSeries.C a * PowerSeries.X) (invQPochhammerSeries k Q)) =
      qBinom Q (l + k - 1) l * a ^ l :=
  coeff_invQPochhammer_subst_pow Q a () k l

end InvQPochhammer

/-! ### Symmetric $q$-Factorial Identity -/

section SymmetricQFactorial

/-- Factoring `qFactorial Q r * qFactorial Q c * qFactorial Q m` into
`qFactorial Q (r - 1) * qFactorial Q (c - 1) * qFactorial Q (m - 1)` times `qInt` factors when
`1 ≤ m`, `1 ≤ r`, `1 ≤ c`. -/
lemma qFactorial_mul_qFactorial_mul_qFactorial_eq {A : Type*} [CommSemiring A] (Q : A)
    {m r c : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hc : 1 ≤ c) :
    qFactorial Q r * qFactorial Q c * qFactorial Q m =
      qFactorial Q (r - 1) * qFactorial Q (c - 1) * qFactorial Q (m - 1) *
        (qInt Q r * qInt Q c * qInt Q m) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel, qFactorial_succ]; ring

private lemma qBinom_mul_qFac {A : Type*} [CommSemiring A] (Q : A) {a b c : ℕ}
    (h : a + c = b) : qBinom Q b a * (qFactorial Q a * qFactorial Q c) = qFactorial Q b := by
  subst h; simpa only [Nat.add_sub_cancel_left] using qBinom_mul_qFactorial Q (Nat.le_add_right a c)

/-- Denominator-cleared symmetric $q$-factorial identity over any commutative semiring `A` for
`1 ≤ m`, `1 ≤ r`, `1 ≤ c`. -/
theorem qBinom_mul_add_pow_mul_qBinom_mul_qFactorial {A : Type*} [CommSemiring A] (Q : A)
    {m r c : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hc : 1 ≤ c) :
    (qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c +
        Q ^ (m - 1) * (qBinom Q (r + m) m * qBinom Q (r + c + m - 2) (c - 1))) *
      (qFactorial Q r * qFactorial Q c * qFactorial Q m) =
    qFactorial Q (r + c + m - 1) * qInt Q m +
      Q ^ (m - 1) * qFactorial Q (r + c + m - 2) * qInt Q r * qInt Q c := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr; obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show r' + 1 + (m' + 1) - 1 = r' + m' + 1 by omega,
    show r' + 1 + (c' + 1) + (m' + 1) - 2 = r' + c' + m' + 1 by omega,
    show r' + 1 + (c' + 1) + (m' + 1) - 1 = r' + c' + m' + 2 by omega,
    show r' + 1 + (m' + 1) = r' + m' + 2 by omega]
  simp only [Nat.add_sub_cancel]
  have hterm1 : qBinom Q (r' + m' + 1) m' * qBinom Q (r' + c' + m' + 1) (c' + 1) *
        (qFactorial Q (r' + 1) * qFactorial Q (c' + 1) * qFactorial Q (m' + 1)) =
      qInt Q (m' + 1) * qInt Q (r' + m' + 1) * qFactorial Q (r' + c' + m' + 1) := by
    rw [qFactorial_succ Q m', show qBinom Q (r' + m' + 1) m' *
        qBinom Q (r' + c' + m' + 1) (c' + 1) * (qFactorial Q (r' + 1) * qFactorial Q (c' + 1) *
        (qFactorial Q m' * qInt Q (m' + 1))) = qInt Q (m' + 1) * (qBinom Q (r' + m' + 1) m' *
        (qFactorial Q m' * qFactorial Q (r' + 1))) * qBinom Q (r' + c' + m' + 1) (c' + 1) *
        qFactorial Q (c' + 1) by ring, qBinom_mul_qFac Q (by omega), qFactorial_succ Q (r' + m'),
      show qInt Q (m' + 1) * (qFactorial Q (r' + m') * qInt Q (r' + m' + 1)) *
        qBinom Q (r' + c' + m' + 1) (c' + 1) * qFactorial Q (c' + 1) = qInt Q (m' + 1) *
        qInt Q (r' + m' + 1) * (qBinom Q (r' + c' + m' + 1) (c' + 1) *
        (qFactorial Q (c' + 1) * qFactorial Q (r' + m'))) by ring, qBinom_mul_qFac Q (by omega)]
  have hterm2 : Q ^ m' * (qBinom Q (r' + m' + 2) (m' + 1) * qBinom Q (r' + c' + m' + 1) c') *
        (qFactorial Q (r' + 1) * qFactorial Q (c' + 1) * qFactorial Q (m' + 1)) =
      Q ^ m' * qInt Q (c' + 1) * qInt Q (r' + m' + 2) * qFactorial Q (r' + c' + m' + 1) := by
    rw [qFactorial_succ Q c', show Q ^ m' * (qBinom Q (r' + m' + 2) (m' + 1) *
        qBinom Q (r' + c' + m' + 1) c') * (qFactorial Q (r' + 1) *
        (qFactorial Q c' * qInt Q (c' + 1)) * qFactorial Q (m' + 1)) = Q ^ m' * qInt Q (c' + 1) *
        (qBinom Q (r' + m' + 2) (m' + 1) * (qFactorial Q (m' + 1) * qFactorial Q (r' + 1))) *
        qBinom Q (r' + c' + m' + 1) c' * qFactorial Q c' by ring,
      qBinom_mul_qFac Q (by omega), qFactorial_succ Q (r' + m' + 1),
      show Q ^ m' * qInt Q (c' + 1) * (qFactorial Q (r' + m' + 1) * qInt Q (r' + m' + 2)) *
        qBinom Q (r' + c' + m' + 1) c' * qFactorial Q c' = Q ^ m' * qInt Q (c' + 1) *
        qInt Q (r' + m' + 2) * (qBinom Q (r' + c' + m' + 1) c' *
        (qFactorial Q c' * qFactorial Q (r' + m' + 1))) by ring, qBinom_mul_qFac Q (by omega)]
  rw [add_mul, hterm1, hterm2, qFactorial_succ Q (r' + c' + m' + 1),
    show qInt Q (r' + c' + m' + 2) = qInt Q (r' + m' + 1) + Q ^ (r' + m' + 1) * qInt Q (c' + 1) by
      rw [← qInt_add, show r' + m' + 1 + (c' + 1) = r' + c' + m' + 2 by omega],
    show qInt Q (r' + m' + 2) = qInt Q (r' + 1) + Q ^ (r' + 1) * qInt Q (m' + 1) by
      rw [← qInt_add, show r' + 1 + (m' + 1) = r' + m' + 2 by omega],
    show Q ^ (r' + m' + 1) = Q ^ m' * Q ^ (r' + 1) by
      rw [← pow_add, show m' + (r' + 1) = r' + m' + 1 by omega]]; ring

/-- Exact symmetric $q$-factorial identity over a field `K` under `1 ≤ m`, `1 ≤ r`, `1 ≤ c` and
non-vanishing `qFactorial Q r`, `qFactorial Q c`, `qFactorial Q m`. -/
theorem qBinom_mul_add_pow_mul_qBinom_eq_div {K : Type*} [Field K] (Q : K)
    {m r c : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (hrf : qFactorial Q r ≠ 0) (hcf : qFactorial Q c ≠ 0) (hmf : qFactorial Q m ≠ 0) :
    qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c +
      Q ^ (m - 1) * (qBinom Q (r + m) m * qBinom Q (r + c + m - 2) (c - 1)) =
    qFactorial Q (r + c + m - 1) / (qFactorial Q r * qFactorial Q c * qFactorial Q (m - 1)) +
    Q ^ (m - 1) * (qFactorial Q (r + c + m - 2) /
      (qFactorial Q (r - 1) * qFactorial Q (c - 1) * qFactorial Q m)) := by
  have hr' : qFactorial Q r = qFactorial Q (r - 1) * qInt Q r :=
    (Nat.exists_eq_add_of_le' hr).elim fun a h ↦ h ▸ qFactorial_succ Q a
  have hc' : qFactorial Q c = qFactorial Q (c - 1) * qInt Q c :=
    (Nat.exists_eq_add_of_le' hc).elim fun a h ↦ h ▸ qFactorial_succ Q a
  have hm' : qFactorial Q m = qFactorial Q (m - 1) * qInt Q m :=
    (Nat.exists_eq_add_of_le' hm).elim fun a h ↦ h ▸ qFactorial_succ Q a
  have hrp : qFactorial Q (r - 1) ≠ 0 := left_ne_zero_of_mul (hr' ▸ hrf)
  have hcp : qFactorial Q (c - 1) ≠ 0 := left_ne_zero_of_mul (hc' ▸ hcf)
  have hmp : qFactorial Q (m - 1) ≠ 0 := left_ne_zero_of_mul (hm' ▸ hmf)
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hrf hcf) hmf)
  rw [qBinom_mul_add_pow_mul_qBinom_mul_qFactorial Q hm hr hc, add_mul,
    qFactorial_mul_qFactorial_mul_qFactorial_eq Q hm hr hc]
  field_simp [mul_ne_zero (mul_ne_zero hrf hcf) hmp, mul_ne_zero (mul_ne_zero hrp hcp) hmf,
    hrf, hcf, hmf, hrp, hcp, hmp]
  rw [hr', hc', hm']; ring

/-- For any field `K` and `1 ≤ s`, `1 ≤ n`, `[n]_{X^s} ≠ 0` in `RatFunc K`. -/
theorem qInt_ratFunc_X_pow_ne_zero {K : Type*} [Field K] {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    qInt ((RatFunc.X : RatFunc K) ^ s) n ≠ 0 := by
  have hpoly : qInt ((Polynomial.X : Polynomial K) ^ s) n ≠ 0 := by
    intro hzero; have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff (s * (n - 1))) hzero
    rw [Polynomial.coeff_zero, qInt_def, Polynomial.finsetSum_coeff] at hcoeff
    have hsum : ∑ i ∈ Finset.range n, (((Polynomial.X : Polynomial K) ^ s) ^ i).coeff
        (s * (n - 1)) = 1 := by
      rw [Finset.sum_eq_single (n - 1)]
      · rw [← pow_mul, Polynomial.coeff_X_pow_self]
      · intro i _ hne; rw [← pow_mul, Polynomial.coeff_X_pow]
        exact ite_eq_right fun heq ↦ hne (Nat.mul_left_cancel hs heq).symm
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.sub_lt hn Nat.zero_lt_one)) hmem
    rw [hsum] at hcoeff; exact one_ne_zero hcoeff
  rw [← show algebraMap (Polynomial K) (RatFunc K) (qInt ((Polynomial.X : Polynomial K) ^ s) n) =
      qInt ((RatFunc.X : RatFunc K) ^ s) n by rw [map_qInt, map_pow, RatFunc.algebraMap_X]]
  exact RatFunc.algebraMap_ne_zero hpoly

/-- For any field `K` and `1 ≤ s`, `[n]_{X^s}! ≠ 0` in `RatFunc K` for all `n : ℕ`. -/
theorem qFactorial_ratFunc_X_pow_ne_zero {K : Type*} [Field K] {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    qFactorial ((RatFunc.X : RatFunc K) ^ s) n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ]; exact mul_ne_zero ih (qInt_ratFunc_X_pow_ne_zero hs (Nat.succ_pos n))

/-- For any field `K`, `[n]_X! ≠ 0` in `RatFunc K` for all `n : ℕ`. -/
theorem qFactorial_ratFunc_X_ne_zero {K : Type*} [Field K] (n : ℕ) :
    qFactorial (RatFunc.X : RatFunc K) n ≠ 0 := by
  simpa using qFactorial_ratFunc_X_pow_ne_zero (K := K) (s := 1) le_rfl n

/-- Specialization of the symmetric $q$-factorial identity to `Q = RatFunc.X ^ s` in `RatFunc K`
(`1 ≤ s`, `1 ≤ m`, `1 ≤ r`, `1 ≤ c`). -/
theorem qBinom_mul_add_pow_mul_qBinom_eq_div_ratFunc {K : Type*} [Field K] {s m r c : ℕ}
    (hs : 1 ≤ s) (hm : 1 ≤ m) (hr : 1 ≤ r) (hc : 1 ≤ c) :
    qBinom ((RatFunc.X : RatFunc K) ^ s) (r + m - 1) (m - 1) *
        qBinom ((RatFunc.X : RatFunc K) ^ s) (r + c + m - 2) c +
      ((RatFunc.X : RatFunc K) ^ s) ^ (m - 1) *
        (qBinom ((RatFunc.X : RatFunc K) ^ s) (r + m) m *
          qBinom ((RatFunc.X : RatFunc K) ^ s) (r + c + m - 2) (c - 1)) =
    qFactorial ((RatFunc.X : RatFunc K) ^ s) (r + c + m - 1) /
      (qFactorial ((RatFunc.X : RatFunc K) ^ s) r * qFactorial ((RatFunc.X : RatFunc K) ^ s) c *
        qFactorial ((RatFunc.X : RatFunc K) ^ s) (m - 1)) +
    ((RatFunc.X : RatFunc K) ^ s) ^ (m - 1) *
      (qFactorial ((RatFunc.X : RatFunc K) ^ s) (r + c + m - 2) /
        (qFactorial ((RatFunc.X : RatFunc K) ^ s) (r - 1) *
          qFactorial ((RatFunc.X : RatFunc K) ^ s) (c - 1) *
          qFactorial ((RatFunc.X : RatFunc K) ^ s) m)) :=
  qBinom_mul_add_pow_mul_qBinom_eq_div ((RatFunc.X : RatFunc K) ^ s) hm hr hc
    (qFactorial_ratFunc_X_pow_ne_zero hs r) (qFactorial_ratFunc_X_pow_ne_zero hs c)
    (qFactorial_ratFunc_X_pow_ne_zero hs m)

/-- Specialization of the symmetric $q$-factorial identity to `Q = RatFunc.X` in `RatFunc K`
(`1 ≤ m`, `1 ≤ r`, `1 ≤ c`). -/
theorem qBinom_mul_add_pow_mul_qBinom_eq_div_ratFunc_X {K : Type*} [Field K] {m r c : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hc : 1 ≤ c) :
    qBinom (RatFunc.X : RatFunc K) (r + m - 1) (m - 1) *
        qBinom (RatFunc.X : RatFunc K) (r + c + m - 2) c +
      (RatFunc.X : RatFunc K) ^ (m - 1) *
        (qBinom (RatFunc.X : RatFunc K) (r + m) m *
          qBinom (RatFunc.X : RatFunc K) (r + c + m - 2) (c - 1)) =
    qFactorial (RatFunc.X : RatFunc K) (r + c + m - 1) /
      (qFactorial (RatFunc.X : RatFunc K) r * qFactorial (RatFunc.X : RatFunc K) c *
        qFactorial (RatFunc.X : RatFunc K) (m - 1)) +
    (RatFunc.X : RatFunc K) ^ (m - 1) *
      (qFactorial (RatFunc.X : RatFunc K) (r + c + m - 2) /
        (qFactorial (RatFunc.X : RatFunc K) (r - 1) * qFactorial (RatFunc.X : RatFunc K) (c - 1) *
          qFactorial (RatFunc.X : RatFunc K) m)) := by
  simpa using qBinom_mul_add_pow_mul_qBinom_eq_div_ratFunc (K := K) (s := 1) le_rfl hm hr hc

end SymmetricQFactorial

end Papers.arxiv_2407_16043
