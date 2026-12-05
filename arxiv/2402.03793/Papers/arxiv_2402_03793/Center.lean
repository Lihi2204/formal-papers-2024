module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanu Bera, Sugata Mandal, Soumendu Nandy,
   "Quantum Heisenberg Enveloping Algebra", arXiv:2402.03793, https://arxiv.org/abs/2402.03793.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2402_03793.Defs
public import Papers.arxiv_2402_03793.MaxOrder

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases

/-!
# The Center of Quantum Heisenberg Enveloping Algebras at Roots of Unity

Formalization of Section 4 of Bera, Mandal, and Nandy (*Quantum Heisenberg Enveloping Algebras at
roots of unity*, `arXiv:2402.03793v1`) in Lean with standard axioms: Eq. (4.1) for $\theta^k$,
lexicographic PBW degree analysis, the $\mathbb{F}_{11}$ counterexample refuting the paper's
stated Theorem 4.1 (`Erratum #1`), the sharp repaired Theorem 4.1, and Corollary 4.2(1)–(3)
including Eq. (4.5) and the polynomial-algebra isomorphisms for $p = 1$ and $q = 1$.
-/

public section

namespace Papers.arxiv_2402_03793

/-! ### 1. Equation (4.1) and polynomial expansion of $\theta^k$ -/

section ThetaIdentities
variable {k : Type*} [Field k] {p q : k}

private lemma qh_pow_smul_comm {a b : QuantumHeisenberg k p q} {c : k}
    (h : a * b = c • (b * a)) (r : ℕ) : a ^ r * b = c ^ r • (b * a ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_comm, ← pow_succ, mul_assoc]

private lemma aeval_qhZ_commute_qhZ (P : Polynomial k) :
    Polynomial.aeval (qhZ k p q) P * qhZ k p q = qhZ k p q * Polynomial.aeval (qhZ k p q) P := by
  simpa only [map_mul, Polynomial.aeval_X] using
    congrArg (Polynomial.aeval (qhZ k p q)) (mul_comm P Polynomial.X)

/-- When $p \ne 0$, $z$ commutes with $x y$ in $\mathcal{H}_{p,q}$. -/
theorem qhZ_commute_qhX_mul_qhY (hp : p ≠ 0) : Commute (qhZ k p q) (qhX k p q * qhY k p q) := by
  rw [Commute, SemiconjBy, ← mul_assoc, qhZ_mul_qhX, smul_mul_assoc, mul_assoc, qhZ_mul_qhY,
    mul_smul_comm, smul_smul, inv_mul_cancel₀ hp, one_smul, mul_assoc]

/-- When $p \ne 0$, $z$ commutes with $x^r y^r$ for every $r \in \mathbb{N}$. -/
theorem qhZ_commute_qhX_pow_mul_qhY_pow (hp : p ≠ 0) (r : ℕ) :
    Commute (qhZ k p q) (qhX k p q ^ r * qhY k p q ^ r) := by
  rw [Commute, SemiconjBy, ← mul_assoc, qh_smul_pow_comm (qhZ_mul_qhX (p := p) (q := q)) r,
    smul_mul_assoc, mul_assoc (qhX k p q ^ r),
    qh_smul_pow_comm (qhZ_mul_qhY (p := p) (q := q)) r, mul_smul_comm, smul_smul, ← mul_pow,
    inv_mul_cancel₀ hp, one_pow, one_smul, mul_assoc]

/-- Commutation step $(x^r y^r)(x y) = q^r x^{r+1} y^{r+1} + p^r [r]_{p,q} z x^r y^r$. -/
theorem qhX_pow_mul_qhY_pow_mul_xy (hp : p ≠ 0) (r : ℕ) :
    (qhX k p q ^ r * qhY k p q ^ r) * (qhX k p q * qhY k p q) =
      q ^ r • (qhX k p q ^ (r + 1) * qhY k p q ^ (r + 1)) +
        (p ^ r * pqNumber p q r) • (qhZ k p q * qhX k p q ^ r * qhY k p q ^ r) := by
  rcases r with _ | r; · simp
  rw [mul_assoc (qhX k p q ^ (r + 1)), ← mul_assoc (qhY k p q ^ (r + 1)),
    qhY_pow_mul_qhX hp (r + 1), Nat.add_sub_cancel, add_mul, mul_add, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_assoc (qhZ k p q),
    ← mul_assoc (qhX k p q ^ (r + 1)) (qhZ k p q),
    qh_pow_smul_comm (qhX_mul_qhZ (p := p) (q := q) hp) (r + 1), smul_mul_assoc, smul_smul,
    mul_comm (pqNumber p q (r + 1))]
  simp only [pow_succ, mul_assoc]

/-- Recursive $k[z]$-coefficients $c_r^{(m)}(z)$ in Eq. (4.1) for $\theta^m$. -/
noncomputable def qhThetaPowCoeff (p q : k) : ℕ → ℕ → Polynomial k
  | 0, _ | 1, _ => 0
  | m + 2, r =>
      let c := (q - p⁻¹) ^ (m + 1) * q ^ ((m + 1) * m / 2)
      let d := (q - p⁻¹) * p ^ (m + 1) * pqNumber p q (m + 1) + 1
      (if r = m + 1 then Polynomial.C (c * d) * Polynomial.X else 0) +
      (if 2 ≤ r then Polynomial.C ((q - p⁻¹) * q ^ (r - 1)) *
        qhThetaPowCoeff p q (m + 1) (r - 1) else 0) +
      (if r < m + 1 then Polynomial.C ((q - p⁻¹) * p ^ r * pqNumber p q r + 1) *
        Polynomial.X * qhThetaPowCoeff p q (m + 1) r else 0) +
      (if r = 1 then Polynomial.C (q - p⁻¹) * Polynomial.X ^ (m + 1) else 0)

private lemma qhThetaPowCoeff_succ (p q : k) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    qhThetaPowCoeff p q (m + 1) r =
      (if r = m then Polynomial.C ((q - p⁻¹) ^ m * q ^ (m * (m - 1) / 2) *
        ((q - p⁻¹) * p ^ m * pqNumber p q m + 1)) * Polynomial.X else 0) +
      (if 2 ≤ r then Polynomial.C ((q - p⁻¹) * q ^ (r - 1)) * qhThetaPowCoeff p q m (r - 1)
      else 0) +
      (if r < m then Polynomial.C ((q - p⁻¹) * p ^ r * pqNumber p q r + 1) * Polynomial.X *
        qhThetaPowCoeff p q m r else 0) +
      (if r = 1 then Polynomial.C (q - p⁻¹) * Polynomial.X ^ m else 0) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm; rfl

private lemma qhTheta_mul_term (hp : p ≠ 0) (P : Polynomial k) (r : ℕ) :
    (Polynomial.aeval (qhZ k p q) P * qhX k p q ^ r * qhY k p q ^ r) * qhTheta k p q =
      Polynomial.aeval (qhZ k p q) (Polynomial.C ((q - p⁻¹) * q ^ r) * P) *
          qhX k p q ^ (r + 1) * qhY k p q ^ (r + 1) +
        Polynomial.aeval (qhZ k p q)
          (Polynomial.C ((q - p⁻¹) * p ^ r * pqNumber p q r + 1) * Polynomial.X * P) *
          qhX k p q ^ r * qhY k p q ^ r := by
  rw [qhTheta_eq_xy_add_z, mul_assoc (Polynomial.aeval _ P), mul_add, mul_smul_comm,
    mul_assoc (Polynomial.aeval _ P), qhX_pow_mul_qhY_pow_mul_xy hp r,
    mul_assoc (Polynomial.aeval _ P) (qhX k p q ^ r * qhY k p q ^ r),
    (qhZ_commute_qhX_pow_mul_qhY_pow hp r).eq.symm]
  simp only [smul_add, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, map_mul,
    Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def, add_smul, one_smul, ← mul_assoc]
  rw [aeval_qhZ_commute_qhZ, add_assoc]

/-- Equation (4.1): explicit expansion of $\theta^m$ ($m \ge 1$) in $x^r y^r$
with polynomial coefficients in $k[z]$. -/
theorem qhTheta_pow_eq (hp : p ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    qhTheta k p q ^ m =
      ((q - p⁻¹) ^ m * q ^ (m * (m - 1) / 2)) • (qhX k p q ^ m * qhY k p q ^ m) +
        (∑ r ∈ Finset.Ico 1 m, Polynomial.aeval (qhZ k p q) (qhThetaPowCoeff p q m r) *
          qhX k p q ^ r * qhY k p q ^ r) + qhZ k p q ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction n with
  | zero => simp [qhTheta_eq_xy_add_z]
  | succ n ih =>
    set m := n + 1; have hm1 : 1 ≤ m := Nat.succ_pos n
    let term : Polynomial k → ℕ → QuantumHeisenberg k p q :=
      fun P r ↦ Polynomial.aeval (qhZ k p q) P * qhX k p q ^ r * qhY k p q ^ r
    have htri : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
      rw [← Nat.add_mul_div_left _ m two_pos]; congr 1
      simp only [m, Nat.add_sub_cancel]; ring
    have hlead : (((q - p⁻¹) ^ m * q ^ (m * (m - 1) / 2)) • (qhX k p q ^ m * qhY k p q ^ m)) *
        qhTheta k p q = ((q - p⁻¹) ^ (m + 1) * q ^ ((m + 1) * m / 2)) •
          (qhX k p q ^ (m + 1) * qhY k p q ^ (m + 1)) + term (Polynomial.C ((q - p⁻¹) ^ m *
            q ^ (m * (m - 1) / 2) * ((q - p⁻¹) * p ^ m * pqNumber p q m + 1)) *
            Polynomial.X) m := by
      dsimp only [term]
      rw [smul_mul_assoc, qhTheta_eq_xy_add_z, mul_add, mul_smul_comm,
        qhX_pow_mul_qhY_pow_mul_xy hp m, ← (qhZ_commute_qhX_pow_mul_qhY_pow hp m).eq, mul_assoc]
      simp only [smul_add, smul_smul, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        ← Algebra.smul_def, smul_mul_assoc, mul_assoc (qhZ k p q), add_assoc, ← add_smul]
      congr 1; · congr 1; rw [← htri, pow_succ, pow_add]; ring
      · congr 1; ring
    have hzpow : qhZ k p q ^ m * qhTheta k p q =
        term (Polynomial.C (q - p⁻¹) * Polynomial.X ^ m) 1 + qhZ k p q ^ (m + 1) := by
      simp only [term, qhTheta_eq_xy_add_z, mul_add, mul_smul_comm, pow_one, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def, smul_mul_assoc,
        mul_assoc (qhZ k p q ^ m), ← pow_succ]
    have hite (P : Polynomial k) (c : Prop) [Decidable c] (r : ℕ) :
        Polynomial.aeval (qhZ k p q) (if c then P else 0) * qhX k p q ^ r * qhY k p q ^ r =
          if c then term P r else 0 := by split_ifs <;> simp [term]
    have hs2 : (∑ r ∈ Finset.Ico 1 (m + 1), if 2 ≤ r then term (Polynomial.C
          ((q - p⁻¹) * q ^ (r - 1)) * qhThetaPowCoeff p q m (r - 1)) r else 0) =
        ∑ r ∈ Finset.Ico 1 m,
          term (Polynomial.C ((q - p⁻¹) * q ^ r) * qhThetaPowCoeff p q m r) (r + 1) := by
      rw [← Finset.sum_filter, show (Finset.Ico 1 (m + 1)).filter (2 ≤ ·) =
          Finset.Ico 2 (m + 1) by ext r; simp only [Finset.mem_filter, Finset.mem_Ico]; omega]
      exact Finset.sum_bij (fun r _ ↦ r - 1)
        (fun r hr ↦ by simp only [Finset.mem_Ico] at hr ⊢; omega)
        (fun _ hr₁ _ hr₂ _ ↦ by simp only [Finset.mem_Ico] at hr₁ hr₂; omega)
        (fun j hj ↦ ⟨j + 1, by simp only [Finset.mem_Ico] at hj ⊢; omega, by omega⟩)
        (fun r hr ↦ by simp only [Finset.mem_Ico] at hr; rw [Nat.sub_add_cancel (by omega)])
    have hs3 : (∑ r ∈ Finset.Ico 1 (m + 1), if r < m then term (Polynomial.C
          ((q - p⁻¹) * p ^ r * pqNumber p q r + 1) * Polynomial.X *
            qhThetaPowCoeff p q m r) r else 0) =
        ∑ r ∈ Finset.Ico 1 m, term (Polynomial.C ((q - p⁻¹) * p ^ r * pqNumber p q r + 1) *
          Polynomial.X * qhThetaPowCoeff p q m r) r := by
      rw [← Finset.sum_filter, show (Finset.Ico 1 (m + 1)).filter (· < m) =
        Finset.Ico 1 m by ext r; simp only [Finset.mem_filter, Finset.mem_Ico]; omega]
    have hsplit : (∑ r ∈ Finset.Ico 1 (m + 1), term (qhThetaPowCoeff p q (m + 1) r) r) =
        term (Polynomial.C ((q - p⁻¹) ^ m * q ^ (m * (m - 1) / 2) *
          ((q - p⁻¹) * p ^ m * pqNumber p q m + 1)) * Polynomial.X) m +
        (∑ r ∈ Finset.Ico 1 m,
          term (Polynomial.C ((q - p⁻¹) * q ^ r) * qhThetaPowCoeff p q m r) (r + 1)) +
        (∑ r ∈ Finset.Ico 1 m, term (Polynomial.C ((q - p⁻¹) * p ^ r * pqNumber p q r + 1) *
          Polynomial.X * qhThetaPowCoeff p q m r) r) +
        term (Polynomial.C (q - p⁻¹) * Polynomial.X ^ m) 1 := by
      have hsub : ∀ r ∈ Finset.Ico 1 (m + 1), term (qhThetaPowCoeff p q (m + 1) r) r =
          (if r = m then term (Polynomial.C ((q - p⁻¹) ^ m * q ^ (m * (m - 1) / 2) *
            ((q - p⁻¹) * p ^ m * pqNumber p q m + 1)) * Polynomial.X) r else 0) +
          (if 2 ≤ r then term (Polynomial.C ((q - p⁻¹) * q ^ (r - 1)) *
            qhThetaPowCoeff p q m (r - 1)) r else 0) +
          (if r < m then term (Polynomial.C ((q - p⁻¹) * p ^ r * pqNumber p q r + 1) *
            Polynomial.X * qhThetaPowCoeff p q m r) r else 0) +
          (if r = 1 then term (Polynomial.C (q - p⁻¹) * Polynomial.X ^ m) r else 0) :=
        fun r _ ↦ by
          dsimp only [term]
          rw [qhThetaPowCoeff_succ p q hm1 r, map_add, map_add, map_add, add_mul, add_mul,
            add_mul, add_mul, add_mul, add_mul, hite, hite, hite, hite]
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr ⟨hm1, by omega⟩) h, hs2, hs3,
        Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) h]
    change _ = _ + (∑ r ∈ Finset.Ico 1 (m + 1), term (qhThetaPowCoeff p q (m + 1) r) r) + _
    rw [pow_succ, ih, add_mul, add_mul, Finset.sum_mul, hlead, hzpow,
      Finset.sum_congr rfl fun r _ ↦ qhTheta_mul_term hp (qhThetaPowCoeff p q m r) r,
      Finset.sum_add_distrib, hsplit, Nat.add_sub_cancel m 1]
    dsimp only [term]; ac_rfl

/-- Existential `Fin m` form of Eq. (4.1) for $\theta^m$ ($m \ge 1$). -/
theorem qhTheta_pow_exists_coeffs (hp : p ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∃ c : Fin m → Polynomial k, qhTheta k p q ^ m =
      ((q - p⁻¹) ^ m * q ^ (m * (m - 1) / 2)) • (qhX k p q ^ m * qhY k p q ^ m) +
        (∑ r : Fin m, if 1 ≤ r.1 then
          Polynomial.aeval (qhZ k p q) (c r) * qhX k p q ^ r.1 * qhY k p q ^ r.1 else 0) +
        qhZ k p q ^ m := by
  refine ⟨fun r ↦ qhThetaPowCoeff p q m r.1, ?_⟩
  rw [qhTheta_pow_eq hp hm]; congr 2; rw [← Finset.sum_filter]
  exact (Finset.sum_bij (fun r _ ↦ r.1)
    (fun r hr ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2, r.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hr).1⟩, rfl⟩)
    (fun _ _ ↦ rfl)).symm

end ThetaIdentities

/-! ### 2. Lexicographic $(u, v)$ PBW degree analysis -/

section PBWDegree
variable {k : Type*} [Field k] {p q : k}

/-- Polynomial coefficient $f_{a,b} \in k[z]$ of $x^a y^b$ in the PBW expansion of $f$. -/
noncomputable def qhZCoeff (hp : p ≠ 0) (hq : q ≠ 0) (f : QuantumHeisenberg k p q)
    (a b : ℕ) : Polynomial k :=
  ((qhPBWBasis hp hq).repr f).sum fun ijk c ↦
    if ijk.2 = (a, b) then Polynomial.monomial ijk.1 c else 0

/-- The $i$-th coefficient of `qhZCoeff hp hq f a b` is the PBW coordinate `(i, a, b)`. -/
@[simp] theorem qhZCoeff_coeff (hp : p ≠ 0) (hq : q ≠ 0) (f : QuantumHeisenberg k p q)
    (i a b : ℕ) : (qhZCoeff hp hq f a b).coeff i = (qhPBWBasis hp hq).repr f (i, a, b) := by
  classical
  rw [qhZCoeff, Finsupp.sum]; change Polynomial.lcoeff k i _ = _; rw [map_sum]
  have hterm : ∀ ijk : ℕ × ℕ × ℕ, Polynomial.lcoeff k i (if ijk.2 = (a, b) then
        Polynomial.monomial ijk.1 ((qhPBWBasis hp hq).repr f ijk) else 0) =
      if ijk = (i, a, b) then (qhPBWBasis hp hq).repr f (i, a, b) else 0 := fun ⟨i', a', b'⟩ ↦ by
    by_cases h2 : (a', b') = (a, b) <;> by_cases hi : i' = i
    · subst hi; simp [h2]
    · simp [h2, Polynomial.coeff_monomial, hi]
    · simp [h2, show (i', a', b') ≠ (i, a, b) from fun h ↦ h2 (congrArg Prod.snd h)]
    · simp [h2, show (i', a', b') ≠ (i, a, b) from fun h ↦ h2 (congrArg Prod.snd h)]
  rw [Finset.sum_congr rfl fun ijk _ ↦ hterm ijk, Finset.sum_ite_eq']
  simp only [Finsupp.mem_support_iff]; split_ifs with h <;> [rfl; exact (not_ne_iff.mp h).symm]

@[simp] theorem qhZCoeff_zero (hp : p ≠ 0) (hq : q ≠ 0) (a b : ℕ) :
    qhZCoeff hp hq 0 a b = 0 := by ext i; simp

@[simp] theorem qhZCoeff_add (hp : p ≠ 0) (hq : q ≠ 0) (f g : QuantumHeisenberg k p q)
    (a b : ℕ) : qhZCoeff hp hq (f + g) a b = qhZCoeff hp hq f a b + qhZCoeff hp hq g a b := by
  ext i; simp

@[simp] theorem qhZCoeff_sub (hp : p ≠ 0) (hq : q ≠ 0) (f g : QuantumHeisenberg k p q)
    (a b : ℕ) : qhZCoeff hp hq (f - g) a b = qhZCoeff hp hq f a b - qhZCoeff hp hq g a b := by
  ext i; simp

@[simp] theorem qhZCoeff_smul (hp : p ≠ 0) (hq : q ≠ 0) (c : k)
    (f : QuantumHeisenberg k p q) (a b : ℕ) :
    qhZCoeff hp hq (c • f) a b = c • qhZCoeff hp hq f a b := by ext i; simp

private lemma qhZCoeff_finset_sum (hp : p ≠ 0) (hq : q ≠ 0) {α : Type*} (S : Finset α)
    (g : α → QuantumHeisenberg k p q) (a b : ℕ) :
    qhZCoeff hp hq (∑ d ∈ S, g d) a b = ∑ d ∈ S, qhZCoeff hp hq (g d) a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp | insert d s hd ih => simp [Finset.sum_insert hd, ih]

/-- `qhZCoeff` extracts $P$ from $P(z) x^a y^b$ at $(a, b)$ and $0$ elsewhere. -/
@[simp] theorem qhZCoeff_aeval_mul_pow (hp : p ≠ 0) (hq : q ≠ 0) (P : Polynomial k)
    (a b a' b' : ℕ) :
    qhZCoeff hp hq (Polynomial.aeval (qhZ k p q) P * qhX k p q ^ a * qhY k p q ^ b) a' b' =
      if (a', b') = (a, b) then P else 0 := by
  have hsum : Polynomial.aeval (qhZ k p q) P * qhX k p q ^ a * qhY k p q ^ b =
      ∑ i ∈ P.support, P.coeff i • qhPBWBasis hp hq (i, a, b) := by
    nth_rw 1 [Polynomial.as_sum_support_C_mul_X_pow P]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Algebra.smul_def, smul_mul_assoc, smul_mul_assoc, qhPBWBasis_apply]
  ext i; rw [qhZCoeff_coeff, hsum, map_sum]; change Finsupp.applyAddHom (i, a', b') _ = _
  rw [map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.applyAddHom_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · by_cases h : (a', b') = (a, b)
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp only [Prod.mk.injEq, true_and, h, ↓reduceIte, mul_ite, mul_one, mul_zero]
      split_ifs with heq <;> [exact absurd (Prod.ext heq.1.symm heq.2.symm) h; rfl]
  · intro j _ hj; simp [hj]
  · intro hi; by_cases h : (a', b') = (a, b) <;> simp [h, Polynomial.notMem_support_iff.mp hi]

/-- Finite set of lexicographic $(x, y)$-degrees appearing in the PBW expansion of $f$. -/
noncomputable def qhXYDegSupport (hp : p ≠ 0) (hq : q ≠ 0) (f : QuantumHeisenberg k p q) :
    Finset (ℕ ×ₗ ℕ) :=
  ((qhPBWBasis hp hq).repr f).support.image fun ijk ↦ toLex (ijk.2.1, ijk.2.2)

/-- Membership in `qhXYDegSupport` is equivalent to `qhZCoeff ≠ 0`. -/
theorem mem_qhXYDegSupport_iff (hp : p ≠ 0) (hq : q ≠ 0) {f : QuantumHeisenberg k p q}
    {a b : ℕ} : toLex (a, b) ∈ qhXYDegSupport hp hq f ↔ qhZCoeff hp hq f a b ≠ 0 := by
  rw [qhXYDegSupport, Finset.mem_image]; constructor
  · rintro ⟨⟨i, a', b'⟩, hmem, heq⟩ hz
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (congrArg ofLex heq)
    have h0 := congrArg (fun P : Polynomial k ↦ P.coeff i) hz
    rw [qhZCoeff_coeff, Polynomial.coeff_zero] at h0; exact (Finsupp.mem_support_iff.mp hmem) h0
  · intro hne
    obtain ⟨i, hi⟩ : ∃ i, (qhZCoeff hp hq f a b).coeff i ≠ 0 := by
      by_contra! hall; exact hne (by ext i; simpa using hall i)
    rw [qhZCoeff_coeff] at hi; exact ⟨(i, a, b), Finsupp.mem_support_iff.mpr hi, rfl⟩

/-- `qhXYDegSupport` is empty if and only if $f = 0$. -/
theorem qhXYDegSupport_eq_empty_iff (hp : p ≠ 0) (hq : q ≠ 0)
    {f : QuantumHeisenberg k p q} : qhXYDegSupport hp hq f = ∅ ↔ f = 0 := by
  rw [qhXYDegSupport, Finset.image_eq_empty, Finsupp.support_eq_empty,
    LinearEquiv.map_eq_zero_iff]

/-- Lexicographic $(u, v)$ PBW degree of $f \in \mathcal{H}_{p,q}$ (zero for $f = 0$). -/
noncomputable def qhLexDeg (hp : p ≠ 0) (hq : q ≠ 0) (f : QuantumHeisenberg k p q) : ℕ ×ₗ ℕ :=
  if h : (qhXYDegSupport hp hq f).Nonempty then (qhXYDegSupport hp hq f).max' h else toLex (0, 0)

private lemma qhLexDeg_mem_and_le (hp : p ≠ 0) (hq : q ≠ 0) {f : QuantumHeisenberg k p q}
    (hf : f ≠ 0) : qhLexDeg hp hq f ∈ qhXYDegSupport hp hq f ∧
      ∀ d ∈ qhXYDegSupport hp hq f, d ≤ qhLexDeg hp hq f := by
  have hne : (qhXYDegSupport hp hq f).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt (qhXYDegSupport_eq_empty_iff hp hq).mp hf)
  rw [qhLexDeg]; split_ifs; exact ⟨Finset.max'_mem _ hne, fun d hd ↦ Finset.le_max' _ _ hd⟩

/-- The leading $k[z]$-coefficient $f_{u,v}$ of a nonzero element $f$ is nonzero. -/
theorem qhZCoeff_qhLexDeg_ne_zero (hp : p ≠ 0) (hq : q ≠ 0) {f : QuantumHeisenberg k p q}
    (hf : f ≠ 0) :
    qhZCoeff hp hq f (ofLex (qhLexDeg hp hq f)).1 (ofLex (qhLexDeg hp hq f)).2 ≠ 0 :=
  (mem_qhXYDegSupport_iff hp hq).mp (qhLexDeg_mem_and_le hp hq hf).1

/-- Every term strictly above `qhLexDeg hp hq f` has zero `qhZCoeff`. -/
theorem qhZCoeff_eq_zero_of_qhLexDeg_lt (hp : p ≠ 0) (hq : q ≠ 0)
    {f : QuantumHeisenberg k p q} {a b : ℕ} (hlt : qhLexDeg hp hq f < toLex (a, b)) :
    qhZCoeff hp hq f a b = 0 := by
  by_contra hne
  have hmem : toLex (a, b) ∈ qhXYDegSupport hp hq f := (mem_qhXYDegSupport_iff hp hq).mpr hne
  have hf : f ≠ 0 := fun h0 ↦ by
    have := (qhXYDegSupport_eq_empty_iff hp hq).mpr h0; rw [this] at hmem; simp at hmem
  exact lt_irrefl _ (hlt.trans_le ((qhLexDeg_mem_and_le hp hq hf).2 _ hmem))

/-- `qhLexDeg hp hq f < d` whenever $f \ne 0$ and all terms at or above $d$ vanish. -/
theorem qhLexDeg_lt_of_forall_eq_zero (hp : p ≠ 0) (hq : q ≠ 0) {f : QuantumHeisenberg k p q}
    (hf : f ≠ 0) {d : ℕ ×ₗ ℕ} (hzero : ∀ a b, d ≤ toLex (a, b) → qhZCoeff hp hq f a b = 0) :
    qhLexDeg hp hq f < d := by
  by_contra! hle; exact qhZCoeff_qhLexDeg_ne_zero hp hq hf (hzero _ _ hle)

/-- Rewriting $f$ as the finite sum of $f_{a,b}(z) x^a y^b$ over its `qhXYDegSupport`. -/
theorem eq_sum_qhZCoeff (hp : p ≠ 0) (hq : q ≠ 0) (f : QuantumHeisenberg k p q) :
    f = ∑ d ∈ qhXYDegSupport hp hq f,
      Polynomial.aeval (qhZ k p q) (qhZCoeff hp hq f (ofLex d).1 (ofLex d).2) *
        qhX k p q ^ (ofLex d).1 * qhY k p q ^ (ofLex d).2 := by
  classical
  conv_lhs =>
    rw [← (qhPBWBasis hp hq).linearCombination_repr f, Finsupp.linearCombination_apply,
      Finsupp.sum]
  rw [← Finset.sum_fiberwise_of_maps_to (t := qhXYDegSupport hp hq f)
    (g := fun ijk : ℕ × ℕ × ℕ ↦ toLex (ijk.2.1, ijk.2.2))
    (fun _ h ↦ Finset.mem_image_of_mem _ h)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  set a := (ofLex d).1; set b := (ofLex d).2
  have hpoly : Polynomial.aeval (qhZ k p q) (qhZCoeff hp hq f a b) =
      ∑ ijk ∈ ((qhPBWBasis hp hq).repr f).support with toLex (ijk.2.1, ijk.2.2) = d,
        ((qhPBWBasis hp hq).repr f ijk) • qhZ k p q ^ ijk.1 := by
    rw [qhZCoeff, Finsupp.sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨i, a', b'⟩ _ ↦ ?_
    by_cases h : toLex (a', b') = d
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (congrArg ofLex h); simp [a, b, Algebra.smul_def]
    · simp [h, show (a', b') ≠ (a, b) from fun heq ↦ h (congrArg toLex heq)]
  rw [hpoly, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ⟨i, a', b'⟩ hmem ↦ ?_
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (congrArg ofLex (Finset.mem_filter.mp hmem).2)
  rw [smul_mul_assoc, smul_mul_assoc, qhPBWBasis_apply]

private lemma mul_aeval_qhZ_of_mul {a : QuantumHeisenberg k p q} {c : k}
    (h : a * qhZ k p q = c • (qhZ k p q * a)) (P : Polynomial k) :
    a * Polynomial.aeval (qhZ k p q) P =
      Polynomial.aeval (qhZ k p q) (qhBaseTwist k c P) * a := by
  induction P using Polynomial.induction_on' with
  | add _ _ ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | monomial n b =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, qhBaseTwist_C,
      qhBaseTwist_X, smul_pow, map_smul, Polynomial.aeval_C, Polynomial.aeval_X,
      ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, qh_smul_pow_comm h n]; rw [smul_comm]

/-- Twist formula $x P(z) = (\alpha P)(z) x$ for `qhBaseTwist`. -/
theorem qhX_mul_aeval_qhZ (hp : p ≠ 0) (P : Polynomial k) :
    qhX k p q * Polynomial.aeval (qhZ k p q) P =
      Polynomial.aeval (qhZ k p q) (qhBaseTwist k p P) * qhX k p q :=
  mul_aeval_qhZ_of_mul (qhX_mul_qhZ (q := q) hp) P

/-- Twist formula $y P(z) = (\alpha^{-1} P)(z) y$ for `qhBaseTwist`. -/
theorem qhY_mul_aeval_qhZ (hp : p ≠ 0) (P : Polynomial k) :
    qhY k p q * Polynomial.aeval (qhZ k p q) P =
      Polynomial.aeval (qhZ k p q) (qhBaseTwist k p⁻¹ P) * qhY k p q :=
  mul_aeval_qhZ_of_mul (qhY_mul_qhZ (q := q) hp) P

/-- Coefficient formula for `qhBaseTwist`: $(\alpha P)_i = c^i P_i$. -/
@[simp] theorem qhBaseTwist_coeff (c : k) (P : Polynomial k) (i : ℕ) :
    (qhBaseTwist k c P).coeff i = c ^ i * P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, qhBaseTwist_C, qhBaseTwist_X,
      smul_pow, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h <;> simp [h, mul_comm]

private lemma comm_term_coeff (hp : p ≠ 0) (hq : q ≠ 0) {f : QuantumHeisenberg k p q} (hf : f ≠ 0)
    (w : QuantumHeisenberg k p q) (u' v' : ℕ) (g : Polynomial k → ℕ → ℕ → Polynomial k)
    (hg : ∀ P a b, toLex (a, b) ≤ qhLexDeg hp hq f →
      qhZCoeff hp hq (w * (Polynomial.aeval (qhZ k p q) P * qhX k p q ^ a * qhY k p q ^ b) -
        (Polynomial.aeval (qhZ k p q) P * qhX k p q ^ a * qhY k p q ^ b) * w) u' v' =
        if toLex (a, b) = qhLexDeg hp hq f then g P a b else 0) :
    let u := (ofLex (qhLexDeg hp hq f)).1; let v := (ofLex (qhLexDeg hp hq f)).2
    qhZCoeff hp hq (w * f - f * w) u' v' = g (qhZCoeff hp hq f u v) u v := by
  dsimp only; obtain ⟨hmem, hle⟩ := qhLexDeg_mem_and_le hp hq hf
  conv_lhs => rw [eq_sum_qhZCoeff hp hq f]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, qhZCoeff_finset_sum,
    Finset.sum_eq_single (qhLexDeg hp hq f)]
  · rw [hg _ _ _ (by simp), ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h]
  · intro d hd hne; rw [hg _ _ _ (by simpa using hle d hd),
      ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) hne]
  · exact fun h ↦ absurd hmem h

/-- Leading `(u + 1, v)` coefficient of `x * f - f * x`. -/
theorem qhZCoeff_qhX_comm (hp : p ≠ 0) (hq : q ≠ 0) {f : QuantumHeisenberg k p q}
    (hf : f ≠ 0) :
    let u := (ofLex (qhLexDeg hp hq f)).1; let v := (ofLex (qhLexDeg hp hq f)).2
    qhZCoeff hp hq (qhX k p q * f - f * qhX k p q) (u + 1) v =
      qhBaseTwist k p (qhZCoeff hp hq f u v) - q ^ v • qhZCoeff hp hq f u v := by
  refine comm_term_coeff hp hq hf _ _ _
    (fun P _ b ↦ qhBaseTwist k p P - q ^ b • P) fun P a b h ↦ ?_
  set d := qhLexDeg hp hq f; set u := (ofLex d).1; set v := (ofLex d).2
  have hL : qhX k p q * (Polynomial.aeval (qhZ k p q) P * qhX k p q ^ a * qhY k p q ^ b) =
      Polynomial.aeval (qhZ k p q) (qhBaseTwist k p P) * qhX k p q ^ (a + 1) * qhY k p q ^ b := by
    rw [← mul_assoc (qhX k p q), ← mul_assoc (qhX k p q), qhX_mul_aeval_qhZ hp,
      mul_assoc (Polynomial.aeval _ _), ← pow_succ']
  have hR : (Polynomial.aeval (qhZ k p q) P * qhX k p q ^ a * qhY k p q ^ b) * qhX k p q =
      Polynomial.aeval (qhZ k p q) (q ^ b • P) * qhX k p q ^ (a + 1) * qhY k p q ^ b +
        Polynomial.aeval (qhZ k p q) ((pqNumber p q b * p ^ a) • (Polynomial.X * P)) *
          qhX k p q ^ a * qhY k p q ^ (b - 1) := by
    rw [mul_assoc _ (qhY k p q ^ b), mul_assoc (Polynomial.aeval (qhZ k p q) P),
      qhY_pow_mul_qhX hp b, mul_add, mul_smul_comm, mul_add, mul_smul_comm]; congr 1
    · rw [map_smul, smul_mul_assoc, smul_mul_assoc, ← mul_assoc (qhX k p q ^ a), ← pow_succ,
        ← mul_assoc]
    · rw [map_smul, map_mul, Polynomial.aeval_X, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        ← mul_assoc (qhX k p q ^ a), qh_pow_smul_comm (qhX_mul_qhZ (q := q) hp) a, smul_mul_assoc,
        mul_smul_comm, mul_smul_comm, smul_smul, mul_comm (pqNumber p q b),
        ← mul_assoc (Polynomial.aeval _ P), ← mul_assoc (Polynomial.aeval _ P) (qhZ k p q),
        aeval_qhZ_commute_qhZ, mul_assoc, mul_assoc]
  have h2 : ((u + 1, v) : ℕ × ℕ) ≠ (a, b - 1) := fun h0 ↦ by
    have := congrArg Prod.fst h0; rcases lt_or_eq_of_le h with hlt | heq
    · rw [Prod.Lex.lt_iff] at hlt; simp only [ofLex_toLex] at hlt; rcases hlt with _ | _ <;> omega
    · have := congrArg (fun x ↦ (ofLex x).1) heq; simp only [ofLex_toLex] at this; omega
  rw [hL, hR, ← sub_sub, qhZCoeff_sub, qhZCoeff_sub, qhZCoeff_aeval_mul_pow,
    qhZCoeff_aeval_mul_pow, qhZCoeff_aeval_mul_pow, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h2,
    sub_zero]
  by_cases h1 : toLex (a, b) = d
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (congrArg ofLex h1); simp [u, v]
  · have hne : (u + 1, v) ≠ (a + 1, b) := fun heq ↦ h1 (by
      obtain ⟨h1', h2'⟩ := Prod.ext_iff.mp heq
      exact (congrArg toLex (Prod.ext (by dsimp only at h1'; omega) h2'.symm :
        (a, b) = (u, v))).trans (toLex_ofLex _))
    simp [h1, hne]

/-- Leading `(u, v + 1)` coefficient of `y * f - f * y`. -/
theorem qhZCoeff_qhY_comm (hp : p ≠ 0) (hq : q ≠ 0) {f : QuantumHeisenberg k p q}
    (hf : f ≠ 0) :
    let u := (ofLex (qhLexDeg hp hq f)).1; let v := (ofLex (qhLexDeg hp hq f)).2
    qhZCoeff hp hq (qhY k p q * f - f * qhY k p q) u (v + 1) =
      q ^ u • qhBaseTwist k p⁻¹ (qhZCoeff hp hq f u v) - qhZCoeff hp hq f u v := by
  refine comm_term_coeff hp hq hf _ _ _ (fun P a _ ↦ q ^ a • qhBaseTwist k p⁻¹ P - P)
    fun P a b h ↦ ?_
  set d := qhLexDeg hp hq f; set u := (ofLex d).1; set v := (ofLex d).2
  have hL : qhY k p q * (Polynomial.aeval (qhZ k p q) P * qhX k p q ^ a * qhY k p q ^ b) =
      Polynomial.aeval (qhZ k p q) (q ^ a • qhBaseTwist k p⁻¹ P) *
          qhX k p q ^ a * qhY k p q ^ (b + 1) +
        (if a = 0 then 0 else Polynomial.aeval (qhZ k p q)
          ((pqNumber p q a * p ^ (a - 1)) • (Polynomial.X * qhBaseTwist k p⁻¹ P)) *
          qhX k p q ^ (a - 1) * qhY k p q ^ b) := by
    rw [← mul_assoc (qhY k p q), ← mul_assoc (qhY k p q), qhY_mul_aeval_qhZ hp,
      mul_assoc (Polynomial.aeval _ _), qhY_mul_qhX_pow]
    rcases a with _ | a
    · simp [pow_zero, pow_succ, mul_assoc, (Commute.pow_right rfl b).eq]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_mul, smul_mul_assoc,
        mul_add, mul_smul_comm, map_smul, map_mul, Polynomial.aeval_X]; congr 1
      · rw [mul_assoc (Polynomial.aeval _ _), mul_assoc (qhX k p q ^ (a + 1)), ← pow_succ',
          ← mul_assoc]
      · rw [qh_pow_smul_comm (qhX_mul_qhZ (q := q) hp) a, mul_smul_comm, smul_mul_assoc,
          smul_smul, mul_comm (pqNumber p q (a + 1)), ← mul_assoc (Polynomial.aeval _ _),
          aeval_qhZ_commute_qhZ, mul_assoc, mul_assoc, ← mul_assoc (qhZ k p q)]
  have hR : (Polynomial.aeval (qhZ k p q) P * qhX k p q ^ a * qhY k p q ^ b) * qhY k p q =
      Polynomial.aeval (qhZ k p q) P * qhX k p q ^ a * qhY k p q ^ (b + 1) := by
    rw [mul_assoc _ (qhY k p q ^ b), pow_succ]
  have hmid : qhZCoeff hp hq (if a = 0 then 0 else Polynomial.aeval (qhZ k p q)
      ((pqNumber p q a * p ^ (a - 1)) • (Polynomial.X * qhBaseTwist k p⁻¹ P)) *
      qhX k p q ^ (a - 1) * qhY k p q ^ b) u (v + 1) = 0 := by
    split_ifs with ha0; · simp
    · rw [qhZCoeff_aeval_mul_pow, ite_eq_right_iff.mpr fun h0 ↦ by
        rcases lt_or_eq_of_le h with hlt | heq
        · rw [Prod.Lex.lt_iff] at hlt; simp only [ofLex_toLex] at hlt
          have := congrArg Prod.fst h0; rcases hlt with _ | _ <;> omega
        · have := congrArg (fun x ↦ (ofLex x).2) heq; simp only [ofLex_toLex] at this
          have := congrArg Prod.snd h0; omega]
  rw [hL, hR, add_sub_right_comm, qhZCoeff_add, qhZCoeff_sub, hmid, add_zero,
    qhZCoeff_aeval_mul_pow, qhZCoeff_aeval_mul_pow]
  by_cases h1 : toLex (a, b) = d
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (congrArg ofLex h1); simp [u, v]
  · have hne : (u, v + 1) ≠ (a, b + 1) := fun heq ↦ h1 (by
      obtain ⟨h1', h2'⟩ := Prod.ext_iff.mp heq
      exact (congrArg toLex (Prod.ext h1'.symm (by dsimp only at h2'; omega) :
        (a, b) = (u, v))).trans (toLex_ofLex _))
    simp [h1, hne]

/-- Leading `(u, v)` coefficient of `z * f - f * z`. -/
theorem qhZCoeff_qhZ_comm (hp : p ≠ 0) (hq : q ≠ 0) {f : QuantumHeisenberg k p q}
    (hf : f ≠ 0) :
    let u := (ofLex (qhLexDeg hp hq f)).1; let v := (ofLex (qhLexDeg hp hq f)).2
    qhZCoeff hp hq (qhZ k p q * f - f * qhZ k p q) u v =
      (1 - p ^ u * (p⁻¹) ^ v) • (Polynomial.X * qhZCoeff hp hq f u v) := by
  refine comm_term_coeff hp hq hf _ _ _
    (fun P a b ↦ (1 - p ^ a * (p⁻¹) ^ b) • (Polynomial.X * P)) fun P a b _ ↦ ?_
  set d := qhLexDeg hp hq f
  have hL : qhZ k p q * (Polynomial.aeval (qhZ k p q) P * qhX k p q ^ a * qhY k p q ^ b) =
      Polynomial.aeval (qhZ k p q) (Polynomial.X * P) * qhX k p q ^ a * qhY k p q ^ b := by
    rw [map_mul, Polynomial.aeval_X, ← mul_assoc, ← mul_assoc]
  have hR : (Polynomial.aeval (qhZ k p q) P * qhX k p q ^ a * qhY k p q ^ b) * qhZ k p q =
      Polynomial.aeval (qhZ k p q) ((p ^ a * (p⁻¹) ^ b) • (Polynomial.X * P)) *
        qhX k p q ^ a * qhY k p q ^ b := by
    rw [mul_assoc _ (qhY k p q ^ b), mul_assoc (Polynomial.aeval (qhZ k p q) P),
      qh_pow_smul_comm (qhY_mul_qhZ (q := q) hp) b, mul_smul_comm, ← mul_assoc (qhX k p q ^ a),
      qh_pow_smul_comm (qhX_mul_qhZ (q := q) hp) a, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      smul_smul, ← mul_assoc (Polynomial.aeval _ P),
      ← mul_assoc (Polynomial.aeval _ P) (qhZ k p q), aeval_qhZ_commute_qhZ, map_smul, map_mul,
      Polynomial.aeval_X, smul_mul_assoc, smul_mul_assoc, mul_comm (p ^ a), mul_assoc, mul_assoc]
  rw [hL, hR, qhZCoeff_sub, qhZCoeff_aeval_mul_pow, qhZCoeff_aeval_mul_pow]
  by_cases h1 : toLex (a, b) = d
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (congrArg ofLex h1); simp [sub_smul]
  · have hne : ((ofLex d).1, (ofLex d).2) ≠ (a, b) := fun heq ↦ h1 (by
      obtain ⟨h1', h2'⟩ := Prod.ext_iff.mp heq
      exact (congrArg toLex (Prod.ext h1'.symm h2'.symm)).trans (toLex_ofLex _))
    simp [h1, hne]

/-- Leading PBW properties of any nonzero central element $f \in Z(\mathcal{H}_{p,q})$. -/
theorem qhMemCenter_leading_props (hp : p ≠ 0) (hq : q ≠ 0) {f : QuantumHeisenberg k p q}
    (hf0 : f ≠ 0) (hfZ : f ∈ Subalgebra.center k (QuantumHeisenberg k p q)) :
    let u := (ofLex (qhLexDeg hp hq f)).1; let v := (ofLex (qhLexDeg hp hq f)).2
    (∀ i ∈ (qhZCoeff hp hq f u v).support, p ^ i = q ^ v ∧ q ^ u = p ^ i) ∧
      q ^ u = q ^ v ∧ p ^ u = p ^ v := by
  dsimp only; set u := (ofLex (qhLexDeg hp hq f)).1; set v := (ofLex (qhLexDeg hp hq f)).2
  obtain ⟨hx, hy, hz⟩ := qhMemCenter_iff.mp hfZ
  have hcx : qhBaseTwist k p (qhZCoeff hp hq f u v) - q ^ v • qhZCoeff hp hq f u v = 0 := by
    rw [← qhZCoeff_qhX_comm hp hq hf0, sub_eq_zero.mpr hx.symm, qhZCoeff_zero]
  have hcy : q ^ u • qhBaseTwist k p⁻¹ (qhZCoeff hp hq f u v) - qhZCoeff hp hq f u v = 0 := by
    rw [← qhZCoeff_qhY_comm hp hq hf0, sub_eq_zero.mpr hy.symm, qhZCoeff_zero]
  have hcz : (1 - p ^ u * (p⁻¹) ^ v) • (Polynomial.X * qhZCoeff hp hq f u v) = 0 := by
    rw [← qhZCoeff_qhZ_comm hp hq hf0, sub_eq_zero.mpr hz.symm, qhZCoeff_zero]
  have hsupp : ∀ i ∈ (qhZCoeff hp hq f u v).support, p ^ i = q ^ v ∧ q ^ u = p ^ i :=
    fun i hi ↦ by
    have hne : (qhZCoeff hp hq f u v).coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have hpi := sub_eq_zero.mp ((mul_eq_zero.mp (by
      simpa [sub_mul] using congrArg (fun P : Polynomial k ↦ P.coeff i) hcx)).resolve_right hne)
    have hyi : (q ^ u * (p⁻¹) ^ i - 1) * (qhZCoeff hp hq f u v).coeff i = 0 := by
      have hcy' := congrArg (fun P : Polynomial k ↦ P.coeff i) hcy
      rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        qhBaseTwist_coeff, Polynomial.coeff_zero, ← mul_assoc, ← sub_one_mul] at hcy'
      exact hcy'
    have hqui := sub_eq_zero.mp ((mul_eq_zero.mp hyi).resolve_right hne)
    exact ⟨hpi, by rw [← one_mul (p ^ i), ← hqui, mul_assoc, ← mul_pow, inv_mul_cancel₀ hp,
      one_pow, mul_one]⟩
  have hlead_ne := qhZCoeff_qhLexDeg_ne_zero hp hq hf0
  obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hlead_ne
  obtain ⟨h1, h2⟩ := hsupp i₀ hi₀
  have hp_eq : p ^ u = p ^ v := by
    have h1eq : p ^ u * (p⁻¹) ^ v = 1 := (sub_eq_zero.mp ((smul_eq_zero.mp hcz).resolve_right
      (mul_ne_zero Polynomial.X_ne_zero hlead_ne))).symm
    rw [← one_mul (p ^ v), ← h1eq, mul_assoc, ← mul_pow, inv_mul_cancel₀ hp, one_pow, mul_one]
  exact ⟨hsupp, h2.trans h1, hp_eq⟩

end PBWDegree

/-! ### 3. Erratum #1 Counterexample and Sharp Repair of Theorem 4.1 -/

section CenterTheorem
variable {k : Type*} [Field k] {p q : k}

private lemma pow_mod_eq_self {M : Type*} [Monoid M] {x : M} {m : ℕ} (hx : x ^ m = 1) (a : ℕ) :
    x ^ (a % m) = x ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, hx, one_pow, one_mul]

/-- Whenever $p^a = q^b$ ($p, q \ne 0$), $z^a \theta^b$ is central in $\mathcal{H}_{p,q}$. -/
theorem qhZ_pow_mul_qhTheta_pow_mem_center (hp : p ≠ 0) (hq : q ≠ 0) {a b : ℕ}
    (hab : p ^ a = q ^ b) :
    qhZ k p q ^ a * qhTheta k p q ^ b ∈ Subalgebra.center k (QuantumHeisenberg k p q) := by
  rw [qhMemCenter_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, qh_pow_smul_comm (qhTheta_mul_qhX (k := k) (p := p) (q := q)) b,
      mul_smul_comm, ← mul_assoc (qhZ k p q ^ a), qh_pow_smul_comm (qhZ_mul_qhX (q := q)) a,
      smul_mul_assoc, smul_smul, ← hab, ← mul_pow, mul_inv_cancel₀ hp, one_pow, one_smul,
      mul_assoc]
  · rw [mul_assoc, qh_pow_smul_comm (qhTheta_mul_qhY hp hq) b, mul_smul_comm,
      ← mul_assoc (qhZ k p q ^ a), qh_pow_smul_comm (qhZ_mul_qhY (p := p) (q := q)) a,
      smul_mul_assoc, smul_smul, hab, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_smul, mul_assoc]
  · rw [mul_assoc, (Commute.pow_left (qhTheta_mul_qhZ hp) b).eq, ← mul_assoc, ← pow_succ,
      pow_succ', mul_assoc]

private noncomputable def qhDegLift (p q : k) :
    QuantumHeisenberg k p q →ₐ[k] Polynomial (QuantumHeisenberg k p q) :=
  qhLiftAlgHom (Polynomial.monomial 1 (qhX k p q)) (Polynomial.monomial 1 (qhY k p q))
    (Polynomial.monomial 2 (qhZ k p q))
    (by rw [Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial,
      Polynomial.smul_monomial, qhZ_mul_qhX, add_comm 2 1])
    (by rw [Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial,
      Polynomial.smul_monomial, qhZ_mul_qhY, add_comm 2 1])
    (by rw [Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial,
      Polynomial.smul_monomial, ← Polynomial.monomial_sub, qhY_mul_qhX_sub])

private lemma qhDegLift_qhTheta :
    qhDegLift (k := k) p q (qhTheta k p q) = Polynomial.monomial 2 (qhTheta k p q) := by
  rw [qhTheta_def, map_sub, map_mul, map_smul, map_mul, qhDegLift, qhLiftAlgHom_qhY,
    qhLiftAlgHom_qhX, Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial,
    Polynomial.smul_monomial, ← Polynomial.monomial_sub]

section ErratumCounterexample
local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- **Erratum #1**: Over `ZMod 11` with $p = 3, q = 9$ ($m = n = l = 5$, $(r, s) = (2, 1)$),
$z \theta^3$ lies in $Z(\mathcal{H}_{3,9})$ yet lies outside
$\mathbb{F}_{11}[z^5, \theta^5, x^5, y^5, z^2 \theta]$. -/
theorem erratum_center_counterexample :
    let p : ZMod 11 := 3; let q : ZMod 11 := 9
    orderOf p = 5 ∧ orderOf q = 5 ∧ p * q ≠ 1 ∧ Nat.lcm 5 5 = 5 ∧ p ^ 2 = q ^ 1 ∧
      qhZ (ZMod 11) p q * qhTheta (ZMod 11) p q ^ 3 ∈
        Subalgebra.center (ZMod 11) (QuantumHeisenberg (ZMod 11) p q) ∧
      qhZ (ZMod 11) p q * qhTheta (ZMod 11) p q ^ 3 ∉
        Algebra.adjoin (ZMod 11)
          ({qhZ (ZMod 11) p q ^ 5, qhTheta (ZMod 11) p q ^ 5, qhX (ZMod 11) p q ^ 5,
            qhY (ZMod 11) p q ^ 5, qhZ (ZMod 11) p q ^ 2 * qhTheta (ZMod 11) p q} :
            Set (QuantumHeisenberg (ZMod 11) p q)) := by
  dsimp only
  have hord5 : ∀ a : ZMod 11, a ^ 5 = 1 → a ≠ 1 → orderOf a = 5 := fun a ha5 ha1 ↦
    orderOf_eq_of_pow_and_pow_div_prime ha5 fun r hr hdvd ↦ by
      have hr5 : r = 5 := ((Nat.dvd_prime (by decide)).mp hdvd).resolve_left hr.ne_one
      subst hr5; simpa using ha1
  have hp0 : (3 : ZMod 11) ≠ 0 := by decide
  have hq0 : (9 : ZMod 11) ≠ 0 := by decide
  refine ⟨hord5 3 (by decide) (by decide), hord5 9 (by decide) (by decide),
    by decide, by decide, by decide, by
      simpa only [pow_one] using qhZ_pow_mul_qhTheta_pow_mem_center hp0 hq0
        (show (3 : ZMod 11) ^ 1 = 9 ^ 3 by decide), ?_⟩
  let GoodDeg : ℕ → Prop := fun d ↦ d = 0 ∨ d = 5 ∨ d = 6 ∨ 10 ≤ d
  let S_deg : Subalgebra (ZMod 11) (QuantumHeisenberg (ZMod 11) 3 9) :=
    { carrier := { f | ∀ d, (qhDegLift (k := ZMod 11) 3 9 f).coeff d ≠ 0 → GoodDeg d }
      mul_mem' := fun {f g} hf hg d hd ↦ by
        rw [map_mul, Polynomial.coeff_mul] at hd
        obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
        have hi := hf i (left_ne_zero_of_mul hne); have hj := hg j (right_ne_zero_of_mul hne)
        have := Finset.mem_antidiagonal.mp hij; dsimp only [GoodDeg] at hi hj ⊢; omega
      one_mem' := fun d hd ↦ by
        rw [map_one, Polynomial.coeff_one] at hd
        split_ifs at hd with h <;> [exact Or.inl h; exact absurd rfl hd]
      add_mem' := fun {f g} hf hg d hd ↦ by
        rw [map_add, Polynomial.coeff_add] at hd
        by_cases hfd : (qhDegLift (k := ZMod 11) 3 9 f).coeff d = 0
        · rw [hfd, zero_add] at hd; exact hg d hd
        · exact hf d hfd
      zero_mem' := fun d hd ↦ by simp at hd
      algebraMap_mem' := fun c d hd ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, AddMonoidAlgebra.coeff_smul_apply,
          Polynomial.coeff_one] at hd
        split_ifs at hd with h
        · exact Or.inl h
        · rw [smul_zero] at hd; exact absurd rfl hd }
  have hmono : ∀ (a g : QuantumHeisenberg (ZMod 11) 3 9) (d₀ : ℕ),
      qhDegLift (k := ZMod 11) 3 9 a = Polynomial.monomial d₀ g → GoodDeg d₀ → a ∈ S_deg := by
    intro a g d₀ ha hg d hd; rw [ha, Polynomial.coeff_monomial, Finsupp.single_apply] at hd
    split_ifs at hd with h <;> [exact h ▸ hg; exact absurd rfl hd]
  have hadj : Algebra.adjoin (ZMod 11)
      ({qhZ (ZMod 11) 3 9 ^ 5, qhTheta (ZMod 11) 3 9 ^ 5, qhX (ZMod 11) 3 9 ^ 5,
        qhY (ZMod 11) 3 9 ^ 5, qhZ (ZMod 11) 3 9 ^ 2 * qhTheta (ZMod 11) 3 9} :
          Set (QuantumHeisenberg (ZMod 11) 3 9)) ≤ S_deg := by
    rw [Algebra.adjoin_le_iff]; rintro w (rfl | rfl | rfl | rfl | rfl)
    · exact hmono _ _ 10 (by rw [map_pow, qhDegLift, qhLiftAlgHom_qhZ, Polynomial.monomial_pow])
        (by decide)
    · exact hmono _ _ 10 (by rw [map_pow, qhDegLift_qhTheta, Polynomial.monomial_pow]) (by decide)
    · exact hmono _ _ 5 (by rw [map_pow, qhDegLift, qhLiftAlgHom_qhX, Polynomial.monomial_pow])
        (by decide)
    · exact hmono _ _ 5 (by rw [map_pow, qhDegLift, qhLiftAlgHom_qhY, Polynomial.monomial_pow])
        (by decide)
    · exact hmono _ _ 6 (by rw [map_mul, map_pow, qhDegLift, qhLiftAlgHom_qhZ, ← qhDegLift,
        qhDegLift_qhTheta, Polynomial.monomial_pow, Polynomial.monomial_mul_monomial]) (by decide)
  intro hmem
  have hs := hadj hmem 8 (by
    rw [map_mul, map_pow, qhDegLift, qhLiftAlgHom_qhZ, ← qhDegLift, qhDegLift_qhTheta,
      Polynomial.monomial_pow, Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial,
      Finsupp.single_eq_same]
    have _ : IsDomain (QuantumHeisenberg (ZMod 11) 3 9) := qh_isDomain hp0 hq0
    exact mul_ne_zero (qhZ_ne_zero hp0 hq0) (pow_ne_zero 3 (qhTheta_ne_zero hp0 hq0)))
  dsimp only [GoodDeg] at hs; omega

end ErratumCounterexample

private lemma qhZCoeff_leading_of_decomp (hp : p ≠ 0) (hq : q ≠ 0)
    {g : QuantumHeisenberg k p q} {F P₀ : Polynomial k} {u v a₀ b₀ : ℕ} {S : Finset ℕ}
    {P : ℕ → Polynomial k} {ax bx : ℕ → ℕ}
    (hg : g = Polynomial.aeval (qhZ k p q) F * qhX k p q ^ u * qhY k p q ^ v +
      (∑ r ∈ S, Polynomial.aeval (qhZ k p q) (P r) * qhX k p q ^ ax r * qhY k p q ^ bx r) +
      Polynomial.aeval (qhZ k p q) P₀ * qhX k p q ^ a₀ * qhY k p q ^ b₀)
    (h0 : toLex (a₀, b₀) < toLex (u, v)) (hS : ∀ r ∈ S, toLex (ax r, bx r) < toLex (u, v)) :
    (∀ a b, toLex (u, v) < toLex (a, b) → qhZCoeff hp hq g a b = 0) ∧
      qhZCoeff hp hq g u v = F := by
  have hvan : ∀ a b, toLex (u, v) ≤ toLex (a, b) →
      qhZCoeff hp hq g a b = if (a, b) = (u, v) then F else 0 := fun a b hle ↦ by
    have hne0 : (a, b) ≠ (a₀, b₀) := fun h ↦ by
      obtain ⟨rfl, rfl⟩ := h; exact absurd (h0.trans_le hle) (lt_irrefl _)
    have hneS : ∀ r ∈ S, (a, b) ≠ (ax r, bx r) := fun r hr h ↦ by
      obtain ⟨rfl, rfl⟩ := h; exact absurd ((hS r hr).trans_le hle) (lt_irrefl _)
    rw [hg, qhZCoeff_add, qhZCoeff_add, qhZCoeff_finset_sum, qhZCoeff_aeval_mul_pow,
      qhZCoeff_aeval_mul_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
      Finset.sum_eq_zero fun r hr ↦ by
        rw [qhZCoeff_aeval_mul_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (hneS r hr)],
      add_zero, add_zero]
  exact ⟨fun a b hlt ↦ by rw [hvan a b hlt.le, ite_eq_right_iff.mpr fun h ↦ by
    obtain ⟨rfl, rfl⟩ := h; exact absurd hlt (lt_irrefl _)], by rw [hvan u v le_rfl]; simp⟩

private lemma qhZCoeff_leading_theta_prod (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p * q ≠ 1)
    (F : Polynomial k) {u v : ℕ} (right? : Bool) (huv : if right? then u ≤ v else v ≤ u)
    (hcomm : if right? then True else ∀ w, Commute (qhX k p q ^ (u - v)) w) :
    let w := if right? then u else v
    let scale := (q - p⁻¹) ^ w * q ^ (w * (w - 1) / 2)
    let tail := if right? then qhY k p q ^ (v - u) else qhX k p q ^ (u - v)
    let g := scale⁻¹ • (Polynomial.aeval (qhZ k p q) F * qhTheta k p q ^ w * tail)
    (∀ a b, toLex (u, v) < toLex (a, b) → qhZCoeff hp hq g a b = 0) ∧
      qhZCoeff hp hq g u v = F := by
  dsimp only
  have hqpi : q - p⁻¹ ≠ 0 := fun h ↦ hpq (by rw [sub_eq_zero.mp h, mul_inv_cancel₀ hp])
  cases right?
  · simp only [Bool.false_eq_true, ↓reduceIte] at huv hcomm ⊢
    set scale := (q - p⁻¹) ^ v * q ^ (v * (v - 1) / 2)
    have hscale : scale ≠ 0 := mul_ne_zero (pow_ne_zero v hqpi) (pow_ne_zero _ hq)
    rcases eq_or_lt_of_le (Nat.zero_le v) with hv0 | hv1
    · subst hv0
      have hpow0 : scale⁻¹ • (Polynomial.aeval (qhZ k p q) F * qhTheta k p q ^ 0 *
          qhX k p q ^ (u - 0)) = Polynomial.aeval (qhZ k p q) F * qhX k p q ^ u *
            qhY k p q ^ 0 := by simp [scale]
      refine ⟨fun a b hlt ↦ ?_, ?_⟩
      · rw [hpow0, qhZCoeff_aeval_mul_pow, ite_eq_right_iff.mpr fun h ↦ by
          obtain ⟨rfl, rfl⟩ := h; exact absurd hlt (lt_irrefl _)]
      · rw [hpow0, qhZCoeff_aeval_mul_pow]; simp
    · refine qhZCoeff_leading_of_decomp hp hq (a₀ := u - v) (b₀ := 0) (S := Finset.Ico 1 v)
        (P := fun r ↦ scale⁻¹ • (F * qhThetaPowCoeff p q v r))
        (ax := fun r ↦ u - v + r) (bx := fun r ↦ r)
        (P₀ := scale⁻¹ • (F * Polynomial.X ^ v)) ?_
        (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by omega))) fun r hr ↦
          Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by have := (Finset.mem_Ico.mp hr).2; omega))
      rw [qhTheta_pow_eq hp hv1, mul_add, mul_add, add_mul, add_mul, Finset.mul_sum,
        Finset.sum_mul, smul_add, smul_add, Finset.smul_sum]; congr 1
      · congr 1
        · rw [mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hscale, one_smul,
            mul_assoc (Polynomial.aeval _ F), (hcomm (qhX k p q ^ v * qhY k p q ^ v)).symm,
            ← mul_assoc (qhX k p q ^ (u - v)), ← pow_add, Nat.sub_add_cancel huv, ← mul_assoc]
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_assoc (Polynomial.aeval _ (qhThetaPowCoeff p q v r)) (qhX k p q ^ r),
            mul_assoc (Polynomial.aeval _ F),
            mul_assoc (Polynomial.aeval _ (qhThetaPowCoeff p q v r)),
            (hcomm (qhX k p q ^ r * qhY k p q ^ r)).symm, ← mul_assoc (qhX k p q ^ (u - v)),
            ← pow_add, ← mul_assoc (Polynomial.aeval _ F) (Polynomial.aeval _ _), ← map_mul,
            ← smul_mul_assoc, ← map_smul, ← mul_assoc]
      · simp
  · simp only [↓reduceIte] at huv ⊢
    set scale := (q - p⁻¹) ^ u * q ^ (u * (u - 1) / 2)
    have hscale : scale ≠ 0 := mul_ne_zero (pow_ne_zero u hqpi) (pow_ne_zero _ hq)
    rcases eq_or_lt_of_le (Nat.zero_le u) with hu0 | hu1
    · subst hu0
      have hpow0 : scale⁻¹ • (Polynomial.aeval (qhZ k p q) F * qhTheta k p q ^ 0 *
          qhY k p q ^ (v - 0)) = Polynomial.aeval (qhZ k p q) F * qhX k p q ^ 0 *
            qhY k p q ^ v := by simp [scale]
      refine ⟨fun a b hlt ↦ ?_, ?_⟩
      · rw [hpow0, qhZCoeff_aeval_mul_pow, ite_eq_right_iff.mpr fun h ↦ by
          obtain ⟨rfl, rfl⟩ := h; exact absurd hlt (lt_irrefl _)]
      · rw [hpow0, qhZCoeff_aeval_mul_pow]; simp
    · refine qhZCoeff_leading_of_decomp hp hq (a₀ := 0) (b₀ := v - u) (S := Finset.Ico 1 u)
        (P := fun r ↦ scale⁻¹ • (F * qhThetaPowCoeff p q u r))
        (ax := fun r ↦ r) (bx := fun r ↦ r + (v - u))
        (P₀ := scale⁻¹ • (F * Polynomial.X ^ u)) ?_
        (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hu1))
        fun r hr ↦ Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Finset.mem_Ico.mp hr).2)
      rw [qhTheta_pow_eq hp hu1, mul_add, mul_add, add_mul, add_mul, Finset.mul_sum,
        Finset.sum_mul, smul_add, smul_add, Finset.smul_sum]; congr 1
      · congr 1
        · rw [mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hscale, one_smul,
            mul_assoc (Polynomial.aeval _ F), mul_assoc (qhX k p q ^ u), ← pow_add,
            Nat.add_sub_cancel' huv, ← mul_assoc]
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← mul_assoc (Polynomial.aeval _ F), ← mul_assoc (Polynomial.aeval _ F), ← map_mul,
            mul_assoc _ (qhY k p q ^ r), ← pow_add, ← smul_mul_assoc, ← smul_mul_assoc,
            ← map_smul]
      · simp

/-- Sharp repaired **Theorem 4.1**: when $p, q \in k^*$ have positive finite orders $m, n$ with
$p q \ne 1$ and $l = \mathrm{lcm}(m, n)$,
$$Z(\mathcal{H}_{p,q}) = k\langle z^m, \theta^n, x^l, y^l, \{z^a \theta^b \mid a < m, b < n,
p^a = q^b\}\rangle.$$ -/
theorem qhCenter_eq_adjoin {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hp : orderOf p = m) (hq : orderOf q = n) (hpq : p * q ≠ 1) :
    let l := Nat.lcm m n
    Subalgebra.center k (QuantumHeisenberg k p q) = Algebra.adjoin k
      ({qhZ k p q ^ m, qhTheta k p q ^ n, qhX k p q ^ l, qhY k p q ^ l} ∪
        {w | ∃ a b, a < m ∧ b < n ∧ p ^ a = q ^ b ∧ w = qhZ k p q ^ a * qhTheta k p q ^ b}) := by
  dsimp only; set l := Nat.lcm m n
  set S : Subalgebra k (QuantumHeisenberg k p q) := Algebra.adjoin k
    ({qhZ k p q ^ m, qhTheta k p q ^ n, qhX k p q ^ l, qhY k p q ^ l} ∪
      {w | ∃ a b, a < m ∧ b < n ∧ p ^ a = q ^ b ∧ w = qhZ k p q ^ a * qhTheta k p q ^ b})
  have hp0 : p ≠ 0 := ne_zero_of_orderOf_eq_pos hm hp
  have hq0 : q ≠ 0 := ne_zero_of_orderOf_eq_pos hn hq
  have hpm : p ^ m = 1 := hp ▸ pow_orderOf_eq_one p
  have hqn : q ^ n = 1 := hq ▸ pow_orderOf_eq_one q
  have hpl : p ^ l = 1 := by
    obtain ⟨c, hc⟩ := Nat.dvd_lcm_left m n; rw [show l = m * c from hc, pow_mul, hpm, one_pow]
  have hql : q ^ l = 1 := by
    obtain ⟨c, hc⟩ := Nat.dvd_lcm_right m n; rw [show l = n * c from hc, pow_mul, hqn, one_pow]
  have hS_le : S ≤ Subalgebra.center k (QuantumHeisenberg k p q) := by
    rw [Algebra.adjoin_le_iff]; rintro w ((rfl | rfl | rfl | rfl) | ⟨a, b, _, _, hab, rfl⟩)
    · exact qhZ_pow_mem_center hp0 hpm
    · exact qhTheta_pow_mem_center hp0 hq0 hqn
    · exact qhX_pow_mem_center hp0 hpq hpl hql
    · exact qhY_pow_mem_center hp0 hpq hpl hql
    · exact qhZ_pow_mul_qhTheta_pow_mem_center hp0 hq0 hab
  refine le_antisymm ?_ hS_le
  by_contra hnot; rw [IsConcreteLE.not_le_iff_exists] at hnot
  let D : Set (ℕ ×ₗ ℕ) :=
    { d | ∃ f ∈ Subalgebra.center k (QuantumHeisenberg k p q), f ∉ S ∧ qhLexDeg hp0 hq0 f = d }
  have hexD : D.Nonempty := by obtain ⟨f, hfZ, hfS⟩ := hnot; exact ⟨_, f, hfZ, hfS, rfl⟩
  let wf := (wellFounded_lt : WellFounded ((· < ·) : (ℕ ×ₗ ℕ) → (ℕ ×ₗ ℕ) → Prop))
  let d_min := wf.min D hexD
  obtain ⟨f, hfZ, hfS, hdeg⟩ := wf.min_mem D hexD
  have hf0 : f ≠ 0 := fun h0 ↦ hfS (by rw [h0]; exact S.zero_mem)
  set u := (ofLex d_min).1; set v := (ofLex d_min).2
  have huv_eq : (ofLex (qhLexDeg hp0 hq0 f)).1 = u ∧ (ofLex (qhLexDeg hp0 hq0 f)).2 = v :=
    ⟨congrArg (fun d ↦ (ofLex d).1) hdeg, congrArg (fun d ↦ (ofLex d).2) hdeg⟩
  obtain ⟨hsupp, hquv, hpuv⟩ := qhMemCenter_leading_props hp0 hq0 hf0 hfZ
  rw [huv_eq.1, huv_eq.2] at hsupp hquv hpuv
  have hpoly_theta_mem : ∀ w : ℕ, (∀ i ∈ (qhZCoeff hp0 hq0 f u v).support, p ^ i = q ^ w) →
      Polynomial.aeval (qhZ k p q) (qhZCoeff hp0 hq0 f u v) * qhTheta k p q ^ w ∈ S :=
    fun w hw ↦ by
    nth_rw 1 [Polynomial.as_sum_support_C_mul_X_pow (qhZCoeff hp0 hq0 f u v)]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Finset.sum_mul]
    refine S.sum_mem fun i hi ↦ ?_
    rw [← Algebra.smul_def, smul_mul_assoc]; refine S.smul_mem ?_ _
    have hpow : p ^ (i % m) = q ^ (w % n) := by
      rw [pow_mod_eq_self hpm, hw i hi, pow_mod_eq_self hqn]
    rw [show qhZ k p q ^ i = (qhZ k p q ^ m) ^ (i / m) * qhZ k p q ^ (i % m) by
        conv_lhs => rw [← Nat.div_add_mod i m, pow_add, pow_mul],
      show qhTheta k p q ^ w = qhTheta k p q ^ (w % n) * (qhTheta k p q ^ n) ^ (w / n) by
        conv_lhs => rw [← Nat.div_add_mod w n, add_comm, pow_add, pow_mul],
      mul_assoc ((qhZ k p q ^ m) ^ (i / m)), ← mul_assoc (qhZ k p q ^ (i % m))]
    exact S.mul_mem (S.pow_mem (Algebra.subset_adjoin (Or.inl (Or.inl rfl))) _) (S.mul_mem
      (Algebra.subset_adjoin (Or.inr ⟨i % m, w % n, Nat.mod_lt i hm, Nat.mod_lt w hn, hpow, rfl⟩))
      (S.pow_mem (Algebra.subset_adjoin (Or.inl (Or.inr (Or.inl rfl)))) _))
  have hsub_dvd : ∀ a b : ℕ, b ≤ a → p ^ a = p ^ b → q ^ a = q ^ b → l ∣ a - b :=
    fun a b hba hpa hqa ↦ Nat.lcm_dvd
      (hp ▸ orderOf_dvd_iff_pow_eq_one.mpr (mul_right_cancel₀ (pow_ne_zero b hp0)
        (by rw [← pow_add, Nat.sub_add_cancel hba, one_mul, hpa])))
      (hq ▸ orderOf_dvd_iff_pow_eq_one.mpr (mul_right_cancel₀ (pow_ne_zero b hq0)
        (by rw [← pow_add, Nat.sub_add_cancel hba, one_mul, hqa])))
  have hreduce : ∀ g ∈ S, (∀ a b, d_min < toLex (a, b) → qhZCoeff hp0 hq0 g a b = 0) →
      qhZCoeff hp0 hq0 g u v = qhZCoeff hp0 hq0 f u v → False := fun g hgS hgt hlead_eq ↦ by
    have hfmg_S : f - g ∉ S := fun hmem ↦ hfS (by simpa using S.add_mem hmem hgS)
    exact wf.not_lt_min D ⟨f - g, Subalgebra.sub_mem _ hfZ (hS_le hgS), hfmg_S, rfl⟩
      (qhLexDeg_lt_of_forall_eq_zero hp0 hq0 (fun h0 ↦ hfmg_S (by rw [h0]; exact S.zero_mem))
        fun a b hle ↦ by
        rw [qhZCoeff_sub, sub_eq_zero]; rcases lt_or_eq_of_le hle with hlt | heq
        · rw [qhZCoeff_eq_zero_of_qhLexDeg_lt hp0 hq0 (hdeg.symm ▸ hlt), hgt a b hlt]
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (congrArg ofLex heq); exact hlead_eq.symm)
  by_cases hvu : v ≤ u
  · obtain ⟨c, hc⟩ := hsub_dvd u v hvu hpuv hquv
    have hxuv_mem : qhX k p q ^ (u - v) ∈ S := by
      rw [hc, pow_mul]
      exact S.pow_mem (Algebra.subset_adjoin (Or.inl (Or.inr (Or.inr (Or.inl rfl))))) c
    obtain ⟨hgt, hlead⟩ := qhZCoeff_leading_theta_prod hp0 hq0 hpq (qhZCoeff hp0 hq0 f u v)
      false hvu fun w ↦ (Subalgebra.mem_center_iff.mp (hS_le hxuv_mem) w).symm
    exact hreduce _ (S.smul_mem (S.mul_mem (hpoly_theta_mem v fun i hi ↦ (hsupp i hi).1)
      hxuv_mem) _) hgt hlead
  · have huv : u ≤ v := Nat.le_of_lt (not_le.mp hvu)
    obtain ⟨c, hc⟩ := hsub_dvd v u huv hpuv.symm hquv.symm
    have hyvu_mem : qhY k p q ^ (v - u) ∈ S := by
      rw [hc, pow_mul]
      exact S.pow_mem (Algebra.subset_adjoin (Or.inl (Or.inr (Or.inr (Or.inr rfl))))) c
    obtain ⟨hgt, hlead⟩ := qhZCoeff_leading_theta_prod hp0 hq0 hpq (qhZCoeff hp0 hq0 f u v)
      true huv trivial
    exact hreduce _ (S.smul_mem (S.mul_mem (hpoly_theta_mem u fun i hi ↦ (hsupp i hi).2.symm)
      hyvu_mem) _) hgt hlead

private lemma qhCyclicParam_pow_eq {m n k₁ k₂ : ℕ} {g : k}
    (hp : orderOf p = m) (hq : orderOf q = n)
    (hpg : p = g ^ ((n / Nat.gcd m n) * k₁)) (hqg : q = g ^ ((m / Nat.gcd m n) * k₂)) :
    p ^ (((m / Nat.gcd m n) * k₂ / Nat.gcd k₁ k₂) % m) =
      q ^ (((n / Nat.gcd m n) * k₁ / Nat.gcd k₁ k₂) % n) := by
  set d := Nat.gcd k₁ k₂; set s₁ := n / Nat.gcd m n; set s₂ := m / Nat.gcd m n
  have hdk₁ : d ∣ k₁ := Nat.gcd_dvd_left k₁ k₂; have hdk₂ : d ∣ k₂ := Nat.gcd_dvd_right k₁ k₂
  rw [pow_mod_eq_self (hp ▸ pow_orderOf_eq_one p), pow_mod_eq_self (hq ▸ pow_orderOf_eq_one q),
    Nat.mul_div_assoc s₂ hdk₂, Nat.mul_div_assoc s₁ hdk₁, hpg, hqg, ← pow_mul, ← pow_mul]
  congr 1; calc s₁ * k₁ * (s₂ * (k₂ / d)) = s₁ * s₂ * (k₁ * (k₂ / d)) := by ring
    _ = s₁ * s₂ * (((k₁ / d) * d) * (k₂ / d)) := by rw [Nat.div_mul_cancel hdk₁]
    _ = s₁ * s₂ * ((k₁ / d) * (d * (k₂ / d))) := by ring
    _ = (s₂ * k₂) * (s₁ * (k₁ / d)) := by rw [Nat.mul_div_cancel' hdk₂]; ring

/-- Cyclic-generator form of Theorem 4.1 given a primitive $\mathrm{lcm}(m, n)$-th root $g$ and
coprime parameters $k_1, k_2$. -/
theorem qhCenter_eq_adjoin_gcd_of_param {m n k₁ k₂ : ℕ} {g : k}
    (hm : 0 < m) (hn : 0 < n) (hp : orderOf p = m) (hq : orderOf q = n) (hpq : p * q ≠ 1)
    (hk₁ : Nat.Coprime k₁ m) (hk₂ : Nat.Coprime k₂ n)
    (hg : IsPrimitiveRoot g (Nat.lcm m n))
    (hpg : p = g ^ ((n / Nat.gcd m n) * k₁)) (hqg : q = g ^ ((m / Nat.gcd m n) * k₂)) :
    let d := Nat.gcd k₁ k₂; let r := ((m / Nat.gcd m n) * k₂ / d) % m
    let s := ((n / Nat.gcd m n) * k₁ / d) % n; let l := Nat.lcm m n
    Subalgebra.center k (QuantumHeisenberg k p q) = Algebra.adjoin k
      ({qhZ k p q ^ m, qhTheta k p q ^ n, qhX k p q ^ l, qhY k p q ^ l} ∪
        {w | ∃ t < Nat.gcd m n,
          w = qhZ k p q ^ ((r * t) % m) * qhTheta k p q ^ ((s * t) % n)}) := by
  dsimp only; set d := Nat.gcd k₁ k₂; set s₁ := n / Nat.gcd m n; set s₂ := m / Nat.gcd m n
  set r := (s₂ * k₂ / d) % m; set s := (s₁ * k₁ / d) % n; set l := Nat.lcm m n
  have hpm : p ^ m = 1 := hp ▸ pow_orderOf_eq_one p
  have hqn : q ^ n = 1 := hq ▸ pow_orderOf_eq_one q
  have hrs_eq : p ^ r = q ^ s := qhCyclicParam_pow_eq hp hq hpg hqg
  have hg_s12 : IsPrimitiveRoot (g ^ (s₁ * s₂)) (Nat.gcd m n) := by
    have hmul : (s₁ * s₂) * Nat.gcd m n = l := Nat.eq_of_mul_eq_mul_left
      (Nat.gcd_pos_of_pos_left n hm) (by
        calc Nat.gcd m n * ((s₁ * s₂) * Nat.gcd m n)
            = (Nat.gcd m n * s₁) * (Nat.gcd m n * s₂) := by ring
          _ = n * m := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right m n),
              Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)]
          _ = Nat.gcd m n * l := by rw [mul_comm n m, Nat.gcd_mul_lcm])
    exact hg.pow (Nat.lcm_pos hm hn) hmul.symm
  have hw_prim : IsPrimitiveRoot (p ^ r) (Nat.gcd m n) := by
    have hcop₁ : Nat.Coprime k₁ (Nat.gcd m n) := hk₁.coprime_dvd_right (Nat.gcd_dvd_left m n)
    have hcop₂ : Nat.Coprime (k₂ / d) (Nat.gcd m n) :=
      (hk₂.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k₁ k₂))).coprime_dvd_right
        (Nat.gcd_dvd_right m n)
    rw [show p ^ r = (g ^ (s₁ * s₂)) ^ (k₁ * (k₂ / d)) by
      rw [pow_mod_eq_self hpm, Nat.mul_div_assoc s₂ (Nat.gcd_dvd_right k₁ k₂), hpg,
        ← pow_mul, ← pow_mul]; congr 1; ring]
    exact hg_s12.pow_of_coprime _ (hcop₁.mul_left hcop₂)
  have hset : {w : QuantumHeisenberg k p q | ∃ a b, a < m ∧ b < n ∧ p ^ a = q ^ b ∧
      w = qhZ k p q ^ a * qhTheta k p q ^ b} =
      {w | ∃ t < Nat.gcd m n, w = qhZ k p q ^ ((r * t) % m) * qhTheta k p q ^ ((s * t) % n)} := by
    ext w; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨a, b, ham, hbn, hab, rfl⟩
      have hpow_gcd : (p ^ a) ^ Nat.gcd m n = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
        (orderOf_dvd_iff_pow_eq_one.mpr (by rw [← pow_mul, mul_comm a m, pow_mul, hpm, one_pow]))
        (orderOf_dvd_iff_pow_eq_one.mpr
          (by rw [hab, ← pow_mul, mul_comm b n, pow_mul, hqn, one_pow])))
      have _ : NeZero (Nat.gcd m n) := ⟨(Nat.gcd_pos_of_pos_left n hm).ne'⟩
      obtain ⟨t, ht, hwt⟩ := hw_prim.eq_pow_of_pow_eq_one hpow_gcd
      have ha_eq : (r * t) % m = a := (IsPrimitiveRoot.iff_orderOf.mpr hp).injOn_pow
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hm)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr ham))
        (by dsimp only; rw [pow_mod_eq_self hpm, pow_mul, hwt])
      have hb_eq : (s * t) % n = b := (IsPrimitiveRoot.iff_orderOf.mpr hq).injOn_pow
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hn)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hbn))
        (by dsimp only; rw [pow_mod_eq_self hqn, pow_mul, ← hrs_eq, hwt, hab])
      exact ⟨t, ht, by rw [ha_eq, hb_eq]⟩
    · rintro ⟨t, _, rfl⟩
      refine ⟨(r * t) % m, (s * t) % n, Nat.mod_lt _ hm, Nat.mod_lt _ hn, ?_, rfl⟩
      rw [pow_mod_eq_self hpm, pow_mod_eq_self hqn, pow_mul, pow_mul, hrs_eq]
  rw [qhCenter_eq_adjoin hm hn hp hq hpq, hset]

/-- Existential cyclic-generator form of Theorem 4.1 over $t < \gcd(m, n)$. -/
theorem qhCenter_eq_adjoin_gcd {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hp : orderOf p = m) (hq : orderOf q = n) (hpq : p * q ≠ 1) :
    ∃ r s : ℕ, r < m ∧ s < n ∧ p ^ r = q ^ s ∧
      Subalgebra.center k (QuantumHeisenberg k p q) = Algebra.adjoin k
        ({qhZ k p q ^ m, qhTheta k p q ^ n, qhX k p q ^ Nat.lcm m n, qhY k p q ^ Nat.lcm m n} ∪
          {w | ∃ t < Nat.gcd m n,
            w = qhZ k p q ^ ((r * t) % m) * qhTheta k p q ^ ((s * t) % n)}) := by
  obtain ⟨g, hg, -, -⟩ := exists_primitiveRoot_lcm_of_orderOf hm hn hp hq
  obtain ⟨⟨k₁, k₂⟩, ⟨_, _, hk₁, hk₂, hpg, hqg⟩, _⟩ :=
    existsUnique_param_of_orderOf hm hn hp hq hg
  exact ⟨_, _, Nat.mod_lt _ hm, Nat.mod_lt _ hn, qhCyclicParam_pow_eq hp hq hpg hqg,
    qhCenter_eq_adjoin_gcd_of_param hm hn hp hq hpq hk₁ hk₂ hg hpg hqg⟩

end CenterTheorem

/-! ### 4. Corollary 4.2(1)–(3) and Eq. (4.5) -/

section Corollary4_2
variable {k : Type*} [Field k]

/-- **Corollary 4.2(1)**: When $\gcd(m, n) = 1$, $Z(\mathcal{H}_{p,q})$ is generated by
$z^m, \theta^n, x^{mn}, y^{mn}$. -/
theorem qhCenter_eq_adjoin_of_coprime {p q : k} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hp : orderOf p = m) (hq : orderOf q = n) (hpq : p * q ≠ 1) (hcop : Nat.Coprime m n) :
    Subalgebra.center k (QuantumHeisenberg k p q) = Algebra.adjoin k
      {qhZ k p q ^ m, qhTheta k p q ^ n, qhX k p q ^ (m * n), qhY k p q ^ (m * n)} := by
  obtain ⟨r, s, _, _, _, hcent⟩ := qhCenter_eq_adjoin_gcd hm hn hp hq hpq
  rw [hcent, hcop.gcd_eq_one, hcop.lcm_eq_mul]
  have hset : {w : QuantumHeisenberg k p q |
      ∃ t < 1, w = qhZ k p q ^ ((r * t) % m) * qhTheta k p q ^ ((s * t) % n)} = {1} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨t, ht, hw⟩ ↦ by have ht0 := Nat.lt_one_iff.mp ht; subst ht0; simpa using hw,
      fun hw ↦ ⟨0, Nat.one_pos, by simpa using hw⟩⟩
  rw [hset]
  refine le_antisymm (Algebra.adjoin_le fun w hw ↦ ?_) (Algebra.adjoin_mono Set.subset_union_left)
  rcases hw with hw | rfl <;> [exact Algebra.subset_adjoin hw; exact Subalgebra.one_mem _]

/-- **Corollary 4.2(2)** (center generators): When $p = 1$, $q \ne 1$, $\mathrm{ord}(q) = n$,
$Z(\mathcal{H}_{1,q})$ is generated by $z, \theta^n, x^n, y^n$. -/
theorem qhCenter_one_left_eq_adjoin {q : k} {n : ℕ} (hq : orderOf q = n) (hn : 1 < n) :
    Subalgebra.center k (QuantumHeisenberg k 1 q) =
      Algebra.adjoin k {qhZ k 1 q, qhTheta k 1 q ^ n, qhX k 1 q ^ n, qhY k 1 q ^ n} := by
  have hq1 : (1 : k) * q ≠ 1 := by rw [one_mul]; intro h; rw [h, orderOf_one] at hq; omega
  simpa only [pow_one, one_mul] using qhCenter_eq_adjoin_of_coprime Nat.one_pos (by omega)
    orderOf_one hq hq1 (Nat.coprime_one_left n)

/-- **Corollary 4.2(2), Eq. (4.5)**: When $p = 1$ and $\mathrm{ord}(q) = n > 1$,
$\theta^n = (q - 1)^n q^{n(n-1)/2} x^n y^n + z^n$. -/
theorem qhTheta_pow_one_left {q : k} {n : ℕ} (hq : orderOf q = n) (hn : 1 < n) :
    qhTheta k 1 q ^ n = ((q - 1) ^ n * q ^ (n * (n - 1) / 2)) •
      (qhX k 1 q ^ n * qhY k 1 q ^ n) + qhZ k 1 q ^ n := by
  have hq0 : q ≠ 0 := ne_zero_of_orderOf_eq_pos (by omega) hq
  have hqn : q ^ n = 1 := hq ▸ pow_orderOf_eq_one q
  have hq1 : (1 : k) * q ≠ 1 := by rw [one_mul]; intro h; rw [h, orderOf_one] at hq; omega
  let diff := qhTheta k 1 q ^ n -
    ((q - 1) ^ n * q ^ (n * (n - 1) / 2)) • (qhX k 1 q ^ n * qhY k 1 q ^ n) - qhZ k 1 q ^ n
  have hdiff_Z : diff ∈ Subalgebra.center k (QuantumHeisenberg k 1 q) :=
    Subalgebra.sub_mem _ (Subalgebra.sub_mem _ (qhTheta_pow_mem_center one_ne_zero hq0 hqn)
      (Subalgebra.smul_mem _ (Subalgebra.mul_mem _
        (qhX_pow_mem_center one_ne_zero hq1 (one_pow n) hqn)
        (qhY_pow_mem_center one_ne_zero hq1 (one_pow n) hqn)) _))
      (Subalgebra.pow_mem _ (by simpa using qhZ_pow_mem_center (q := q) one_ne_zero (one_pow 1))
        n)
  have hdiff_eq : diff = ∑ r ∈ Finset.Ico 1 n, Polynomial.aeval (qhZ k 1 q)
      (qhThetaPowCoeff (1 : k) q n r) * qhX k 1 q ^ r * qhY k 1 q ^ r := by
    dsimp only [diff]; rw [qhTheta_pow_eq (p := (1 : k)) one_ne_zero (by omega), inv_one]; abel
  have hdiff_zero : diff = 0 := by
    by_contra hne
    set u := (ofLex (qhLexDeg (p := (1 : k)) one_ne_zero hq0 diff)).1
    set v := (ofLex (qhLexDeg (p := (1 : k)) one_ne_zero hq0 diff)).2
    have hcoeff_ne := qhZCoeff_qhLexDeg_ne_zero (p := (1 : k)) one_ne_zero hq0 hne
    have hcoeff_diff : qhZCoeff (p := (1 : k)) one_ne_zero hq0 diff u v =
        ∑ r ∈ Finset.Ico 1 n, if (u, v) = (r, r) then qhThetaPowCoeff (1 : k) q n r else 0 := by
      rw [hdiff_eq, qhZCoeff_finset_sum]
      exact Finset.sum_congr rfl fun r _ ↦ qhZCoeff_aeval_mul_pow one_ne_zero hq0 _ _ _ _ _
    have huv_mem : u = v ∧ 1 ≤ v ∧ v < n := by
      by_contra hnot
      exact hcoeff_ne (hcoeff_diff.trans (Finset.sum_eq_zero fun r hr ↦ by
        have hr' := Finset.mem_Ico.mp hr
        rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (by
          obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq; exact hnot ⟨by omega, by omega, by omega⟩)]))
    have hcx := qhZCoeff_qhX_comm (p := (1 : k)) one_ne_zero hq0 hne; dsimp only at hcx
    rw [sub_eq_zero.mpr ((qhMemCenter_iff.mp hdiff_Z).1.symm), qhZCoeff_zero,
      show qhBaseTwist k (1 : k) (qhZCoeff (p := (1 : k)) one_ne_zero hq0 diff u v) =
        qhZCoeff (p := (1 : k)) one_ne_zero hq0 diff u v from
        (by ext i; simp)] at hcx
    obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hcoeff_ne
    have h0 := congrArg (fun P : Polynomial k ↦ P.coeff i₀) hcx.symm
    rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Polynomial.coeff_zero, sub_eq_zero] at h0
    have hqu_eq : q ^ v = 1 :=
      mul_right_cancel₀ (Polynomial.mem_support_iff.mp hi₀) (by simpa using h0.symm)
    have hle : n ≤ v := Nat.le_of_dvd (by omega) (hq ▸ orderOf_dvd_iff_pow_eq_one.mpr hqu_eq)
    omega
  rw [sub_eq_zero, sub_eq_iff_eq_add] at hdiff_zero; exact hdiff_zero.trans (add_comm _ _)

private lemma adjoin_four_eq_three {A : Type*} [Ring A] [Algebra k A] (a b x y : A) (c : k)
    (n : ℕ) (hrel : b = c • (x * y) + a ^ n) :
    Algebra.adjoin k {a, b, x, y} = Algebra.adjoin k {a, x, y} := by
  refine le_antisymm (Algebra.adjoin_le fun w hw ↦ ?_) (Algebra.adjoin_mono fun w hw ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto)
  rcases hw with rfl | rfl | rfl | rfl
  · exact Algebra.subset_adjoin (by simp)
  · rw [hrel]
    exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))) _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) n)
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)

/-- **Corollary 4.2(2)** (three polynomial generators):
$Z(\mathcal{H}_{1,q}) = k\langle z, x^n, y^n\rangle$. -/
theorem qhCenter_one_left_eq_adjoin_three {q : k} {n : ℕ} (hq : orderOf q = n) (hn : 1 < n) :
    Subalgebra.center k (QuantumHeisenberg k 1 q) =
      Algebra.adjoin k {qhZ k 1 q, qhX k 1 q ^ n, qhY k 1 q ^ n} := by
  rw [qhCenter_one_left_eq_adjoin hq hn]
  exact adjoin_four_eq_three _ _ _ _ _ n (qhTheta_pow_one_left hq hn)

/-- **Corollary 4.2(2)**: Explicit $k$-algebra isomorphism $Z(\mathcal{H}_{1,q}) \simeq_k
k[X_0, X_1, X_2]$ identifying $z, x^n, y^n$ with $X_0, X_1, X_2$. -/
noncomputable def qhCenterOneLeftEquivMvPolynomial {q : k} {n : ℕ}
    (hq : orderOf q = n) (hn : 1 < n) :
    Subalgebra.center k (QuantumHeisenberg k 1 q) ≃ₐ[k] MvPolynomial (Fin 3) k :=
  have hq0 : q ≠ 0 := ne_zero_of_orderOf_eq_pos (by omega) hq
  have hqn : q ^ n = 1 := hq ▸ pow_orderOf_eq_one q
  have hq1 : (1 : k) * q ≠ 1 := by rw [one_mul]; intro h; rw [h, orderOf_one] at hq; omega
  let hz : Subalgebra.center k (QuantumHeisenberg k 1 q) :=
    ⟨qhZ k 1 q, by simpa using qhZ_pow_mem_center (q := q) one_ne_zero (one_pow 1)⟩
  let hx : Subalgebra.center k (QuantumHeisenberg k 1 q) :=
    ⟨qhX k 1 q ^ n, qhX_pow_mem_center one_ne_zero hq1 (one_pow n) hqn⟩
  let hy : Subalgebra.center k (QuantumHeisenberg k 1 q) :=
    ⟨qhY k 1 q ^ n, qhY_pow_mem_center one_ne_zero hq1 (one_pow n) hqn⟩
  let φ : MvPolynomial (Fin 3) k →ₐ[k] Subalgebra.center k (QuantumHeisenberg k 1 q) :=
    MvPolynomial.aeval ![hz, hx, hy]
  have hbij : Function.Bijective φ := ⟨fun F G hFG ↦ by
    rw [← sub_eq_zero, ← map_sub] at hFG
    suffices h : ∀ H : MvPolynomial (Fin 3) k, φ H = 0 → H = 0 from
      sub_eq_zero.mp (h (F - G) hFG)
    intro H hH; by_contra hH0
    obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hH0
    let valHom := (Subalgebra.center k (QuantumHeisenberg k 1 q)).val
    have hH_pbw : valHom (φ H) = ∑ α ∈ H.support, H.coeff α •
        qhPBWBasis (p := (1 : k)) one_ne_zero hq0 (α 0, n * α 1, n * α 2) := by
      conv_lhs => rw [MvPolynomial.as_sum H]; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hmon : φ (MvPolynomial.monomial α (H.coeff α)) =
          algebraMap k _ (H.coeff α) * (hz ^ α 0 * hx ^ α 1 * hy ^ α 2) := by
        simp only [φ, MvPolynomial.aeval_monomial]
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
        simp [mul_assoc]
      rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, AlgHom.commutes,
        ← Algebra.smul_def, show valHom hz = qhZ k 1 q from rfl,
        show valHom hx = qhX k 1 q ^ n from rfl, show valHom hy = qhY k 1 q ^ n from rfl,
        ← pow_mul, ← pow_mul, qhPBWBasis_apply]
    have hcoord := congrArg (fun w ↦
      (qhPBWBasis (p := (1 : k)) one_ne_zero hq0).repr w (α₀ 0, n * α₀ 1, n * α₀ 2))
      (hH_pbw.symm.trans (congrArg valHom hH))
    rw [map_sum, map_zero valHom, LinearEquiv.map_zero, Finsupp.zero_apply] at hcoord
    change Finsupp.applyAddHom (α₀ 0, n * α₀ 1, n * α₀ 2) _ = (0 : k) at hcoord
    rw [map_sum] at hcoord
    have hterm : ∀ α ∈ H.support, Finsupp.applyAddHom (α₀ 0, n * α₀ 1, n * α₀ 2)
        ((qhPBWBasis (p := (1 : k)) one_ne_zero hq0).repr (H.coeff α •
          qhPBWBasis (p := (1 : k)) one_ne_zero hq0 (α 0, n * α 1, n * α 2))) =
        if α = α₀ then H.coeff α₀ else 0 := fun α _ ↦ by
      rw [map_smul, Module.Basis.repr_self, Finsupp.applyAddHom_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      by_cases hα : α = α₀
      · subst hα; simp
      · have hne : (α 0, n * α 1, n * α 2) ≠ (α₀ 0, n * α₀ 1, n * α₀ 2) := fun heq ↦ hα (by
          ext i; fin_cases i
          · exact congrArg Prod.fst heq
          · exact Nat.mul_left_cancel (by omega) (congrArg (fun t ↦ t.2.1) heq)
          · exact Nat.mul_left_cancel (by omega) (congrArg (fun t ↦ t.2.2) heq))
        simp [hα, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd hα₀ h] at hcoord
    exact (MvPolynomial.mem_support_iff.mp hα₀) hcoord,
  fun y ↦ by
    have hle : Algebra.adjoin k {qhZ k 1 q, qhX k 1 q ^ n, qhY k 1 q ^ n} ≤
        φ.range.map (Subalgebra.center k (QuantumHeisenberg k 1 q)).val := by
      rw [Algebra.adjoin_le_iff]; rintro w (rfl | rfl | rfl)
      · exact ⟨hz, ⟨MvPolynomial.X 0, by simp [φ, hz]⟩, rfl⟩
      · exact ⟨hx, ⟨MvPolynomial.X 1, by simp [φ, hx]⟩, rfl⟩
      · exact ⟨hy, ⟨MvPolynomial.X 2, by simp [φ, hy]⟩, rfl⟩
    rw [← qhCenter_one_left_eq_adjoin_three hq hn] at hle
    obtain ⟨z, ⟨F, rfl⟩, hzy⟩ := hle y.2; exact ⟨F, Subtype.ext hzy⟩⟩
  (AlgEquiv.ofBijective φ hbij).symm

/-- **Corollary 4.2(3)** isomorphism $\mathcal{H}_{p,1} \simeq_k \mathcal{H}_{1,p^{-1}}$
sending $x \mapsto x, y \mapsto y, z \mapsto \theta, \theta \mapsto z$. -/
noncomputable def qhOneRightEquiv {p : k} (hp : p ≠ 0) :
    QuantumHeisenberg k p 1 ≃ₐ[k] QuantumHeisenberg k 1 p⁻¹ :=
  let toFun : QuantumHeisenberg k p 1 →ₐ[k] QuantumHeisenberg k 1 p⁻¹ :=
    qhLiftAlgHom (qhX k 1 p⁻¹) (qhY k 1 p⁻¹) (qhTheta k 1 p⁻¹) (qhTheta_mul_qhX (q := p⁻¹))
      (by simpa [inv_inv] using
        qhTheta_mul_qhY (p := (1 : k)) (q := p⁻¹) one_ne_zero (inv_ne_zero hp))
      (by simp [qhTheta_def])
  let invFun : QuantumHeisenberg k 1 p⁻¹ →ₐ[k] QuantumHeisenberg k p 1 :=
    qhLiftAlgHom (qhX k p 1) (qhY k p 1) (qhTheta k p 1)
      (by simpa [inv_one] using qhTheta_mul_qhX (p := p) (q := (1 : k)))
      (by simpa [inv_one] using qhTheta_mul_qhY (p := p) (q := (1 : k)) hp one_ne_zero)
      (by simp [qhTheta_def])
  AlgEquiv.ofAlgHom toFun invFun
    (qhAlgHom_ext (by simp [toFun, invFun]) (by simp [toFun, invFun]) (by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toFun, invFun, qhLiftAlgHom_qhZ,
        qhTheta_def, map_sub, map_mul, map_smul, qhLiftAlgHom_qhY, qhLiftAlgHom_qhX]
      exact qhY_mul_qhX_sub (k := k) (p := (1 : k)) (q := p⁻¹)))
    (qhAlgHom_ext (by simp [toFun, invFun]) (by simp [toFun, invFun]) (by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toFun, invFun, qhLiftAlgHom_qhZ,
        qhTheta_def, map_sub, map_mul, qhLiftAlgHom_qhY, qhLiftAlgHom_qhX, inv_one, one_smul]
      simpa only [one_smul] using qhY_mul_qhX_sub (k := k) (p := p) (q := (1 : k))))

@[simp] theorem qhOneRightEquiv_qhX {p : k} (hp : p ≠ 0) :
    qhOneRightEquiv hp (qhX k p 1) = qhX k 1 p⁻¹ := qhLiftAlgHom_qhX _ _ _ _ _ _

@[simp] theorem qhOneRightEquiv_qhY {p : k} (hp : p ≠ 0) :
    qhOneRightEquiv hp (qhY k p 1) = qhY k 1 p⁻¹ := qhLiftAlgHom_qhY _ _ _ _ _ _

@[simp] theorem qhOneRightEquiv_qhZ {p : k} (hp : p ≠ 0) :
    qhOneRightEquiv hp (qhZ k p 1) = qhTheta k 1 p⁻¹ := qhLiftAlgHom_qhZ _ _ _ _ _ _

@[simp] theorem qhOneRightEquiv_qhTheta {p : k} (hp : p ≠ 0) :
    qhOneRightEquiv hp (qhTheta k p 1) = qhZ k 1 p⁻¹ := by
  simp [qhTheta_def, qhY_mul_qhX_sub (k := k) (p := (1 : k)) (q := p⁻¹)]

@[simp] theorem qhOneRightEquiv_symm_qhX {p : k} (hp : p ≠ 0) :
    (qhOneRightEquiv hp).symm (qhX k 1 p⁻¹) = qhX k p 1 := qhLiftAlgHom_qhX _ _ _ _ _ _

@[simp] theorem qhOneRightEquiv_symm_qhY {p : k} (hp : p ≠ 0) :
    (qhOneRightEquiv hp).symm (qhY k 1 p⁻¹) = qhY k p 1 := qhLiftAlgHom_qhY _ _ _ _ _ _

@[simp] theorem qhOneRightEquiv_symm_qhZ {p : k} (hp : p ≠ 0) :
    (qhOneRightEquiv hp).symm (qhZ k 1 p⁻¹) = qhTheta k p 1 := qhLiftAlgHom_qhZ _ _ _ _ _ _

@[simp] theorem qhOneRightEquiv_symm_qhTheta {p : k} (hp : p ≠ 0) :
    (qhOneRightEquiv hp).symm (qhTheta k 1 p⁻¹) = qhZ k p 1 := by
  simp only [qhTheta_def, map_sub, map_mul, qhOneRightEquiv_symm_qhY,
    qhOneRightEquiv_symm_qhX, inv_one, one_smul]
  simpa only [one_smul] using qhY_mul_qhX_sub (k := k) (p := p) (q := (1 : k))

private lemma orderOf_inv_of_ne_zero {p : k} (hp : p ≠ 0) : orderOf p⁻¹ = orderOf p := by
  have hu : Units.mk0 p⁻¹ (inv_ne_zero hp) = (Units.mk0 p hp)⁻¹ := Units.ext rfl
  have h1 : orderOf p⁻¹ = orderOf (Units.mk0 p⁻¹ (inv_ne_zero hp)) := by
    rw [← orderOf_units (y := Units.mk0 p⁻¹ (inv_ne_zero hp))]; rfl
  have h2 : orderOf p = orderOf (Units.mk0 p hp) := by
    rw [← orderOf_units (y := Units.mk0 p hp)]; rfl
  rw [h1, h2, hu, orderOf_inv]

/-- **Corollary 4.2(3)** transferred identity: when $q = 1$ and $\mathrm{ord}(p) = m > 1$,
$z^m = (p^{-1} - 1)^m p^{-m(m-1)/2} x^m y^m + \theta^m$. -/
theorem qhZ_pow_one_right {p : k} {m : ℕ} (hp : orderOf p = m) (hm : 1 < m) :
    qhZ k p 1 ^ m = ((p⁻¹ - 1) ^ m * p⁻¹ ^ (m * (m - 1) / 2)) •
      (qhX k p 1 ^ m * qhY k p 1 ^ m) + qhTheta k p 1 ^ m := by
  have hp0 : p ≠ 0 := ne_zero_of_orderOf_eq_pos (by omega) hp
  simpa using congrArg (qhOneRightEquiv hp0).symm
    (qhTheta_pow_one_left ((orderOf_inv_of_ne_zero hp0).trans hp) hm)

/-- **Corollary 4.2(3)** (center generators): when $q = 1$ and $\mathrm{ord}(p) = m > 1$,
$Z(\mathcal{H}_{p,1})$ is generated by $z^m, \theta, x^m, y^m$. -/
theorem qhCenter_one_right_eq_adjoin {p : k} {m : ℕ} (hp : orderOf p = m) (hm : 1 < m) :
    Subalgebra.center k (QuantumHeisenberg k p 1) =
      Algebra.adjoin k {qhZ k p 1 ^ m, qhTheta k p 1, qhX k p 1 ^ m, qhY k p 1 ^ m} := by
  have hp1 : p * (1 : k) ≠ 1 := by rw [mul_one]; intro h; rw [h, orderOf_one] at hp; omega
  simpa only [pow_one, mul_one] using qhCenter_eq_adjoin_of_coprime (by omega) Nat.one_pos
    hp orderOf_one hp1 (Nat.coprime_one_right m)

/-- **Corollary 4.2(3)** (three polynomial generators):
$Z(\mathcal{H}_{p,1}) = k\langle \theta, x^m, y^m\rangle$. -/
theorem qhCenter_one_right_eq_adjoin_three {p : k} {m : ℕ} (hp : orderOf p = m) (hm : 1 < m) :
    Subalgebra.center k (QuantumHeisenberg k p 1) =
      Algebra.adjoin k {qhTheta k p 1, qhX k p 1 ^ m, qhY k p 1 ^ m} := by
  rw [qhCenter_one_right_eq_adjoin hp hm,
    show ({qhZ k p 1 ^ m, qhTheta k p 1, qhX k p 1 ^ m, qhY k p 1 ^ m} :
        Set (QuantumHeisenberg k p 1)) =
      {qhTheta k p 1, qhZ k p 1 ^ m, qhX k p 1 ^ m, qhY k p 1 ^ m} by
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
  exact adjoin_four_eq_three _ _ _ _ _ m (qhZ_pow_one_right hp hm)

/-- **Corollary 4.2(3)**: Explicit $k$-algebra isomorphism $Z(\mathcal{H}_{p,1}) \simeq_k
k[X_0, X_1, X_2]$ via $Z(\mathcal{H}_{p,1}) \simeq_k Z(\mathcal{H}_{1,p^{-1}})$. -/
noncomputable def qhCenterOneRightEquivMvPolynomial {p : k} {m : ℕ}
    (hp : orderOf p = m) (hm : 1 < m) :
    Subalgebra.center k (QuantumHeisenberg k p 1) ≃ₐ[k] MvPolynomial (Fin 3) k :=
  let hp0 : p ≠ 0 := ne_zero_of_orderOf_eq_pos (by omega) hp
  (Subalgebra.centerCongr (qhOneRightEquiv hp0)).trans
    (qhCenterOneLeftEquivMvPolynomial ((orderOf_inv_of_ne_zero hp0).trans hp) hm)

end Corollary4_2

end Papers.arxiv_2402_03793
