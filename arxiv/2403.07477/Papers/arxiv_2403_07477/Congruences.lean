module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "$M$-ary partition
   polynomials", arXiv:2403.07477, https://arxiv.org/abs/2403.07477. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Papers.arxiv_2403_07477.ComplexRoots
public import Papers.arxiv_2403_07477.MaryRepresentation

import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Data.Nat.Digits

/-!
# $M$-ary Partition Polynomials: Congruences Modulo Polynomials

Section 5 of Błażej Żmija, "$M$-ary partition polynomials" (`arXiv:2403.07477`), establishing
polynomial congruences for $p_M(n, t)$ and $P_m(n, q)$ in $\mathbb{Z}[t]$ and integer
congruences for $b_M(n)$ and $b_m(n)$.

## Main declarations

- `Papers.«arxiv-2403.07477».maryPoly_mul_eq_sum_prefix`,
  `Papers.«arxiv-2403.07477».maryPoly_mul_eq_sum`, `Papers.«arxiv-2403.07477».stepModPoly`,
  `Papers.«arxiv-2403.07477».stepModPoly_dvd_maryPoly_mul_sub`.
- `Papers.«arxiv-2403.07477».polyGcd`, `Papers.«arxiv-2403.07477».polyGcdList`,
  `Papers.«arxiv-2403.07477».charModPoly`,
  `Papers.«arxiv-2403.07477».dvd_maryPoly_sub_prod_of_forall_dvd`,
  `Papers.«arxiv-2403.07477».charModPoly_dvd_maryPoly_sub_prod`.
- `Papers.«arxiv-2403.07477».stepModPoly_dvd_mryPoly_sub_prod`,
  `Papers.«arxiv-2403.07477».seqGcd`, `Papers.«arxiv-2403.07477».maryPartTotal_modEq_prod`,
  `Papers.«arxiv-2403.07477».mryPartTotal_modEq_prod`.
- `Papers.«arxiv-2403.07477».qDeriv_pow_eq_qInt_mul`,
  `Papers.«arxiv-2403.07477».polyQInt_dvd_mryPolyReduced_sub_prod`,
  `Papers.«arxiv-2403.07477».polyQInt_dvd_mryPolyReduced_sub_prod_Icc`.

## Source correspondence

Source file: `M-ary_partition_polynomials_arxiv.tex`
(`arXiv:2403.07477`, Section `\label{SectionCertainPropertiesModulo}`):
`\eqref{EquLemEquiv}`, `\eqref{EquLemEquality1}`, `\label{LemCharacterisationModuloM}`,
`\label{TheoremCharacterisationModulo}`, `\label{CorCharModm}`, `\label{CorCharModg}`,
`\eqref{Chacterisationmodm}`, and the final quantum-calculus identity and corollary.

## Formalization notes

- In Lemma 5.1, intermediate displays pass to negative powers of $t$ and omit `, t` or
  $p_{M'}(k m_2, t)$; we work directly over $\mathbb{Z}[t]$ via index reversal.
- In Corollary 5.5, evaluating $g_k(t)$ at $t = 1$ yields a divisor of
  $\gcd(m_2, \dots, m_{k+1})$ rather than $\gcd(m_1, \dots, m_k)$ (counterexample
  `charModPoly_eval_one_not_dvd_seqGcd` for $M = (1, 2, 2, 3, \dots)$, $k = 2$). The statement
  holds unconditionally via the sharper induction evaluated at $t = 1$.
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_07477

/-! ### Iterated Sum Identities and the Step Modulus Lemma -/

/-- Iterated recurrence identity for $p_M(m_1 n, t)$: for every $k \le n$,
$$p_M(m_1 n, t) = t^{k m_1} p_M(m_1 (n - k), t) + \sum_{j=0}^{k-1} t^{j m_1} p_{M'}(n - j, t).$$
-/
theorem maryPoly_mul_eq_sum_prefix (M : MarySeq) {k n : ℕ} (hk : k ≤ n) :
    maryPoly M (M.seq 1 * n) =
      Polynomial.X ^ (k * M.seq 1) * maryPoly M (M.seq 1 * (n - k)) +
        ∑ j ∈ Finset.range k, Polynomial.X ^ (j * M.seq 1) * maryPoly M.tail (n - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [ih (Nat.le_of_succ_le hk), hsub, maryPoly_mul_succ M (n - (k + 1)), mul_add, ← mul_assoc,
      ← pow_add, show k * M.seq 1 + M.seq 1 = (k + 1) * M.seq 1 by ring, ← hsub,
      Finset.sum_range_succ]
    ring

/-- Complete sum expansion of $p_M(m_1 n, t)$ in terms of the shifted sequence $M'$:
$$p_M(m_1 n, t) = \sum_{j=0}^{n} t^{(n - j) m_1} p_{M'}(j, t).$$ -/
theorem maryPoly_mul_eq_sum (M : MarySeq) (n : ℕ) :
    maryPoly M (M.seq 1 * n) =
      ∑ j ∈ Finset.range (n + 1), Polynomial.X ^ ((n - j) * M.seq 1) * maryPoly M.tail j := by
  have h := maryPoly_mul_eq_sum_prefix M (k := n) (n := n) le_rfl
  rw [Nat.sub_self, mul_zero, maryPoly_zero, mul_one] at h
  have hhead : (Polynomial.X : Polynomial ℤ) ^ (n * M.seq 1) =
      Polynomial.X ^ (n * M.seq 1) * maryPoly M.tail (n - n) := by simp
  rw [h, hhead, add_comm, ← Finset.sum_range_succ (fun j ↦
    Polynomial.X ^ (j * M.seq 1) * maryPoly M.tail (n - j)) n,
    ← Finset.sum_range_reflect (fun j ↦
      Polynomial.X ^ (j * M.seq 1) * maryPoly M.tail (n - j)) (n + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjle]

/-- The single-step modulus polynomial
$t^{m_1 + m_2 - 1} [m_2]_{t^{m_1 - 1}} \in \mathbb{Z}[t]$. -/
noncomputable def stepModPoly (m₁ m₂ : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ (m₁ + m₂ - 1) * QAnalogue.qInt (Polynomial.X ^ (m₁ - 1) : Polynomial ℤ) m₂

/-- Definitional unfolding of `stepModPoly`. -/
theorem stepModPoly_def (m₁ m₂ : ℕ) :
    stepModPoly m₁ m₂ =
      Polynomial.X ^ (m₁ + m₂ - 1) * QAnalogue.qInt (Polynomial.X ^ (m₁ - 1) : Polynomial ℤ) m₂ :=
  (rfl)

private lemma qInt_X_pow_eq_comp (d m : ℕ) :
    QAnalogue.qInt (Polynomial.X ^ d : Polynomial ℤ) m =
      (QAnalogue.polyQInt ℤ m).comp (Polynomial.X ^ d) := by
  simp [QAnalogue.polyQInt_def, QAnalogue.qInt_def, Polynomial.sum_comp]

/-- For every $m_1, m_2 \ge 2$, `stepModPoly m₁ m₂` is a monic polynomial in $\mathbb{Z}[t]$. -/
theorem monic_stepModPoly {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) :
    (stepModPoly m₁ m₂).Monic := by
  rw [stepModPoly_def, qInt_X_pow_eq_comp]
  have hdeg : (Polynomial.X ^ (m₁ - 1) : Polynomial ℤ).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_X_pow]; omega
  exact (Polynomial.monic_X_pow _).mul
    ((QAnalogue.monic_polyQInt ℤ (by omega)).comp (Polynomial.monic_X_pow _) hdeg)

/-- Evaluating `stepModPoly m₁ m₂` at $t = 1$ yields $m_2$. -/
@[simp]
theorem stepModPoly_eval_one (m₁ m₂ : ℕ) : (stepModPoly m₁ m₂).eval 1 = (m₂ : ℤ) := by
  rw [stepModPoly_def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    one_mul, ← Polynomial.coe_evalRingHom, QAnalogue.map_qInt, map_pow,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow, QAnalogue.qInt_one_left]

private lemma sum_tail_block_eq (M : MarySeq) (k b n : ℕ) (hb : b < M.seq 2)
    (hbn : k * M.seq 2 + b ≤ n) :
    ∑ i ∈ Finset.range (b + 1),
      Polynomial.X ^ ((n - (k * M.seq 2 + i)) * M.seq 1) * maryPoly M.tail (k * M.seq 2 + i) =
    Polynomial.X ^ ((n - (k * M.seq 2 + b)) * M.seq 1 + b) *
      QAnalogue.qInt (Polynomial.X ^ (M.seq 1 - 1) : Polynomial ℤ) (b + 1) *
      maryPoly M.tail (k * M.seq 2) := by
  have hm₁ : 1 ≤ M.seq 1 := M.seq_pos 1
  have h1 :
      ∑ i ∈ Finset.range (b + 1),
        Polynomial.X ^ ((n - (k * M.seq 2 + i)) * M.seq 1) * maryPoly M.tail (k * M.seq 2 + i) =
      (∑ i ∈ Finset.range (b + 1),
        (Polynomial.X : Polynomial ℤ) ^ ((n - (k * M.seq 2 + i)) * M.seq 1 + i)) *
        maryPoly M.tail (k * M.seq 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : i < M.tail.seq 1 := by
      simpa using lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hb
    rw [mul_comm k (M.seq 2), ← M.tail_seq_succ 0, maryPoly_mul_add_eq_pow_mul M.tail k hi2,
      M.tail_seq_succ 0, mul_comm (M.seq 2) k, ← mul_assoc, ← pow_add]
  have h2 :
      ∑ i ∈ Finset.range (b + 1),
        (Polynomial.X : Polynomial ℤ) ^ ((n - (k * M.seq 2 + i)) * M.seq 1 + i) =
      Polynomial.X ^ ((n - (k * M.seq 2 + b)) * M.seq 1 + b) *
        QAnalogue.qInt (Polynomial.X ^ (M.seq 1 - 1) : Polynomial ℤ) (b + 1) := by
    rw [← Finset.sum_range_reflect (fun i ↦
      (Polynomial.X : Polynomial ℤ) ^ ((n - (k * M.seq 2 + i)) * M.seq 1 + i)) (b + 1),
      QAnalogue.qInt_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hub : u ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    have hbound : k * M.seq 2 + (b - u) ≤ n := by omega
    have hexp : (n - (k * M.seq 2 + (b - u))) * M.seq 1 + (b - u) =
        (n - (k * M.seq 2 + b)) * M.seq 1 + b + (M.seq 1 - 1) * u := by
      zify [hbound, hbn, hub, hm₁]; ring
    rw [show b + 1 - 1 - u = b - u by omega, hexp, ← pow_mul, ← pow_add]
  rw [h1, h2]

private lemma stepModPoly_dvd_sum_blocks (M : MarySeq) {k' k n : ℕ} (hk : k' ≤ k)
    (hkn : k * M.seq 2 ≤ n) :
    stepModPoly (M.seq 1) (M.seq 2) ∣
      ∑ j ∈ Finset.range (k' * M.seq 2),
        Polynomial.X ^ ((n - j) * M.seq 1) * maryPoly M.tail j := by
  induction k' with
  | zero => simp
  | succ k' ih =>
    rw [Nat.succ_mul, Finset.sum_range_add]
    refine dvd_add (ih (Nat.le_of_succ_le hk)) ?_
    have hm₁ : 1 ≤ M.seq 1 := M.seq_pos 1
    have hm₂ : 2 ≤ M.seq 2 := M.two_le (by omega)
    have hle : (k' + 1) * M.seq 2 ≤ n := le_trans (Nat.mul_le_mul_right _ hk) hkn
    have hbn : k' * M.seq 2 + (M.seq 2 - 1) ≤ n := by rw [Nat.succ_mul] at hle; omega
    have hblk := sum_tail_block_eq M k' (M.seq 2 - 1) n (by omega) hbn
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M.seq 2)] at hblk
    have hexp : (n - (k' * M.seq 2 + (M.seq 2 - 1))) * M.seq 1 + (M.seq 2 - 1) =
        (n - (k' + 1) * M.seq 2) * M.seq 1 + (M.seq 1 + M.seq 2 - 1) := by
      have h1 : 1 ≤ M.seq 1 + M.seq 2 := by omega
      have h2 : 1 ≤ M.seq 2 := by omega
      rw [Nat.succ_mul] at hle ⊢
      zify [hbn, hle, hm₁, h2, h1]; ring
    refine ⟨Polynomial.X ^ ((n - (k' + 1) * M.seq 2) * M.seq 1) * maryPoly M.tail (k' * M.seq 2),
      ?_⟩
    rw [hblk, hexp, pow_add, stepModPoly_def]; ring

/-- Single-step polynomial congruence: for $r < m_2$,
$$p_M(m_1 (k m_2 + r), t) \equiv t^r [r + 1]_{t^{m_1 - 1}} p_{M'}(k m_2, t)
  \pmod{t^{m_1 + m_2 - 1} [m_2]_{t^{m_1 - 1}}}.$$ -/
theorem stepModPoly_dvd_maryPoly_mul_sub (M : MarySeq) (k : ℕ) {r : ℕ} (hr : r < M.seq 2) :
    stepModPoly (M.seq 1) (M.seq 2) ∣
      maryPoly M (M.seq 1 * (k * M.seq 2 + r)) -
        Polynomial.X ^ r *
          QAnalogue.qInt (Polynomial.X ^ (M.seq 1 - 1) : Polynomial ℤ) (r + 1) *
          maryPoly M.tail (k * M.seq 2) := by
  rw [maryPoly_mul_eq_sum, add_assoc, Finset.sum_range_add]
  have htail := sum_tail_block_eq M k r (k * M.seq 2 + r) hr le_rfl
  rw [Nat.sub_self, zero_mul, zero_add] at htail
  rw [htail, add_sub_cancel_right]
  exact stepModPoly_dvd_sum_blocks M le_rfl (Nat.le_add_right _ _)

/-! ### Polynomial GCD and the Modular Characterization Theorem -/

/-- Normalized greatest common divisor of two polynomials in $\mathbb{Z}[t]$. -/
noncomputable def polyGcd (f g : Polynomial ℤ) : Polynomial ℤ :=
  GCDMonoid.gcd f g

/-- Definitional unfolding of `polyGcd`. -/
theorem polyGcd_def (f g : Polynomial ℤ) : polyGcd f g = GCDMonoid.gcd f g :=
  (rfl)

/-- Divisibility characterization of `polyGcd`: $d \mid \gcd(f, g) \iff d \mid f \land d \mid g$.
-/
@[simp]
theorem dvd_polyGcd_iff {d f g : Polynomial ℤ} : d ∣ polyGcd f g ↔ d ∣ f ∧ d ∣ g :=
  ⟨fun h ↦ ⟨h.trans (GCDMonoid.gcd_dvd_left f g), h.trans (GCDMonoid.gcd_dvd_right f g)⟩,
    fun ⟨hf, hg⟩ ↦ GCDMonoid.dvd_gcd hf hg⟩

/-- Among common divisors of `f` and `g` (when `f ≠ 0` or `g ≠ 0`), `polyGcd f g` has maximum
degree. -/
theorem natDegree_le_natDegree_polyGcd {d f g : Polynomial ℤ} (hne : f ≠ 0 ∨ g ≠ 0)
    (hdf : d ∣ f) (hdg : d ∣ g) : d.natDegree ≤ (polyGcd f g).natDegree := by
  have hgcd_ne : polyGcd f g ≠ 0 := fun h0 ↦ by
    have hdiv := h0 ▸ (dvd_polyGcd_iff.mp (dvd_refl (polyGcd f g)))
    rcases hne with hf | hg
    · exact hf (zero_dvd_iff.mp hdiv.1)
    · exact hg (zero_dvd_iff.mp hdiv.2)
  exact Polynomial.natDegree_le_of_dvd (dvd_polyGcd_iff.mpr ⟨hdf, hdg⟩) hgcd_ne

/-- If `f` is monic, then `polyGcd f g` is monic. -/
theorem monic_polyGcd_of_monic_left {f : Polynomial ℤ} (hf : f.Monic) (g : Polynomial ℤ) :
    (polyGcd f g).Monic := by
  set u := polyGcd f g
  have huf : u ∣ f := (dvd_polyGcd_iff.mp dvd_rfl).1
  have hu_ne : u ≠ 0 := fun h0 ↦ hf.ne_zero (zero_dvd_iff.mp (h0 ▸ huf))
  have hnu : (normUnit u : Polynomial ℤ) = 1 :=
    mul_left_cancel₀ hu_ne
      ((normalize_apply u).symm.trans ((_root_.normalize_gcd f g).trans (mul_one u).symm))
  rw [Polynomial.coe_normUnit, ← Polynomial.C_1, Polynomial.C_inj, Int.normUnit_eq] at hnu
  have hlc_pos : 0 ≤ u.leadingCoeff := by by_contra!; simp_all
  obtain ⟨q, hq⟩ := huf
  have hmul : u.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hq, hf.leadingCoeff]
  rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨q.leadingCoeff, hmul⟩) with h1 | _
  · exact h1
  · exfalso; omega

/-- Left-iterated greatest common divisor of a list of polynomials in $\mathbb{Z}[t]$. -/
noncomputable def polyGcdList : List (Polynomial ℤ) → Polynomial ℤ
  | [] => 0
  | f :: fs => fs.foldl polyGcd f

/-- Base case `polyGcdList [] = 0`. -/
@[simp] theorem polyGcdList_nil : polyGcdList [] = 0 := (rfl)

/-- Singleton case `polyGcdList [f] = f`. -/
@[simp] theorem polyGcdList_singleton (f : Polynomial ℤ) : polyGcdList [f] = f := (rfl)

/-- Left-recursive identity `polyGcdList (fs ++ [g]) = polyGcd (polyGcdList fs) g` for nonempty
`fs`. -/
theorem polyGcdList_append_singleton {fs : List (Polynomial ℤ)} (hfs : fs ≠ [])
    (g : Polynomial ℤ) : polyGcdList (fs ++ [g]) = polyGcd (polyGcdList fs) g := by
  cases fs with | nil => exact absurd rfl hfs | cons _ _ => simp [polyGcdList]

private lemma dvd_foldl_polyGcd {d : Polynomial ℤ} :
    ∀ (x : Polynomial ℤ) (xs : List (Polynomial ℤ)),
      d ∣ xs.foldl polyGcd x ↔ d ∣ x ∧ ∀ f ∈ xs, d ∣ f := by
  intro x xs
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih (polyGcd x y), dvd_polyGcd_iff, List.mem_cons,
      forall_eq_or_imp, and_assoc]

/-- Universal divisibility property of `polyGcdList`. -/
@[simp]
theorem dvd_polyGcdList_iff {d : Polynomial ℤ} {fs : List (Polynomial ℤ)} :
    d ∣ polyGcdList fs ↔ ∀ f ∈ fs, d ∣ f := by
  cases fs with
  | nil => simp
  | cons x xs => change d ∣ xs.foldl polyGcd x ↔ _; simp [dvd_foldl_polyGcd]

/-- The characteristic modulus polynomial
$g_h(t) = \gcd\big(t^{m_1 + m_2 - 1} [m_2]_{t^{m_1 - 1}}, \dots,
  t^{m_h + m_{h+1} - 1} [m_{h+1}]_{t^{m_h - 1}}\big) \in \mathbb{Z}[t]$
for $h \ge 1$ (with $g_0(t) = 0$). -/
noncomputable def charModPoly (M : MarySeq) : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => stepModPoly (M.seq 1) (M.seq 2)
  | h + 2 => polyGcd (charModPoly M (h + 1)) (stepModPoly (M.seq (h + 2)) (M.seq (h + 3)))

/-- Base case `charModPoly M 0 = 0`. -/
@[simp] theorem charModPoly_zero (M : MarySeq) : charModPoly M 0 = 0 := (rfl)

/-- Length-one modulus `charModPoly M 1 = stepModPoly (M.seq 1) (M.seq 2)`. -/
@[simp] theorem charModPoly_one (M : MarySeq) :
    charModPoly M 1 = stepModPoly (M.seq 1) (M.seq 2) := (rfl)

/-- Inductive step `charModPoly M (h + 2) = polyGcd (charModPoly M (h + 1)) (stepModPoly ...)`. -/
theorem charModPoly_add_two (M : MarySeq) (h : ℕ) :
    charModPoly M (h + 2) =
      polyGcd (charModPoly M (h + 1)) (stepModPoly (M.seq (h + 2)) (M.seq (h + 3))) :=
  (rfl)

/-- For every $h \ge 1$, `charModPoly M h` is monic. -/
theorem monic_charModPoly (M : MarySeq) {h : ℕ} (hh : 1 ≤ h) : (charModPoly M h).Monic := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  induction k with
  | zero => rw [charModPoly_one]; exact monic_stepModPoly (M.two_le le_rfl) (M.two_le (by omega))
  | succ k ih =>
    rw [charModPoly_add_two]
    exact monic_polyGcd_of_monic_left (ih (Nat.succ_pos k)) _

/-- For every $h \ge 1$, `charModPoly M h` is nonzero. -/
theorem charModPoly_ne_zero (M : MarySeq) {h : ℕ} (hh : 1 ≤ h) : charModPoly M h ≠ 0 :=
  (monic_charModPoly M hh).ne_zero

/-- Universal divisibility property of `charModPoly M h` for $h \ge 1$: $d \mid g_h(t)$ iff
$d$ divides every step modulus `stepModPoly (M.seq j) (M.seq (j + 1))` ($1 \le j \le h$). -/
@[simp]
theorem dvd_charModPoly_iff (M : MarySeq) {h : ℕ} (hh : 1 ≤ h) (d : Polynomial ℤ) :
    d ∣ charModPoly M h ↔ ∀ j ∈ Finset.Icc 1 h, d ∣ stepModPoly (M.seq j) (M.seq (j + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  induction k generalizing d with
  | zero => rw [charModPoly_one]; simp [Finset.Icc_self]
  | succ k ih =>
    rw [charModPoly_add_two, dvd_polyGcd_iff, ih _ (Nat.succ_pos k)]
    refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_, fun h ↦ ⟨fun j hj ↦ h j ?_, h (k + 2) ?_⟩⟩
    · rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).2 with rfl | hjlt
      · exact h2
      · exact h1 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, Nat.lt_succ_iff.mp hjlt⟩)
    · exact Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩

/-- For $1 \le j \le h$, `charModPoly M h` divides `stepModPoly (M.seq j) (M.seq (j + 1))`. -/
theorem charModPoly_dvd_stepModPoly (M : MarySeq) {h j : ℕ} (hj1 : 1 ≤ j) (hjh : j ≤ h) :
    charModPoly M h ∣ stepModPoly (M.seq j) (M.seq (j + 1)) :=
  (dvd_charModPoly_iff M (le_trans hj1 hjh) _).mp dvd_rfl j (Finset.mem_Icc.mpr ⟨hj1, hjh⟩)

/-- `charModPoly M h` has maximum degree among common divisors of the step moduli
($1 \le j \le h$). -/
theorem natDegree_le_natDegree_charModPoly (M : MarySeq) {h : ℕ} (hh : 1 ≤ h)
    {d : Polynomial ℤ}
    (hd : ∀ j ∈ Finset.Icc 1 h, d ∣ stepModPoly (M.seq j) (M.seq (j + 1))) :
    d.natDegree ≤ (charModPoly M h).natDegree :=
  Polynomial.natDegree_le_of_dvd ((dvd_charModPoly_iff M hh d).mpr hd) (charModPoly_ne_zero M hh)

private lemma prod_Icc_shift {α : Type*} [CommMonoid α] (g : ℕ → α) (k : ℕ) :
    g 1 * ∏ j ∈ Finset.Icc 1 (k + 1), g (j + 1) = ∏ j ∈ Finset.Icc 1 (k + 2), g j := by
  induction k with
  | zero => simp [Finset.prod_Icc_succ_top]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 2), ← mul_assoc, ih,
      ← Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 3)]

private theorem map_dvd_maryPoly_sub_prod {R : Type*} [CommRing R]
    (φ : Polynomial ℤ →+* R) (M : MarySeq) {k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j ≤ k, a j < M.seq (j + 1)) {d : R}
    (hd : ∀ j ∈ Finset.Icc 1 (k - 1), d ∣ φ (stepModPoly (M.seq j) (M.seq (j + 1)))) :
    d ∣ φ (maryPoly M (maryRepVal M a k) -
      Polynomial.X ^ (a 0) * ∏ j ∈ Finset.Icc 1 k,
        (Polynomial.X ^ (a j) *
          QAnalogue.qInt (Polynomial.X ^ (M.seq j - 1) : Polynomial ℤ) (a j + 1))) := by
  induction k using Nat.strong_induction_on generalizing M a with
  | _ k ih =>
    match k with
    | 0 => simp [maryPoly_of_lt_seq_one M (ha 0 le_rfl)]
    | 1 =>
      have hrep : maryRepVal M a 1 = a 1 * M.seq 1 + a 0 := by
        simp [maryRepVal_def, Finset.sum_range_succ, add_comm]
      have heq : maryPoly M (maryRepVal M a 1) =
          Polynomial.X ^ (a 0) * ∏ j ∈ Finset.Icc 1 1, (Polynomial.X ^ (a j) *
            QAnalogue.qInt (Polynomial.X ^ (M.seq j - 1) : Polynomial ℤ) (a j + 1)) := by
        rw [hrep, maryPoly_small_cases M (ha 1 le_rfl) (ha 0 (Nat.zero_le 1)), Finset.Icc_self,
          Finset.prod_singleton, ← mul_assoc, ← pow_add, add_comm (a 0) (a 1)]
      rw [heq, sub_self, map_zero]; exact dvd_zero d
    | k' + 2 =>
      let b : ℕ → ℕ := fun j ↦ if j = 0 then 0 else a (j + 1)
      let n₁ : ℕ := maryRepVal M.tail (fun j ↦ a (j + 1)) (k' + 1)
      let n₂ : ℕ := maryRepVal M.tail.tail (fun j ↦ a (j + 2)) k'
      have hn₂ : n₁ = n₂ * M.seq 2 + a 1 := by
        have h := maryRepVal_succ M.tail (fun j ↦ a (j + 1)) k'
        have hfun : (fun j ↦ a (j + 1 + 1)) = fun j ↦ a (j + 2) := rfl
        rw [M.tail_seq_succ 0, hfun] at h
        rw [show n₁ = maryRepVal M.tail (fun j ↦ a (j + 1)) (k' + 1) from rfl, h, add_comm,
          mul_comm]
      have hd_step : d ∣ φ (maryPoly M (M.seq 1 * n₁) -
          Polynomial.X ^ (a 1) *
            QAnalogue.qInt (Polynomial.X ^ (M.seq 1 - 1) : Polynomial ℤ) (a 1 + 1) *
            maryPoly M.tail (n₂ * M.seq 2)) := by
        have hstep := stepModPoly_dvd_maryPoly_mul_sub M n₂ (ha 1 (by omega))
        rw [← hn₂] at hstep
        exact (hd 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans (map_dvd φ hstep)
      have hb_bound : ∀ j ≤ k' + 1, b j < M.tail.seq (j + 1) := fun j hj ↦ by
        cases j with
        | zero => simpa [b] using M.tail.seq_pos 1
        | succ j => simpa [b] using ha (j + 2) (by omega)
      have hd_tail : ∀ j ∈ Finset.Icc 1 (k' + 1 - 1),
          d ∣ φ (stepModPoly (M.tail.seq j) (M.tail.seq (j + 1))) := fun j hj ↦ by
        have hmem := Finset.mem_Icc.mp hj
        obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [M.tail_seq_succ u, M.tail_seq_succ (u + 1)]
        exact hd (u + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hih := ih (k' + 1) (by omega) M.tail hb_bound hd_tail
      have hb_val : maryRepVal M.tail b (k' + 1) = n₂ * M.seq 2 := by
        rw [maryRepVal_succ, M.tail_seq_succ 0]; simp [b, n₂, mul_comm]
      have hprod_tail : Polynomial.X ^ (b 0) * ∏ j ∈ Finset.Icc 1 (k' + 1),
          (Polynomial.X ^ (b j) *
            QAnalogue.qInt (Polynomial.X ^ (M.tail.seq j - 1) : Polynomial ℤ) (b j + 1)) =
          ∏ j ∈ Finset.Icc 1 (k' + 1), (Polynomial.X ^ (a (j + 1)) *
            QAnalogue.qInt (Polynomial.X ^ (M.seq (j + 1) - 1) : Polynomial ℤ)
              (a (j + 1) + 1)) := by
        rw [show b 0 = 0 from rfl, pow_zero, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j)
          (by have := (Finset.mem_Icc.mp hj).1; omega)
        simp [b]
      rw [hb_val, hprod_tail] at hih
      let Q₁ : Polynomial ℤ := Polynomial.X ^ (a 1) *
        QAnalogue.qInt (Polynomial.X ^ (M.seq 1 - 1) : Polynomial ℤ) (a 1 + 1)
      let P₂ : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 (k' + 1), (Polynomial.X ^ (a (j + 1)) *
        QAnalogue.qInt (Polynomial.X ^ (M.seq (j + 1) - 1) : Polynomial ℤ) (a (j + 1) + 1))
      have hprod_full : Q₁ * P₂ = ∏ j ∈ Finset.Icc 1 (k' + 2), (Polynomial.X ^ (a j) *
          QAnalogue.qInt (Polynomial.X ^ (M.seq j - 1) : Polynomial ℤ) (a j + 1)) :=
        prod_Icc_shift (fun j ↦ Polynomial.X ^ (a j) *
          QAnalogue.qInt (Polynomial.X ^ (M.seq j - 1) : Polynomial ℤ) (a j + 1)) k'
      have hd_mid : d ∣ φ (maryPoly M (M.seq 1 * n₁) - Q₁ * P₂) := by
        have hcomb : φ (maryPoly M (M.seq 1 * n₁) - Q₁ * P₂) =
            φ (maryPoly M (M.seq 1 * n₁) - Q₁ * maryPoly M.tail (n₂ * M.seq 2)) +
              φ Q₁ * φ (maryPoly M.tail (n₂ * M.seq 2) - P₂) := by
          simp only [map_sub, map_mul]; ring
        rw [hcomb]; exact dvd_add hd_step (dvd_mul_of_dvd_right hih _)
      rw [maryRepVal_succ, add_comm (a 0), maryPoly_mul_add_eq_pow_mul M n₁ (ha 0 (Nat.zero_le _)),
        ← hprod_full, ← mul_sub, map_mul]
      exact dvd_mul_of_dvd_right hd_mid _

/-- Sharper polynomial congruence characterization: any common divisor `d` of
`stepModPoly (M.seq j) (M.seq (j + 1))` ($1 \le j \le k - 1$) divides
$p_M(\sum_{j=0}^k a_j M_j, t) - t^{a_0} \prod_{j=1}^{k} t^{a_j} [a_j + 1]_{t^{m_j - 1}}$. -/
theorem dvd_maryPoly_sub_prod_of_forall_dvd (M : MarySeq) {k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j ≤ k, a j < M.seq (j + 1)) {d : Polynomial ℤ}
    (hd : ∀ j ∈ Finset.Icc 1 (k - 1), d ∣ stepModPoly (M.seq j) (M.seq (j + 1))) :
    d ∣ maryPoly M (maryRepVal M a k) -
      Polynomial.X ^ (a 0) * ∏ j ∈ Finset.Icc 1 k,
        (Polynomial.X ^ (a j) *
          QAnalogue.qInt (Polynomial.X ^ (M.seq j - 1) : Polynomial ℤ) (a j + 1)) :=
  map_dvd_maryPoly_sub_prod (RingHom.id (Polynomial ℤ)) M ha hd

/-- **Modular characterization of $M$-ary partition polynomials**: for any $k \in \mathbb{N}$ and
valid $M$-ary representation $n = \sum_{j=0}^{k} a_j M_j$,
$$p_M(n, t) \equiv t^{a_0} \prod_{j=1}^{k} t^{a_j} [a_j + 1]_{t^{m_j - 1}} \pmod{g_k(t)}.$$ -/
theorem charModPoly_dvd_maryPoly_sub_prod (M : MarySeq) {k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j ≤ k, a j < M.seq (j + 1)) :
    charModPoly M k ∣ maryPoly M (maryRepVal M a k) -
      Polynomial.X ^ (a 0) * ∏ j ∈ Finset.Icc 1 k,
        (Polynomial.X ^ (a j) *
          QAnalogue.qInt (Polynomial.X ^ (M.seq j - 1) : Polynomial ℤ) (a j + 1)) :=
  dvd_maryPoly_sub_prod_of_forall_dvd M ha fun j hj ↦
    charModPoly_dvd_stepModPoly M (Finset.mem_Icc.mp hj).1
      (by have := (Finset.mem_Icc.mp hj).2; omega)

/-! ### Specializations to Constant $m$-ary Polynomials and Integer Partition Counts -/

/-- Specialization to constant $m$-ary partition polynomials ($m \ge 2$): for any valid base-$m$
representation $n = \sum_{j=0}^{s} a_j m^j$,
$$p_m(n, t) \equiv t^{a_0} \prod_{j=1}^{s} t^{a_j} [a_j + 1]_{t^{m - 1}}
  \pmod{t^{2m - 1} [m]_{t^{m - 1}}}.$$ -/
theorem stepModPoly_dvd_mryPoly_sub_prod (m : ℕ) (hm : 2 ≤ m) {s : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j ≤ s, a j < m) :
    (Polynomial.X ^ (2 * m - 1) *
        QAnalogue.qInt (Polynomial.X ^ (m - 1) : Polynomial ℤ) m) ∣
      mryPoly m hm (∑ j ∈ Finset.range (s + 1), a j * m ^ j) -
        Polynomial.X ^ (a 0) * ∏ j ∈ Finset.Icc 1 s,
          (Polynomial.X ^ (a j) *
            QAnalogue.qInt (Polynomial.X ^ (m - 1) : Polynomial ℤ) (a j + 1)) := by
  let M := MarySeq.const m hm
  have haM : ∀ j ≤ s, a j < M.seq (j + 1) := fun j hj ↦ by simpa [M] using ha j hj
  have hd : ∀ j ∈ Finset.Icc 1 (s - 1),
      (Polynomial.X ^ (2 * m - 1) *
        QAnalogue.qInt (Polynomial.X ^ (m - 1) : Polynomial ℤ) m) ∣
          stepModPoly (M.seq j) (M.seq (j + 1)) := fun j hj ↦ by
    have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj1
    rw [stepModPoly_def, MarySeq.const_seq_succ, MarySeq.const_seq_succ, two_mul]
  have hprod :
      ∏ j ∈ Finset.Icc 1 s, (Polynomial.X ^ (a j) *
        QAnalogue.qInt (Polynomial.X ^ (m - 1) : Polynomial ℤ) (a j + 1)) =
      ∏ j ∈ Finset.Icc 1 s, (Polynomial.X ^ (a j) *
        QAnalogue.qInt (Polynomial.X ^ (M.seq j - 1) : Polynomial ℤ) (a j + 1)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj1
    simp [M]
  rw [mryPoly_def, show ∑ j ∈ Finset.range (s + 1), a j * m ^ j = maryRepVal M a s by
    simp [M, maryRepVal_def], hprod]
  exact dvd_maryPoly_sub_prod_of_forall_dvd M haM hd

/-- Greatest common divisor $\gcd(m_1, \dots, m_k)$ of the first $k$ nontrivial multipliers of
`M` (with `seqGcd M 0 = 0`). -/
def seqGcd (M : MarySeq) (k : ℕ) : ℕ := (Finset.Icc 1 k).gcd M.seq

/-- Definitional unfolding of `seqGcd`. -/
theorem seqGcd_def (M : MarySeq) (k : ℕ) : seqGcd M k = (Finset.Icc 1 k).gcd M.seq := (rfl)

/-- Base case `seqGcd M 0 = 0`. -/
@[simp] theorem seqGcd_zero (M : MarySeq) : seqGcd M 0 = 0 := by simp [seqGcd_def]

/-- Length-one evaluation `seqGcd M 1 = M.seq 1`. -/
@[simp] theorem seqGcd_one (M : MarySeq) : seqGcd M 1 = M.seq 1 := by
  simp [seqGcd_def, Finset.Icc_self]

/-- For every $1 \le j \le k$, `seqGcd M k` divides `M.seq j`. -/
theorem seqGcd_dvd_seq (M : MarySeq) {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    seqGcd M k ∣ M.seq j :=
  Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)

/-- For every $k \ge 1$, `seqGcd M k` is strictly positive. -/
theorem seqGcd_pos (M : MarySeq) {k : ℕ} (hk : 1 ≤ k) : 0 < seqGcd M k :=
  Nat.pos_of_dvd_of_pos (seqGcd_dvd_seq M le_rfl hk) (M.seq_pos 1)

/-- For the constant sequence $(1, m, m, \dots)$ and $k \ge 1$, `seqGcd` equals $m$. -/
@[simp]
theorem seqGcd_const (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    seqGcd (MarySeq.const m hm) k = m := by
  refine Nat.dvd_antisymm (by simpa using seqGcd_dvd_seq (MarySeq.const m hm) le_rfl hk) ?_
  refine Finset.dvd_gcd fun j hj ↦ ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj1
  simp

/-- **Integer congruence for $M$-ary partition counts**: for any valid $M$-ary representation
$n = \sum_{j=0}^{k} a_j M_j$,
$$b_M(n) \equiv \prod_{j=1}^{k} (a_j + 1) \pmod{\gcd(m_1, \dots, m_k)}.$$ -/
theorem maryPartTotal_modEq_prod (M : MarySeq) {k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j ≤ k, a j < M.seq (j + 1)) :
    maryPartTotal M (maryRepVal M a k) ≡ ∏ j ∈ Finset.Icc 1 k, (a j + 1) [MOD seqGcd M k] := by
  rw [Nat.modEq_iff_dvd]
  have hd : ∀ j ∈ Finset.Icc 1 (k - 1),
      (seqGcd M k : ℤ) ∣
        (Polynomial.evalRingHom (1 : ℤ)) (stepModPoly (M.seq j) (M.seq (j + 1))) := fun j hj ↦ by
    have hmem := Finset.mem_Icc.mp hj
    rw [Polynomial.coe_evalRingHom, stepModPoly_eval_one]
    exact Int.natCast_dvd_natCast.mpr (seqGcd_dvd_seq M (by omega) (by omega))
  have hdvd := map_dvd_maryPoly_sub_prod (Polynomial.evalRingHom (1 : ℤ)) M ha hd
  have heval_poly : (Polynomial.evalRingHom (1 : ℤ)) (maryPoly M (maryRepVal M a k)) =
      (maryPartTotal M (maryRepVal M a k) : ℤ) := by
    simp [Polynomial.coe_evalRingHom, maryPoly_eval_one]
  have heval_prod :
      (Polynomial.evalRingHom (1 : ℤ))
          (Polynomial.X ^ (a 0) * ∏ j ∈ Finset.Icc 1 k, (Polynomial.X ^ (a j) *
            QAnalogue.qInt (Polynomial.X ^ (M.seq j - 1) : Polynomial ℤ) (a j + 1))) =
        ((∏ j ∈ Finset.Icc 1 k, (a j + 1) : ℕ) : ℤ) := by
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, one_mul, Polynomial.eval_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.coe_evalRingHom, QAnalogue.map_qInt, map_pow,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow, QAnalogue.qInt_one_left]
  rw [map_sub, heval_poly, heval_prod] at hdvd
  simpa [neg_sub] using dvd_neg.mpr hdvd

/-- **Alkauskas–Andrews–Fraenkel–Sellers congruence**: for $m \ge 2$ and any valid base-$m$
representation $n = \sum_{j=0}^{k} a_j m^j$,
$$b_m(n) \equiv \prod_{j=1}^{k} (a_j + 1) \pmod{m}.$$ -/
theorem mryPartTotal_modEq_prod (m : ℕ) (hm : 2 ≤ m) {k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j ≤ k, a j < m) :
    mryPartTotal m hm (∑ j ∈ Finset.range (k + 1), a j * m ^ j) ≡
      ∏ j ∈ Finset.Icc 1 k, (a j + 1) [MOD m] := by
  cases k with
  | zero =>
    have heval : mryPartTotal m hm (a 0) = 1 := by
      have h1 := mryPoly_eval_one m hm (a 0)
      rw [mryPoly_of_lt m hm (ha 0 le_rfl), Polynomial.eval_pow, Polynomial.eval_X, one_pow] at h1
      exact Nat.cast_inj.mp h1.symm
    simp [heval]; rfl
  | succ k =>
    have h := maryPartTotal_modEq_prod (MarySeq.const m hm) (k := k + 1) (a := a)
      fun j hj ↦ by simpa using ha j hj
    rw [seqGcd_const m hm (Nat.succ_pos k)] at h
    simpa [mryPartTotal_def, maryRepVal_def] using h

/-- Counterexample to the proof step of `\label{CorCharModg}`: for
$M = (1, 2, 2, 3, 2, \dots)$ and $k = 2$, $\gcd(m_1, m_2) = 2$ does not divide $g_2(1)$. -/
theorem charModPoly_eval_one_not_dvd_seqGcd :
    let M : MarySeq :=
      { seq := fun | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | _ => 2
        zero_eq := rfl
        two_le := fun {i} hi ↦ by rcases i with _ | _ | _ | _ | _ <;> simp_all }
    ¬ ((seqGcd M 2 : ℤ) ∣ (charModPoly M 2).eval 1) := by
  intro M hdvd
  have he1 : (charModPoly M 2).eval 1 ∣ (2 : ℤ) := by
    simpa [M] using map_dvd (Polynomial.evalRingHom (1 : ℤ))
      (charModPoly_dvd_stepModPoly M (h := 2) (j := 1) le_rfl (by omega))
  have he2 : (charModPoly M 2).eval 1 ∣ (3 : ℤ) := by
    simpa [M] using map_dvd (Polynomial.evalRingHom (1 : ℤ))
      (charModPoly_dvd_stepModPoly M (h := 2) (j := 2) (by omega) le_rfl)
  have hgcd : seqGcd M 2 = 2 := by
    refine Nat.dvd_antisymm (seqGcd_dvd_seq M le_rfl (by omega))
      (Finset.dvd_gcd fun j hj ↦ ?_)
    rcases (by have := Finset.mem_Icc.mp hj; omega : j = 1 ∨ j = 2) with rfl | rfl <;> simp [M]
  rw [hgcd] at hdvd
  have h2dvd1 : (2 : ℤ) ∣ 1 := hdvd.trans (by simpa using dvd_sub he2 he1)
  norm_num at h2dvd1

/-! ### Quantum Calculus Formulation and Final Section 5 Corollary -/

/-- Quantum calculus power rule: for a nontrivially normed field $\mathbb{k}$, $q \neq 1$,
$n \in \mathbb{N}$, and $x \in \mathbb{k}$, $D_q(t \mapsto t^n)(x) = [n]_q x^{n - 1}$. -/
theorem qDeriv_pow_eq_qInt_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq : q ≠ 1) (n : ℕ) (x : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ t ^ n) x = QAnalogue.qInt q n * x ^ (n - 1) :=
  QCalculus.qDeriv_pow hq n x

private lemma sum_digits_sum_range {m : ℕ} (hm : 2 ≤ m) :
    ∀ (s : ℕ) (a : ℕ → ℕ), (∀ j ≤ s, a j < m) →
      (Nat.digits m (∑ j ∈ Finset.range (s + 1), a j * m ^ j)).sum =
        ∑ j ∈ Finset.range (s + 1), a j
  | 0, a, ha => by simpa using Nat.sum_digits_add_mul (ha 0 le_rfl) 0
  | s + 1, a, ha => by
    rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.sum_range_succ' a (s + 1)]
    have hmul : ∑ x ∈ Finset.range (s + 1), a (x + 1) * m ^ (x + 1) =
        m * ∑ x ∈ Finset.range (s + 1), a (x + 1) * m ^ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hmul, add_comm _ (a 0), Nat.sum_digits_add_mul (ha 0 (Nat.zero_le _)),
      sum_digits_sum_range hm s (fun j ↦ a (j + 1)) (fun j hj ↦ ha (j + 1) (Nat.succ_le_succ hj)),
      add_comm (a 0)]

private lemma prod_Icc_succ_eq_range {α : Type*} [CommMonoid α] (f : ℕ → α) (s : ℕ) :
    ∏ j ∈ Finset.Icc 1 (s + 1), f j = ∏ j ∈ Finset.range (s + 1), f (j + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ s + 2), ih]
    exact (Finset.prod_range_succ (fun j ↦ f (j + 1)) (s + 1)).symm

private lemma sum_Icc_succ_eq_range (f : ℕ → ℕ) (s : ℕ) :
    ∑ j ∈ Finset.Icc 1 (s + 1), f j = ∑ j ∈ Finset.range (s + 1), f (j + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 2), ih]
    exact (Finset.sum_range_succ (fun j ↦ f (j + 1)) (s + 1)).symm

private lemma dvd_of_comp_X_pow_dvd {f d : Polynomial ℤ} (hd : d.Monic) (hd1 : d ≠ 1)
    {e : ℕ} (he : 0 < e) (hdvd : d.comp (Polynomial.X ^ e) ∣ f.comp (Polynomial.X ^ e)) :
    d ∣ f := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hd]
  by_contra hrem
  set r := f %ₘ d
  have hr_lt : r.natDegree < d.natDegree := Polynomial.natDegree_modByMonic_lt f hd hd1
  have hcomp : f.comp (Polynomial.X ^ e) =
      r.comp (Polynomial.X ^ e) +
        d.comp (Polynomial.X ^ e) * (f /ₘ d).comp (Polynomial.X ^ e) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div f d, Polynomial.add_comp, Polynomial.mul_comp]
  have hr_dvd : d.comp (Polynomial.X ^ e) ∣ r.comp (Polynomial.X ^ e) :=
    (dvd_add_left (dvd_mul_right _ _)).mp (hcomp ▸ hdvd)
  have hq_deg : (Polynomial.X ^ e : Polynomial ℤ).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_X_pow]; exact he.ne'
  have hr_comp_ne : r.comp (Polynomial.X ^ e) ≠ 0 := fun h0 ↦ by
    have hlc : (r.comp (Polynomial.X ^ e)).leadingCoeff = 0 := by
      rw [h0, Polynomial.leadingCoeff_zero]
    rw [Polynomial.leadingCoeff_comp hq_deg, (Polynomial.monic_X_pow e).leadingCoeff, one_pow,
      mul_one, Polynomial.leadingCoeff_eq_zero] at hlc
    exact hrem hlc
  have hle := Polynomial.natDegree_le_of_dvd hr_dvd hr_comp_ne
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow] at hle
  have := Nat.le_of_mul_le_mul_right hle he
  omega

/-- **Final Section 5 Corollary**: for $m \ge 2$ and any valid base-$m$ representation
$n = \sum_{j=0}^{s} a_j m^j$ ($0 \le a_j < m$),
$$P_m(n, q) \equiv \prod_{j=0}^{s} [a_j + 1]_q \pmod{[m]_q}$$
in $\mathbb{Z}[q]$. -/
theorem polyQInt_dvd_mryPolyReduced_sub_prod (m : ℕ) (hm : 2 ≤ m) {s : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j ≤ s, a j < m) :
    QAnalogue.polyQInt ℤ m ∣
      ((mryPolyReduced m hm (∑ j ∈ Finset.range (s + 1), a j * m ^ j)).map
          (Nat.castRingHom ℤ)) -
        ∏ j ∈ Finset.range (s + 1), QAnalogue.polyQInt ℤ (a j + 1) := by
  let n := ∑ j ∈ Finset.range (s + 1), a j * m ^ j
  let S := ∑ j ∈ Finset.range (s + 1), a j
  let qPoly : Polynomial ℤ := Polynomial.X ^ (m - 1)
  let b : ℕ → ℕ | 0 => 0 | j + 1 => a j
  have hb : ∀ j ≤ s + 1, b j < m := fun j hj ↦ by
    cases j with | zero => simp [b]; omega | succ j => exact ha j (Nat.le_of_succ_le_succ hj)
  have hsum_b : ∑ j ∈ Finset.range (s + 2), b j * m ^ j = m * n := by
    rw [Finset.sum_range_succ', pow_zero, show b 0 = 0 from rfl, zero_mul, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [b]; ring
  have hprod_b :
      Polynomial.X ^ (b 0) * ∏ j ∈ Finset.Icc 1 (s + 1), (Polynomial.X ^ (b j) *
        QAnalogue.qInt qPoly (b j + 1)) =
      Polynomial.X ^ S * (∏ j ∈ Finset.range (s + 1), QAnalogue.polyQInt ℤ (a j + 1)).comp
        qPoly := by
    rw [show b 0 = 0 from rfl, pow_zero, one_mul, prod_Icc_succ_eq_range, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ by simp only [b, qPoly, qInt_X_pow_eq_comp]
  have hd1 : QAnalogue.qInt qPoly m ∣ mryPoly m hm (m * n) -
      Polynomial.X ^ S * (∏ j ∈ Finset.range (s + 1), QAnalogue.polyQInt ℤ (a j + 1)).comp
        qPoly := by
    rw [← hsum_b, ← hprod_b]
    exact (dvd_mul_left _ _).trans (stepModPoly_dvd_mryPoly_sub_prod m hm (s := s + 1) hb)
  have hdigits : (Nat.digits m (m * n)).sum = S := by
    have h0 : (Nat.digits m (m * n)).sum = (Nat.digits m n).sum := by
      simpa using Nat.sum_digits_add_mul (by omega : 0 < m) n
    rw [h0]; exact sum_digits_sum_range hm s a ha
  rw [← X_pow_sum_digits_mul_mryPolyTilde m hm (m * n), mryPolyTilde_mul, hdigits,
    ← mul_sub, ← Polynomial.sub_comp, qInt_X_pow_eq_comp] at hd1
  have hcop : IsCoprime (Polynomial.X : Polynomial ℤ) ((QAnalogue.polyQInt ℤ m).comp qPoly) := by
    have heval0 : ((QAnalogue.polyQInt ℤ m).comp qPoly).eval 0 = 1 := by
      have hq0 : qPoly.eval 0 = 0 := by simp [qPoly, zero_pow (by omega : m - 1 ≠ 0)]
      rw [Polynomial.eval_comp, hq0, QAnalogue.eval_polyQInt,
        show m = (m - 1) + 1 by omega, QAnalogue.qInt_succ', zero_mul, add_zero]
    obtain ⟨R, hR⟩ : Polynomial.X ∣ (QAnalogue.polyQInt ℤ m).comp qPoly - 1 := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_zero_eq_eval_zero, heval0,
        AddMonoidAlgebra.coeff_one_zero, sub_self]
    exact ⟨-R, 1, by rw [eq_add_of_sub_eq' hR]; ring⟩
  have hdvd_comp := (IsCoprime.pow_left (m := S) hcop).symm.dvd_of_dvd_mul_left hd1
  have hd_ne1 : QAnalogue.polyQInt ℤ m ≠ 1 := fun h1 ↦ by
    have := congrArg Polynomial.natDegree h1
    rw [QAnalogue.natDegree_polyQInt ℤ (by omega), Polynomial.natDegree_one] at this; omega
  exact dvd_of_comp_X_pow_dvd (QAnalogue.monic_polyQInt ℤ (by omega)) hd_ne1
    (by omega : 0 < m - 1) hdvd_comp

/-- One-based index variant matching $n = a_1 + a_2 m + \cdots + a_k m^{k - 1}$:
for $m \ge 2$ and $0 \le a_j < m$ ($1 \le j \le k$),
$$P_m(n, q) \equiv \prod_{j=1}^{k} [a_j + 1]_q \pmod{[m]_q}.$$ -/
theorem polyQInt_dvd_mryPolyReduced_sub_prod_Icc (m : ℕ) (hm : 2 ≤ m) {k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j ∈ Finset.Icc 1 k, a j < m) :
    QAnalogue.polyQInt ℤ m ∣
      ((mryPolyReduced m hm (∑ j ∈ Finset.Icc 1 k, a j * m ^ (j - 1))).map
          (Nat.castRingHom ℤ)) -
        ∏ j ∈ Finset.Icc 1 k, QAnalogue.polyQInt ℤ (a j + 1) := by
  cases k with
  | zero => simp
  | succ s =>
    have hb : ∀ j ≤ s, a (j + 1) < m := fun j hj ↦
      ha (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [sum_Icc_succ_eq_range (fun j ↦ a j * m ^ (j - 1)) s,
      prod_Icc_succ_eq_range (fun j ↦ QAnalogue.polyQInt ℤ (a j + 1)) s]
    simpa only [Nat.add_sub_cancel] using polyQInt_dvd_mryPolyReduced_sub_prod m hm hb

/-! ### Concrete Non-Vacuity Computations -/

/-- Non-vacuity check: $b_2(6) \equiv 4 \pmod{2}$ ($m = 2$, $n = 6 = 0 + 1 \cdot 2 + 1 \cdot 4$).
-/
theorem mryPartTotal_two_six_modEq : mryPartTotal 2 le_rfl 6 ≡ 4 [MOD 2] := by
  let a : ℕ → ℕ | 0 => 0 | _ => 1
  have h := mryPartTotal_modEq_prod 2 le_rfl (k := 2) (a := a) fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide
  have hsum : ∑ j ∈ Finset.range 3, a j * 2 ^ j = 6 := by simp [Finset.sum_range_succ, a]
  have hprod : ∏ j ∈ Finset.Icc 1 2, (a j + 1) = 4 := by
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton]
    simp [a]
  rwa [hsum, hprod] at h

/-- Non-vacuity check on $M = (1, 2, 3, 2, \dots)$, $k = 2$, $n = 7 = 1 + 0 \cdot 2 + 1 \cdot 6$.
-/
theorem nonconst_charModPoly_example :
    let M : MarySeq :=
      { seq := fun | 0 => 1 | 1 => 2 | 2 => 3 | _ => 2
        zero_eq := rfl
        two_le := fun {i} hi ↦ by rcases i with _ | _ | _ | _ <;> simp_all }
    let a : ℕ → ℕ | 0 => 1 | 1 => 0 | _ => 1
    charModPoly M 2 ∣ maryPoly M (maryRepVal M a 2) -
      Polynomial.X ^ (a 0) * ∏ j ∈ Finset.Icc 1 2,
        (Polynomial.X ^ (a j) *
          QAnalogue.qInt (Polynomial.X ^ (M.seq j - 1) : Polynomial ℤ) (a j + 1)) := by
  intro M a
  refine charModPoly_dvd_maryPoly_sub_prod M (k := 2) fun j hj ↦ ?_
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide

/-- Non-vacuity check for `polyQInt_dvd_mryPolyReduced_sub_prod` at $m = 2$, $n = 3$. -/
theorem polyQInt_dvd_mryPolyReduced_two_three :
    QAnalogue.polyQInt ℤ 2 ∣
      ((mryPolyReduced 2 le_rfl 3).map (Nat.castRingHom ℤ)) -
        ∏ _ ∈ Finset.range 2, QAnalogue.polyQInt ℤ (1 + 1) := by
  let a : ℕ → ℕ := fun _ ↦ 1
  have hsum : ∑ j ∈ Finset.range 2, a j * 2 ^ j = 3 := by simp [a, Finset.sum_range_succ]
  simpa [a, hsum] using polyQInt_dvd_mryPolyReduced_sub_prod 2 le_rfl (s := 1) (a := a)
    fun _ _ ↦ by decide

/-- Non-vacuity check for `polyQInt_dvd_mryPolyReduced_sub_prod` at $m = 3$, $n = 4$. -/
theorem polyQInt_dvd_mryPolyReduced_three_four :
    QAnalogue.polyQInt ℤ 3 ∣
      ((mryPolyReduced 3 (by decide) 4).map (Nat.castRingHom ℤ)) -
        ∏ _ ∈ Finset.range 2, QAnalogue.polyQInt ℤ (1 + 1) := by
  let a : ℕ → ℕ := fun _ ↦ 1
  have hsum : ∑ j ∈ Finset.range 2, a j * 3 ^ j = 4 := by simp [a, Finset.sum_range_succ]
  simpa [a, hsum] using polyQInt_dvd_mryPolyReduced_sub_prod 3 (by decide) (s := 1) (a := a)
    fun _ _ ↦ by decide

end Papers.arxiv_2403_07477
