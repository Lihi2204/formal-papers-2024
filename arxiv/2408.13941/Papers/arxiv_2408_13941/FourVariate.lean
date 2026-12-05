module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyao Xiong, "Generalizations of wreath
   product identities via Garsia-Gessel bijections", arXiv:2408.13941 (v1),
   https://arxiv.org/abs/2408.13941. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13941.CompGenPoly
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Generalized $(r, a, p)$-Analogues and the Four-Variate Generating Function Identity

This module formalizes Definition 3.17 and Theorem 3.18 of Tingyao Xiong's paper on wreath product
identities under standard Lean axioms: the generalized $(r, a, p)$-integers `genQInt`, generalized
factorials `genQFactorial`, generalized $p$-exponential series `genQExp`, the four-variate
generating function identity over any positive-dominant ordering (`four_variate_identity_field` and
`four_variate_identity`), and its $r = 1$ Garsia--Gessel specialization
(`four_variate_identity_one`).

## Main declarations

* `genQInt`, `genQFactorial`, `genQFactorial_eq_prod_mul_qFactorial`, `genQExp`.
* `fourVariateLHS`, `fourVariateRHS`, `four_variate_identity_field`, `four_variate_identity`,
  `four_variate_identity_one`.

## Source correspondence

- `main.tex` (Section 3, lines 584--602):
  - `\label{general multinomial}`: `genQInt`, `genQFactorial`, `genQExp`.
  - `\label{four variate identity}`: `four_variate_identity_field`,
    `four_variate_identity`, `four_variate_identity_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_13941
/-! ### Generalized $(r, a, p)$-analogues and the four-variate generating function identity -/

/-- The generalized $(r, a, p)$-integer $[n]_{r, a, p} = \left(1 + \sum_{j = 1}^{r - 1}
a^j p^{j + n - 1}\right) [n]_p$ (`0` when `n = 0`) in a commutative ring `A`. -/
def genQInt {A : Type*} [CommRing A] (r : ℕ) (a p : A) : ℕ → A
  | 0 => 0
  | m + 1 => (1 + ∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m)) * QAnalogue.qInt p (m + 1)

@[simp, grind =]
lemma genQInt_zero {A : Type*} [CommRing A] (r : ℕ) (a p : A) : genQInt r a p 0 = 0 := rfl

@[simp, grind =]
lemma genQInt_succ {A : Type*} [CommRing A] (r : ℕ) (a p : A) (m : ℕ) :
    genQInt r a p (m + 1) =
      (1 + ∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + m)) * QAnalogue.qInt p (m + 1) := rfl

@[simp, grind =]
lemma genQInt_one_left {A : Type*} [CommRing A] (a p : A) (n : ℕ) :
    genQInt 1 a p n = QAnalogue.qInt p n := by cases n <;> simp

/-- Ring homomorphisms commute with `genQInt`. -/
lemma map_genQInt {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (r : ℕ) (a p : A)
    (n : ℕ) : f (genQInt r a p n) = genQInt r (f a) (f p) n := by
  cases n with | zero => simp | succ m => simp [QAnalogue.map_qInt]

/-- The generalized $(r, a, p)$-factorial $[n]_{r, a, p}! = \prod_{k = 1}^n [k]_{r, a, p}$
in a commutative ring `A`. -/
def genQFactorial {A : Type*} [CommRing A] (r : ℕ) (a p : A) : ℕ → A
  | 0 => 1
  | n + 1 => genQFactorial r a p n * genQInt r a p (n + 1)

@[simp, grind =]
lemma genQFactorial_zero {A : Type*} [CommRing A] (r : ℕ) (a p : A) :
    genQFactorial r a p 0 = 1 := rfl

@[simp, grind =]
lemma genQFactorial_succ {A : Type*} [CommRing A] (r : ℕ) (a p : A) (n : ℕ) :
    genQFactorial r a p (n + 1) = genQFactorial r a p n * genQInt r a p (n + 1) := rfl

@[simp, grind =]
lemma genQFactorial_one_left {A : Type*} [CommRing A] (a p : A) (n : ℕ) :
    genQFactorial 1 a p n = QAnalogue.qFactorial p n := by
  induction n with | zero => rfl | succ m ih => simp [ih, QAnalogue.qFactorial_succ]

/-- Ring homomorphisms commute with `genQFactorial`. -/
lemma map_genQFactorial {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (r : ℕ) (a p : A)
    (n : ℕ) : f (genQFactorial r a p n) = genQFactorial r (f a) (f p) n := by
  induction n with
  | zero => simp
  | succ m ih => rw [genQFactorial_succ, genQFactorial_succ, map_mul, ih, map_genQInt]

/-- Factorization $[n]_{r, a, p}! = \left(\prod_{i = 0}^{n - 1} \left(1 + \sum_{j = 1}^{r - 1}
a^j p^{j + i}\right)\right) [n]_p!$. -/
theorem genQFactorial_eq_prod_mul_qFactorial {A : Type*} [CommRing A] (r : ℕ) (a p : A)
    (n : ℕ) :
    genQFactorial r a p n =
      (∏ i ∈ Finset.range n, (1 + ∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + i))) *
        QAnalogue.qFactorial p n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [genQFactorial_succ, genQInt_succ, QAnalogue.qFactorial_succ, Finset.prod_range_succ, ih]
    ring

/-- Scaled generalized $(r, a, p)$-exponential series
$e[c u]_{r, a, p} = \sum_{n \ge 0} \frac{c^n u^n}{[n]_{r, a, p}!}$ in `PowerSeries K`. -/
noncomputable def qScaledGenQExp {K : Type*} [Field K] (r : ℕ) (a p c : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ c ^ n / genQFactorial r a p n

@[simp, grind =]
theorem coeff_qScaledGenQExp {K : Type*} [Field K] (r : ℕ) (a p c : K) (n : ℕ) :
    PowerSeries.coeff n (qScaledGenQExp r a p c) = c ^ n / genQFactorial r a p n :=
  PowerSeries.coeff_mk n _

/-- The generalized $(r, a, p)$-exponential series
$e[u]_{r, a, p} = \sum_{n \ge 0} \frac{u^n}{[n]_{r, a, p}!}$ in `PowerSeries K`. -/
noncomputable def genQExp {K : Type*} [Field K] (r : ℕ) (a p : K) : PowerSeries K :=
  qScaledGenQExp r a p 1

@[simp, grind =]
theorem coeff_genQExp {K : Type*} [Field K] (r : ℕ) (a p : K) (n : ℕ) :
    PowerSeries.coeff n (genQExp r a p) = (genQFactorial r a p n)⁻¹ := by simp [genQExp]

@[simp, grind =]
theorem genQExp_one_left {K : Type*} [Field K] (a p : K) :
    genQExp 1 a p = PowerSeries.mk fun n ↦ (QAnalogue.qFactorial p n)⁻¹ := by ext n; simp

/-- The $k$-th product summand $\left(\prod_{j = 0}^{k - 1} e[q^j u]_p\right) e[q^k u]_{r, a, p}$
on the right-hand side of the four-variate generating function identity. -/
noncomputable def fourVariateSummand {K : Type*} [Field K] (r : ℕ) (a p q : K) (k : ℕ) :
    PowerSeries K :=
  (∏ j ∈ Finset.range k, qScaledGenQExp 1 1 p (q ^ j)) * qScaledGenQExp r a p (q ^ k)

private def lastCasesFin {k n : ℕ} (d : Fin (n + 1))
    (f : Fin (k + 1) → Fin (n + 1)) (i : Fin (k + 2)) : Fin (n + 1) :=
  Fin.lastCases (motive := fun _ ↦ Fin (n + 1)) d f i

@[simp]
private lemma lastCasesFin_last {k n : ℕ} (d : Fin (n + 1)) (f : Fin (k + 1) → Fin (n + 1)) :
    lastCasesFin d f (Fin.last (k + 1)) = d := Fin.lastCases_last

@[simp]
private lemma lastCasesFin_castSucc {k n : ℕ} (d : Fin (n + 1)) (f : Fin (k + 1) → Fin (n + 1))
    (s : Fin (k + 1)) :
    lastCasesFin d f s.castSucc = f s := Fin.lastCases_castSucc s

private def compSplitLastEquiv (k n : ℕ) :
    {ns : Fin (k + 2) → Fin (n + 1) // ∑ s : Fin (k + 2), (ns s).val = n} ≃
      {p : Fin (n + 1) × (Fin (k + 1) → Fin (n + 1)) //
        ∑ s : Fin (k + 1), (p.2 s).val = n - p.1.val} where
  toFun ns :=
    let d := ns.1 (Fin.last (k + 1))
    have hsum : (∑ s : Fin (k + 1), (ns.1 s.castSucc).val) + d.val = n := by
      simpa [d] using (Fin.sum_univ_castSucc (fun i : Fin (k + 2) ↦ (ns.1 i).val)).symm.trans ns.2
    ⟨(d, fun s : Fin (k + 1) ↦ ns.1 s.castSucc), by simp; omega⟩
  invFun p :=
    ⟨lastCasesFin p.1.1 p.1.2, by
      rw [Fin.sum_univ_castSucc]; simp only [lastCasesFin_last, lastCasesFin_castSucc]
      have := p.2; have := p.1.1.isLt; omega⟩
  left_inv ns := by
    apply Subtype.ext; ext i
    cases i using Fin.lastCases with
    | last => simp
    | cast s => simp
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · simp
    · funext s; simp

private lemma sum_antidiagonal_range {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ × ℕ → M) :
    ∑ p ∈ Finset.antidiagonal n, g p = ∑ i ∈ Finset.range (n + 1), g (i, n - i) := by
  symm; refine Finset.sum_bij (fun i _ ↦ (i, n - i))
    (fun i hi ↦ Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hi))))
    (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)
    (fun p hp ↦ ⟨p.1, Finset.mem_range.mpr (by have := Finset.mem_antidiagonal.mp hp; omega),
      Prod.ext rfl (by have := Finset.mem_antidiagonal.mp hp; omega)⟩)
    (fun _ _ ↦ rfl)

private theorem coeff_fourVariateSummand_scale {K : Type*} [Field K] (r : ℕ) (a p q c : K)
    (k m : ℕ) :
    PowerSeries.coeff m
      ((∏ j ∈ Finset.range k, qScaledGenQExp 1 1 p (c * q ^ j)) *
        qScaledGenQExp r a p (c * q ^ k)) =
      c ^ m * PowerSeries.coeff m (fourVariateSummand r a p q k) := by
  induction k generalizing c m with
  | zero => simp [fourVariateSummand, div_eq_mul_inv]
  | succ k' ihk =>
    rw [Finset.prod_range_succ', mul_comm _ (qScaledGenQExp 1 1 p (c * q ^ 0)), mul_assoc,
      PowerSeries.coeff_mul, fourVariateSummand, Finset.prod_range_succ',
      mul_comm _ (qScaledGenQExp 1 1 p (q ^ 0)), mul_assoc, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hshift :
        (∏ j ∈ Finset.range k', qScaledGenQExp 1 1 p (c * q ^ (j + 1))) *
          qScaledGenQExp r a p (c * q ^ (k' + 1)) =
        (∏ j ∈ Finset.range k', qScaledGenQExp 1 1 p ((c * q) * q ^ j)) *
          qScaledGenQExp r a p ((c * q) * q ^ k') := by
      simp only [pow_succ', ← mul_assoc]
    have hshift1 :
        (∏ j ∈ Finset.range k', qScaledGenQExp 1 1 p (q ^ (j + 1))) *
          qScaledGenQExp r a p (q ^ (k' + 1)) =
        (∏ j ∈ Finset.range k', qScaledGenQExp 1 1 p (q * q ^ j)) *
          qScaledGenQExp r a p (q * q ^ k') := by
      simp only [pow_succ']
    rw [hshift, hshift1, ihk (c * q) ab.2, ihk q ab.2, coeff_qScaledGenQExp, coeff_qScaledGenQExp,
      pow_zero, mul_one, mul_pow, ← Finset.mem_antidiagonal.mp hab, pow_add]; ring

private lemma sum_subtype_univ {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : α → M) :
    (∑ x : {x : α // p x}, f x.1) = ∑ x ∈ Finset.univ.filter p, f x := by
  refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Explicit Cauchy-product expansion of the $u^n$-coefficient of `fourVariateSummand r a p q k`. -/
theorem coeff_fourVariateSummand {K : Type*} [Field K] (r : ℕ) (a p q : K) (k n : ℕ) :
    PowerSeries.coeff n (fourVariateSummand r a p q k) =
      ∑ ns : {ns : Fin (k + 1) → Fin (n + 1) // ∑ s : Fin (k + 1), (ns s).val = n},
        q ^ (k * n - ∑ s : Fin (k + 1), s.val * (ns.1 s).val) /
          (genQFactorial r a p (ns.1 0).val *
            ∏ s : Fin k, QAnalogue.qFactorial p (ns.1 s.succ).val) := by
  induction k generalizing n with
  | zero =>
    simp only [fourVariateSummand, Finset.range_zero, Finset.prod_empty, one_mul, pow_zero,
      coeff_qScaledGenQExp, one_pow, zero_mul, Nat.zero_sub]
    let ns₀ : {ns : Fin (0 + 1) → Fin (n + 1) // ∑ s : Fin (0 + 1), (ns s).val = n} :=
      ⟨fun _ ↦ ⟨n, Nat.lt_succ_self n⟩, by simp⟩
    have huniv :
        (Finset.univ :
          Finset {ns : Fin (0 + 1) → Fin (n + 1) // ∑ s : Fin (0 + 1), (ns s).val = n}) =
        {ns₀} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext; funext i; fin_cases i; apply Fin.ext
      exact (Fin.sum_univ_one _).symm.trans x.2
    rw [huniv, Finset.sum_singleton]; simp [ns₀]
  | succ k ih =>
    have hprod :
        fourVariateSummand r a p q (k + 1) =
          qScaledGenQExp 1 1 p 1 *
            ((∏ j ∈ Finset.range k, qScaledGenQExp 1 1 p (q * q ^ j)) *
              qScaledGenQExp r a p (q * q ^ k)) := by
      simp only [fourVariateSummand, Finset.prod_range_succ', pow_zero, pow_succ',
        mul_comm _ (qScaledGenQExp 1 1 p 1), mul_assoc]
    rw [hprod, PowerSeries.coeff_mul, sum_antidiagonal_range,
      Finset.sum_range (fun d : ℕ ↦
        PowerSeries.coeff d (qScaledGenQExp 1 1 p 1) *
          PowerSeries.coeff (n - d)
            ((∏ j ∈ Finset.range k, qScaledGenQExp 1 1 p (q * q ^ j)) *
              qScaledGenQExp r a p (q * q ^ k)))]
    simp only [coeff_qScaledGenQExp, one_pow, genQFactorial_one_left,
      coeff_fourVariateSummand_scale, ih]
    symm
    rw [← Equiv.sum_comp (compSplitLastEquiv k n).symm]
    dsimp [compSplitLastEquiv]
    rw [sum_subtype_univ
        (fun pr : Fin (n + 1) × (Fin (k + 1) → Fin (n + 1)) ↦
          ∑ s : Fin (k + 1), (pr.2 s).val = n - pr.1.val)
        (fun pr ↦ q ^ ((k + 1) * n - ∑ s : Fin (k + 2), s.val * (lastCasesFin pr.1 pr.2 s).val) /
          (genQFactorial r a p (lastCasesFin pr.1 pr.2 0).val *
            ∏ s : Fin (k + 1), QAnalogue.qFactorial p (lastCasesFin pr.1 pr.2 s.succ).val)),
      Finset.sum_filter, Fintype.sum_prod_type]
    symm
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun ns' _ s ↦ (⟨(ns'.1 s).val, by have := (ns'.1 s).isLt; omega⟩ : Fin (n + 1)))
      ?_ ?_ ?_ ?_
    · intro ns' _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ns'.2⟩
    · intro ns₁ _ ns₂ _ h
      apply Subtype.ext; funext s; apply Fin.ext
      exact congrArg (Fin.val : Fin (n + 1) → ℕ) (congrFun h s)
    · intro ns' hns'
      have hsum' := (Finset.mem_filter.mp hns').2
      refine ⟨⟨fun s ↦ ⟨(ns' s).val,
        Nat.lt_succ_of_le ((Finset.single_le_sum
          (f := fun i : Fin (k + 1) ↦ (ns' i).val)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans_eq hsum')⟩, hsum'⟩,
        Finset.mem_univ _, by funext s; apply Fin.ext; rfl⟩
    · intro ns' _
      dsimp only
      have h0 :
          (lastCasesFin d
            (fun s : Fin (k + 1) ↦ (⟨(ns'.1 s).val, by have := (ns'.1 s).isLt; omega⟩ :
              Fin (n + 1))) 0).val = (ns'.1 0).val := by
        rw [← Fin.castSucc_zero, lastCasesFin_castSucc]
      have hprod_fact :
          (∏ s : Fin (k + 1), QAnalogue.qFactorial p
            (lastCasesFin d
              (fun s : Fin (k + 1) ↦ (⟨(ns'.1 s).val, by have := (ns'.1 s).isLt; omega⟩ :
                Fin (n + 1))) s.succ).val) =
          (∏ s : Fin k, QAnalogue.qFactorial p (ns'.1 s.succ).val) *
            QAnalogue.qFactorial p d.val := by
        rw [Fin.prod_univ_castSucc]; congr 1
        · refine Finset.prod_congr rfl fun s _ ↦ ?_
          have hsucc : s.castSucc.succ = s.succ.castSucc := rfl
          rw [hsucc, lastCasesFin_castSucc]
        · have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [hlast, lastCasesFin_last]
      have hexp_eq :
          (n - d.val) + (k * (n - d.val) - ∑ s : Fin (k + 1), s.val * (ns'.1 s).val) =
            (k + 1) * n - ∑ s : Fin (k + 2), s.val *
              (lastCasesFin d
                (fun s : Fin (k + 1) ↦ (⟨(ns'.1 s).val, by have := (ns'.1 s).isLt; omega⟩ :
                  Fin (n + 1))) s).val := by
        conv_rhs =>
          rw [Fin.sum_univ_castSucc]
          simp only [lastCasesFin_castSucc, lastCasesFin_last, Fin.val_castSucc, Fin.val_last]
        have hsum_eq : ∑ s : Fin (k + 1), (ns'.1 s).val = n - d.val := ns'.2
        have hsum_le : ∑ s : Fin (k + 1), s.val * (ns'.1 s).val ≤
            k * ∑ s : Fin (k + 1), (ns'.1 s).val := by
          calc
            ∑ s : Fin (k + 1), s.val * (ns'.1 s).val
                ≤ ∑ s : Fin (k + 1), k * (ns'.1 s).val :=
                  Finset.sum_le_sum fun s _ ↦ Nat.mul_le_mul_right _ (Nat.le_of_lt_succ s.isLt)
            _ = k * ∑ s : Fin (k + 1), (ns'.1 s).val := (Finset.mul_sum _ _ _).symm
        rw [hsum_eq] at hsum_le
        have hd_le : d.val ≤ n := Nat.le_of_lt_succ d.isLt
        have hmul1 : (k + 1) * n = k * n + n := Nat.succ_mul k n
        have hmul2 : k * (n - d.val) + k * d.val = k * n := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hd_le]
        have hmul3 : (k + 1) * d.val = k * d.val + d.val := Nat.succ_mul k d.val
        omega
      rw [h0, hprod_fact, ← hexp_eq, pow_add]; ring

private def seqBoundedEquivSigmaComp (r n k : ℕ) :
    {f : ColoredSeq r n // f.maxVal ≤ k} ≃
      Σ ns : {ns : Fin (k + 1) → Fin (n + 1) // ∑ s : Fin (k + 1), (ns s).val = n},
        {f : ColoredSeq r n //
          f ∈ seqOfComp r n (List.ofFn fun s : Fin (k + 1) ↦ (ns.1 s).val)} where
  toFun f :=
    let ns : Fin (k + 1) → Fin (n + 1) := fun s ↦
      ⟨f.1.valCount s.val,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩
    have hsum : ∑ s : Fin (k + 1), (ns s).val = n := by
      change ∑ s : Fin (k + 1), f.1.valCount s.val = n
      rw [← Finset.sum_range (fun s : ℕ ↦ f.1.valCount s), ColoredSeq.sum_range_valCount]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ (f.1 i).val < k + 1) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Nat.lt_succ_of_le (ColoredSeq.maxVal_le_iff.mp f.2 i)
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    have hsum_list : (List.ofFn fun s : Fin (k + 1) ↦ (ns s).val).sum = n := by
      rw [List.sum_ofFn]; exact hsum
    ⟨⟨ns, hsum⟩, ⟨f.1, (mem_seqOfComp_iff_of_sum_eq hsum_list f.1).mpr fun j ↦
      (List.getElem_ofFn (f := fun s : Fin (k + 1) ↦ (ns s).val) (i := j.val)
        (h := j.isLt)).symm⟩⟩
  invFun p :=
    ⟨p.2.1, ColoredSeq.maxVal_le_iff.mpr fun i ↦ by
      have hlt := val_lt_length_of_mem_seqOfComp p.2.2 i
      simp only [List.length_ofFn] at hlt; omega⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨⟨ns, hsum⟩, ⟨f, hf⟩⟩
    have hsum_list : (List.ofFn fun s : Fin (k + 1) ↦ (ns s).val).sum = n := by
      rw [List.sum_ofFn]; exact hsum
    have hns_eq :
        (fun s : Fin (k + 1) ↦
          (⟨f.valCount s.val,
            Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩ :
            Fin (n + 1))) = ns := by
      funext s; apply Fin.ext
      have hmem := (mem_seqOfComp_iff_of_sum_eq hsum_list f).mp hf
        ⟨s.val, by simp [Nat.lt_succ_iff.mp s.isLt]⟩
      rw [Fin.getElem_fin, List.getElem_ofFn] at hmem; exact hmem
    subst hns_eq; rfl

private theorem sum_mul_valCount_eq_weight {r n k : ℕ} {f : ColoredSeq r n} (hf : f.maxVal ≤ k) :
    ∑ s : Fin (k + 1), s.val * f.valCount s.val = f.weight := by
  have h1 : ∀ s : Fin (k + 1), s.val * f.valCount s.val =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (f i).val = s.val), (f i).val := fun s ↦ by
    rw [ColoredSeq.valCount_def, Finset.sum_congr rfl fun _ hi ↦ (Finset.mem_filter.mp hi).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  simp_rw [h1]; rw [← Finset.sum_biUnion]
  · congr 1; ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    exact ⟨⟨(f i).val, Nat.lt_succ_of_le (ColoredSeq.maxVal_le_iff.mp hf i)⟩, rfl⟩
  · intro s₁ _ s₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro _ hi₁ hi₂
    exact hne (Fin.ext ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2))

/-- Sequence-sum formula for `PowerSeries.coeff n (fourVariateSummand r a p q k)` obtained from
`compGenPoly_eq_prod_mul_qMultinomial`. -/
theorem coeff_fourVariateSummand_eq_sum_seq {K : Type*} [Field K] {r : ℕ} [NeZero r]
    (O : ∀ n : ℕ, LinearOrder (ColoredEntry r n)) (hO : ∀ n : ℕ, IsPositiveDominant (O n))
    {a p q : K} (k n : ℕ)
    (hp : QAnalogue.qFactorial p n ≠ 0) (hgen : genQFactorial r a p n ≠ 0) :
    PowerSeries.coeff n (fourVariateSummand r a p q k) =
      (∑ f : {f : ColoredSeq r n // f.maxVal ≤ k},
        q ^ (k * n - f.1.weight) * p ^ seqInv (O n) f.1 * a ^ f.1.colWeight) /
        genQFactorial r a p n := by
  rw [coeff_fourVariateSummand]
  symm
  rw [← Equiv.sum_comp (seqBoundedEquivSigmaComp r n k).symm, Fintype.sum_sigma]
  dsimp [seqBoundedEquivSigmaComp]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  symm
  refine Finset.sum_congr rfl fun ns _ ↦ ?_
  rw [← Finset.sum_mul]
  conv_rhs => rw [← div_eq_mul_inv]
  let nsList : CompList n :=
    ⟨List.ofFn (fun s : Fin (k + 1) ↦ (ns.1 s).val), by rw [List.sum_ofFn]; exact ns.2⟩
  have hpoly :
      (∑ f : {f : ColoredSeq r n // f ∈ seqOfComp r n nsList.1},
        q ^ (k * n - f.1.weight) * p ^ seqInv (O n) f.1 * a ^ f.1.colWeight) =
      q ^ (k * n - ∑ s : Fin (k + 1), s.val * (ns.1 s).val) *
        MvPolynomial.eval ![p, a] (compGenPoly K (O n) nsList) := by
    rw [compGenPoly_def, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hwt : ∑ s : Fin (k + 1), s.val * (ns.1 s).val = f.1.weight := by
      have hmax : f.1.maxVal ≤ k := ColoredSeq.maxVal_le_iff.mpr fun i ↦ by
        have hlt := val_lt_length_of_mem_seqOfComp f.2 i
        simp only [nsList, List.length_ofFn] at hlt; omega
      rw [← sum_mul_valCount_eq_weight hmax]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcnt := (mem_seqOfComp_iff_of_sum_eq nsList.2 f.1).mp f.2
        ⟨s.val, by simp [nsList, Nat.lt_succ_iff.mp s.isLt]⟩
      simp only [nsList, Fin.getElem_fin, List.getElem_ofFn] at hcnt; rw [hcnt]
    rw [hwt]; simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  rw [hpoly, compGenPoly_eq_prod_mul_qMultinomial K (hO n) nsList]
  simp only [map_mul, map_prod, map_add, map_one, map_sum, map_pow, map_qMultinomial,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hhead : nsList.1.headD 0 = (ns.1 0).val := by simp [nsList]
  have hmap_prod :
      (nsList.1.map (QAnalogue.qFactorial p)).prod =
        QAnalogue.qFactorial p (ns.1 0).val *
          ∏ s : Fin k, QAnalogue.qFactorial p (ns.1 s.succ).val := by
    simp only [nsList, List.map_ofFn, List.prod_ofFn]; exact Fin.prod_univ_succ _
  have hqm := qMultinomial_mul_prod_qFactorial p nsList.1
  rw [nsList.2, hmap_prod] at hqm
  have hsplit_prod := Finset.prod_range_mul_prod_Ico
    (fun i ↦ 1 + ∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + i))
    (Nat.le_of_lt_succ (ns.1 0).isLt)
  have hgen_n := genQFactorial_eq_prod_mul_qFactorial r a p n
  rw [hhead, genQFactorial_eq_prod_mul_qFactorial r a p (ns.1 0).val]
  have hmult_ne :
      QAnalogue.qFactorial p (ns.1 0).val *
        ∏ s : Fin k, QAnalogue.qFactorial p (ns.1 s.succ).val ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hqm; exact hp hqm.symm
  have hprod0_ne :
      (∏ i ∈ Finset.range (ns.1 0).val, (1 + ∑ j ∈ Finset.Ico 1 r, a ^ j * p ^ (j + i))) ≠ 0 :=
    fun h0 ↦ by rw [← hsplit_prod, h0, zero_mul, zero_mul] at hgen_n; exact hgen hgen_n
  rw [← div_eq_mul_inv, mul_assoc _ (QAnalogue.qFactorial p _),
    div_eq_div_iff (mul_ne_zero hprod0_ne hmult_ne) hgen, hgen_n, ← hsplit_prod, ← hqm]; ring

/-- Univariate denominator polynomial $\prod_{i = 0}^{m - 1} (1 - t q^i)$ in `PowerSeries K`
(`t = PowerSeries.X`). -/
noncomputable def uniProdOneSub (K : Type*) [CommRing K] (q : K) (m : ℕ) : PowerSeries K :=
  ∏ i ∈ Finset.range m, (1 - PowerSeries.X * PowerSeries.C (q ^ i))

private lemma one_sub_X_mul_C_mul_geom {K : Type*} [CommRing K] (x : K) :
    (1 - PowerSeries.X * PowerSeries.C x) * PowerSeries.mk (fun d ↦ x ^ d) = 1 := by
  ext d; cases d with
  | zero => simp
  | succ d' =>
    rw [sub_mul, one_mul, map_sub, mul_assoc PowerSeries.X, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul]; simp [pow_succ']

/-- Invertibility of `uniProdOneSub K q m` in `PowerSeries K`. -/
theorem isUnit_uniProdOneSub (K : Type*) [CommRing K] (q : K) (m : ℕ) :
    IsUnit (uniProdOneSub K q m) := by
  induction m with
  | zero => simp [uniProdOneSub]
  | succ m ih =>
    rw [uniProdOneSub, Finset.prod_range_succ]
    exact ih.mul (isUnit_iff_exists_inv.mpr
      ⟨PowerSeries.mk fun d ↦ (q ^ m) ^ d, one_sub_X_mul_C_mul_geom (q ^ m)⟩)

/-- Left-hand side of the four-variate generating function identity as a bivariate
power series in `MvPowerSeries (Fin 2) K` (`X 0 = t`, `X 1 = u`). -/
noncomputable def fourVariateLHS {K : Type*} [Field K] {r : ℕ} [NeZero r]
    (O : ∀ n : ℕ, LinearOrder (ColoredEntry r n)) (q p a : K) : MvPowerSeries (Fin 2) K :=
  fun s ↦
    (∑ γ : ColoredPerm r (s 1),
      p ^ len (O (s 1)) γ * a ^ γ.colWeight * q ^ maj (O (s 1)) γ *
        PowerSeries.coeff (s 0)
          ((PowerSeries.X : PowerSeries K) ^ des (O (s 1)) γ *
            (isUnit_uniProdOneSub K q (s 1 + 1)).unit⁻¹.val)) /
      genQFactorial r a p (s 1)

/-- Right-hand side $\sum_{k \ge 0} t^k \left(\prod_{j = 0}^{k - 1} e[q^j u]_p\right)
e[q^k u]_{r, a, p}$ of the four-variate generating function identity in `MvPowerSeries (Fin 2) K`
(`X 0 = t`, `X 1 = u`). -/
noncomputable def fourVariateRHS {K : Type*} [Field K] (r : ℕ) (a p q : K) :
    MvPowerSeries (Fin 2) K :=
  fun s ↦ PowerSeries.coeff (s 1) (fourVariateSummand r a p q (s 0))

private noncomputable def uniFiberSeries {K : Type*} [CommRing K] {r n : ℕ}
    (O : LinearOrder (ColoredEntry r n)) (q : K) (γ : ColoredPerm r n) : PowerSeries K :=
  PowerSeries.mk fun m ↦
    ∑ f ∈ Finset.univ.filter (fun f : {f : ColoredSeq r n // f.maxVal ≤ m} ↦
        toColoredPerm O f.1 = γ ∧ f.1.maxVal = m),
      q ^ (n * f.1.maxVal - f.1.weight)

private lemma coeff_fiberSeries_prod_eq_zero_of_lt (K : Type*) [CommRing K] {r n : ℕ}
    {O : LinearOrder (ColoredEntry r n)} (γ : ColoredPerm r n) (i m w : ℕ)
    (hlt : (n + i) * m < w) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 w)
      (fiberSeries K O γ *
        ∏ j ∈ Finset.range i,
          (1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) * MvPowerSeries.X 1 ^ j)) = 0 := by
  induction i generalizing m w with
  | zero =>
    have hs0 : (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) w) 0 = m := by simp
    have hs1 : (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) w) 1 = w := by simp
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, coeff_fiberSeries, hs1]
    have hemp :
        (Finset.univ.filter fun f :
            {f : ColoredSeq r n // f.maxVal ≤ (Finsupp.single (0 : Fin 2) m +
              Finsupp.single (1 : Fin 2) w) 0} ↦
          toColoredPerm O f.1 = γ ∧
            f.1.maxVal = (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) w) 0 ∧
            n * f.1.maxVal - f.1.weight = w) = ∅ := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨_, hm, hw⟩
      have hwt := f.1.weight_le_mul_maxVal
      have hnm :
          n * (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) w) 0 = n * m :=
        congrArg (n * ·) hs0
      rw [hm] at hwt hw; simp only [Nat.add_zero] at hlt; omega
    rw [Finset.card_eq_zero.mpr hemp, Nat.cast_zero]
  | succ i ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, mul_sub, mul_one, map_sub]
    have h1 : MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 w)
        (fiberSeries K O γ * ∏ j ∈ Finset.range i,
          (1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) * MvPowerSeries.X 1 ^ j)) = 0 :=
      ih m w (by nlinarith)
    have hmon :
        (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) * MvPowerSeries.X 1 ^ i =
          MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 i) 1 := by
      rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_pow,
        MvPowerSeries.monomial_mul_monomial, one_pow, one_mul, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    rw [h1, zero_sub, neg_eq_zero, hmon, mul_comm, MvPowerSeries.coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul]
      have hm1 : 1 ≤ m := by simpa using hle (0 : Fin 2)
      have hiw : i ≤ w := by simpa using hle (1 : Fin 2)
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le hiw
      have heq : Finsupp.single (0 : Fin 2) (m' + 1) + Finsupp.single 1 (i + w') -
          (Finsupp.single 0 1 + Finsupp.single 1 i) =
          Finsupp.single 0 m' + Finsupp.single 1 w' := by
        ext j; fin_cases j <;> simp
      rw [heq]; exact ih m' w' (by nlinarith)
    · rfl

private theorem uniFiberSeries_mul_uniProdOneSub {K : Type*} [CommRing K] {r n : ℕ} [NeZero r]
    {O : LinearOrder (ColoredEntry r n)} (hO : IsPositiveDominant O)
    (q : K) (γ : ColoredPerm r n) :
    uniFiberSeries O q γ * uniProdOneSub K q n =
      PowerSeries.C (q ^ maj O γ) * PowerSeries.X ^ des O γ := by
  have hstep : ∀ (i : ℕ) (m : ℕ),
      PowerSeries.coeff m (uniFiberSeries O q γ * uniProdOneSub K q i) =
        ∑ w ∈ Finset.range ((n + i) * m + 1),
          MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 w)
            (fiberSeries K O γ *
              ∏ j ∈ Finset.range i,
                (1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) * MvPowerSeries.X 1 ^ j)) *
            q ^ w := by
    intro i; induction i with
    | zero =>
      intro m
      simp only [uniProdOneSub, Finset.range_zero, Finset.prod_empty, mul_one, add_zero,
        uniFiberSeries, PowerSeries.coeff_mk, coeff_fiberSeries]
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun f : {f : ColoredSeq r n // f.maxVal ≤ m} ↦
          toColoredPerm O f.1 = γ ∧ f.1.maxVal = m))
        (t := Finset.range (n * m + 1))
        (g := fun f : {f : ColoredSeq r n // f.maxVal ≤ m} ↦ n * f.1.maxVal - f.1.weight)
        (fun f hf ↦ Finset.mem_range.mpr (by
          have hwt := f.1.weight_le_mul_maxVal
          have hm : f.1.maxVal = m := (Finset.mem_filter.mp hf).2.2
          rw [hm] at hwt ⊢; omega))
        (fun f : {f : ColoredSeq r n // f.maxVal ≤ m} ↦ q ^ (n * f.1.maxVal - f.1.weight))]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hs0 : (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) w) 0 = m := by simp
      have hs1 : (Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) w) 1 = w := by simp
      rw [hs1, Finset.sum_congr rfl (fun _ hf ↦ by rw [(Finset.mem_filter.mp hf).2]),
        Finset.sum_const, nsmul_eq_mul]
      congr 1; refine congrArg (fun k : ℕ ↦ (k : K)) ?_
      refine Finset.card_bij (fun f _ ↦ (⟨f.1, by have := f.2; omega⟩ :
          {f : ColoredSeq r n // f.maxVal ≤ (Finsupp.single (0 : Fin 2) m +
            Finsupp.single (1 : Fin 2) w) 0})) ?_ ?_ ?_
      · intro f hf; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs0] at hf ⊢; tauto
      · intro f₁ _ f₂ _ h
        exact Subtype.ext (congrArg (fun x :
          {f : ColoredSeq r n // f.maxVal ≤ (Finsupp.single (0 : Fin 2) m +
            Finsupp.single (1 : Fin 2) w) 0} ↦ x.1) h)
      · intro f hf; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs0] at hf ⊢
        exact ⟨⟨f.1, by have := f.2; omega⟩, by tauto, Subtype.ext rfl⟩
    | succ i ih =>
      intro m
      rw [uniProdOneSub, Finset.prod_range_succ, ← mul_assoc, ← uniProdOneSub,
        Finset.prod_range_succ, ← mul_assoc]
      rcases m with _ | m'
      · have h0 := ih 0
        have hmul0 :
            PowerSeries.coeff 0
              (uniFiberSeries O q γ * uniProdOneSub K q i *
                (1 - PowerSeries.X * PowerSeries.C (q ^ i))) =
            PowerSeries.coeff 0 (uniFiberSeries O q γ * uniProdOneSub K q i) := by
          rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm _ PowerSeries.X,
            mul_assoc PowerSeries.X, PowerSeries.coeff_zero_X_mul, sub_zero]
        rw [hmul0, h0]
        simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
        rw [mul_sub, mul_one, map_sub]
        have hx0 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 0)
            ((fiberSeries K O γ * ∏ j ∈ Finset.range i,
              (1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) * MvPowerSeries.X 1 ^ j)) *
              (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ i)) = 0 := by
          have hmon :
              (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) * MvPowerSeries.X 1 ^ i =
                MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 i) 1 := by
            rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_pow,
              MvPowerSeries.monomial_mul_monomial, one_pow, one_mul, Finsupp.smul_single,
              smul_eq_mul, mul_one]
          rw [hmon, mul_comm, MvPowerSeries.coeff_monomial_mul, ite_eq_right_iff.mpr]
          intro hle; have := hle (0 : Fin 2); simp at this
        rw [hx0, sub_zero]
      · have hmul_u :
            PowerSeries.coeff (m' + 1)
              (uniFiberSeries O q γ * uniProdOneSub K q i *
                (1 - PowerSeries.X * PowerSeries.C (q ^ i))) =
            PowerSeries.coeff (m' + 1) (uniFiberSeries O q γ * uniProdOneSub K q i) -
              PowerSeries.coeff m' (uniFiberSeries O q γ * uniProdOneSub K q i) * q ^ i := by
          rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm _ PowerSeries.X,
            mul_assoc PowerSeries.X, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C]
        rw [hmul_u, ih (m' + 1), ih m', Finset.sum_mul]
        set F := fiberSeries K O γ *
          ∏ j ∈ Finset.range i,
            (1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) * MvPowerSeries.X 1 ^ j)
        have hmul_mv : ∀ w : ℕ,
            MvPowerSeries.coeff (Finsupp.single 0 (m' + 1) + Finsupp.single 1 w)
              (F * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ i)) =
            MvPowerSeries.coeff (Finsupp.single 0 (m' + 1) + Finsupp.single 1 w) F -
              if i ≤ w then MvPowerSeries.coeff (Finsupp.single 0 m' + Finsupp.single 1 (w - i)) F
              else 0 := by
          intro w; rw [mul_sub, mul_one, map_sub]; congr 1
          have hmon :
              (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) * MvPowerSeries.X 1 ^ i =
                MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 i) 1 := by
            rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_pow,
              MvPowerSeries.monomial_mul_monomial, one_pow, one_mul, Finsupp.smul_single,
              smul_eq_mul, mul_one]
          rw [hmon, mul_comm F, MvPowerSeries.coeff_monomial_mul]
          split_ifs with hle hiw
          · rw [one_mul]; congr 2; ext j; fin_cases j <;> simp
          · exfalso; apply hiw; simpa using hle (1 : Fin 2)
          · exfalso; apply hle; intro j; fin_cases j <;> simp [‹i ≤ w›]
          · rfl
        simp_rw [hmul_mv, sub_mul, Finset.sum_sub_distrib]; congr 1
        · refine Finset.sum_subset (Finset.range_mono (by
            have : (n + (i + 1)) * (m' + 1) = (n + i) * (m' + 1) + (m' + 1) := by ring
            omega)) fun w hw hnot ↦ ?_
          have hzero := coeff_fiberSeries_prod_eq_zero_of_lt (O := O) K γ i (m' + 1) w (by
            have h1 := Finset.mem_range.mp hw
            have h2 : ¬ w < (n + i) * (m' + 1) + 1 := fun hlt ↦ hnot (Finset.mem_range.mpr hlt)
            omega)
          rw [hzero, zero_mul]
        · have hico := Finset.sum_Ico_add (fun w ↦
              (MvPowerSeries.coeff (Finsupp.single 0 m' + Finsupp.single 1 (w - i)) F *
                q ^ (w - i)) * q ^ i)
            0 ((n + i) * m' + 1) i
          simp only [zero_add, add_tsub_cancel_left, Nat.Ico_zero_eq_range] at hico; rw [hico]
          have hsub_rng : Finset.Ico i ((n + i) * m' + 1 + i) ⊆
              Finset.range ((n + (i + 1)) * (m' + 1) + 1) := by
            intro w hw; rcases Finset.mem_Ico.mp hw with ⟨_, hhi⟩; refine Finset.mem_range.mpr ?_
            have : (n + (i + 1)) * (m' + 1) = (n + i) * m' + n + i + m' + 1 := by ring
            omega
          rw [← Finset.sum_subset hsub_rng (fun w hw hnot ↦ by
            simp only [Finset.mem_Ico, not_and_or, not_le] at hnot
            rcases hnot with hlt | hge
            · simp [Nat.not_le.mpr hlt]
            · have hiw : i ≤ w := by omega
              simp only [hiw, ↓reduceIte]
              have hzero :=
                coeff_fiberSeries_prod_eq_zero_of_lt (O := O) K γ i m' (w - i) (by omega)
              rw [hzero, zero_mul])]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hiw : i ≤ w := (Finset.mem_Ico.mp hw).1
          simp only [hiw, ↓reduceIte]
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hiw]
  ext m
  rw [hstep n m, fiberSeries_mul_prod_one_sub K hO γ, PowerSeries.coeff_C_mul_X_pow]
  have hmon :
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) ^ des O γ * MvPowerSeries.X 1 ^ maj O γ =
        MvPowerSeries.monomial (Finsupp.single 0 (des O γ) + Finsupp.single 1 (maj O γ)) 1 := by
    rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_pow, MvPowerSeries.monomial_pow,
      MvPowerSeries.monomial_mul_monomial, one_pow, one_pow, one_mul, Finsupp.smul_single,
      Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  simp_rw [hmon, MvPowerSeries.coeff_monomial]
  by_cases hm : m = des O γ
  · subst hm
    have hmem : maj O γ ∈ Finset.range ((n + n) * des O γ + 1) := by
      refine Finset.mem_range.mpr ?_
      have hmaj := maj_le_mul_des O γ
      have : (n + n) * des O γ = n * des O γ + n * des O γ := Nat.add_mul _ _ _; omega
    rw [Finset.sum_eq_single (maj O γ)
      (fun w _ hw ↦ by
        have hne : Finsupp.single (0 : Fin 2) (des O γ) + Finsupp.single 1 (maj O γ) ≠
            Finsupp.single 0 (des O γ) + Finsupp.single 1 w := fun h ↦ by
          have h1 := DFunLike.congr_fun h 1; simp at h1; exact hw h1.symm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), zero_mul])
      (fun hnot ↦ absurd hmem hnot)]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hne : Finsupp.single (0 : Fin 2) (des O γ) + Finsupp.single 1 (maj O γ) ≠
        Finsupp.single 0 m + Finsupp.single 1 w := fun h ↦ by
      have h0 := DFunLike.congr_fun h 0; simp at h0; exact hm h0.symm
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), zero_mul]

/-- Four-variate generating function identity over any field `K` where the denominators
`[n]_p!` and `[n]_{r, a, p}!` are nonzero. -/
theorem four_variate_identity_field {K : Type*} [Field K] {r : ℕ} [NeZero r]
    (O : ∀ n : ℕ, LinearOrder (ColoredEntry r n)) (hO : ∀ n : ℕ, IsPositiveDominant (O n))
    {q p a : K}
    (hp : ∀ n : ℕ, QAnalogue.qFactorial p n ≠ 0)
    (hgen : ∀ n : ℕ, genQFactorial r a p n ≠ 0) :
    fourVariateLHS O q p a = fourVariateRHS r a p q := by
  ext s; let k := s 0; let n := s 1
  change (∑ γ : ColoredPerm r n,
      p ^ len (O n) γ * a ^ γ.colWeight * q ^ maj (O n) γ *
        PowerSeries.coeff k
          ((PowerSeries.X : PowerSeries K) ^ des (O n) γ *
            (isUnit_uniProdOneSub K q (n + 1)).unit⁻¹.val)) /
      genQFactorial r a p n =
    PowerSeries.coeff n (fourVariateSummand r a p q k)
  rw [coeff_fourVariateSummand_eq_sum_seq O hO k n (hp n) (hgen n)]; congr 1
  have hgroup :
      (∑ f : {f : ColoredSeq r n // f.maxVal ≤ k},
        q ^ (k * n - f.1.weight) * p ^ seqInv (O n) f.1 * a ^ f.1.colWeight) =
      ∑ γ : ColoredPerm r n,
        p ^ len (O n) γ * a ^ γ.colWeight *
          ∑ f ∈ Finset.univ.filter (fun f : {f : ColoredSeq r n // f.maxVal ≤ k} ↦
              toColoredPerm (O n) f.1 = γ),
            q ^ (k * n - f.1.weight) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset {f : ColoredSeq r n // f.maxVal ≤ k}))
      (t := (Finset.univ : Finset (ColoredPerm r n)))
      (g := fun f : {f : ColoredSeq r n // f.maxVal ≤ k} ↦ toColoredPerm (O n) f.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun f : {f : ColoredSeq r n // f.maxVal ≤ k} ↦
        q ^ (k * n - f.1.weight) * p ^ seqInv (O n) f.1 * a ^ f.1.colWeight)]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hγ : toColoredPerm (O n) f.1 = γ := (Finset.mem_filter.mp hf).2
    rw [seqInv_def, hγ, ← colWeight_toColoredPerm (O n) f.1, hγ]; ring
  rw [hgroup]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [mul_assoc]; congr 1
  let geom : PowerSeries K := PowerSeries.mk fun d ↦ (q ^ n) ^ d
  have hgeom_mul : (1 - PowerSeries.X * PowerSeries.C (q ^ n)) * geom = 1 :=
    one_sub_X_mul_C_mul_geom (q ^ n)
  have hunit_cancel :
      uniProdOneSub K q n * (1 - PowerSeries.X * PowerSeries.C (q ^ n)) *
        (isUnit_uniProdOneSub K q (n + 1)).unit⁻¹.val = 1 := by
    have hps : uniProdOneSub K q n * (1 - PowerSeries.X * PowerSeries.C (q ^ n)) =
        uniProdOneSub K q (n + 1) := by
      symm; rw [uniProdOneSub, Finset.prod_range_succ]; rfl
    rw [hps]; exact (isUnit_uniProdOneSub K q (n + 1)).mul_val_inv
  have hseries_eq :
      PowerSeries.C (q ^ maj (O n) γ) *
          ((PowerSeries.X : PowerSeries K) ^ des (O n) γ *
            (isUnit_uniProdOneSub K q (n + 1)).unit⁻¹.val) =
        uniFiberSeries (O n) q γ * geom := by
    calc
      PowerSeries.C (q ^ maj (O n) γ) *
          ((PowerSeries.X : PowerSeries K) ^ des (O n) γ *
            (isUnit_uniProdOneSub K q (n + 1)).unit⁻¹.val)
        = (PowerSeries.C (q ^ maj (O n) γ) * PowerSeries.X ^ des (O n) γ) *
            (isUnit_uniProdOneSub K q (n + 1)).unit⁻¹.val := by ring
      _ = (uniFiberSeries (O n) q γ * uniProdOneSub K q n) *
            (isUnit_uniProdOneSub K q (n + 1)).unit⁻¹.val *
            ((1 - PowerSeries.X * PowerSeries.C (q ^ n)) * geom) := by
          rw [uniFiberSeries_mul_uniProdOneSub (hO n) q γ, hgeom_mul, mul_one]
      _ = uniFiberSeries (O n) q γ *
            (uniProdOneSub K q n * (1 - PowerSeries.X * PowerSeries.C (q ^ n)) *
              (isUnit_uniProdOneSub K q (n + 1)).unit⁻¹.val) * geom := by ring
      _ = uniFiberSeries (O n) q γ * geom := by rw [hunit_cancel, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff k) hseries_eq
  rw [PowerSeries.coeff_C_mul] at hcoeff
  rw [hcoeff, PowerSeries.coeff_mul, sum_antidiagonal_range]
  simp only [uniFiberSeries, geom, PowerSeries.coeff_mk, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun f : {f : ColoredSeq r n // f.maxVal ≤ k} ↦
      toColoredPerm (O n) f.1 = γ))
    (t := Finset.range (k + 1))
    (g := fun f : {f : ColoredSeq r n // f.maxVal ≤ k} ↦ f.1.maxVal)
    (fun f _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le f.2))
    (fun f : {f : ColoredSeq r n // f.maxVal ≤ k} ↦ q ^ (k * n - f.1.weight))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine Finset.sum_bij (fun f _ ↦ ⟨f.1, f.2.trans hmk⟩) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact ⟨hf.1, hf.2⟩
  · intro f₁ _ f₂ _ h
    exact Subtype.ext (congrArg (fun x : {f : ColoredSeq r n // f.maxVal ≤ k} ↦ x.1) h)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact ⟨⟨f.1, le_of_eq hf.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1, hf.2⟩, Subtype.ext rfl⟩
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hwt := f.1.weight_le_mul_maxVal
    rw [hf.2] at hwt
    have hexp : n * m - f.1.weight + n * (k - m) = k * n - f.1.weight := by
      have : n * m + n * (k - m) = k * n := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hmk, mul_comm]
      omega
    dsimp only
    rw [← pow_mul, ← pow_add, hf.2, hexp]

/-- Four-variate generating function identity in the canonical rational function field
`FractionRing (MvPolynomial (Fin 3) ℚ)` (`q = X 0`, `p = X 1`, `a = X 2`). -/
theorem four_variate_identity {r : ℕ} [NeZero r]
    (O : ∀ n : ℕ, LinearOrder (ColoredEntry r n)) (hO : ∀ n : ℕ, IsPositiveDominant (O n)) :
    let K := FractionRing (MvPolynomial (Fin 3) ℚ)
    let q : K := algebraMap (MvPolynomial (Fin 3) ℚ) K (MvPolynomial.X 0)
    let p : K := algebraMap (MvPolynomial (Fin 3) ℚ) K (MvPolynomial.X 1)
    let a : K := algebraMap (MvPolynomial (Fin 3) ℚ) K (MvPolynomial.X 2)
    fourVariateLHS O q p a = fourVariateRHS r a p q := by
  intro K q p a
  let ev : MvPolynomial (Fin 3) ℚ →+* ℚ := MvPolynomial.eval ![1, 1, 0]
  have hp : ∀ n : ℕ, QAnalogue.qFactorial p n ≠ 0 := fun n h0 ↦ by
    have h2 : QAnalogue.qFactorial (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) n = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) K
        (by simpa [p, QAnalogue.map_qFactorial] using h0)
    have h3 := congrArg ev h2; rw [QAnalogue.map_qFactorial] at h3
    simp only [ev, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      QAnalogue.qFactorial_one_left, map_zero, Nat.cast_eq_zero] at h3
    exact Nat.factorial_ne_zero n h3
  have hgen : ∀ n : ℕ, genQFactorial r a p n ≠ 0 := fun n h0 ↦ by
    have h2 :
        genQFactorial r (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 1) n = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) K
        (by simpa [a, p, map_genQFactorial] using h0)
    have h3 := congrArg ev h2
    rw [map_genQFactorial, genQFactorial_eq_prod_mul_qFactorial] at h3
    simp only [ev, MvPolynomial.eval_X, Matrix.cons_val_two, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, QAnalogue.qFactorial_one_left,
      one_pow, mul_one, map_zero, mul_eq_zero, Nat.cast_eq_zero] at h3
    rcases h3 with hprod0 | hfac0
    · rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨i, _, hi⟩
      have hsum0 : (∑ j ∈ Finset.Ico 1 r, (0 : ℚ) ^ j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ zero_pow (by have := (Finset.mem_Ico.mp hj).1; omega)
      rw [hsum0, add_zero] at hi; exact one_ne_zero hi
    · exact Nat.factorial_ne_zero n hfac0
  exact four_variate_identity_field O hO hp hgen

/-- Classical Garsia--Gessel four-variate generating function identity obtained by specializing
the four-variate identity at $r = 1$. -/
theorem four_variate_identity_one {K : Type*} [Field K]
    (O : ∀ n : ℕ, LinearOrder (ColoredEntry 1 n)) (hO : ∀ n : ℕ, IsPositiveDominant (O n))
    {q p a : K} (hp : ∀ n : ℕ, QAnalogue.qFactorial p n ≠ 0) :
    (fun s : Fin 2 →₀ ℕ ↦
      (∑ γ : ColoredPerm 1 (s 1),
        p ^ len (O (s 1)) γ * q ^ maj (O (s 1)) γ *
          PowerSeries.coeff (s 0)
            ((PowerSeries.X : PowerSeries K) ^ des (O (s 1)) γ *
              (isUnit_uniProdOneSub K q (s 1 + 1)).unit⁻¹.val)) /
        QAnalogue.qFactorial p (s 1)) =
      fourVariateRHS 1 a p q := by
  have hgen : ∀ n : ℕ, genQFactorial 1 a p n ≠ 0 := fun n ↦ by
    rw [genQFactorial_one_left]; exact hp n
  have hmain := four_variate_identity_field (q := q) (p := p) (a := a) O hO hp hgen
  ext s; have hs := congrFun hmain s
  simp only [fourVariateLHS, genQFactorial_one_left] at hs
  have hcol0 : ∀ γ : ColoredPerm 1 (s 1), γ.colWeight = 0 := fun γ ↦
    Finset.sum_eq_zero fun i _ ↦ congrArg Fin.val (Fin.eq_zero (γ.colorVec i))
  simpa [hcol0] using hs

end Papers.arxiv_2408_13941
