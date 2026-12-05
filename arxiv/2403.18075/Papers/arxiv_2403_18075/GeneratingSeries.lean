module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.WordShuffle
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Formal Power Series Generating Functions and $p$-Integrality

This module formalizes the formal power series generating functions $Li_{\mathbf{q}(\mathbf{w})}(X)$
(`eulerPowerSeries`) and $T_\shuffle(\mathbf{w}; X)$ (`altTPowerSeries`) over $\mathbb{Q}$ from
Section 3 (`lines 395--532`) of Jianqiang Zhao, *Finite and Symmetric Euler Sums and Finite and
Symmetric (Alternating) Multiple $T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210):

1. Iterated-integral recurrence `iterCoeffList` and shuffle multiplicativity
   `eulerPowerSeries_shuffle` and `altTPowerSeries_shuffle`.
2. $p$-integrality of coefficients of degree $j < p$ (`coeff_eulerPowerSeries_p_integral`,
   `coeff_altTPowerSeries_p_integral`).
3. Prime-$p$ coefficient extraction at $\mathtt{x}_1 \mathbf{w}$ and $\mathtt{y}_1 \mathbf{w}$
   (`coeff_p_eulerPowerSeries_pos_mul`, `coeff_p_altTPowerSeries_pos_mul`).
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

/-! ### Section 2: Formal Power Series Generating Functions & $p$-Integrality -/

section GeneratingPowerSeries

private lemma isPIntegral_add {p : ℕ} {a b : ℚ} (ha : a.den.Coprime p) (hb : b.den.Coprime p) :
    (a + b).den.Coprime p := (ha.mul_left hb).coprime_dvd_left (Rat.add_den_dvd a b)

private lemma isPIntegral_mul {p : ℕ} {a b : ℚ} (ha : a.den.Coprime p) (hb : b.den.Coprime p) :
    (a * b).den.Coprime p := (ha.mul_left hb).coprime_dvd_left (Rat.mul_den_dvd a b)

private lemma isPIntegral_sum {ι : Type*} {s : Finset ι} {f : ι → ℚ} {p : ℕ}
    (hf : ∀ x ∈ s, (f x).den.Coprime p) : (∑ x ∈ s, f x).den.Coprime p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact isPIntegral_add (hf x (Finset.mem_insert_self x s))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma isPIntegral_neg_one_pow (p k : ℕ) : ((-1 : ℚ) ^ k).den.Coprime p := by
  have h : ((-1 : ℚ) ^ k) = (((-1 : ℤ) ^ k : ℤ) : ℚ) := by push_cast; rfl
  rw [h, Rat.den_intCast]; exact Nat.coprime_one_left p

private lemma isPIntegral_inv_natCast {p m : ℕ} (hp : p.Prime) (hm0 : m ≠ 0) (hmp : m < p) :
    ((m : ℚ)⁻¹).den.Coprime p := by
  set q : ℚ := (m : ℚ)⁻¹
  have hmul : (q.num : ℚ) * (m : ℚ) = (q.den : ℚ) := by
    have h1 : q * (m : ℚ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm0)
    rw [← Rat.num_div_den q, div_mul_eq_mul_div,
      div_eq_one_iff_eq (Nat.cast_ne_zero.mpr q.den_nz)] at h1; exact h1
  have hmulZ : q.num * (m : ℤ) = (q.den : ℤ) := by exact_mod_cast hmul
  have hdvd_mul : q.den ∣ q.num.natAbs * m := by
    refine ⟨1, ?_⟩
    have hmpos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hdpos : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
    have hnum_nn : 0 ≤ q.num := nonneg_of_mul_nonneg_left (hmulZ ▸ hdpos.le) hmpos
    zify
    rw [mul_one, abs_of_nonneg hnum_nn, hmulZ]
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt q.den_pos
    (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
      (Nat.Coprime.dvd_of_dvd_mul_left q.reduced.symm hdvd_mul)) hmp))).symm

private lemma card_descBoundedTuple_zero (M : ℕ) : Fintype.card (DescBoundedTuple M 0) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨Fin.elim0, fun i _ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun x ↦ ?_⟩
  ext i; exact Fin.elim0 i

private def descBoundedTupleCongr {M d1 d2 : ℕ} (h : d1 = d2) :
    DescBoundedTuple M d1 ≃ DescBoundedTuple M d2 where
  toFun n := ⟨fun j ↦ n.1 (Fin.cast h.symm j), fun _ _ hab ↦ n.2.1 hab,
    fun j ↦ n.2.2 (Fin.cast h.symm j)⟩
  invFun n := ⟨fun j ↦ n.1 (Fin.cast h j), fun _ _ hab ↦ n.2.1 hab,
    fun j ↦ n.2.2 (Fin.cast h j)⟩
  left_inv n := by ext j; simp
  right_inv n := by ext j; simp

private def descBoundedTupleHeadEquiv (M d : ℕ) :
    DescBoundedTuple M (d + 1) ≃ Σ m : Finset.Ioo 0 M, DescBoundedTuple m.1 d where
  toFun n :=
    ⟨⟨n.1 0, Finset.mem_Ioo.mpr (n.2.2 0)⟩,
      ⟨fun j ↦ n.1 j.succ, fun _ _ hij ↦ n.2.1 (Fin.succ_lt_succ_iff.mpr hij),
        fun j ↦ ⟨(n.2.2 j.succ).1, n.2.1 (Fin.succ_pos j)⟩⟩⟩
  invFun p :=
    ⟨Fin.cons p.1.1 p.2.1,
      Fin.strictAnti_iff_succ_lt.mpr fun i ↦ by
        rcases d with _ | d
        · exact Fin.elim0 i
        · cases i using Fin.cases with
          | zero => exact (p.2.2.2 0).2
          | succ j => exact p.2.2.1 (Fin.castSucc_lt_succ (i := j)),
      fun j ↦ by
        cases j using Fin.cases with
        | zero => exact Finset.mem_Ioo.mp p.1.2
        | succ k =>
          exact ⟨(p.2.2.2 k).1, lt_trans (p.2.2.2 k).2 (Finset.mem_Ioo.mp p.1.2).2⟩⟩
  left_inv n := by apply Subtype.ext; funext j; cases j using Fin.cases <;> rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

private def signedIdxSign : SignedIndex → ℤ | .pos _ => 1 | .neg _ => -1
private def signedIdxAbs : SignedIndex → ℕ+ | .pos a => a | .neg a => a
private def mkSignedIdx (σ : ℤ) (a : ℕ+) : SignedIndex := if σ = -1 then .neg a else .pos a

private lemma signedIdxSign_sq (x : SignedIndex) : signedIdxSign x * signedIdxSign x = 1 := by
  cases x <;> rfl
private lemma signedIdxAbs_mkSignedIdx (σ : ℤ) (a : ℕ+) :
    signedIdxAbs (mkSignedIdx σ a) = a := by unfold mkSignedIdx; split_ifs <;> rfl

private def signedPrefixProd (s : List SignedIndex) (m : ℕ) : ℤ :=
  (List.range m).foldl
    (fun acc i ↦ if hi : i < s.length then acc * signedIdxSign s[i] else acc) 1

private lemma signedPrefixProd_succ (s : List SignedIndex) {m : ℕ} (hm : m < s.length) :
    signedPrefixProd s (m + 1) = signedPrefixProd s m * signedIdxSign s[m] := by
  simp [signedPrefixProd, List.range_succ, hm]

private lemma signedPrefixProd_sq (s : List SignedIndex) (m : ℕ) :
    signedPrefixProd s m * signedPrefixProd s m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < s.length
    · rw [signedPrefixProd_succ s hm]
      calc (signedPrefixProd s m * signedIdxSign s[m]) *
            (signedPrefixProd s m * signedIdxSign s[m])
          = (signedPrefixProd s m * signedPrefixProd s m) *
              (signedIdxSign s[m] * signedIdxSign s[m]) := by ring
        _ = 1 := by rw [ih, signedIdxSign_sq, mul_one]
    · have heq : signedPrefixProd s (m + 1) = signedPrefixProd s m := by
        simp [signedPrefixProd, List.range_succ, hm]
      rw [heq, ih]

private lemma signedPrefixProd_one_or_neg_one (s : List SignedIndex) (m : ℕ) :
    signedPrefixProd s m = 1 ∨ signedPrefixProd s m = -1 := by
  have h := signedPrefixProd_sq s m
  rcases mul_eq_zero.mp
    (show (signedPrefixProd s m - 1) * (signedPrefixProd s m + 1) = 0 by linarith) with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

private def integralSignedList (s : List SignedIndex) : List SignedIndex :=
  List.ofFn fun j : Fin s.length ↦
    mkSignedIdx (signedPrefixProd s (j.1 + 1)) (signedIdxAbs s[j])

private lemma integralSignedList_length (s : List SignedIndex) :
    (integralSignedList s).length = s.length := List.length_ofFn

private def seriesSignedList (s : List SignedIndex) : List SignedIndex :=
  List.ofFn fun j : Fin s.length ↦
    let sgnJ := signedIdxSign s[j]
    mkSignedIdx (if hj : 0 < j.1 then sgnJ * signedIdxSign s[j.1 - 1] else sgnJ)
      (signedIdxAbs s[j])

private lemma wordToIntegral_eq (w : Word3) :
    wordToIntegral w = wordOfSignedList (integralSignedList (signedListOfWord w)) := rfl
private lemma wordToSeries_eq (w : Word3) :
    wordToSeries w = wordOfSignedList (seriesSignedList (signedListOfWord w)) := rfl

private lemma signedIndexRingSign_integralSignedList (q : List SignedIndex) (j : Fin q.length) :
    signedIndexRingSign ℚ
      ((integralSignedList q)[j.1]'(by rw [integralSignedList_length]; exact j.2)) =
      ∏ i ∈ Finset.range (j.1 + 1),
        if hi : i < q.length then signedIndexRingSign ℚ q[i] else 1 := by
  simp only [integralSignedList, List.getElem_ofFn]
  have hprod : ∀ m : ℕ, (hm : m ≤ q.length) →
      signedIndexRingSign ℚ (mkSignedIdx (signedPrefixProd q m) (signedIdxAbs q[j])) =
      ∏ i ∈ Finset.range m, if hi : i < q.length then signedIndexRingSign ℚ q[i] else 1 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; have hmq : m < q.length := Nat.lt_of_succ_le hm
      rw [Finset.prod_range_succ, ← ih (Nat.le_of_lt hmq), dite_eq_left hmq,
        signedPrefixProd_succ q hmq]
      rcases signedPrefixProd_one_or_neg_one q m with h1 | h1 <;> cases q[m] <;>
        simp [h1, mkSignedIdx, signedIdxSign, signedIndexRingSign_def]
  exact hprod (j.1 + 1) (Nat.succ_le_of_lt j.2)

private lemma mul_sum_Ico_telescoping (e f : ℕ → ℕ) (m a b : ℕ) (hab : a ≤ b)
    (hdiff : ∀ k < b, m * e k = f k - f (k + 1))
    (hanti : AntitoneOn f (Finset.Icc 0 b)) :
    m * ∑ k ∈ Finset.Ico a b, e k = f a - f b := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab', Nat.mul_add,
        ih hab' (fun k hk ↦ hdiff k (Nat.lt_succ_of_lt hk))
          (hanti.mono (Finset.Icc_subset_Icc_right (Nat.le_succ b))),
        hdiff b (Nat.lt_succ_self b)]
      have h1 : f (b + 1) ≤ f b :=
        hanti (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_succ b⟩)
          (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩) (Nat.le_succ b)
      have h2 : f b ≤ f a :=
        hanti (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_succ_of_le hab'⟩)
          (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_succ b⟩) hab'
      omega

private lemma prod_integralSignedList_telescoping_sub (q : List SignedIndex)
    (e f : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hdiff : ∀ k < q.length, m * e k = f k - f (k + 1))
    (hanti : AntitoneOn f (Finset.Icc 0 q.length)) (hf0 : f q.length = 0) :
    (∏ j : Fin q.length,
      signedIndexRingSign ℚ
        ((integralSignedList q)[j.1]'(by rw [integralSignedList_length]; exact j.2)) ^ e j.1) =
      ∏ i : Fin q.length, signedIndexRingSign ℚ q[i] ^ (f i.1 / m) := by
  calc
    (∏ j : Fin q.length,
        signedIndexRingSign ℚ
          ((integralSignedList q)[j.1]'(by rw [integralSignedList_length]; exact j.2)) ^ e j.1)
      = ∏ j : Fin q.length, ∏ i ∈ Finset.range (j.1 + 1),
          (if hi : i < q.length then signedIndexRingSign ℚ q[i] else 1) ^ e j.1 := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [signedIndexRingSign_integralSignedList, Finset.prod_pow]
    _ = ∏ x ∈ (Finset.univ : Finset (Fin q.length)).sigma
          (fun j : Fin q.length ↦ Finset.range (j.1 + 1)),
          (if hi : x.2 < q.length then signedIndexRingSign ℚ q[x.2] else 1) ^ e x.1.1 :=
        Finset.prod_sigma' _ _ _
    _ = ∏ x ∈ (Finset.univ : Finset (Fin q.length)).sigma
          (fun i : Fin q.length ↦ Finset.Ico i.1 q.length),
          signedIndexRingSign ℚ q[x.1] ^ e x.2 := by
        refine Finset.prod_bij
          (fun a ha ↦ ⟨⟨a.2, lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_sigma.mp ha).2) a.1.2⟩,
            a.1.1⟩) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ico, true_and] at ha ⊢
          exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp ha), a.1.2⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 : a₁.2 = a₂.2 := congrArg (fun x : Σ _ : Fin q.length, ℕ ↦ x.1.1) heq
          have h2 : a₁.1 = a₂.1 := Fin.ext (congrArg (fun x : Σ _ : Fin q.length, ℕ ↦ x.2) heq)
          exact Sigma.ext h2 (heq_of_eq h1)
        · intro b hb
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ico, true_and] at hb
          exact ⟨⟨⟨b.2, hb.2⟩, b.1.1⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.lt_succ_of_le hb.1)⟩,
            rfl⟩
        · intro a ha
          have ha_lt : a.2 < q.length :=
            lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_sigma.mp ha).2) a.1.2
          dsimp only
          rw [dite_eq_left ha_lt]; rfl
    _ = ∏ i : Fin q.length, ∏ j ∈ Finset.Ico i.1 q.length, signedIndexRingSign ℚ q[i] ^ e j :=
        (Finset.prod_sigma' (Finset.univ : Finset (Fin q.length))
          (fun i : Fin q.length ↦ Finset.Ico i.1 q.length)
          (fun (i : Fin q.length) (j : ℕ) ↦ signedIndexRingSign ℚ q[i] ^ e j)).symm
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum]; congr 1
  have htel := mul_sum_Ico_telescoping e f m i.1 q.length (Nat.le_of_lt i.2) hdiff hanti
  rw [hf0, Nat.sub_zero] at htel
  rw [← htel, Nat.mul_div_cancel_left _ hm]

/-- Unified iterated-integral coefficient recurrence for $Li_{\mathbf{q}(\mathbf{w})}(X)$
(`isAltT = false`) and $T_\shuffle(\mathbf{w}; X)$ (`isAltT = true`). -/
def iterCoeffList (isAltT : Bool) : List Letter3 → ℕ → ℚ
  | [], n => if n = 0 then 1 else 0
  | .zero :: u, n => if n = 0 then 0 else ((n : ℚ)⁻¹) * iterCoeffList isAltT u n
  | .pos :: u, n =>
      if isAltT then
        ∑ k ∈ Finset.range ((n + 1) / 2), ((n : ℚ)⁻¹) * iterCoeffList true u (n - (2 * k + 1))
      else
        ∑ m ∈ Finset.range n, ((n : ℚ)⁻¹) * iterCoeffList false u m
  | .neg :: u, n =>
      if isAltT then
        ∑ k ∈ Finset.range ((n + 1) / 2),
          ((n : ℚ)⁻¹) * ((-1 : ℚ) ^ k) * iterCoeffList true u (n - (2 * k + 1))
      else
        ∑ m ∈ Finset.range n, ((n : ℚ)⁻¹) * ((-1 : ℚ) ^ (n - m)) * iterCoeffList false u m

/-- Word-level iterated-integral coefficient recurrence on `Word3`. -/
def iterCoeff (isAltT : Bool) (w : Word3) (n : ℕ) : ℚ :=
  iterCoeffList isAltT w.toList n

/-- Coefficient $a_{\mathbf{w}}(n)$ of $Li_{\mathbf{q}(\mathbf{w})}(X)$. -/
def eulerCoeff (w : Word3) (n : ℕ) : ℚ := iterCoeff false w n

/-- Formal power series generating function $Li_{\mathbf{q}(\mathbf{w})}(X) \in \mathbb{Q}[[X]]$. -/
noncomputable def eulerPowerSeries (w : Word3) : PowerSeries ℚ := PowerSeries.mk (eulerCoeff w)

/-- Coefficient $b_{\mathbf{w}}(n)$ of $T_\shuffle(\mathbf{w}; X)$. -/
def altTCoeff (w : Word3) (n : ℕ) : ℚ := iterCoeff true w n

/-- Formal power series generating function $T_\shuffle(\mathbf{w}; X) \in \mathbb{Q}[[X]]$. -/
noncomputable def altTPowerSeries (w : Word3) : PowerSeries ℚ := PowerSeries.mk (altTCoeff w)

@[simp] lemma coeff_eulerPowerSeries (w : Word3) (n : ℕ) :
    PowerSeries.coeff n (eulerPowerSeries w) = eulerCoeff w n :=
  PowerSeries.coeff_mk n (eulerCoeff w)

@[simp] lemma coeff_altTPowerSeries (w : Word3) (n : ℕ) :
    PowerSeries.coeff n (altTPowerSeries w) = altTCoeff w n :=
  PowerSeries.coeff_mk n (altTCoeff w)

lemma eulerCoeff_one (n : ℕ) : eulerCoeff 1 n = if n = 0 then 1 else 0 := rfl
lemma eulerCoeff_zero_mul (u : Word3) (n : ℕ) :
    eulerCoeff (FreeMonoid.of .zero * u) n =
      if n = 0 then 0 else ((n : ℚ)⁻¹) * eulerCoeff u n := by
  simp [eulerCoeff, iterCoeff, iterCoeffList]
lemma eulerCoeff_pos_mul (u : Word3) (n : ℕ) :
    eulerCoeff (FreeMonoid.of .pos * u) n = ∑ m ∈ Finset.range n, ((n : ℚ)⁻¹) * eulerCoeff u m := by
  simp [eulerCoeff, iterCoeff, iterCoeffList]
lemma eulerCoeff_neg_mul (u : Word3) (n : ℕ) :
    eulerCoeff (FreeMonoid.of .neg * u) n =
      ∑ m ∈ Finset.range n, ((n : ℚ)⁻¹) * ((-1 : ℚ) ^ (n - m)) * eulerCoeff u m := by
  simp [eulerCoeff, iterCoeff, iterCoeffList]

lemma altTCoeff_one (n : ℕ) : altTCoeff 1 n = if n = 0 then 1 else 0 := rfl
lemma altTCoeff_zero_mul (u : Word3) (n : ℕ) :
    altTCoeff (FreeMonoid.of .zero * u) n =
      if n = 0 then 0 else ((n : ℚ)⁻¹) * altTCoeff u n := by
  simp [altTCoeff, iterCoeff, iterCoeffList]
lemma altTCoeff_pos_mul (u : Word3) (n : ℕ) :
    altTCoeff (FreeMonoid.of .pos * u) n =
      ∑ k ∈ Finset.range ((n + 1) / 2), ((n : ℚ)⁻¹) * altTCoeff u (n - (2 * k + 1)) := by
  simp [altTCoeff, iterCoeff, iterCoeffList]
lemma altTCoeff_neg_mul (u : Word3) (n : ℕ) :
    altTCoeff (FreeMonoid.of .neg * u) n =
      ∑ k ∈ Finset.range ((n + 1) / 2),
        ((n : ℚ)⁻¹) * ((-1 : ℚ) ^ k) * altTCoeff u (n - (2 * k + 1)) := by
  simp [altTCoeff, iterCoeff, iterCoeffList]

private lemma iterCoeff_zero_of_ne_one (isAltT : Bool) {w : Word3} (hw : w ≠ 1) :
    iterCoeff isAltT w 0 = 0 := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact absurd rfl hw
  | of_mul a u _ =>
    cases isAltT <;> cases a <;> simp [iterCoeff, iterCoeffList]

lemma coeff_eulerPowerSeries_zero_of_ne_one {w : Word3} (hw : w ≠ 1) :
    PowerSeries.coeff 0 (eulerPowerSeries w) = 0 := by
  rw [coeff_eulerPowerSeries]; exact iterCoeff_zero_of_ne_one false hw

lemma coeff_altTPowerSeries_zero_of_ne_one {w : Word3} (hw : w ≠ 1) :
    PowerSeries.coeff 0 (altTPowerSeries w) = 0 := by
  rw [coeff_altTPowerSeries]; exact iterCoeff_zero_of_ne_one true hw

private lemma iterCoeff_zero_pow_mul (isAltT : Bool) (k : ℕ) (u : Word3) {n : ℕ} (hn : n ≠ 0) :
    iterCoeff isAltT (FreeMonoid.of .zero ^ k * u) n =
      (((n : ℚ) ^ k)⁻¹) * iterCoeff isAltT u n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz : iterCoeff isAltT (FreeMonoid.of .zero * (FreeMonoid.of .zero ^ k * u)) n =
        ((n : ℚ)⁻¹) * iterCoeff isAltT (FreeMonoid.of .zero ^ k * u) n := by
      simp [iterCoeff, iterCoeffList, hn]
    rw [pow_succ', mul_assoc, hz, ih, ← mul_assoc, pow_succ', mul_inv]

private lemma sum_antidiag_shift_left (n : ℕ) (S : ℕ → Finset ℕ)
    (shift : ℕ → ℕ → ℕ) (wt : ℕ → ℕ → ℚ)
    (h1 : ∀ i j k, i + j = n → k ∈ S i → k ∈ S n ∧ shift i k + j = shift n k ∧ wt i k = wt n k)
    (h2 : ∀ k m j, k ∈ S n → m + j = shift n k → m + j ≤ n ∧
      k ∈ S (n - j) ∧ shift (n - j) k = m)
    (f g : ℕ → ℚ) :
    (∑ x ∈ Finset.antidiagonal n, (∑ k ∈ S x.1, wt x.1 k * f (shift x.1 k)) * g x.2) =
      ∑ k ∈ S n, wt n k * ∑ y ∈ Finset.antidiagonal (shift n k), f y.1 * g y.2 := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ ↦ ⟨a.2, (shift a.1.1 a.2, a.1.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, k⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ha ⊢
    obtain ⟨hk, hs, _⟩ := h1 i j k ha.1 ha.2; exact ⟨hk, hs⟩
  · rintro ⟨⟨i₁, j₁⟩, k₁⟩ ha₁ ⟨⟨i₂, j₂⟩, k₂⟩ ha₂ heq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ha₁ ha₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, _, rfl⟩
    have hi : i₁ = i₂ := by omega
    subst hi; rfl
  · rintro ⟨k, ⟨m, j⟩⟩ hb
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hb
    obtain ⟨hle, hk, hs⟩ := h2 k m j hb.1 hb.2
    refine ⟨⟨(n - j, j), k⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨Nat.sub_add_cancel (by omega), hk⟩
    · exact Sigma.ext rfl (heq_of_eq (Prod.ext hs rfl))
  · rintro ⟨⟨i, j⟩, k⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ha
    obtain ⟨_, _, hw⟩ := h1 i j k ha.1 ha.2; dsimp only; rw [hw]

private lemma isAdmissibleTailWord_of_mul_left {a : Letter3} {u : Word3}
    (h : IsAdmissibleTailWord (FreeMonoid.of a * u)) : IsAdmissibleTailWord u := by
  rcases h with h1 | ⟨hlast, _⟩
  · have := congrArg FreeMonoid.toList h1; simp at this
  · cases hu : u.toList with
    | nil => exact Or.inl (FreeMonoid.toListEquiv.injective hu)
    | cons c cs =>
      right; refine ⟨?_, fun hnil ↦ by simp [hnil] at hu⟩
      rw [FreeMonoid.toList_of_mul, hu, List.getLast?_cons_cons] at hlast
      rwa [hu]

private lemma eulerCoeff_eq_iterCoeff (w : Word3) (n : ℕ) :
    eulerCoeff w n = iterCoeff false w n := rfl

private lemma altTCoeff_eq_iterCoeff (w : Word3) (n : ℕ) :
    altTCoeff w n = iterCoeff true w n := rfl

private lemma wordShuffle3_perm (u v : Word3) :
    List.Perm (wordShuffle3 u v) (wordShuffle3 v u) := by
  induction u using FreeMonoid.inductionOn' generalizing v with
  | one => simp
  | of_mul a u ihu =>
    induction v using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul b v ihv =>
      rw [wordShuffle3_of_mul, wordShuffle3_of_mul]
      exact List.perm_append_comm.trans
        ((ihv.map (FreeMonoid.of b * ·)).append
          ((ihu (FreeMonoid.of b * v)).map (FreeMonoid.of a * ·)))

private lemma iter_step_left (isAltT : Bool) (a : Letter3) (u v : Word3) (n : ℕ) (hn0 : n ≠ 0)
    (hau : IsAdmissibleTailWord (FreeMonoid.of a * u))
    (ih : ∀ m, ∑ ij ∈ Finset.antidiagonal m, iterCoeff isAltT u ij.1 * iterCoeff isAltT v ij.2 =
      ((wordShuffle3 u v).map fun w ↦ iterCoeff isAltT w m).sum) :
    (∑ x ∈ Finset.antidiagonal n,
      ((x.1 : ℚ) * iterCoeff isAltT (FreeMonoid.of a * u) x.1) * iterCoeff isAltT v x.2) =
    (n : ℚ) * (((wordShuffle3 u v).map (FreeMonoid.of a * ·)).map
      fun w ↦ iterCoeff isAltT w n).sum := by
  have hn_nz : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [List.map_map]
  have run_sum (S : ℕ → Finset ℕ) (shift : ℕ → ℕ → ℕ) (wt : ℕ → ℕ → ℚ)
      (hS0 : S 0 = ∅)
      (hc : ∀ m w, iterCoeff isAltT (FreeMonoid.of a * w) m =
        ∑ k ∈ S m, ((m : ℚ)⁻¹) * wt m k * iterCoeff isAltT w (shift m k))
      (hant : ∀ f g : ℕ → ℚ,
        (∑ x ∈ Finset.antidiagonal n, (∑ k ∈ S x.1, wt x.1 k * f (shift x.1 k)) * g x.2) =
          ∑ k ∈ S n, wt n k * ∑ y ∈ Finset.antidiagonal (shift n k), f y.1 * g y.2) :
      (∑ x ∈ Finset.antidiagonal n,
        ((x.1 : ℚ) * iterCoeff isAltT (FreeMonoid.of a * u) x.1) * iterCoeff isAltT v x.2) =
      (n : ℚ) * ((wordShuffle3 u v).map ((fun w ↦ iterCoeff isAltT w n) ∘
        (FreeMonoid.of a * ·))).sum := by
    have hstep : (n : ℚ) * ((wordShuffle3 u v).map ((fun w ↦ iterCoeff isAltT w n) ∘
        (FreeMonoid.of a * ·))).sum =
        ∑ k ∈ S n, wt n k *
          ((wordShuffle3 u v).map fun w ↦ iterCoeff isAltT w (shift n k)).sum := by
      induction (wordShuffle3 u v) with
      | nil => simp
      | cons w ws ihL =>
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, mul_add, ihL, hc n,
          Finset.mul_sum, Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn_nz, one_mul]
    rw [hstep]; simp_rw [← ih, ← hant]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx0 : x.1 = 0
    · simp [hx0, hS0]
    · congr 1; rw [hc x.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hx0), one_mul]
  cases a with
  | zero =>
    have hstep : (n : ℚ) * ((wordShuffle3 u v).map ((fun w ↦ iterCoeff isAltT w n) ∘
        (FreeMonoid.of .zero * ·))).sum =
        ((wordShuffle3 u v).map fun w ↦ iterCoeff isAltT w n).sum := by
      induction (wordShuffle3 u v) with
      | nil => simp
      | cons w ws ihL =>
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, mul_add, ihL]
        congr 1
        simp only [iterCoeff, FreeMonoid.toList_of_mul, iterCoeffList,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn0, ← mul_assoc, mul_inv_cancel₀ hn_nz, one_mul]
    rw [hstep, ← ih n]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx0 : x.1 = 0
    · have hu_ne : u ≠ 1 := by
        rintro rfl
        rcases hau with h1 | ⟨hlast, _⟩
        · have := congrArg FreeMonoid.toList h1; simp at this
        · simp at hlast
      simp [hx0, iterCoeff_zero_of_ne_one isAltT hu_ne]
    · have hx0_q : (x.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx0
      simp only [iterCoeff, FreeMonoid.toList_of_mul, iterCoeffList,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx0, ← mul_assoc, mul_inv_cancel₀ hx0_q, one_mul]
  | pos =>
    cases isAltT
    · exact run_sum Finset.range (fun m k ↦ m - (k + 1)) (fun _ _ ↦ 1) (by simp)
        (fun m w ↦ by
          rw [← eulerCoeff_eq_iterCoeff, eulerCoeff_pos_mul]
          simp_rw [eulerCoeff_eq_iterCoeff, mul_one]
          refine Finset.sum_bij (fun r _ ↦ m - (r + 1))
            (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
            (fun r₁ hr₁ r₂ hr₂ h ↦ by
              have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega)
            (fun r hr ↦ ⟨m - (r + 1),
              Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
              by have := Finset.mem_range.mp hr; omega⟩)
            (fun r hr ↦ by have := Finset.mem_range.mp hr; congr 2; omega))
        (sum_antidiag_shift_left n Finset.range (fun m k ↦ m - (k + 1)) (fun _ _ ↦ 1)
          (fun i j k hij hk ↦ by
            have := Finset.mem_range.mp hk
            refine ⟨Finset.mem_range.mpr (by omega), by omega, rfl⟩)
          (fun k m j hk hmj ↦ by
            have := Finset.mem_range.mp hk
            exact ⟨by omega, Finset.mem_range.mpr (by omega), by omega⟩))
    · exact run_sum (fun m ↦ Finset.range ((m + 1) / 2)) (fun m k ↦ m - (2 * k + 1))
        (fun _ _ ↦ 1) (by simp)
        (fun m w ↦ by
          rw [← altTCoeff_eq_iterCoeff, altTCoeff_pos_mul]
          simp_rw [altTCoeff_eq_iterCoeff, mul_one])
        (sum_antidiag_shift_left n (fun m ↦ Finset.range ((m + 1) / 2))
          (fun m k ↦ m - (2 * k + 1)) (fun _ _ ↦ 1)
          (fun i j k hij hk ↦ by
            have := Finset.mem_range.mp hk
            refine ⟨Finset.mem_range.mpr (by omega), by omega, rfl⟩)
          (fun k m j hk hmj ↦ by
            have := Finset.mem_range.mp hk
            exact ⟨by omega, Finset.mem_range.mpr (by omega), by omega⟩))
  | neg =>
    cases isAltT
    · exact run_sum Finset.range (fun m k ↦ m - (k + 1)) (fun _ k ↦ (-1 : ℚ) ^ (k + 1)) (by simp)
        (fun m w ↦ by
          rw [← eulerCoeff_eq_iterCoeff, eulerCoeff_neg_mul]
          simp_rw [eulerCoeff_eq_iterCoeff]
          refine Finset.sum_bij (fun r _ ↦ m - (r + 1))
            (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
            (fun r₁ hr₁ r₂ hr₂ h ↦ by
              have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega)
            (fun r hr ↦ ⟨m - (r + 1),
              Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
              by have := Finset.mem_range.mp hr; omega⟩)
            (fun r hr ↦ by
              have := Finset.mem_range.mp hr
              rw [show m - (r + 1) + 1 = m - r by omega, show m - (m - r) = r by omega]))
        (sum_antidiag_shift_left n Finset.range (fun m k ↦ m - (k + 1))
          (fun _ k ↦ (-1 : ℚ) ^ (k + 1))
          (fun i j k hij hk ↦ by
            have := Finset.mem_range.mp hk
            refine ⟨Finset.mem_range.mpr (by omega), by omega, rfl⟩)
          (fun k m j hk hmj ↦ by
            have := Finset.mem_range.mp hk
            exact ⟨by omega, Finset.mem_range.mpr (by omega), by omega⟩))
    · exact run_sum (fun m ↦ Finset.range ((m + 1) / 2))
        (fun m k ↦ m - (2 * k + 1)) (fun _ k ↦ (-1 : ℚ) ^ k) (by simp)
        (fun m w ↦ by
          rw [← altTCoeff_eq_iterCoeff, altTCoeff_neg_mul]
          simp_rw [altTCoeff_eq_iterCoeff])
        (sum_antidiag_shift_left n (fun m ↦ Finset.range ((m + 1) / 2))
          (fun m k ↦ m - (2 * k + 1)) (fun _ k ↦ (-1 : ℚ) ^ k)
          (fun i j k hij hk ↦ by
            have := Finset.mem_range.mp hk
            refine ⟨Finset.mem_range.mpr (by omega), by omega, rfl⟩)
          (fun k m j hk hmj ↦ by
            have := Finset.mem_range.mp hk
            exact ⟨by omega, Finset.mem_range.mpr (by omega), by omega⟩))

private lemma sum_antidiagonal_iterCoeff_eq_shuffle (isAltT : Bool)
    {u v : Word3} (hu : IsAdmissibleTailWord u) (hv : IsAdmissibleTailWord v) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, iterCoeff isAltT u ij.1 * iterCoeff isAltT v ij.2 =
      ((wordShuffle3 u v).map fun w ↦ iterCoeff isAltT w n).sum := by
  have hone (m : ℕ) : iterCoeff isAltT 1 m = if m = 0 then 1 else 0 := rfl
  induction u using FreeMonoid.inductionOn' generalizing v n with
  | one =>
    rw [wordShuffle3_one_left, List.map_singleton, List.sum_singleton, Finset.sum_eq_single (0, n)]
    · simp [hone]
    · rintro ⟨i, _⟩ hij hne
      have hi : i ≠ 0 := fun h0 ↦ hne <| by
        subst h0; rw [Finset.mem_antidiagonal, zero_add] at hij; exact Prod.ext rfl hij
      simp [hone, hi]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h
  | of_mul a u ihu =>
    induction v using FreeMonoid.inductionOn' generalizing n with
    | one =>
      rw [wordShuffle3_one_right, List.map_singleton, List.sum_singleton,
        Finset.sum_eq_single (n, 0)]
      · simp [hone]
      · rintro ⟨_, j⟩ hij hne
        have hj : j ≠ 0 := fun h0 ↦ hne <| by
          subst h0; rw [Finset.mem_antidiagonal, add_zero] at hij; exact Prod.ext hij rfl
        simp [hone, hj]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) h
    | of_mul b v ihv =>
      rw [wordShuffle3_of_mul, List.map_append, List.sum_append]
      by_cases hn0 : n = 0
      · subst hn0
        have hne_au : FreeMonoid.of a * u ≠ 1 := fun h ↦ by
          have := congrArg FreeMonoid.toList h; simp at this
        have hz (c : Letter3) (L : List Word3) :
            ((L.map (FreeMonoid.of c * ·)).map fun w ↦ iterCoeff isAltT w 0).sum = 0 :=
          List.sum_eq_zero fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨w', hw', rfl⟩
            rcases List.mem_map.mp hw' with ⟨y, _, rfl⟩
            exact iterCoeff_zero_of_ne_one isAltT fun h ↦ by
              have := congrArg FreeMonoid.toList h; simp at this
        rw [hz, hz, add_zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          iterCoeff_zero_of_ne_one isAltT hne_au, zero_mul]
      · apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn0)
        rw [Finset.mul_sum, mul_add]
        have hlhs :
            (∑ x ∈ Finset.antidiagonal n,
              (n : ℚ) * (iterCoeff isAltT (FreeMonoid.of a * u) x.1 *
                iterCoeff isAltT (FreeMonoid.of b * v) x.2)) =
            (∑ x ∈ Finset.antidiagonal n,
              ((x.1 : ℚ) * iterCoeff isAltT (FreeMonoid.of a * u) x.1) *
                iterCoeff isAltT (FreeMonoid.of b * v) x.2) +
            (∑ x ∈ Finset.antidiagonal n,
              ((x.1 : ℚ) * iterCoeff isAltT (FreeMonoid.of b * v) x.1) *
                iterCoeff isAltT (FreeMonoid.of a * u) x.2) := by
          have hsplit :
              (∑ x ∈ Finset.antidiagonal n,
                (n : ℚ) * (iterCoeff isAltT (FreeMonoid.of a * u) x.1 *
                  iterCoeff isAltT (FreeMonoid.of b * v) x.2)) =
              (∑ x ∈ Finset.antidiagonal n,
                ((x.1 : ℚ) * iterCoeff isAltT (FreeMonoid.of a * u) x.1) *
                  iterCoeff isAltT (FreeMonoid.of b * v) x.2) +
              (∑ x ∈ Finset.antidiagonal n,
                iterCoeff isAltT (FreeMonoid.of a * u) x.1 *
                  ((x.2 : ℚ) * iterCoeff isAltT (FreeMonoid.of b * v) x.2)) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hadd : (x.1 : ℚ) + (x.2 : ℚ) = (n : ℚ) := by
              exact_mod_cast Finset.mem_antidiagonal.mp hx
            rw [← hadd]; ring
          rw [hsplit]; congr 1; rw [← Finset.Nat.sum_antidiagonal_swap]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
        rw [hlhs, iter_step_left isAltT a u (FreeMonoid.of b * v) n hn0 hu
            (ihu (isAdmissibleTailWord_of_mul_left hu) hv),
          iter_step_left isAltT b v (FreeMonoid.of a * u) n hn0 hv (fun m ↦ by
            rw [← Finset.Nat.sum_antidiagonal_swap]
            simp_rw [Prod.snd_swap, Prod.fst_swap, mul_comm (iterCoeff isAltT v _)]
            rw [ihv (isAdmissibleTailWord_of_mul_left hv) m]
            exact ((wordShuffle3_perm _ _).map _).sum_eq)]
        congr 2
        exact (((wordShuffle3_perm v (FreeMonoid.of a * u)).map _).map _).sum_eq

private lemma iterCoeff_p_integral (isAltT : Bool) (w : Word3) {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : j < p) : (iterCoeff isAltT w j).den.Coprime p := by
  induction w using FreeMonoid.inductionOn' generalizing j with
  | one => change (if j = 0 then (1 : ℚ) else 0).den.Coprime p; split_ifs <;> simp
  | of_mul a u ih =>
    cases a with
    | zero =>
      simp only [iterCoeff, FreeMonoid.toList_of_mul, iterCoeffList]
      split_ifs with hj0
      · simp
      · exact isPIntegral_mul (isPIntegral_inv_natCast hp hj0 hj) (ih hj)
    | pos =>
      cases isAltT
      · change (eulerCoeff (FreeMonoid.of .pos * u) j).den.Coprime p
        rw [eulerCoeff_pos_mul]; refine isPIntegral_sum fun m hm ↦ ?_
        have hmj := Finset.mem_range.mp hm
        exact isPIntegral_mul (isPIntegral_inv_natCast hp (by omega) hj) (ih (lt_trans hmj hj))
      · change (altTCoeff (FreeMonoid.of .pos * u) j).den.Coprime p
        rw [altTCoeff_pos_mul]; refine isPIntegral_sum fun k hk ↦ ?_
        have hklt := Finset.mem_range.mp hk
        exact isPIntegral_mul (isPIntegral_inv_natCast hp (by omega) hj) (ih (by omega))
    | neg =>
      cases isAltT
      · change (eulerCoeff (FreeMonoid.of .neg * u) j).den.Coprime p
        rw [eulerCoeff_neg_mul]; refine isPIntegral_sum fun m hm ↦ ?_
        have hmj := Finset.mem_range.mp hm
        exact isPIntegral_mul
          (isPIntegral_mul (isPIntegral_inv_natCast hp (by omega) hj)
            (isPIntegral_neg_one_pow p (j - m)))
          (ih (lt_trans hmj hj))
      · change (altTCoeff (FreeMonoid.of .neg * u) j).den.Coprime p
        rw [altTCoeff_neg_mul]; refine isPIntegral_sum fun k hk ↦ ?_
        have hklt := Finset.mem_range.mp hk
        exact isPIntegral_mul
          (isPIntegral_mul (isPIntegral_inv_natCast hp (by omega) hj) (isPIntegral_neg_one_pow p k))
          (ih (by omega))

/-- Shuffle multiplicativity of $Li_{\mathbf{q}(\mathbf{w})}(X)$. -/
theorem eulerPowerSeries_shuffle {u v : Word3}
    (hu : IsAdmissibleTailWord u) (hv : IsAdmissibleTailWord v) :
    eulerPowerSeries u * eulerPowerSeries v = ((wordShuffle3 u v).map eulerPowerSeries).sum := by
  ext n; rw [PowerSeries.coeff_mul, map_list_sum, List.map_map]
  simp_rw [Function.comp_def, coeff_eulerPowerSeries, eulerCoeff_eq_iterCoeff]
  exact sum_antidiagonal_iterCoeff_eq_shuffle false hu hv n

/-- $p$-integrality of coefficients of $Li_{\mathbf{q}(\mathbf{w})}(X)$ in degrees $j < p$. -/
theorem coeff_eulerPowerSeries_p_integral (w : Word3) {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : j < p) : (PowerSeries.coeff j (eulerPowerSeries w)).den.Coprime p := by
  rw [coeff_eulerPowerSeries]; exact iterCoeff_p_integral false w hp hj

/-- Shuffle multiplicativity of $T_\shuffle(\mathbf{w}; X)$ (`main.tex` line 524). -/
theorem altTPowerSeries_shuffle {u v : Word3}
    (hu : IsAdmissibleTailWord u) (hv : IsAdmissibleTailWord v) :
    altTPowerSeries u * altTPowerSeries v = ((wordShuffle3 u v).map altTPowerSeries).sum := by
  ext n; rw [PowerSeries.coeff_mul, map_list_sum, List.map_map]
  simp_rw [Function.comp_def, coeff_altTPowerSeries, altTCoeff_eq_iterCoeff]
  exact sum_antidiagonal_iterCoeff_eq_shuffle true hu hv n

/-- $p$-integrality of coefficients of $T_\shuffle(\mathbf{w}; X)$ in degrees $j < p$
(`main.tex` line 526). -/
theorem coeff_altTPowerSeries_p_integral (w : Word3) {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : j < p) : (PowerSeries.coeff j (altTPowerSeries w)).den.Coprime p := by
  rw [coeff_altTPowerSeries]; exact iterCoeff_p_integral true w hp hj

private lemma prod_descBoundedTupleCongr {M : ℕ} (q : List SignedIndex)
    (e : ℕ → ℕ → ℕ) (t : DescBoundedTuple M (integralSignedList q).length) :
    let hlen : (integralSignedList q).length = q.length := integralSignedList_length q
    (∏ j : Fin (integralSignedList q).length,
      (signedIndexRingSign ℚ (integralSignedList q)[j] ^
        e (t.1 j) (if hj : j.1 + 1 < (integralSignedList q).length then
          t.1 ⟨j.1 + 1, hj⟩ else 0)) /
      ((t.1 j : ℚ) ^ (integralSignedList q)[j].abs)) =
    ∏ j : Fin q.length,
      (signedIndexRingSign ℚ (integralSignedList q)[j] ^
        e ((descBoundedTupleCongr hlen t).1 j) (if hj : j.1 + 1 < q.length then
          (descBoundedTupleCongr hlen t).1 ⟨j.1 + 1, hj⟩ else 0)) /
      (((descBoundedTupleCongr hlen t).1 j : ℚ) ^ q[j].abs) := by
  intro hlen
  rw [← Fintype.prod_equiv (finCongr hlen)]
  intro j
  have hj : j.1 < q.length := hlen ▸ j.2
  have habs : (integralSignedList q)[j].abs = (q[j.1]'hj).abs := by
    rw [Fin.getElem_fin]
    simp only [integralSignedList, List.getElem_ofFn]
    cases q[j.1]'hj <;> simp [mkSignedIdx, signedIdxAbs] <;> split_ifs <;> simp
  have ht1 : (descBoundedTupleCongr hlen t).1 ((finCongr hlen) j) = t.1 j := by
    dsimp only [descBoundedTupleCongr]; congr 1
  have ht2 : (if h : ((finCongr hlen) j).1 + 1 < q.length then
      (descBoundedTupleCongr hlen t).1 ⟨((finCongr hlen) j).1 + 1, h⟩ else 0) =
      if hj' : j.1 + 1 < (integralSignedList q).length then t.1 ⟨j.1 + 1, hj'⟩ else 0 := by
    have hval : ((finCongr hlen) j).1 = j.1 := rfl
    split_ifs with h1 h2
    · dsimp only [descBoundedTupleCongr]; congr 1
    · rw [hval] at h1; omega
    · rw [hval] at h1; omega
    · rfl
  rw [ht1, ht2, habs]; rfl

private lemma fin_cons_mk_succ {n : ℕ} {α : Fin (n + 1) → Sort*} (a : α 0)
    (b : ∀ i : Fin n, α i.succ) (k : ℕ) (h : k + 1 < n + 1) :
    Fin.cons a b ⟨k + 1, h⟩ = b ⟨k, Nat.lt_of_succ_lt_succ h⟩ := rfl

private lemma eulerCoeff_blockWord_mul (x : SignedIndex) (u : Word3) {n : ℕ} (hn : n ≠ 0) :
    eulerCoeff (blockWordOfSigned x * u) n =
      ∑ m ∈ Finset.range n,
        ((signedIndexRingSign ℚ x ^ (n - m)) / ((n : ℚ) ^ x.abs)) * eulerCoeff u m := by
  cases x with
  | pos a =>
    rw [blockWordOfSigned_pos, mul_assoc]
    have h1 : eulerCoeff (FreeMonoid.of .zero ^ (a.1 - 1) * (FreeMonoid.of .pos * u)) n =
        ((n : ℚ) ^ (a.1 - 1))⁻¹ * eulerCoeff (FreeMonoid.of .pos * u) n :=
      iterCoeff_zero_pow_mul false (a.1 - 1) _ hn
    have hpow : (n : ℚ) ^ (a.1 - 1) * (n : ℚ) = (n : ℚ) ^ (a : ℕ) := by
      rw [← pow_succ]; congr 1; exact Nat.sub_add_cancel a.pos
    have hinv : ((n : ℚ) ^ (a.1 - 1))⁻¹ * ((n : ℚ))⁻¹ = ((n : ℚ) ^ (a : ℕ))⁻¹ := by
      rw [← mul_inv, hpow]
    rw [h1, eulerCoeff_pos_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [signedIndexRingSign_def, SignedIndex.pos_abs, one_pow, div_eq_mul_inv, one_mul,
      ← mul_assoc, hinv]
  | neg a =>
    rw [blockWordOfSigned_neg, mul_assoc]
    have h1 : eulerCoeff (FreeMonoid.of .zero ^ (a.1 - 1) * (FreeMonoid.of .neg * u)) n =
        ((n : ℚ) ^ (a.1 - 1))⁻¹ * eulerCoeff (FreeMonoid.of .neg * u) n :=
      iterCoeff_zero_pow_mul false (a.1 - 1) _ hn
    have hpow : (n : ℚ) ^ (a.1 - 1) * (n : ℚ) = (n : ℚ) ^ (a : ℕ) := by
      rw [← pow_succ]; congr 1; exact Nat.sub_add_cancel a.pos
    have hinv : ((n : ℚ) ^ (a.1 - 1))⁻¹ * ((n : ℚ))⁻¹ = ((n : ℚ) ^ (a : ℕ))⁻¹ := by
      rw [← mul_inv, hpow]
    rw [h1, eulerCoeff_neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [signedIndexRingSign_def, SignedIndex.neg_abs, div_eq_mul_inv]
    rw [← mul_assoc, ← mul_assoc, hinv]; ring

private lemma eulerCoeff_wordOfSignedList (s : List SignedIndex) (m : ℕ) :
    eulerCoeff (wordOfSignedList s) m =
      match s with
      | [] => if m = 0 then 1 else 0
      | x :: rest =>
        if m = 0 then 0
        else
          ∑ t : DescBoundedTuple m rest.length,
            ((signedIndexRingSign ℚ x ^
                (m - if hj : 0 < rest.length then t.1 ⟨0, hj⟩ else 0)) /
              ((m : ℚ) ^ x.abs)) *
            ∏ j : Fin rest.length,
              (signedIndexRingSign ℚ rest[j] ^
                (t.1 j - if hj : j.1 + 1 < rest.length then t.1 ⟨j.1 + 1, hj⟩ else 0)) /
              ((t.1 j : ℚ) ^ rest[j].abs) := by
  induction s generalizing m with
  | nil => exact eulerCoeff_one m
  | cons x rest ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hne1 : wordOfSignedList (x :: rest) ≠ 1 := fun h ↦ by
        have := congrArg wordDepth h
        rw [wordDepth_wordOfSignedList] at this; simp [wordDepth_one] at this
      exact iterCoeff_zero_of_ne_one false hne1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0, wordOfSignedList_cons,
        eulerCoeff_blockWord_mul x _ hm0]
      cases rest with
      | nil =>
        simp_rw [ih]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
        simp only [List.length_nil, lt_self_iff_false, ↓reduceDIte, Nat.sub_zero]
        rw [Finset.sum_eq_single 0]
        · have hprod : ∀ t : DescBoundedTuple m 0,
              (∏ j : Fin 0, (signedIndexRingSign ℚ ([] : List SignedIndex)[j] ^
                (t.1 j - if hj : j.1 + 1 < 0 then t.1 ⟨j.1 + 1, hj⟩ else 0)) /
                ((t.1 j : ℚ) ^ ([] : List SignedIndex)[j].abs)) = 1 :=
            fun _ ↦ Finset.prod_eq_one fun j _ ↦ Fin.elim0 j
          simp_rw [hprod]
          simp only [↓reduceIte, Nat.sub_zero, mul_one, Finset.sum_const, Finset.card_univ,
            card_descBoundedTuple_zero, one_smul]
        · intro r _ hr0; simp only [hr0, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hm0)) h
      | cons y ys =>
        simp_rw [ih]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
        have hIoo : Finset.range m = insert 0 (Finset.Ioo 0 m) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
        rw [hIoo, Finset.sum_insert (by simp)]
        simp only [↓reduceIte, mul_zero, zero_add]
        have hstep :
            (∑ r ∈ Finset.Ioo 0 m,
              ((signedIndexRingSign ℚ x ^ (m - r)) / ((m : ℚ) ^ x.abs)) *
                if r = 0 then 0 else
                  ∑ t : DescBoundedTuple r ys.length,
                    ((signedIndexRingSign ℚ y ^
                        (r - if hj : 0 < ys.length then t.1 ⟨0, hj⟩ else 0)) /
                      ((r : ℚ) ^ y.abs)) *
                    ∏ j : Fin ys.length,
                      (signedIndexRingSign ℚ ys[j] ^
                        (t.1 j - if hj : j.1 + 1 < ys.length then t.1 ⟨j.1 + 1, hj⟩ else 0)) /
                      ((t.1 j : ℚ) ^ ys[j].abs)) =
            ∑ r ∈ Finset.Ioo 0 m, ∑ t : DescBoundedTuple r ys.length,
              ((signedIndexRingSign ℚ x ^ (m - r)) / ((m : ℚ) ^ x.abs)) *
                (((signedIndexRingSign ℚ y ^
                    (r - if hj : 0 < ys.length then t.1 ⟨0, hj⟩ else 0)) /
                  ((r : ℚ) ^ y.abs)) *
                ∏ j : Fin ys.length,
                  (signedIndexRingSign ℚ ys[j] ^
                    (t.1 j - if hj : j.1 + 1 < ys.length then t.1 ⟨j.1 + 1, hj⟩ else 0)) /
                  ((t.1 j : ℚ) ^ ys[j].abs)) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr0 : r ≠ 0 := by have := (Finset.mem_Ioo.mp hr).1; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0, Finset.mul_sum]
        rw [hstep, Finset.sum_sigma']
        refine Finset.sum_bij
          (fun p hp ↦ (descBoundedTupleHeadEquiv m ys.length).symm
            ⟨⟨p.1, (Finset.mem_sigma.mp hp).1⟩, p.2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ _ p₂ _ heq
          have h1 : p₁.1 = p₂.1 :=
            congrArg (fun n : DescBoundedTuple m (ys.length + 1) ↦ n.1 0) heq
          obtain ⟨r₁, t₁⟩ := p₁; obtain ⟨r₂, t₂⟩ := p₂; dsimp only at h1; subst h1
          have h2 : t₁ = t₂ := Subtype.ext <| funext fun k ↦
            congrArg (fun n : DescBoundedTuple m (ys.length + 1) ↦ n.1 k.succ) heq
          subst h2; rfl
        · intro n _
          exact ⟨⟨n.1 0, ((descBoundedTupleHeadEquiv m ys.length) n).2⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_Ioo.mpr (n.2.2 0), Finset.mem_univ _⟩,
            (descBoundedTupleHeadEquiv m ys.length).symm_apply_apply n⟩
        · intro _ _
          dsimp only [descBoundedTupleHeadEquiv, Equiv.coe_fn_symm_mk]
          congr 1; simp [Fin.prod_univ_succ, div_mul_div_comm, fin_cons_mk_succ]; rfl

private lemma sum_range_eulerCoeff_wordOfSignedList (s : List SignedIndex) (M : ℕ) (hM : 0 < M) :
    (∑ m ∈ Finset.range M, eulerCoeff (wordOfSignedList s) m) =
      ∑ t : DescBoundedTuple M s.length,
        ∏ j : Fin s.length,
          (signedIndexRingSign ℚ s[j] ^
            (t.1 j - if hj : j.1 + 1 < s.length then t.1 ⟨j.1 + 1, hj⟩ else 0)) /
          ((t.1 j : ℚ) ^ s[j].abs) := by
  simp_rw [eulerCoeff_wordOfSignedList]
  cases s with
  | nil =>
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, List.length_nil]
      have hprod : ∀ t : DescBoundedTuple M 0,
          (∏ j : Fin 0, (signedIndexRingSign ℚ ([] : List SignedIndex)[j] ^
            (t.1 j - if hj : j.1 + 1 < 0 then t.1 ⟨j.1 + 1, hj⟩ else 0)) /
            ((t.1 j : ℚ) ^ ([] : List SignedIndex)[j].abs)) = 1 :=
        fun _ ↦ Finset.prod_eq_one fun j _ ↦ Fin.elim0 j
      simp_rw [hprod]
      rw [Finset.sum_const, Finset.card_univ, card_descBoundedTuple_zero, one_smul]
    · intro m _ hm0; simp only [hm0, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_range.mpr hM) h
  | cons x rest =>
    have hIoo : Finset.range M = insert 0 (Finset.Ioo 0 M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hIoo, Finset.sum_insert (by simp)]
    simp only [↓reduceIte, zero_add]
    have hdrop :
        (∑ m ∈ Finset.Ioo 0 M,
          if m = 0 then 0 else
            ∑ t : DescBoundedTuple m rest.length,
              ((signedIndexRingSign ℚ x ^
                  (m - if hj : 0 < rest.length then t.1 ⟨0, hj⟩ else 0)) /
                ((m : ℚ) ^ x.abs)) *
              ∏ j : Fin rest.length,
                (signedIndexRingSign ℚ rest[j] ^
                  (t.1 j - if hj : j.1 + 1 < rest.length then t.1 ⟨j.1 + 1, hj⟩ else 0)) /
                ((t.1 j : ℚ) ^ rest[j].abs)) =
        ∑ m ∈ Finset.Ioo 0 M, ∑ t : DescBoundedTuple m rest.length,
          ((signedIndexRingSign ℚ x ^
              (m - if hj : 0 < rest.length then t.1 ⟨0, hj⟩ else 0)) /
            ((m : ℚ) ^ x.abs)) *
          ∏ j : Fin rest.length,
            (signedIndexRingSign ℚ rest[j] ^
              (t.1 j - if hj : j.1 + 1 < rest.length then t.1 ⟨j.1 + 1, hj⟩ else 0)) /
            ((t.1 j : ℚ) ^ rest[j].abs) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by have := (Finset.mem_Ioo.mp hm).1; omega
      simp only [hm0, ↓reduceIte]
    rw [hdrop, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p hp ↦ (descBoundedTupleHeadEquiv M rest.length).symm
        ⟨⟨p.1, (Finset.mem_sigma.mp hp).1⟩, p.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1 = p₂.1 := congrArg (fun n : DescBoundedTuple M (rest.length + 1) ↦ n.1 0) heq
      obtain ⟨m₁, t₁⟩ := p₁; obtain ⟨m₂, t₂⟩ := p₂; dsimp only at h1; subst h1
      have h2 : t₁ = t₂ := Subtype.ext <| funext fun k ↦
        congrArg (fun n : DescBoundedTuple M (rest.length + 1) ↦ n.1 k.succ) heq
      subst h2; rfl
    · intro n _
      exact ⟨⟨n.1 0, ((descBoundedTupleHeadEquiv M rest.length) n).2⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_Ioo.mpr (n.2.2 0), Finset.mem_univ _⟩,
        (descBoundedTupleHeadEquiv M rest.length).symm_apply_apply n⟩
    · intro _ _
      dsimp only [descBoundedTupleHeadEquiv, Equiv.coe_fn_symm_mk]
      simp [Fin.prod_univ_succ, div_mul_div_comm, fin_cons_mk_succ]; rfl

/-- Prime-$p$ coefficient extraction for $Li_{\mathbf{q}(\mathtt{x}_1 \mathbf{w})}(X)$
(`main.tex` lines 443--456). -/
theorem coeff_p_eulerPowerSeries_pos_mul {w : Word3} (hw : IsAdmissibleTailWord w)
    {p : ℕ} (hp : p.Prime) :
    PowerSeries.coeff p (eulerPowerSeries (FreeMonoid.of .pos * w)) =
      (1 / (p : ℚ)) * descTruncatedEulerSum ℚ p (signedListOfWord (wordToSeries w)) := by
  rw [coeff_eulerPowerSeries, eulerCoeff_pos_mul, ← Finset.mul_sum, one_div]; congr 1
  set q := signedListOfWord (wordToSeries w)
  have hw_eq : w = wordOfSignedList (integralSignedList q) := by
    have h1 := (wordToIntegral_wordToSeries hw).symm; rwa [wordToIntegral_eq] at h1
  rw [hw_eq, sum_range_eulerCoeff_wordOfSignedList _ p hp.pos, descTruncatedEulerSum_def]
  have hlen : (integralSignedList q).length = q.length := integralSignedList_length q
  rw [← Fintype.sum_equiv (descBoundedTupleCongr hlen)]
  intro t
  rw [prod_descBoundedTupleCongr q (fun cur nxt ↦ cur - nxt)]
  simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib]; congr 1
  let f : ℕ → ℕ := fun k ↦ if hk : k < q.length then t.1 ⟨k, hlen.symm ▸ hk⟩ else 0
  have htel := prod_integralSignedList_telescoping_sub q
    (fun k ↦ f k - f (k + 1)) f 1 le_rfl (fun k _ ↦ one_mul _)
    (fun a ha b hb hab ↦ by
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      by_cases hbq : b < q.length
      · simp only [f, dite_eq_left (lt_of_le_of_lt hab hbq), dite_eq_left hbq]
        exact t.2.1.antitone hab
      · simp only [f, dite_eq_right hbq]; exact Nat.zero_le _)
    (by simp [f])
  change ∏ j : Fin q.length,
      signedIndexRingSign ℚ (integralSignedList q)[j] ^
        (t.1 ⟨j.1, hlen.symm ▸ j.2⟩ -
          if hj : j.1 + 1 < q.length then t.1 ⟨j.1 + 1, hlen.symm ▸ hj⟩ else 0) =
    ∏ j : Fin q.length,
      signedIndexRingSign ℚ q[j] ^ t.1 ⟨j.1, hlen.symm ▸ j.2⟩
  simpa [f] using htel

private lemma altTCoeff_blockWord_mul (x : SignedIndex) (u : Word3) {n : ℕ} (hn : n ≠ 0) :
    altTCoeff (blockWordOfSigned x * u) n =
      ∑ k ∈ Finset.range ((n + 1) / 2),
        ((signedIndexRingSign ℚ x ^ k) / ((n : ℚ) ^ x.abs)) * altTCoeff u (n - (2 * k + 1)) := by
  cases x with
  | pos a =>
    rw [blockWordOfSigned_pos, mul_assoc]
    have h1 : altTCoeff (FreeMonoid.of .zero ^ (a.1 - 1) * (FreeMonoid.of .pos * u)) n =
        ((n : ℚ) ^ (a.1 - 1))⁻¹ * altTCoeff (FreeMonoid.of .pos * u) n :=
      iterCoeff_zero_pow_mul true (a.1 - 1) _ hn
    have hpow : (n : ℚ) ^ (a.1 - 1) * (n : ℚ) = (n : ℚ) ^ (a : ℕ) := by
      rw [← pow_succ]; congr 1; exact Nat.sub_add_cancel a.pos
    have hinv : ((n : ℚ) ^ (a.1 - 1))⁻¹ * ((n : ℚ))⁻¹ = ((n : ℚ) ^ (a : ℕ))⁻¹ := by
      rw [← mul_inv, hpow]
    rw [h1, altTCoeff_pos_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [signedIndexRingSign_def, SignedIndex.pos_abs, one_pow, div_eq_mul_inv, one_mul,
      ← mul_assoc, hinv]
  | neg a =>
    rw [blockWordOfSigned_neg, mul_assoc]
    have h1 : altTCoeff (FreeMonoid.of .zero ^ (a.1 - 1) * (FreeMonoid.of .neg * u)) n =
        ((n : ℚ) ^ (a.1 - 1))⁻¹ * altTCoeff (FreeMonoid.of .neg * u) n :=
      iterCoeff_zero_pow_mul true (a.1 - 1) _ hn
    have hpow : (n : ℚ) ^ (a.1 - 1) * (n : ℚ) = (n : ℚ) ^ (a : ℕ) := by
      rw [← pow_succ]; congr 1; exact Nat.sub_add_cancel a.pos
    have hinv : ((n : ℚ) ^ (a.1 - 1))⁻¹ * ((n : ℚ))⁻¹ = ((n : ℚ) ^ (a : ℕ))⁻¹ := by
      rw [← mul_inv, hpow]
    rw [h1, altTCoeff_neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [signedIndexRingSign_def, SignedIndex.neg_abs, div_eq_mul_inv]
    rw [← mul_assoc, ← mul_assoc, hinv]; ring

private lemma sum_range_half_succ_eq_filter_range (M : ℕ) (f : ℕ → ℚ) :
    (∑ k ∈ Finset.range ((M + 1) / 2), f (M - (2 * k + 1))) =
      ∑ m ∈ Finset.range M with m % 2 = (M - 1) % 2, f m := by
  refine Finset.sum_bij (fun k _ ↦ M - (2 * k + 1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; have hklt := Finset.mem_range.mp hk
    simp only [Finset.mem_filter, Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂; omega
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
    refine ⟨(M - 1 - m) / 2, Finset.mem_range.mpr (by omega), by omega⟩

private lemma altTCoeff_wordOfSignedList (s : List SignedIndex) (m : ℕ) :
    altTCoeff (wordOfSignedList s) m =
      match s with
      | [] => if m = 0 then 1 else 0
      | x :: rest =>
        if m = 0 then 0
        else
          ∑ t : DescBoundedTuple m rest.length with
            IsMultipleTParity t.1 ∧ (rest = [] → m % 2 = 1) ∧
              (∀ h : rest ≠ [], t.1 ⟨0, List.length_pos_of_ne_nil h⟩ % 2 = (m - 1) % 2),
            ((signedIndexRingSign ℚ x ^
                ((m - (if hj : 0 < rest.length then t.1 ⟨0, hj⟩ else 0) - 1) / 2)) /
              ((m : ℚ) ^ x.abs)) *
            ∏ j : Fin rest.length,
              (signedIndexRingSign ℚ rest[j] ^
                ((t.1 j - (if hj : j.1 + 1 < rest.length then
                  t.1 ⟨j.1 + 1, hj⟩ else 0) - 1) / 2)) /
              ((t.1 j : ℚ) ^ rest[j].abs) := by
  induction s generalizing m with
  | nil => exact altTCoeff_one m
  | cons x rest ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hne1 : wordOfSignedList (x :: rest) ≠ 1 := fun h ↦ by
        have := congrArg wordDepth h
        rw [wordDepth_wordOfSignedList] at this; simp [wordDepth_one] at this
      exact iterCoeff_zero_of_ne_one true hne1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0, wordOfSignedList_cons,
        altTCoeff_blockWord_mul x _ hm0]
      have hsum_k :
          (∑ k ∈ Finset.range ((m + 1) / 2),
            ((signedIndexRingSign ℚ x ^ k) / ((m : ℚ) ^ x.abs)) *
              altTCoeff (wordOfSignedList rest) (m - (2 * k + 1))) =
          ∑ k ∈ Finset.range ((m + 1) / 2),
            ((signedIndexRingSign ℚ x ^ ((m - (m - (2 * k + 1)) - 1) / 2)) /
              ((m : ℚ) ^ x.abs)) *
              altTCoeff (wordOfSignedList rest) (m - (2 * k + 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt := Finset.mem_range.mp hk
        rw [show (m - (m - (2 * k + 1)) - 1) / 2 = k by omega]
      rw [hsum_k, sum_range_half_succ_eq_filter_range m (fun r ↦
        ((signedIndexRingSign ℚ x ^ ((m - r - 1) / 2)) / ((m : ℚ) ^ x.abs)) *
          altTCoeff (wordOfSignedList rest) r)]
      cases rest with
      | nil =>
        simp_rw [ih]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
        simp only [List.length_nil, lt_self_iff_false, ↓reduceDIte, Nat.sub_zero, ne_eq,
          not_true_eq_false, IsEmpty.forall_iff, and_true, forall_true_left]
        by_cases hm1 : m % 2 = 1
        · rw [Finset.sum_eq_single 0]
          · have hall : ∀ t : DescBoundedTuple m 0, IsMultipleTParity t.1 := fun _ j ↦ Fin.elim0 j
            have hprod : ∀ t : DescBoundedTuple m 0,
                (∏ j : Fin 0, (signedIndexRingSign ℚ ([] : List SignedIndex)[j] ^
                  (((t.1 j - if hj : j.1 + 1 < 0 then t.1 ⟨j.1 + 1, hj⟩ else 0) - 1) / 2)) /
                  ((t.1 j : ℚ) ^ ([] : List SignedIndex)[j].abs)) = 1 :=
              fun _ ↦ Finset.prod_eq_one fun j _ ↦ Fin.elim0 j
            simp_rw [hprod]
            simp only [↓reduceIte, Nat.sub_zero, mul_one, hm1, hall, and_self, Finset.filter_true,
              Finset.sum_const, Finset.card_univ, card_descBoundedTuple_zero, one_smul]
          · intro r _ hr0; simp only [hr0, ↓reduceIte, mul_zero]
          · intro h; simp only [Finset.mem_filter, Finset.mem_range] at h; omega
        · have hl0 : (∑ r ∈ Finset.range m with r % 2 = (m - 1) % 2,
              ((signedIndexRingSign ℚ x ^ ((m - r - 1) / 2)) / ((m : ℚ) ^ x.abs)) *
                if r = 0 then (1 : ℚ) else 0) = 0 :=
            Finset.sum_eq_zero fun r hr ↦ by
              simp only [Finset.mem_filter, Finset.mem_range] at hr
              have hr0 : r ≠ 0 := by omega
              simp only [hr0, ↓reduceIte, mul_zero]
          rw [hl0]; symm
          exact Finset.sum_eq_zero fun t ht ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; exact absurd ht.2 hm1
      | cons y ys =>
        simp_rw [ih]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
        have hsplit :
            (∑ r ∈ Finset.range m with r % 2 = (m - 1) % 2,
              ((signedIndexRingSign ℚ x ^ ((m - r - 1) / 2)) / ((m : ℚ) ^ x.abs)) *
                if r = 0 then 0 else
                  ∑ t : DescBoundedTuple r ys.length with
                    IsMultipleTParity t.1 ∧ (ys = [] → r % 2 = 1) ∧
                      (∀ h : ys ≠ [], t.1 ⟨0, List.length_pos_of_ne_nil h⟩ % 2 = (r - 1) % 2),
                    ((signedIndexRingSign ℚ y ^
                        ((r - (if hj : 0 < ys.length then t.1 ⟨0, hj⟩ else 0) - 1) / 2)) /
                      ((r : ℚ) ^ y.abs)) *
                    ∏ j : Fin ys.length,
                      (signedIndexRingSign ℚ ys[j] ^
                        ((t.1 j - (if hj : j.1 + 1 < ys.length then
                          t.1 ⟨j.1 + 1, hj⟩ else 0) - 1) / 2)) /
                      ((t.1 j : ℚ) ^ ys[j].abs)) =
            ∑ r ∈ Finset.Ioo 0 m with r % 2 = (m - 1) % 2,
              ((signedIndexRingSign ℚ x ^ ((m - r - 1) / 2)) / ((m : ℚ) ^ x.abs)) *
                ∑ t : DescBoundedTuple r ys.length with
                  IsMultipleTParity t.1 ∧ (ys = [] → r % 2 = 1) ∧
                    (∀ h : ys ≠ [], t.1 ⟨0, List.length_pos_of_ne_nil h⟩ % 2 = (r - 1) % 2),
                  ((signedIndexRingSign ℚ y ^
                      ((r - (if hj : 0 < ys.length then t.1 ⟨0, hj⟩ else 0) - 1) / 2)) /
                    ((r : ℚ) ^ y.abs)) *
                  ∏ j : Fin ys.length,
                    (signedIndexRingSign ℚ ys[j] ^
                      ((t.1 j - (if hj : j.1 + 1 < ys.length then
                        t.1 ⟨j.1 + 1, hj⟩ else 0) - 1) / 2)) /
                    ((t.1 j : ℚ) ^ ys[j].abs) := by
          calc
            _ = ∑ r ∈ Finset.Ioo 0 m with r % 2 = (m - 1) % 2,
                  ((signedIndexRingSign ℚ x ^ ((m - r - 1) / 2)) / ((m : ℚ) ^ x.abs)) *
                    if r = 0 then 0 else
                      ∑ t : DescBoundedTuple r ys.length with
                        IsMultipleTParity t.1 ∧ (ys = [] → r % 2 = 1) ∧
                          (∀ h : ys ≠ [], t.1 ⟨0, List.length_pos_of_ne_nil h⟩ % 2 = (r - 1) % 2),
                        ((signedIndexRingSign ℚ y ^
                            ((r - (if hj : 0 < ys.length then t.1 ⟨0, hj⟩ else 0) - 1) / 2)) /
                          ((r : ℚ) ^ y.abs)) *
                        ∏ j : Fin ys.length,
                          (signedIndexRingSign ℚ ys[j] ^
                            ((t.1 j - (if hj : j.1 + 1 < ys.length then
                              t.1 ⟨j.1 + 1, hj⟩ else 0) - 1) / 2)) /
                          ((t.1 j : ℚ) ^ ys[j].abs) := by
              symm
              refine Finset.sum_subset (fun r hr ↦ ?_) (fun r hr hnot ↦ ?_)
              · simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range] at hr ⊢
                exact ⟨hr.1.2, hr.2⟩
              · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, not_and] at hr hnot
                have hr0 : r = 0 := by omega
                simp [hr0]
            _ = _ := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hr0 : r ≠ 0 := by
                have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hr).1).1; omega
              simp only [hr0, ↓reduceIte]
        have hmul_in :
            (∑ r ∈ Finset.Ioo 0 m with r % 2 = (m - 1) % 2,
              ((signedIndexRingSign ℚ x ^ ((m - r - 1) / 2)) / ((m : ℚ) ^ x.abs)) *
                ∑ t ∈ Finset.univ.filter (fun t : DescBoundedTuple r ys.length ↦
                  IsMultipleTParity t.1 ∧ (ys = [] → r % 2 = 1) ∧
                    (∀ h : ys ≠ [],
                      t.1 ⟨0, List.length_pos_of_ne_nil h⟩ % 2 = (r - 1) % 2)),
                  ((signedIndexRingSign ℚ y ^
                      ((r - (if hj : 0 < ys.length then t.1 ⟨0, hj⟩ else 0) - 1) / 2)) /
                    ((r : ℚ) ^ y.abs)) *
                  ∏ j : Fin ys.length,
                    (signedIndexRingSign ℚ ys[j] ^
                      ((t.1 j - (if hj : j.1 + 1 < ys.length then
                        t.1 ⟨j.1 + 1, hj⟩ else 0) - 1) / 2)) /
                    ((t.1 j : ℚ) ^ ys[j].abs)) =
            ∑ r ∈ Finset.Ioo 0 m with r % 2 = (m - 1) % 2,
              ∑ t ∈ Finset.univ.filter (fun t : DescBoundedTuple r ys.length ↦
                IsMultipleTParity t.1 ∧ (ys = [] → r % 2 = 1) ∧
                  (∀ h : ys ≠ [],
                    t.1 ⟨0, List.length_pos_of_ne_nil h⟩ % 2 = (r - 1) % 2)),
                ((signedIndexRingSign ℚ x ^ ((m - r - 1) / 2)) / ((m : ℚ) ^ x.abs)) *
                  (((signedIndexRingSign ℚ y ^
                      ((r - (if hj : 0 < ys.length then t.1 ⟨0, hj⟩ else 0) - 1) / 2)) /
                    ((r : ℚ) ^ y.abs)) *
                  ∏ j : Fin ys.length,
                    (signedIndexRingSign ℚ ys[j] ^
                      ((t.1 j - (if hj : j.1 + 1 < ys.length then
                        t.1 ⟨j.1 + 1, hj⟩ else 0) - 1) / 2)) /
                    ((t.1 j : ℚ) ^ ys[j].abs)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        rw [hsplit, hmul_in, Finset.sum_sigma']
        refine Finset.sum_bij
          (fun p hp ↦ (descBoundedTupleHeadEquiv m ys.length).symm
            ⟨⟨p.1, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1⟩, p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          have hp_mem := Finset.mem_sigma.mp hp
          have hr_f := Finset.mem_filter.mp hp_mem.1; have ht_f := (Finset.mem_filter.mp hp_mem.2).2
          simp only [Finset.mem_filter, Finset.mem_univ, List.length_cons, ne_eq, reduceCtorEq,
            not_false_eq_true, forall_true_left, true_and, descBoundedTupleHeadEquiv,
            Equiv.coe_fn_symm_mk]
          refine ⟨fun j ↦ ?_, False.elim, hr_f.2⟩
          cases j using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero]
            have hrpos : 0 < p.1 := (Finset.mem_Ioo.mp hr_f.1).1
            cases ys with
            | nil =>
              have h1 := ht_f.2.1 rfl
              simp only [List.length_nil] at h1 ⊢; omega
            | cons z zs =>
              have h0 := ht_f.1 ⟨0, Nat.succ_pos _⟩
              have h1 := ht_f.2.2 (List.cons_ne_nil z zs)
              simp only [List.length_cons, Fin.val_zero, tsub_zero] at h0 ⊢; omega
          | succ k => simpa [Nat.succ_sub_succ] using ht_f.1 k
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : p₁.1 = p₂.1 :=
            congrArg (fun n : DescBoundedTuple m (ys.length + 1) ↦ n.1 0) heq
          obtain ⟨r₁, t₁⟩ := p₁; obtain ⟨r₂, t₂⟩ := p₂; dsimp only at h1; subst h1
          have h2 : t₁ = t₂ := Subtype.ext <| funext fun k ↦
            congrArg (fun n : DescBoundedTuple m (ys.length + 1) ↦ n.1 k.succ) heq
          subst h2; rfl
        · intro n hn
          have hn_f := (Finset.mem_filter.mp hn).2
          have hr_mem :
              n.1 0 ∈ Finset.filter (fun r ↦ r % 2 = (m - 1) % 2) (Finset.Ioo 0 m) :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_Ioo.mpr (n.2.2 0), hn_f.2.2 (List.cons_ne_nil y ys)⟩
          let t' : DescBoundedTuple (n.1 0) ys.length :=
            ((descBoundedTupleHeadEquiv m ys.length) n).2
          have ht'_mem : t' ∈ Finset.univ.filter (fun t : DescBoundedTuple (n.1 0) ys.length ↦
              IsMultipleTParity t.1 ∧ (ys = [] → n.1 0 % 2 = 1) ∧
                (∀ h : ys ≠ [],
                  t.1 ⟨0, List.length_pos_of_ne_nil h⟩ % 2 = (n.1 0 - 1) % 2)) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, t', descBoundedTupleHeadEquiv,
              Equiv.coe_fn_mk]
            refine ⟨fun k ↦ by simpa [Nat.succ_sub_succ] using hn_f.1 k.succ, ?_, ?_⟩
            · rintro rfl; simpa using hn_f.1 0
            · intro hne
              have h0 := hn_f.1 0
              have h1 := hn_f.1 ⟨1, Nat.succ_lt_succ (List.length_pos_of_ne_nil hne)⟩
              have hlt :=
                n.2.1 (Fin.succ_pos (⟨0, List.length_pos_of_ne_nil hne⟩ : Fin ys.length))
              simp only [List.length_cons, Fin.val_zero, Fin.succ_mk, zero_add, tsub_zero,
                Nat.add_sub_cancel] at h0 h1 ⊢
              omega
          exact ⟨⟨n.1 0, t'⟩, Finset.mem_sigma.mpr ⟨hr_mem, ht'_mem⟩,
            (descBoundedTupleHeadEquiv m ys.length).symm_apply_apply n⟩
        · intro p _
          dsimp only [descBoundedTupleHeadEquiv, Equiv.coe_fn_symm_mk]
          congr 1; simp [Fin.prod_univ_succ, div_mul_div_comm, fin_cons_mk_succ]; rfl

private lemma sum_range_altTCoeff_wordOfSignedList (s : List SignedIndex) (M : ℕ) :
    (∑ k ∈ Finset.range ((M + 1) / 2), altTCoeff (wordOfSignedList s) (M - (2 * k + 1))) =
      ∑ t : DescBoundedTuple M s.length with
        IsMultipleTParity t.1 ∧ (s = [] → M % 2 = 1) ∧
          (∀ h : s ≠ [], t.1 ⟨0, List.length_pos_of_ne_nil h⟩ % 2 = (M - 1) % 2),
        ∏ j : Fin s.length,
          (signedIndexRingSign ℚ s[j] ^
            ((t.1 j - (if hj : j.1 + 1 < s.length then t.1 ⟨j.1 + 1, hj⟩ else 0) - 1) / 2)) /
          ((t.1 j : ℚ) ^ s[j].abs) := by
  rw [sum_range_half_succ_eq_filter_range]
  simp_rw [altTCoeff_wordOfSignedList]
  cases s with
  | nil =>
    by_cases hM : M % 2 = 1
    · rw [Finset.sum_eq_single 0]
      · have hall : ∀ t : DescBoundedTuple M 0, IsMultipleTParity t.1 := fun _ j ↦ Fin.elim0 j
        simp only [List.length_nil, Finset.univ_eq_empty, Finset.prod_empty, ↓reduceIte, hM, hall,
          ne_eq, not_true_eq_false, IsEmpty.forall_iff, imp_self, and_self, Finset.filter_true,
          Finset.sum_const, Finset.card_univ, card_descBoundedTuple_zero, one_smul]
      · intro m _ hm0; simp only [hm0, ↓reduceIte]
      · intro h; simp only [Finset.mem_filter, Finset.mem_range] at h; omega
    · have h1 : (∑ m ∈ Finset.range M with m % 2 = (M - 1) % 2,
          if m = 0 then (1 : ℚ) else 0) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hm
          have hm0 : m ≠ 0 := by omega
          simp only [hm0, ↓reduceIte]
      rw [h1]; symm
      exact Finset.sum_eq_zero fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact absurd (ht.2.1 trivial) hM
  | cons x rest =>
    have hsplit :
        (∑ m ∈ Finset.range M with m % 2 = (M - 1) % 2,
          if m = 0 then 0 else
            ∑ t : DescBoundedTuple m rest.length with
              IsMultipleTParity t.1 ∧ (rest = [] → m % 2 = 1) ∧
                (∀ h : rest ≠ [], t.1 ⟨0, List.length_pos_of_ne_nil h⟩ % 2 = (m - 1) % 2),
              ((signedIndexRingSign ℚ x ^
                  ((m - (if hj : 0 < rest.length then t.1 ⟨0, hj⟩ else 0) - 1) / 2)) /
                ((m : ℚ) ^ x.abs)) *
              ∏ j : Fin rest.length,
                (signedIndexRingSign ℚ rest[j] ^
                  ((t.1 j - (if hj : j.1 + 1 < rest.length then
                    t.1 ⟨j.1 + 1, hj⟩ else 0) - 1) / 2)) /
                ((t.1 j : ℚ) ^ rest[j].abs)) =
        ∑ m ∈ Finset.Ioo 0 M with m % 2 = (M - 1) % 2,
          ∑ t : DescBoundedTuple m rest.length with
            IsMultipleTParity t.1 ∧ (rest = [] → m % 2 = 1) ∧
              (∀ h : rest ≠ [], t.1 ⟨0, List.length_pos_of_ne_nil h⟩ % 2 = (m - 1) % 2),
            ((signedIndexRingSign ℚ x ^
                ((m - (if hj : 0 < rest.length then t.1 ⟨0, hj⟩ else 0) - 1) / 2)) /
              ((m : ℚ) ^ x.abs)) *
            ∏ j : Fin rest.length,
              (signedIndexRingSign ℚ rest[j] ^
                ((t.1 j - (if hj : j.1 + 1 < rest.length then
                  t.1 ⟨j.1 + 1, hj⟩ else 0) - 1) / 2)) /
              ((t.1 j : ℚ) ^ rest[j].abs) := by
      calc
        _ = ∑ m ∈ Finset.Ioo 0 M with m % 2 = (M - 1) % 2,
              if m = 0 then 0 else
                ∑ t : DescBoundedTuple m rest.length with
                  IsMultipleTParity t.1 ∧ (rest = [] → m % 2 = 1) ∧
                    (∀ h : rest ≠ [], t.1 ⟨0, List.length_pos_of_ne_nil h⟩ % 2 = (m - 1) % 2),
                  ((signedIndexRingSign ℚ x ^
                      ((m - (if hj : 0 < rest.length then t.1 ⟨0, hj⟩ else 0) - 1) / 2)) /
                    ((m : ℚ) ^ x.abs)) *
                  ∏ j : Fin rest.length,
                    (signedIndexRingSign ℚ rest[j] ^
                      ((t.1 j - (if hj : j.1 + 1 < rest.length then
                        t.1 ⟨j.1 + 1, hj⟩ else 0) - 1) / 2)) /
                    ((t.1 j : ℚ) ^ rest[j].abs) := by
          symm
          refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range] at hm ⊢
            exact ⟨hm.1.2, hm.2⟩
          · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, not_and] at hm hnot
            have hm0 : m = 0 := by omega
            simp [hm0]
        _ = _ := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm0 : m ≠ 0 := by
            have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).1; omega
          simp only [hm0, ↓reduceIte]
    rw [hsplit, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p hp ↦ (descBoundedTupleHeadEquiv M rest.length).symm
        ⟨⟨p.1, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1⟩, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      have hp_mem := Finset.mem_sigma.mp hp
      have hm_f := Finset.mem_filter.mp hp_mem.1; have ht_f := (Finset.mem_filter.mp hp_mem.2).2
      simp only [Finset.mem_filter, Finset.mem_univ, List.length_cons, ne_eq, reduceCtorEq,
        not_false_eq_true, forall_true_left, true_and, descBoundedTupleHeadEquiv,
        Equiv.coe_fn_symm_mk]
      refine ⟨fun j ↦ ?_, False.elim, hm_f.2⟩
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        cases rest with
        | nil =>
          have h1 := ht_f.2.1 rfl
          simp only [List.length_nil] at h1 ⊢; omega
        | cons y ys =>
          have h0 := ht_f.1 ⟨0, Nat.succ_pos _⟩
          have h1 := ht_f.2.2 (List.cons_ne_nil y ys)
          simp only [List.length_cons, Fin.val_zero, tsub_zero] at h0 ⊢
          have hmpos : 0 < p.1 := (Finset.mem_Ioo.mp hm_f.1).1; omega
      | succ k => simpa [Nat.succ_sub_succ] using ht_f.1 k
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 = p₂.1 := congrArg (fun n : DescBoundedTuple M (rest.length + 1) ↦ n.1 0) heq
      obtain ⟨m₁, t₁⟩ := p₁; obtain ⟨m₂, t₂⟩ := p₂; dsimp only at h1; subst h1
      have h2 : t₁ = t₂ := Subtype.ext <| funext fun k ↦
        congrArg (fun n : DescBoundedTuple M (rest.length + 1) ↦ n.1 k.succ) heq
      subst h2; rfl
    · intro n hn
      have hn_f := (Finset.mem_filter.mp hn).2
      have hm_mem : n.1 0 ∈ Finset.filter (fun m ↦ m % 2 = (M - 1) % 2) (Finset.Ioo 0 M) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr (n.2.2 0), hn_f.2.2 (List.cons_ne_nil x rest)⟩
      let t' : DescBoundedTuple (n.1 0) rest.length :=
        ((descBoundedTupleHeadEquiv M rest.length) n).2
      have ht'_mem : t' ∈ Finset.univ.filter (fun t : DescBoundedTuple (n.1 0) rest.length ↦
          IsMultipleTParity t.1 ∧ (rest = [] → n.1 0 % 2 = 1) ∧
            (∀ h : rest ≠ [], t.1 ⟨0, List.length_pos_of_ne_nil h⟩ % 2 = (n.1 0 - 1) % 2)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, t', descBoundedTupleHeadEquiv,
          Equiv.coe_fn_mk]
        refine ⟨fun k ↦ by simpa [Nat.succ_sub_succ] using hn_f.1 k.succ, ?_, ?_⟩
        · rintro rfl; simpa using hn_f.1 0
        · intro hne
          have h0 := hn_f.1 0
          have h1 := hn_f.1 ⟨1, Nat.succ_lt_succ (List.length_pos_of_ne_nil hne)⟩
          have hlt := n.2.1 (Fin.succ_pos (⟨0, List.length_pos_of_ne_nil hne⟩ : Fin rest.length))
          simp only [List.length_cons, Fin.val_zero, Fin.succ_mk, zero_add, tsub_zero,
            Nat.add_sub_cancel] at h0 h1 ⊢
          omega
      exact ⟨⟨n.1 0, t'⟩, Finset.mem_sigma.mpr ⟨hm_mem, ht'_mem⟩,
        (descBoundedTupleHeadEquiv M rest.length).symm_apply_apply n⟩
    · intro p _
      dsimp only [descBoundedTupleHeadEquiv, Equiv.coe_fn_symm_mk]
      simp [Fin.prod_univ_succ, div_mul_div_comm, fin_cons_mk_succ]; rfl

/-- Prime-$p$ coefficient extraction for $T_\shuffle(\mathtt{y}_1 \mathbf{w}; X)$ when
$\mathrm{dep}(\mathbf{w})$ is even and $p$ is an odd prime (`main.tex` lines 503--508). -/
theorem coeff_p_altTPowerSeries_pos_mul {w : Word3} (hw : IsAdmissibleTailWord w)
    (hdepth : Even (wordDepth w)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    PowerSeries.coeff p (altTPowerSeries (FreeMonoid.of .pos * w)) =
      (1 / (p : ℚ)) * descTruncatedAltT ℚ p (signedListOfWord (wordToSeries w)) := by
  rw [coeff_altTPowerSeries, altTCoeff_pos_mul, ← Finset.mul_sum, one_div]; congr 1
  set q := signedListOfWord (wordToSeries w)
  have hw_eq : w = wordOfSignedList (integralSignedList q) := by
    have h1 := (wordToIntegral_wordToSeries hw).symm; rwa [wordToIntegral_eq] at h1
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hq_even : Even q.length := by
    have h1 : wordDepth (wordToSeries w) = q.length := by
      rw [← wordOfSignedList_signedListOfWord (isAdmissibleTailWord_wordToSeries w),
        wordDepth_wordOfSignedList]
    have h2 : wordDepth (wordToSeries w) = wordDepth w := by
      rw [wordToSeries_eq, wordDepth_wordOfSignedList, seriesSignedList, List.length_ofFn,
        ← wordDepth_wordOfSignedList, wordOfSignedList_signedListOfWord hw]
    rwa [← h1, h2]
  rw [hw_eq, sum_range_altTCoeff_wordOfSignedList, descTruncatedAltT_def]
  have hlen : (integralSignedList q).length = q.length := integralSignedList_length q
  refine Finset.sum_bij (fun t _ ↦ descBoundedTupleCongr hlen t) ?_ ?_ ?_ ?_
  · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    intro j; simpa [descBoundedTupleCongr, hlen] using ht.1 (Fin.cast hlen.symm j)
  · intro _ _ _ _ h; exact (descBoundedTupleCongr hlen).injective h
  · intro t ht
    have ht_par := (Finset.mem_filter.mp ht).2
    refine ⟨(descBoundedTupleCongr hlen).symm t, ?_,
      (descBoundedTupleCongr hlen).apply_symm_apply t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun j ↦ by simpa [descBoundedTupleCongr, hlen] using ht_par (Fin.cast hlen j),
      fun _ ↦ hp_odd, ?_⟩
    intro hne
    have hq_ne : q ≠ [] := fun hq0 ↦ hne (by simp [hq0, integralSignedList])
    have h0 := ht_par ⟨0, List.length_pos_of_ne_nil hq_ne⟩
    have hval : ((descBoundedTupleCongr hlen).symm t).1 ⟨0, List.length_pos_of_ne_nil hne⟩ =
        t.1 ⟨0, List.length_pos_of_ne_nil hq_ne⟩ := rfl
    rw [hval]
    obtain ⟨k, hk⟩ := hq_even
    simp only [tsub_zero] at h0 ⊢; omega
  · intro t ht
    have ht_par := (Finset.mem_filter.mp ht).2.1
    rw [prod_descBoundedTupleCongr q (fun cur nxt ↦ (cur - nxt - 1) / 2)]
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib]; congr 1
    let f : ℕ → ℕ := fun k ↦
      if hk : k < q.length then t.1 ⟨k, hlen.symm ▸ hk⟩ - (q.length - k) else 0
    have hgap : ∀ a b : ℕ, (hb : b < q.length) → (hab : a ≤ b) →
        t.1 ⟨b, hlen.symm ▸ hb⟩ + (b - a) ≤ t.1 ⟨a, hlen.symm ▸ lt_of_le_of_lt hab hb⟩ := by
      intro a b hb hab
      induction b with
      | zero =>
        obtain rfl : a = 0 := Nat.le_zero.mp hab
        simp
      | succ b ihb =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
          have hb' : b < q.length := Nat.lt_of_succ_lt hb
          have h1 := ihb hb' hab'
          have h2 := t.2.1 (show (⟨b, hlen.symm ▸ hb'⟩ : Fin (integralSignedList q).length) <
            ⟨b + 1, hlen.symm ▸ hb⟩ from Nat.lt_succ_self b)
          omega
    have hlb : ∀ k : ℕ, (hk : k < q.length) → q.length - k ≤ t.1 ⟨k, hlen.symm ▸ hk⟩ := by
      intro k hk
      have hpos := (t.2.2 ⟨q.length - 1, by omega⟩).1
      have hg := hgap k (q.length - 1) (by omega) (by omega)
      omega
    have htel := prod_integralSignedList_telescoping_sub q
      (fun k ↦ (f k - f (k + 1)) / 2) f 2 (by decide)
      (fun k hk ↦ by
        simp only [f, dite_eq_left hk]; have hpk := ht_par ⟨k, hlen.symm ▸ hk⟩
        simp only [hlen] at hpk
        by_cases hk1 : k + 1 < q.length
        · rw [dite_eq_left hk1]; have hpk1 := ht_par ⟨k + 1, hlen.symm ▸ hk1⟩
          simp only [hlen] at hpk1
          have hlt := t.2.1 (show (⟨k, hlen.symm ▸ hk⟩ : Fin (integralSignedList q).length) <
            ⟨k + 1, hlen.symm ▸ hk1⟩ from Nat.lt_succ_self k)
          omega
        · rw [dite_eq_right hk1]; omega)
      (fun a ha b hb hab ↦ by
        simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
        by_cases hbq : b < q.length
        · have haq : a < q.length := lt_of_le_of_lt hab hbq
          simp only [f, dite_eq_left haq, dite_eq_left hbq]
          have hg := hgap a b hbq hab
          omega
        · simp only [f, dite_eq_right hbq]; exact Nat.zero_le _)
      (by simp [f])
    have hexp : ∀ j : Fin q.length,
        (f j.1 - f (j.1 + 1)) / 2 =
          ((t.1 ⟨j.1, hlen.symm ▸ j.2⟩ -
            if hj : j.1 + 1 < q.length then t.1 ⟨j.1 + 1, hlen.symm ▸ hj⟩ else 0) - 1) / 2 := by
      intro j
      simp only [f, dite_eq_left j.2]
      by_cases hj : j.1 + 1 < q.length
      · simp only [dite_eq_left hj]
        have hb1 := hlb (j.1 + 1) hj
        congr 1; omega
      · simp only [dite_eq_right hj, Nat.sub_zero]
        have hb0 := hlb j.1 j.2
        congr 1; omega
    change ∏ j : Fin q.length,
        signedIndexRingSign ℚ (integralSignedList q)[j] ^
          (((t.1 ⟨j.1, hlen.symm ▸ j.2⟩ -
            if hj : j.1 + 1 < q.length then t.1 ⟨j.1 + 1, hlen.symm ▸ hj⟩ else 0) - 1) / 2) =
      ∏ j : Fin q.length,
        signedIndexRingSign ℚ q[j] ^ ((t.1 ⟨j.1, hlen.symm ▸ j.2⟩ - (q.length - j.1)) / 2)
    simp_rw [← hexp]
    simpa [f] using htel

end GeneratingPowerSeries

end Papers.arxiv_2403_18075
