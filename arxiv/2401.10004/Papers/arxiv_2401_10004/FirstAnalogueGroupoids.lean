module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "Continuous Analogues for the
   Pochhammer Symbol", arXiv:2401.10004, https://arxiv.org/abs/2401.10004. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Groupoid.Cardinality
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2401_10004.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# First Continuous Analogue: Triangular Inversion, Groupoid Cardinalities, and Möbius Inversion

This module formalizes the combinatorial, finite-groupoid, and asymptotic results of Section 3
of Rafael Díaz, *Continuous Analogues for the Pochhammer Symbol* (`arXiv:2401.10004`):

1. **Lower-triangular matrix inversion (`\widetilde{s}_{n, k}` and `\widetilde{S}_{n, k}`)**:
   * `sum_sTildeFirst_mul_sTildeSecond` and `sum_sTildeSecond_mul_sTildeFirst`: mutual inverse
     identities `∑_{k ≤ l ≤ n} \widetilde{s}_{n, l} \widetilde{S}_{l, k} = δ_{n, k} =
     ∑_{k ≤ l ≤ n} \widetilde{S}_{n, l} \widetilde{s}_{l, k}`.
   * Boundary evaluations `sTildeSecond_zero_zero` and `sTildeSecond_succ_zero` (together with
     `sTildeSecond_self` exported from `Defs.lean`).
2. **Cardinalities of the finite action groupoids `G_{n, k}`, `G^e_{n, k}`, and `G^o_{n, k}`**:
   * `fintypeCard_signedPermGroup`: `|\mathbb{Z}_2^m \rtimes S_m| = 2^m m!`.
   * `ratCard_G_nk`: `|G_{n, k}| = (n - 1)^{2(n - k)} / (2^{n - k} (n - k)!)` for `1 ≤ k ≤ n`.
   * `ratCard_Ge_nk` and `ratCard_Go_nk`: exact multinomial sum formulas for `|G^e_{n, k}|` and
     `|G^o_{n, k}|` for `1 ≤ k < n`.
3. **Groupoid interpretation and Möbius inversion (Theorem `\label{2312a}` and Corollary)**:
   * `thm_2312a_a`: `\widetilde{s}_{n, k} = (-1)^{n - k} |G_{n, k}|` for `1 ≤ k ≤ n`.
   * `thm_2312a_b`: `\widetilde{S}_{n, k} = (-1)^{n - k} (|G^e_{n, k}| - |G^o_{n, k}|)` for
     `1 ≤ k < n`, proved via Möbius chain inversion over strictly increasing chains
     `k = i_0 < i_1 < ⋯ < i_l = n`.
   * `cor_2312a`: upper bound `|G^e_{n, k}| + |G^o_{n, k}| ≤ (n - 1)^{2(n - k)} S_{n - k}(n - k) /
     (2^{n - k} (n - k)!)`.
4. **Power sum and continuous power integral asymptotics (Remark)**:
   * `powerIntegral_eq`: `S(x, y) = ∫_0^x t^y dt = x^{y + 1} / (y + 1)` for `0 ≤ x` and `0 ≤ y`.
   * `tendsto_powerSum_div_powerIntegral`: `lim_{n → ∞} S_k(n) / S(n, k) = 1` for `1 ≤ k`.

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10004

open Finset

/-! ### 1. Lower-Triangular Matrix Inversion for `sTildeFirst` and `sTildeSecond` -/

/-- Right lower-triangular inversion:
`∑_{l ∈ [k, n]} \widetilde{s}_{n, l} \widetilde{S}_{l, k} = δ_{n, k}` for `k ≤ n`. -/
theorem sum_sTildeFirst_mul_sTildeSecond {n k : ℕ} (hk : k ≤ n) :
    ∑ l ∈ Finset.Icc k n, sTildeFirst n l * sTildeSecond l k = if n = k then 1 else 0 := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne', ← Finset.insert_right_Ico hk,
      Finset.sum_insert Finset.right_notMem_Ico, sTildeFirst_self, one_mul,
      sTildeSecond_of_lt hlt, neg_add_cancel]

/-- Left lower-triangular inversion:
`∑_{l ∈ [k, n]} \widetilde{S}_{n, l} \widetilde{s}_{l, k} = δ_{n, k}` for `k ≤ n`. -/
theorem sum_sTildeSecond_mul_sTildeFirst {n k : ℕ} (hk : k ≤ n) :
    ∑ l ∈ Finset.Icc k n, sTildeSecond n l * sTildeFirst l k = if n = k then 1 else 0 := by
  induction hd : n - k using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne']
      have hsig1 :
          ∑ p ∈ (Finset.Icc k n).sigma (fun l ↦ Finset.Icc k l),
            sTildeFirst n p.1 * (sTildeSecond p.1 p.2 * sTildeFirst p.2 k) =
          ∑ l ∈ Finset.Icc k n, ∑ m ∈ Finset.Icc k l,
            sTildeFirst n l * (sTildeSecond l m * sTildeFirst m k) :=
        (Finset.sum_sigma' (Finset.Icc k n) (fun l ↦ Finset.Icc k l)
          (fun l m ↦ sTildeFirst n l * (sTildeSecond l m * sTildeFirst m k))).symm
      have hsig2 :
          ∑ p ∈ (Finset.Icc k n).sigma (fun m ↦ Finset.Icc m n),
            sTildeFirst n p.2 * (sTildeSecond p.2 p.1 * sTildeFirst p.1 k) =
          ∑ m ∈ Finset.Icc k n, ∑ l ∈ Finset.Icc m n,
            sTildeFirst n l * (sTildeSecond l m * sTildeFirst m k) :=
        (Finset.sum_sigma' (Finset.Icc k n) (fun m ↦ Finset.Icc m n)
          (fun m l ↦ sTildeFirst n l * (sTildeSecond l m * sTildeFirst m k))).symm
      have hswap :
          ∑ l ∈ Finset.Icc k n, ∑ m ∈ Finset.Icc k l,
            sTildeFirst n l * (sTildeSecond l m * sTildeFirst m k) =
          ∑ m ∈ Finset.Icc k n, ∑ l ∈ Finset.Icc m n,
            sTildeFirst n l * (sTildeSecond l m * sTildeFirst m k) := by
        rw [← hsig1, ← hsig2]
        refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
          (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
          exact ⟨⟨hp.2.1, hp.2.2.trans hp.1.2⟩, hp.2.2, hp.1.2⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
          exact ⟨⟨hp.1.1.trans hp.2.1, hp.2.2⟩, hp.1.1, hp.2.1⟩
      have hlhs :
          ∑ l ∈ Finset.Icc k n, ∑ m ∈ Finset.Icc k l,
            sTildeFirst n l * (sTildeSecond l m * sTildeFirst m k) =
          sTildeFirst n k + ∑ m ∈ Finset.Icc k n, sTildeSecond n m * sTildeFirst m k := by
        conv_lhs =>
          rw [← Finset.insert_right_Ico hk, Finset.sum_insert Finset.right_notMem_Ico,
            sTildeFirst_self]
        simp_rw [one_mul, ← Finset.mul_sum]
        rw [add_comm]
        congr 1
        have hico : ∑ l ∈ Finset.Ico k n,
            sTildeFirst n l * ∑ m ∈ Finset.Icc k l, sTildeSecond l m * sTildeFirst m k =
            ∑ l ∈ Finset.Ico k n, if l = k then sTildeFirst n l else 0 := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rcases Finset.mem_Ico.mp hl with ⟨hkl, hln⟩
          rw [ih (l - k) (by omega) hkl rfl]
          split_ifs <;> ring
        rw [hico, Finset.sum_ite_eq' (Finset.Ico k n) k (fun l ↦ sTildeFirst n l),
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.left_mem_Ico.mpr hlt) h]
      have hrhs :
          ∑ m ∈ Finset.Icc k n, ∑ l ∈ Finset.Icc m n,
            sTildeFirst n l * (sTildeSecond l m * sTildeFirst m k) =
          sTildeFirst n k := by
        have hinner : ∑ m ∈ Finset.Icc k n, ∑ l ∈ Finset.Icc m n,
            sTildeFirst n l * (sTildeSecond l m * sTildeFirst m k) =
            ∑ m ∈ Finset.Icc k n, if n = m then sTildeFirst m k else 0 := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
          simp_rw [← mul_assoc, ← Finset.sum_mul]
          rw [sum_sTildeFirst_mul_sTildeSecond hmn]
          split_ifs <;> ring
        rw [hinner]
        simp_rw [eq_comm (a := n)]
        rw [Finset.sum_ite_eq' (Finset.Icc k n) n (fun m ↦ sTildeFirst m k),
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.right_mem_Icc.mpr hk) h]
      linarith

/-! ### 2. Boundary Values of `sTildeSecond` -/

/-- Boundary value `\widetilde{S}_{0, 0} = 1`. -/
theorem sTildeSecond_zero_zero : sTildeSecond 0 0 = 1 :=
  sTildeSecond_self 0

/-- Boundary value `\widetilde{S}_{n + 1, 0} = 0` for all `n : ℕ`. -/
@[simp, grind =]
theorem sTildeSecond_succ_zero (n : ℕ) : sTildeSecond (n + 1) 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [sTildeSecond_of_lt (Nat.succ_pos n), neg_eq_zero]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hln : l < n + 1 := (Finset.mem_Ico.mp hl).2
    rcases l with _ | m
    · simp [sTildeFirst_def]
    · rw [ih m (Nat.succ_lt_succ_iff.mp hln), mul_zero]

/-! ### 3. Cardinalities of `SignedPermGroup` and `G_{n, k}` -/

noncomputable instance instFintypeSignedPermGroup (m : ℕ) : Fintype (SignedPermGroup m) :=
  Fintype.ofEquiv (Multiplicative (Fin m → ZMod 2) × Equiv.Perm (Fin m))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun g ↦ (g.left, g.right)
      left_inv := fun _ ↦ rfl
      right_inv := fun g ↦ by cases g; rfl }

/-- Cardinality of the hyperoctahedral group `\mathbb{Z}_2^m \rtimes S_m`:
`|\mathbb{Z}_2^m \rtimes S_m| = 2^m m!`. -/
theorem fintypeCard_signedPermGroup (m : ℕ) :
    Fintype.card (SignedPermGroup m) = 2 ^ m * m.factorial := by
  let e : SignedPermGroup m ≃ Multiplicative (Fin m → ZMod 2) × Equiv.Perm (Fin m) :=
    { toFun := fun g ↦ (g.left, g.right)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun g ↦ by cases g; rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_multiplicative, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]

/-- Rational groupoid cardinality of `G_{n, k}` for `1 ≤ k ≤ n`:
`|G_{n, k}| = (n - 1)^{2(n - k)} / (2^{n - k} (n - k)!)`. -/
theorem ratCard_G_nk {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    CategoryTheory.Groupoid.ratCard (G_nk n k) =
      ((n - 1 : ℚ) ^ (2 * (n - k))) / (2 ^ (n - k) * ((n - k).factorial : ℚ)) := by
  rw [CategoryTheory.ActionCategory.ratCard_eq_fintypeCard_div,
    Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin, Fintype.card_fin,
    fintypeCard_signedPermGroup, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_sub (hk.trans hkn), Nat.cast_one]

/-! ### 4. Multinomial Enumeration of Ordered Set Partitions and `X_{n, k}` -/

private abbrev FiberFuncs (m l : ℕ) (a : Fin l → ℕ) : Type :=
  {c : Fin m → Fin l // ∀ i : Fin l, (Finset.univ.filter (fun x : Fin m ↦ c x = i)).card = a i}

private lemma exists_fiberFunc :
    ∀ (l m : ℕ) (a : Fin l → ℕ), ∑ i : Fin l, a i = m → Nonempty (FiberFuncs m l a)
  | 0, m, a, hsum => by
    rw [Fin.sum_univ_zero] at hsum
    subst hsum
    exact ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩⟩
  | l + 1, m, a, hsum => by
    rw [Fin.sum_univ_succ] at hsum
    obtain ⟨⟨c₁, hc₁⟩⟩ := exists_fiberFunc l (∑ i : Fin l, a i.succ) (fun i ↦ a i.succ) rfl
    let e : Fin (a 0) ⊕ Fin (∑ i : Fin l, a i.succ) ≃ Fin m :=
      finSumFinEquiv.trans (finCongr hsum)
    refine ⟨⟨fun x ↦ match e.symm x with
        | Sum.inl _ => 0
        | Sum.inr y => (c₁ y).succ, fun i ↦ ?_⟩⟩
    refine Fin.cases ?_ ?_ i
    · have hcard : (Finset.univ.filter (fun x : Fin m ↦
          (match e.symm x with | Sum.inl _ => (0 : Fin (l + 1)) | Sum.inr y => (c₁ y).succ) = 0)) =
          (Finset.univ : Finset (Fin (a 0))).map
            ⟨fun u ↦ e (Sum.inl u), e.injective.comp Sum.inl_injective⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          rcases h : e.symm x with u | y
          · exact ⟨u, by rw [← h, Equiv.apply_symm_apply]⟩
          · rw [h] at hx
            exact absurd hx (Fin.succ_ne_zero _)
        · rintro ⟨u, rfl⟩
          simp
      rw [hcard, Finset.card_map, Finset.card_fin]
    · intro j
      have hcard : (Finset.univ.filter (fun x : Fin m ↦
          (match e.symm x with | Sum.inl _ => (0 : Fin (l + 1)) | Sum.inr y => (c₁ y).succ) =
            j.succ)) =
          (Finset.univ.filter (fun y : Fin (∑ r : Fin l, a r.succ) ↦ c₁ y = j)).map
            ⟨fun y ↦ e (Sum.inr y), e.injective.comp Sum.inr_injective⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          rcases h : e.symm x with u | y
          · rw [h] at hx
            exact absurd hx (Fin.succ_ne_zero j).symm
          · rw [h] at hx
            simp only [Fin.succ_inj] at hx
            exact ⟨y, hx, by rw [← h, Equiv.apply_symm_apply]⟩
        · rintro ⟨y, hy, rfl⟩
          simp [hy]
      rw [hcard, Finset.card_map, hc₁ j]

private lemma fiberEquiv_val_congr {α β ι : Type*} {p : α → ι} {q : β → ι}
    (e : ∀ i, {x // p x = i} ≃ {y // q y = i}) {i j : ι} (hij : i = j)
    (x : {x // p x = i}) (y : {y // p y = j}) (hxy : x.1 = y.1) :
    (e i x).1 = (e j y).1 := by
  subst hij
  have : x = y := Subtype.ext hxy
  subst this
  rfl

private lemma fiberEquiv_symm_val_congr {α β ι : Type*} {p : α → ι} {q : β → ι}
    (e : ∀ i, {x // p x = i} ≃ {y // q y = i}) {i j : ι} (hij : i = j)
    (x : {y // q y = i}) (y : {y // q y = j}) (hxy : x.1 = y.1) :
    ((e i).symm x).1 = ((e j).symm y).1 := by
  subst hij
  have : x = y := Subtype.ext hxy
  subst this
  rfl

private lemma fiberFuncs_pi_heq {m l : ℕ} {a : Fin l → ℕ} {c₀ c₁ c₂ : FiberFuncs m l a}
    (hc : c₁ = c₂)
    (e₁ : ∀ i : Fin l, {x : Fin m // c₀.1 x = i} ≃ {y : Fin m // c₁.1 y = i})
    (e₂ : ∀ i : Fin l, {x : Fin m // c₀.1 x = i} ≃ {y : Fin m // c₂.1 y = i})
    (hval : ∀ (i : Fin l) (x : {x : Fin m // c₀.1 x = i}), (e₁ i x).1 = (e₂ i x).1) :
    e₁ ≍ e₂ := by
  subst hc
  refine heq_of_eq (funext fun i ↦ Equiv.ext fun x ↦ Subtype.ext (hval i x))

private def fiberPermEquiv {m l : ℕ} {a : Fin l → ℕ} (c₀ : FiberFuncs m l a) :
    (Σ c : FiberFuncs m l a, ∀ i : Fin l, {x : Fin m // c₀.1 x = i} ≃ {y : Fin m // c.1 y = i}) ≃
      Equiv.Perm (Fin m) where
  toFun p :=
    { toFun := fun x ↦ (p.2 (c₀.1 x) ⟨x, rfl⟩).1
      invFun := fun y ↦ ((p.2 (p.1.1 y)).symm ⟨y, rfl⟩).1
      left_inv := fun x ↦ by
        let z := p.2 (c₀.1 x) ⟨x, rfl⟩
        have h1 : ((p.2 (p.1.1 z.1)).symm ⟨z.1, rfl⟩).1 = ((p.2 (c₀.1 x)).symm z).1 :=
          fiberEquiv_symm_val_congr p.2 z.2 ⟨z.1, rfl⟩ z rfl
        change ((p.2 (p.1.1 z.1)).symm ⟨z.1, rfl⟩).1 = x
        rw [h1, Equiv.symm_apply_apply]
      right_inv := fun y ↦ by
        let z := (p.2 (p.1.1 y)).symm ⟨y, rfl⟩
        have h1 : (p.2 (c₀.1 z.1) ⟨z.1, rfl⟩).1 = (p.2 (p.1.1 y) z).1 :=
          fiberEquiv_val_congr p.2 z.2 ⟨z.1, rfl⟩ z rfl
        change (p.2 (c₀.1 z.1) ⟨z.1, rfl⟩).1 = y
        rw [h1, Equiv.apply_symm_apply] }
  invFun π :=
    ⟨⟨fun y ↦ c₀.1 (π⁻¹ y), fun i ↦ by
        have hcard : Fintype.card {y : Fin m // c₀.1 (π⁻¹ y) = i} =
            Fintype.card {x : Fin m // c₀.1 x = i} :=
          Fintype.card_congr
            { toFun := fun y ↦ ⟨π⁻¹ y.1, y.2⟩
              invFun := fun x ↦ ⟨π x.1, by simp [x.2]⟩
              left_inv := fun y ↦ by ext; simp
              right_inv := fun x ↦ by ext; simp }
        rw [← Fintype.card_subtype, hcard, Fintype.card_subtype, c₀.2 i]⟩,
      fun i ↦
        { toFun := fun x ↦ ⟨π x.1, by simp [x.2]⟩
          invFun := fun y ↦ ⟨π⁻¹ y.1, y.2⟩
          left_inv := fun x ↦ by ext; simp
          right_inv := fun y ↦ by ext; simp }⟩
  left_inv p := by
    rcases p with ⟨c, e⟩
    let finv : Fin m → Fin m := fun y ↦ ((e (c.1 y)).symm ⟨y, rfl⟩).1
    have hc : (⟨fun y ↦ c₀.1 (finv y), fun i ↦ by
        have hcard : Fintype.card {y : Fin m // c₀.1 (finv y) = i} =
            Fintype.card {x : Fin m // c₀.1 x = i} :=
          Fintype.card_congr
            { toFun := fun y ↦ ⟨finv y.1, y.2⟩
              invFun := fun x ↦ ⟨(e (c₀.1 x.1) ⟨x.1, rfl⟩).1, by
                let z := e (c₀.1 x.1) ⟨x.1, rfl⟩
                have h1 : finv z.1 = ((e (c₀.1 x.1)).symm z).1 :=
                  fiberEquiv_symm_val_congr e z.2 ⟨z.1, rfl⟩ z rfl
                change c₀.1 (finv z.1) = i
                rw [h1, Equiv.symm_apply_apply]
                exact x.2⟩
              left_inv := fun y ↦ Subtype.ext <| by
                let z := (e (c.1 y.1)).symm ⟨y.1, rfl⟩
                exact (fiberEquiv_val_congr e z.2 ⟨z.1, rfl⟩ z rfl).trans
                  (congr_arg Subtype.val ((e (c.1 y.1)).apply_symm_apply ⟨y.1, rfl⟩))
              right_inv := fun x ↦ Subtype.ext <| by
                let z := e (c₀.1 x.1) ⟨x.1, rfl⟩
                exact (fiberEquiv_symm_val_congr e z.2 ⟨z.1, rfl⟩ z rfl).trans
                  (congr_arg Subtype.val ((e (c₀.1 x.1)).symm_apply_apply ⟨x.1, rfl⟩)) }
        rw [← Fintype.card_subtype, hcard, Fintype.card_subtype, c₀.2 i]⟩ : FiberFuncs m l a) = c :=
      Subtype.ext <| funext fun y ↦ ((e (c.1 y)).symm ⟨y, rfl⟩).2
    exact Sigma.ext hc
      (fiberFuncs_pi_heq hc _ _ fun _ x ↦ fiberEquiv_val_congr e x.2 ⟨x.1, rfl⟩ x rfl)
  right_inv π := by
    ext x
    rfl

private lemma fintypeCard_fiberFuncs {m l : ℕ} {a : Fin l → ℕ} (hsum : ∑ i : Fin l, a i = m) :
    Fintype.card (FiberFuncs m l a) = Nat.multinomial Finset.univ a := by
  obtain ⟨c₀⟩ := exists_fiberFunc l m a hsum
  have hcard : Fintype.card (FiberFuncs m l a) * ∏ i : Fin l, (a i).factorial =
      m.factorial := by
    calc Fintype.card (FiberFuncs m l a) * ∏ i : Fin l, (a i).factorial
        = ∑ _c : FiberFuncs m l a, ∏ i : Fin l, (a i).factorial := by
          simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ c : FiberFuncs m l a, ∏ i : Fin l,
            Fintype.card ({x : Fin m // c₀.1 x = i} ≃ {y : Fin m // c.1 y = i}) := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
          have h1 : Fintype.card {x : Fin m // c₀.1 x = i} = a i := by
            rw [Fintype.card_subtype, c₀.2 i]
          have h2 : Fintype.card {y : Fin m // c.1 y = i} = a i := by
            rw [Fintype.card_subtype, c.2 i]
          rw [Fintype.card_congr
              (Equiv.equivCongr (Fintype.equivFinOfCardEq h1) (Fintype.equivFinOfCardEq h2)),
            Fintype.card_perm, Fintype.card_fin]
      _ = Fintype.card (Σ c : FiberFuncs m l a,
            ∀ i : Fin l, {x : Fin m // c₀.1 x = i} ≃ {y : Fin m // c.1 y = i}) := by
          rw [Fintype.card_sigma]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Fintype.card_pi]
      _ = Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_congr (fiberPermEquiv c₀)
      _ = m.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  have hspec : (∏ i : Fin l, (a i).factorial) * Nat.multinomial Finset.univ a = m.factorial := by
    rw [Nat.multinomial_spec, hsum]
  have hpos : 0 < ∏ i : Fin l, (a i).factorial :=
    Finset.prod_pos fun i _ ↦ Nat.factorial_pos (a i)
  rw [mul_comm] at hcard
  exact Nat.eq_of_mul_eq_mul_left hpos (hcard.trans hspec.symm)

private noncomputable def blockIndex {m : ℕ} (P : OrderedSetPartition m) (x : Fin m) :
    Fin P.length :=
  (Finset.mem_biUnion.mp (by rw [P.biUnion_eq]; exact Finset.mem_univ x)).choose

private lemma blockIndex_mem {m : ℕ} (P : OrderedSetPartition m) (x : Fin m) :
    x ∈ P.blocks (blockIndex P x) :=
  (Finset.mem_biUnion.mp (by rw [P.biUnion_eq]; exact Finset.mem_univ x)).choose_spec.2

private lemma blockIndex_eq {m : ℕ} (P : OrderedSetPartition m) {x : Fin m} {i : Fin P.length}
    (hx : x ∈ P.blocks i) : blockIndex P x = i := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne) (blockIndex_mem P x) hx

private abbrev PartitionWithSizes (m l : ℕ) (a : Fin l → ℕ) : Type :=
  {P : OrderedSetPartition m // ∃ h : P.length = l, ∀ i : Fin l, (P.blocks (h ▸ i)).card = a i}

private noncomputable def partitionEquivFiberFuncs {m l : ℕ} (hl : 1 ≤ l) {a : Fin l → ℕ}
    (ha : ∀ i : Fin l, 0 < a i) :
    PartitionWithSizes m l a ≃ FiberFuncs m l a where
  toFun P :=
    ⟨fun x ↦ P.2.1.symm ▸ blockIndex P.1 x, fun i ↦ by
      rcases P with ⟨P, hlen, hcard⟩
      have hfib : Finset.univ.filter (fun x : Fin m ↦ hlen.symm ▸ blockIndex P x = i) =
          P.blocks (hlen ▸ i) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          have hj : blockIndex P x = hlen ▸ i := by
            subst hlen
            exact h
          rw [← hj]
          exact blockIndex_mem P x
        · intro h
          have hj : blockIndex P x = hlen ▸ i := blockIndex_eq P h
          subst hlen
          exact hj
      rw [hfib, hcard i]⟩
  invFun c :=
    ⟨{ length := l
       length_pos := hl
       blocks := fun i ↦ Finset.univ.filter (fun x : Fin m ↦ c.1 x = i)
       nonempty_blocks := fun i ↦ Finset.card_pos.mp (by rw [c.2 i]; exact ha i)
       pairwiseDisjoint := fun i j hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦ by
         simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
         exact hij (hxi.symm.trans hxj)
       biUnion_eq := by
         ext x
         simp }, ⟨rfl, fun i ↦ by simpa using c.2 i⟩⟩
  left_inv P := by
    rcases P with ⟨⟨len, hpos, blocks, hne, hdisj, hunion⟩, hlen, hcard⟩
    dsimp at hlen hcard
    subst hlen
    ext1
    refine OrderedSetPartition.ext rfl (heq_of_eq (funext fun i ↦ Finset.ext fun x ↦ ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h ▸ blockIndex_mem ⟨len, hpos, blocks, hne, hdisj, hunion⟩ x,
      fun h ↦ blockIndex_eq ⟨len, hpos, blocks, hne, hdisj, hunion⟩ h⟩
  right_inv c := by
    ext x
    let Q : OrderedSetPartition m :=
      { length := l
        length_pos := hl
        blocks := fun i ↦ Finset.univ.filter (fun y : Fin m ↦ c.1 y = i)
        nonempty_blocks := fun i ↦ Finset.card_pos.mp (by rw [c.2 i]; exact ha i)
        pairwiseDisjoint := fun i j hij ↦ Finset.disjoint_left.mpr fun y hyi hyj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyi hyj
          exact hij (hyi.symm.trans hyj)
        biUnion_eq := by
          ext y
          simp }
    have hmem : x ∈ Q.blocks (blockIndex Q x) := blockIndex_mem Q x
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    dsimp
    exact congr_arg Fin.val hmem.symm

private lemma fintypeCard_partitionWithSizes {m l : ℕ} (hl : 1 ≤ l) {a : Fin l → ℕ}
    (ha : ∀ i : Fin l, 0 < a i) (hsum : ∑ i : Fin l, a i = m) :
    Fintype.card (PartitionWithSizes m l a) = Nat.multinomial Finset.univ a := by
  rw [Fintype.card_congr (partitionEquivFiberFuncs hl ha), fintypeCard_fiberFuncs hsum]

private def allowedSet {n k : ℕ} (P : OrderedSetPartition (n - k)) (i : Fin P.length) :
    Finset (Fin (n - 1)) :=
  Finset.univ.filter fun y : Fin (n - 1) ↦
    (∃ (j : Fin P.length), j ≤ i ∧ ∃ (t : Fin (n - k)), t ∈ P.blocks j ∧ y.val = t.val) ∨
      n - k ≤ y.val

private lemma card_allowedSet {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (P : OrderedSetPartition (n - k)) (i : Fin P.length) :
    (allowedSet P i).card = (∑ j ∈ Finset.univ.filter (· ≤ i), (P.blocks j).card) + (k - 1) := by
  have hm : n - k ≤ n - 1 := by omega
  let embedLow : Fin (n - k) ↪ Fin (n - 1) :=
    ⟨fun t ↦ ⟨t.val, lt_of_lt_of_le t.isLt hm⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let sLow : Finset (Fin (n - 1)) :=
    ((Finset.univ.filter (· ≤ i)).biUnion P.blocks).map embedLow
  let sHigh : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun y : Fin (n - 1) ↦ n - k ≤ y.val
  have hunion : allowedSet P i = sLow ∪ sHigh := by
    ext y
    simp only [allowedSet, sLow, sHigh, embedLow, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_map, Finset.mem_biUnion]
    constructor
    · rintro (⟨j, hj, t, ht, hval⟩ | hge)
      · exact Or.inl ⟨t, ⟨j, hj, ht⟩, Fin.ext hval.symm⟩
      · exact Or.inr hge
    · rintro (⟨t, ⟨j, hj, ht⟩, rfl⟩ | hge)
      · exact Or.inl ⟨j, hj, t, ht, rfl⟩
      · exact Or.inr hge
  have hdisj : Disjoint sLow sHigh := by
    rw [Finset.disjoint_left]
    intro y hyL hyH
    simp only [sLow, sHigh, embedLow, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and] at hyL hyH
    rcases hyL with ⟨t, _, rfl⟩
    exact Nat.not_lt_of_ge hyH t.isLt
  have hcardLow : sLow.card = ∑ j ∈ Finset.univ.filter (· ≤ i), (P.blocks j).card := by
    rw [Finset.card_map, Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ P.pairwiseDisjoint hne]
  have hcardHigh : sHigh.card = k - 1 := by
    let eHigh : Fin (k - 1) ≃ sHigh :=
      { toFun := fun r ↦ ⟨⟨(n - k) + r.val, by
          have hr1 : r.val + 1 < k :=
            (Nat.add_lt_add_right r.isLt 1).trans_eq (Nat.sub_add_cancel hk)
          have hlt1 : (n - k) + r.val + 1 < n := by
            rw [Nat.add_assoc, Nat.add_comm (n - k)]
            exact (Nat.add_lt_add_right hr1 (n - k)).trans_eq (Nat.add_sub_cancel' (le_of_lt hkn))
          exact Nat.lt_sub_iff_add_lt.mpr hlt1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right (n - k) r.val⟩⟩
        invFun := fun y ↦ ⟨y.1.val - (n - k), by
          have hlt : y.1.val < n - 1 := y.1.isLt
          have hge : n - k ≤ y.1.val := (Finset.mem_filter.mp y.2).2
          omega⟩
        left_inv := fun r ↦ by ext; simp
        right_inv := fun y ↦ by
          ext
          have hy : n - k ≤ y.1.val := (Finset.mem_filter.mp y.2).2
          simp [Nat.add_sub_of_le hy] }
    rw [← Fintype.card_coe, ← Fintype.card_congr eHigh, Fintype.card_fin]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcardLow, hcardHigh]

private lemma fintypeCard_adapted_maps {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (P : OrderedSetPartition (n - k)) :
    Fintype.card {f : ZMod 2 × Fin (n - k) → Fin (n - 1) // IsPartitionAdapted P f} =
      ∏ i : Fin P.length,
        ((∑ j ∈ Finset.univ.filter (· ≤ i), (P.blocks j).card) + (k - 1)) ^
          (2 * (P.blocks i).card) := by
  let e : {f : ZMod 2 × Fin (n - k) → Fin (n - 1) // IsPartitionAdapted P f} ≃
      ∀ q : ZMod 2 × Fin (n - k), allowedSet P (blockIndex P q.2) :=
    { toFun := fun f q ↦ ⟨f.1 q, by
        simp only [allowedSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact f.2 (blockIndex P q.2) q.2 (blockIndex_mem P q.2) q.1⟩
      invFun := fun g ↦ ⟨fun q ↦ (g q).1, fun i s hs b ↦ by
        have hg : (g (b, s)).1 ∈ allowedSet P i := blockIndex_eq P hs ▸ (g (b, s)).2
        exact (Finset.mem_filter.mp hg).2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp_rw [Fintype.card_coe]
  have hprod : ∏ q : ZMod 2 × Fin (n - k), (allowedSet P (blockIndex P q.2)).card =
      ∏ i : Fin P.length, ∏ _q ∈ Finset.univ.filter
        (fun q : ZMod 2 × Fin (n - k) ↦ blockIndex P q.2 = i), (allowedSet P i).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun q : ZMod 2 × Fin (n - k) ↦ blockIndex P q.2)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun q hq ↦ ?_
    rw [(Finset.mem_filter.mp hq).2]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_const, card_allowedSet hk hkn P i]
  congr 1
  have hfib : (Finset.univ.filter (fun q : ZMod 2 × Fin (n - k) ↦ blockIndex P q.2 = i)) =
      (Finset.univ : Finset (ZMod 2)) ×ˢ P.blocks i := by
    ext ⟨b, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    exact ⟨fun h ↦ h ▸ blockIndex_mem P s, fun hs ↦ blockIndex_eq P hs⟩
  rw [hfib, Finset.card_product, Finset.card_univ, ZMod.card]

private lemma fintypeCard_X_nk {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (p : ZMod 2) :
    Fintype.card (X_nk n k p) =
      ∑ l ∈ (Finset.Icc 1 (n - k)).filter (fun l : ℕ ↦ (l : ZMod 2) = p),
        ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
            (fun a ↦ ∀ i, 0 < a i),
          Nat.multinomial Finset.univ a *
            ∏ i : Fin l, ((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + (k - 1)) ^ (2 * a i) := by
  let e1 : X_nk n k p ≃
      Σ P : {P : OrderedSetPartition (n - k) // (P.length : ZMod 2) = p},
        {f : ZMod 2 × Fin (n - k) → Fin (n - 1) // IsPartitionAdapted P.1 f} :=
    { toFun := fun x ↦ ⟨⟨x.part, x.parity_eq⟩, ⟨x.map, x.adapted⟩⟩
      invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2.1, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e1, Fintype.card_sigma]
  have hpart_fib :
      ∑ P : {P : OrderedSetPartition (n - k) // (P.length : ZMod 2) = p},
        Fintype.card {f : ZMod 2 × Fin (n - k) → Fin (n - 1) // IsPartitionAdapted P.1 f} =
      ∑ l ∈ (Finset.Icc 1 (n - k)).filter (fun l : ℕ ↦ (l : ZMod 2) = p),
        ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
            (fun a ↦ ∀ i, 0 < a i),
          ∑ _P : PartitionWithSizes (n - k) l a,
            ∏ i : Fin l, ((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + (k - 1)) ^ (2 * a i) := by
    let S : Finset ℕ := (Finset.Icc 1 (n - k)).filter (fun l : ℕ ↦ (l : ZMod 2) = p)
    let T (l : ℕ) : Finset (Fin l → ℕ) :=
      (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter (fun a ↦ ∀ i, 0 < a i)
    let e2 : {P : OrderedSetPartition (n - k) // (P.length : ZMod 2) = p} ≃
        Σ l : S, Σ a : T l.1, PartitionWithSizes (n - k) l.1 a.1 :=
      { toFun := fun P ↦
          ⟨⟨P.1.length, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨P.1.length_pos, P.1.length_le⟩, P.2⟩⟩,
           ⟨fun i ↦ (P.1.blocks i).card, Finset.mem_filter.mpr
              ⟨Finset.mem_piAntidiag.mpr ⟨by
                rw [← Finset.card_biUnion fun i _ j _ hij ↦ P.1.pairwiseDisjoint hij,
                  P.1.biUnion_eq, Finset.card_univ, Fintype.card_fin], fun _ _ ↦ Finset.mem_univ _⟩,
               fun i ↦ (P.1.nonempty_blocks i).card_pos⟩⟩,
           ⟨P.1, rfl, fun _ ↦ rfl⟩⟩
        invFun := fun z ↦
          ⟨z.2.2.1, by
            rcases z with ⟨⟨l, hl⟩, _, ⟨P, hlen, _⟩⟩
            dsimp at hlen
            rw [hlen]
            exact (Finset.mem_filter.mp hl).2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun z ↦ by
          rcases z with ⟨⟨l, hl⟩, ⟨a, ha⟩, ⟨⟨len, hpos, blocks, hne, hdisj, hunion⟩, hlen, hcard⟩⟩
          dsimp at hlen hcard
          subst hlen
          have ha' : (fun i : Fin len ↦ (blocks i).card) = a := funext hcard
          subst ha'
          rfl }
    rw [Fintype.sum_equiv e2 _ (fun z ↦
      ∏ i : Fin z.1.1, ((∑ j ∈ Finset.univ.filter (· ≤ i), z.2.1.1 j) + (k - 1)) ^
        (2 * z.2.1.1 i))]
    · rw [Fintype.sum_sigma, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (T l)]
    · intro P
      rw [fintypeCard_adapted_maps hk hkn P.1]
      rfl
  rw [hpart_fib]
  refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1
  rcases Finset.mem_filter.mp ha with ⟨hanti, hpos⟩
  have hsum : ∑ i : Fin l, a i = n - k := (Finset.mem_piAntidiag.mp hanti).1
  rw [Finset.sum_const, Finset.card_univ, fintypeCard_partitionWithSizes hl1 hpos hsum, smul_eq_mul]

private lemma zmodTwo_eq_zero_iff_even (l : ℕ) : (l : ZMod 2) = 0 ↔ Even l := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma zmodTwo_eq_one_iff_odd (l : ℕ) : (l : ZMod 2) = 1 ↔ Odd l := by
  rw [← Nat.not_even_iff_odd, ← zmodTwo_eq_zero_iff_even]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
  rcases Nat.mod_two_eq_zero_or_one l with h0 | h1
  · have hz : (l : ZMod 2) = 0 := by
      rw [← Nat.mod_add_div l 2, h0, Nat.cast_add, Nat.cast_mul, h2]
      simp
    simp [hz]
  · have ho : (l : ZMod 2) = 1 := by
      rw [← Nat.mod_add_div l 2, h1, Nat.cast_add, Nat.cast_mul, h2]
      simp
    simp [ho]

private lemma ratCard_X_nk_formula {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (p : ZMod 2) :
    CategoryTheory.Groupoid.ratCard
        (@CategoryTheory.ActionCategory (SignedPermGroup (n - k)) _ (X_nk n k p)
          (@instMulActionX_nk n k ⟨by omega⟩ p)) =
      (1 / (2 ^ (n - k) * ((n - k).factorial : ℚ))) *
        ∑ l ∈ (Finset.Icc 1 (n - k)).filter (fun l : ℕ ↦ (l : ZMod 2) = p),
          ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
              (fun a ↦ ∀ i, 0 < a i),
            (((n - k).factorial : ℚ) / (∏ i : Fin l, ((a i).factorial : ℚ))) *
              ∏ i : Fin l,
                (((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + k - 1 : ℚ) ^ (2 * a i)) := by
  have : NeZero k := ⟨by omega⟩
  rw [CategoryTheory.ActionCategory.ratCard_eq_fintypeCard_div,
    fintypeCard_X_nk hk hkn p, fintypeCard_signedPermGroup, div_eq_mul_inv,
    mul_comm _ (((2 ^ (n - k) * (n - k).factorial : ℕ) : ℚ)⁻¹), ← one_div,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Nat.cast_mul, Nat.cast_prod]
  have hsum : ∑ i : Fin l, a i = n - k :=
    (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp ha).1).1
  have hspec : (∏ i : Fin l, ((a i).factorial : ℚ)) * (Nat.multinomial Finset.univ a : ℚ) =
      ((n - k).factorial : ℚ) := by
    exact_mod_cast (by rw [Nat.multinomial_spec, hsum] :
      (∏ i : Fin l, (a i).factorial) * Nat.multinomial Finset.univ a = (n - k).factorial)
  have hprod_ne : (∏ i : Fin l, ((a i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmult : (Nat.multinomial Finset.univ a : ℚ) =
      ((n - k).factorial : ℚ) / (∏ i : Fin l, ((a i).factorial : ℚ)) :=
    eq_div_of_mul_eq hprod_ne (by linarith)
  rw [hmult]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_pow]
  congr 1
  rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_sum, Nat.cast_one, ← add_sub_assoc]

/-- Rational groupoid cardinality of `G^e_{n, k}` for `1 ≤ k < n`:
`|G^e_{n, k}| = (1 / (2^{n - k} (n - k)!)) ∑_{l even} ∑_{a_1 + ⋯ + a_l = n - k, a_i > 0}
\binom{n - k}{a_1, ..., a_l} ∏_{i = 1}^l (a_1 + ⋯ + a_i + k - 1)^{2 a_i}`. -/
theorem ratCard_Ge_nk {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    CategoryTheory.Groupoid.ratCard (@Ge_nk n k ⟨by omega⟩) =
      (1 / (2 ^ (n - k) * ((n - k).factorial : ℚ))) *
        ∑ l ∈ (Finset.Icc 1 (n - k)).filter Even,
          ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
              (fun a ↦ ∀ i, 0 < a i),
            (((n - k).factorial : ℚ) / (∏ i : Fin l, ((a i).factorial : ℚ))) *
              ∏ i : Fin l,
                (((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + k - 1 : ℚ) ^ (2 * a i)) := by
  have : NeZero k := ⟨by omega⟩
  rw [ratCard_X_nk_formula hk hkn 0]
  congr 2

/-- Rational groupoid cardinality of `G^o_{n, k}` for `1 ≤ k < n`:
`|G^o_{n, k}| = (1 / (2^{n - k} (n - k)!)) ∑_{l odd} ∑_{a_1 + ⋯ + a_l = n - k, a_i > 0}
\binom{n - k}{a_1, ..., a_l} ∏_{i = 1}^l (a_1 + ⋯ + a_i + k - 1)^{2 a_i}`. -/
theorem ratCard_Go_nk {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    CategoryTheory.Groupoid.ratCard (@Go_nk n k ⟨by omega⟩) =
      (1 / (2 ^ (n - k) * ((n - k).factorial : ℚ))) *
        ∑ l ∈ (Finset.Icc 1 (n - k)).filter Odd,
          ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
              (fun a ↦ ∀ i, 0 < a i),
            (((n - k).factorial : ℚ) / (∏ i : Fin l, ((a i).factorial : ℚ))) *
              ∏ i : Fin l,
                (((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + k - 1 : ℚ) ^ (2 * a i)) := by
  have : NeZero k := ⟨by omega⟩
  rw [ratCard_X_nk_formula hk hkn 1]
  congr 2

/-! ### 5. Theorem `\label{2312a}`: Groupoid Interpretation and Möbius Inversion -/

/-- Theorem `\label{2312a}`(a): for `1 ≤ k ≤ n`, `\widetilde{s}_{n, k} = (-1)^{n - k} |G_{n, k}|`.
-/
theorem thm_2312a_a {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    sTildeFirst n k = (-1 : ℚ) ^ (n - k) * CategoryTheory.Groupoid.ratCard (G_nk n k) := by
  have hn0 : n ≠ 0 := by omega
  have hk0 : 0 < k := by omega
  rw [sTildeFirst_def, rTildeCoeff_def, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk0, hkn⟩ h, ratCard_G_nk hk hkn]

private def chains (k n l : ℕ) : Finset (Fin (l + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (l + 1) ↦ Finset.Icc k n).filter fun c ↦
    c 0 = k ∧ c (Fin.last l) = n ∧ StrictMono c

private lemma mem_chains_iff {k n l : ℕ} {c : Fin (l + 1) → ℕ} :
    c ∈ chains k n l ↔ c 0 = k ∧ c (Fin.last l) = n ∧ StrictMono c := by
  simp only [chains, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨rfl, rfl, hmono⟩ i
  exact ⟨hmono.monotone (Fin.zero_le i), hmono.monotone (Fin.le_last i)⟩

private lemma chains_eq_empty_of_gt {k n l : ℕ} (hl : n - k < l) :
    chains k n l = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rcases mem_chains_iff.mp hc with ⟨h0, hlast, hmono⟩
  have hstep : ∀ i : Fin (l + 1), c 0 + i.val ≤ c i := by
    intro i
    rcases i with ⟨i, hi⟩
    induction i with
    | zero => simp
    | succ i ih =>
      have hlt : (⟨i, by omega⟩ : Fin (l + 1)) < ⟨i + 1, hi⟩ :=
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)
      have := ih (by omega)
      have := hmono hlt
      dsimp at *
      omega
  have := hstep (Fin.last l)
  simp only [h0, hlast, Fin.val_last] at this
  omega

private lemma sTildeSecond_eq_sum_chains {n k : ℕ} (hkn : k < n) :
    sTildeSecond n k =
      ∑ l ∈ Finset.Icc 1 (n - k), (-1 : ℚ) ^ l *
        ∑ c ∈ chains k n l, ∏ j : Fin l, sTildeFirst (c j.succ) (c j.castSucc) := by
  induction hd : n - k using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    have hkn' : k ≤ n := le_of_lt hkn
    have hdk : d = n - k := hd.symm
    rw [sTildeSecond_of_lt hkn, ← Finset.insert_left_Ioo hkn,
      Finset.sum_insert Finset.left_notMem_Ioo, sTildeSecond_self, mul_one, neg_add_rev]
    have hl1 : (-1 : ℚ) ^ 1 *
        ∑ c ∈ chains k n 1, ∏ j : Fin 1, sTildeFirst (c j.succ) (c j.castSucc) =
        -sTildeFirst n k := by
      have huniq : chains k n 1 = {![k, n]} := by
        ext c
        rw [mem_chains_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨h0, h1, _⟩
          ext i
          fin_cases i
          · exact h0
          · exact h1
        · rintro rfl
          refine ⟨rfl, rfl, fun i j hij ↦ ?_⟩
          fin_cases i <;> fin_cases j <;>
            simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
              Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              at hij ⊢ <;>
            omega
      rw [huniq, Finset.sum_singleton, Fin.prod_univ_one]
      simp
    rcases Nat.eq_or_lt_of_le (Nat.sub_pos_of_lt hkn) with hd1 | hdgt1
    · have h1 : d = 1 := hd.symm.trans hd1.symm
      subst h1
      rw [Finset.Icc_self, Finset.sum_singleton, hl1]
      have hnk1 : n = k + 1 := by omega
      subst hnk1
      have hIoo : Finset.Ioo k (k + 1) = ∅ := by
        ext x
        simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
        omega
      rw [hIoo, Finset.sum_empty, neg_zero, zero_add]
    · have hsplit : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
        ext l
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), hl1, add_comm (-sTildeFirst n k)]
      congr 1
      have hrest :
          -(∑ m ∈ Finset.Ioo k n, sTildeFirst n m * sTildeSecond m k) =
          ∑ m ∈ Finset.Ioo k n, ∑ l' ∈ Finset.Icc 1 (d - 1),
            (-1 : ℚ) ^ (l' + 1) * ∑ c' ∈ chains k m l',
              sTildeFirst n m * ∏ j : Fin l', sTildeFirst (c' j.succ) (c' j.castSucc) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rcases Finset.mem_Ioo.mp hm with ⟨hkm, hmn⟩
        have hmk_lt : m - k < d := by omega
        have hle_sub : m - k ≤ d - 1 := Nat.le_sub_one_of_lt hmk_lt
        rw [ih (m - k) hmk_lt hkm rfl, Finset.mul_sum, ← Finset.sum_neg_distrib]
        have hext :
            ∑ l' ∈ Finset.Icc 1 (m - k), -(sTildeFirst n m * ((-1 : ℚ) ^ l' *
              ∑ c' ∈ chains k m l', ∏ j : Fin l', sTildeFirst (c' j.succ) (c' j.castSucc))) =
            ∑ l' ∈ Finset.Icc 1 (d - 1), -(sTildeFirst n m * ((-1 : ℚ) ^ l' *
              ∑ c' ∈ chains k m l', ∏ j : Fin l', sTildeFirst (c' j.succ) (c' j.castSucc))) := by
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle_sub) fun l' hmem hnot ↦ ?_
          have hgt : m - k < l' := by
            simp only [Finset.mem_Icc] at hmem hnot
            omega
          simp [chains_eq_empty_of_gt hgt]
        rw [hext]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [← neg_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ ↦ by ring
      rw [hrest]
      have hshift :
          ∑ l ∈ Finset.Icc 2 d, (-1 : ℚ) ^ l *
            ∑ c ∈ chains k n l, ∏ j : Fin l, sTildeFirst (c j.succ) (c j.castSucc) =
          ∑ l' ∈ Finset.Icc 1 (d - 1), (-1 : ℚ) ^ (l' + 1) *
            ∑ c ∈ chains k n (l' + 1),
              ∏ j : Fin (l' + 1), sTildeFirst (c j.succ) (c j.castSucc) := by
        refine Finset.sum_nbij' (fun l ↦ l - 1) (fun l' ↦ l' + 1)
          (fun l hl ↦ by simp only [Finset.mem_Icc] at hl ⊢; omega)
          (fun l' hl' ↦ by simp only [Finset.mem_Icc] at hl' ⊢; omega)
          (fun l hl ↦ by simp only [Finset.mem_Icc] at hl; omega)
          (fun _ _ ↦ by omega)
          (fun l hl ↦ by
            simp only [Finset.mem_Icc] at hl
            have hsub : l - 1 + 1 = l := by omega
            rw [hsub])
      rw [hshift, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l' hl' ↦ ?_
      simp_rw [← Finset.mul_sum]
      congr 1
      have hsig :
          ∑ p ∈ (Finset.Ioo k n).sigma (fun m ↦ chains k m l'),
            sTildeFirst n p.1 * ∏ j : Fin l', sTildeFirst (p.2 j.succ) (p.2 j.castSucc) =
          ∑ m ∈ Finset.Ioo k n,
            sTildeFirst n m * ∑ c' ∈ chains k m l',
              ∏ j : Fin l', sTildeFirst (c' j.succ) (c' j.castSucc) := by
        simp_rw [Finset.mul_sum]
        exact (Finset.sum_sigma' (Finset.Ioo k n) (fun m ↦ chains k m l')
          (fun m c' ↦ sTildeFirst n m * ∏ j : Fin l', sTildeFirst (c' j.succ) (c' j.castSucc))).symm
      rw [← hsig]
      refine Finset.sum_nbij'
        (fun p : Σ _m : ℕ, (Fin (l' + 1) → ℕ) ↦ Fin.snoc p.2 n)
        (fun c ↦ ⟨c (Fin.last l').castSucc, Fin.init c⟩)
        (fun p hp ↦ ?_) (fun c hc ↦ ?_) (fun p hp ↦ ?_) (fun c hc ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Finset.mem_sigma, Finset.mem_Ioo, mem_chains_iff] at hp ⊢
        rcases hp with ⟨⟨hkm, hmn⟩, h0, hlast, hmono⟩
        refine ⟨by simpa [Fin.snoc] using h0, by simp, fun i j hij ↦ ?_⟩
        revert hij
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · intro hij
          exfalso
          have hlt : (Fin.last (l' + 1)).val < j.val := hij
          have hj : j.val < l' + 2 := j.isLt
          simp only [Fin.val_last] at hlt
          omega
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro _
            rw [Fin.snoc_last, Fin.snoc_castSucc]
            have hlast_lt : p.2 (Fin.last l') < n := hlast.symm ▸ hmn
            exact lt_of_le_of_lt (hmono.monotone (Fin.le_last i')) hlast_lt
          · intro hij
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · rw [mem_chains_iff] at hc
        rcases hc with ⟨h0, hlast, hmono⟩
        simp only [Finset.mem_sigma, Finset.mem_Ioo, mem_chains_iff]
        refine ⟨⟨?_, ?_⟩, ?_, rfl, fun i j hij ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
        · rcases l' with _ | l'
          · simp at hl'
          · rw [← h0]
            exact hmono (Fin.castSucc_pos Fin.last_pos)
        · rw [← hlast]
          exact hmono (Fin.castSucc_lt_last _)
        · simpa [Fin.init] using h0
      · simp only [Finset.mem_sigma, Finset.mem_Ioo, mem_chains_iff] at hp
        rcases hp with ⟨_, _, hlast, _⟩
        refine Sigma.ext ?_ (heq_of_eq (funext fun i ↦ by simp [Fin.init, Fin.snoc_castSucc]))
        simpa [Fin.snoc] using hlast
      · rw [mem_chains_iff] at hc
        rcases hc with ⟨_, hlast, _⟩
        rw [← hlast]
        exact Fin.snoc_init_self c
      · simp only [Finset.mem_sigma, Finset.mem_Ioo, mem_chains_iff] at hp
        rcases hp with ⟨_, _, hlast, _⟩
        rw [Fin.prod_univ_castSucc, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlast,
          mul_comm]
        refine congr_arg (· * sTildeFirst n p.1) (Finset.prod_congr rfl fun j _ ↦ ?_)
        rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]

private def chainAntidiagEquiv (k n l : ℕ) (hl : 1 ≤ l) :
    chains k n l ≃
      (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter (fun a ↦ ∀ j, 0 < a j) where
  toFun c :=
    ⟨fun j ↦ c.1 j.succ - c.1 j.castSucc, by
      rcases mem_chains_iff.mp c.2 with ⟨h0, hlast, hmono⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩,
        fun j ↦ Nat.sub_pos_of_lt (hmono (@Fin.castSucc_lt_succ l j))⟩
      have htel : ∀ r : Fin (l + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.castSucc < r), (c.1 j.succ - c.1 j.castSucc) =
            c.1 r - c.1 0 := by
        intro r
        rcases r with ⟨r, hr⟩
        induction r with
        | zero => simp
        | succ r ih =>
          have hfilt : Finset.univ.filter (fun j : Fin l ↦ j.castSucc < ⟨r + 1, hr⟩) =
              insert ⟨r, by omega⟩
                (Finset.univ.filter (fun j : Fin l ↦ j.castSucc < ⟨r, by omega⟩)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, Fin.lt_def]
            dsimp
            omega
          rw [hfilt, Finset.sum_insert (by simp), ih (by omega)]
          have hle1 : c.1 0 ≤ c.1 ⟨r, by omega⟩ := hmono.monotone (Fin.zero_le _)
          have hle2 : c.1 ⟨r, by omega⟩ ≤ c.1 ⟨r + 1, hr⟩ :=
            hmono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ r))
          dsimp
          omega
      have := htel (Fin.last l)
      have hall : Finset.univ.filter (fun j : Fin l ↦ j.castSucc < Fin.last l) = Finset.univ := by
        ext j
        simp [Fin.castSucc_lt_last]
      rw [hall, h0, hlast] at this
      exact this⟩
  invFun a :=
    ⟨fun r ↦ k + ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.castSucc < r), a.1 j, by
      rcases Finset.mem_filter.mp a.2 with ⟨hanti, hpos⟩
      have hsum : ∑ j : Fin l, a.1 j = n - k := (Finset.mem_piAntidiag.mp hanti).1
      rw [mem_chains_iff]
      refine ⟨by simp, ?_, fun r₁ r₂ hlt ↦ ?_⟩
      · have hall : Finset.univ.filter (fun j : Fin l ↦ j.castSucc < Fin.last l) = Finset.univ := by
          ext j
          simp [Fin.castSucc_lt_last]
        rw [hall, hsum]
        have hkn : k ≤ n := by
          by_contra hlt
          have h0 : n - k = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hlt)
          have hsum' : ∑ j : Fin l, a.1 j = 0 := hsum.trans h0
          rcases l with _ | l
          · omega
          · have := hpos 0
            have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a.1 j))
              (Finset.mem_univ (0 : Fin (l + 1)))
            omega
        exact Nat.add_sub_of_le hkn
      · apply Nat.add_lt_add_left
        have hlt_val : r₁.val < r₂.val := hlt
        let j₁ : Fin l := ⟨r₁.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ r₂.isLt)⟩
        have hj₁ : j₁ ∈ Finset.univ.filter (fun j : Fin l ↦ j.castSucc < r₂) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, Fin.lt_def.mpr hlt_val⟩
        refine Finset.sum_lt_sum_of_subset
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_trans (Finset.mem_filter.mp hj).2 hlt⟩)
          hj₁ (by simp [j₁]) (hpos j₁) (fun j _ _ ↦ Nat.zero_le _)⟩
  left_inv c := by
    ext r
    rcases mem_chains_iff.mp c.2 with ⟨h0, _, hmono⟩
    rcases r with ⟨r, hr⟩
    induction r with
    | zero =>
      dsimp only
      simp [h0]
    | succ r ih =>
      dsimp only at ih ⊢
      have hfilt : Finset.univ.filter (fun j : Fin l ↦ j.castSucc < ⟨r + 1, hr⟩) =
          insert ⟨r, by omega⟩
            (Finset.univ.filter (fun j : Fin l ↦ j.castSucc < ⟨r, by omega⟩)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.lt_def]
        dsimp
        omega
      rw [hfilt, Finset.sum_insert (by simp), ← Nat.add_assoc, add_comm k, Nat.add_assoc,
        ih (by omega)]
      have hle : c.1 ⟨r, by omega⟩ ≤ c.1 ⟨r + 1, hr⟩ :=
        hmono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ r))
      dsimp
      omega
  right_inv a := by
    ext j
    have hfilt : Finset.univ.filter (fun r : Fin l ↦ r.castSucc < j.succ) =
        insert j (Finset.univ.filter (fun r : Fin l ↦ r.castSucc < j.castSucc)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.lt_def]
      dsimp
      omega
    dsimp
    rw [hfilt, Finset.sum_insert (by simp)]
    omega

/-- Theorem `\label{2312a}`(b): for `1 ≤ k < n`,
`\widetilde{S}_{n, k} = (-1)^{n - k} (|G^e_{n, k}| - |G^o_{n, k}|)`. -/
theorem thm_2312a_b {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    sTildeSecond n k =
      (-1 : ℚ) ^ (n - k) *
        (CategoryTheory.Groupoid.ratCard (@Ge_nk n k ⟨by omega⟩) -
          CategoryTheory.Groupoid.ratCard (@Go_nk n k ⟨by omega⟩)) := by
  have : NeZero k := ⟨by omega⟩
  rw [sTildeSecond_eq_sum_chains hkn, ratCard_Ge_nk hk hkn, ratCard_Go_nk hk hkn,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n - k)) Even]
  have hparity :
      ∑ l ∈ (Finset.Icc 1 (n - k)).filter Even, (-1 : ℚ) ^ l *
        ∑ c ∈ chains k n l, ∏ j : Fin l, sTildeFirst (c j.succ) (c j.castSucc) +
      ∑ l ∈ (Finset.Icc 1 (n - k)).filter (fun l ↦ ¬ Even l), (-1 : ℚ) ^ l *
        ∑ c ∈ chains k n l, ∏ j : Fin l, sTildeFirst (c j.succ) (c j.castSucc) =
      ((-1 : ℚ) ^ (n - k) / (2 ^ (n - k) * ((n - k).factorial : ℚ))) *
        (∑ l ∈ (Finset.Icc 1 (n - k)).filter Even,
          ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
              (fun a ↦ ∀ i, 0 < a i),
            (((n - k).factorial : ℚ) / (∏ i : Fin l, ((a i).factorial : ℚ))) *
              ∏ i : Fin l,
                (((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + k - 1 : ℚ) ^ (2 * a i)) -
        ∑ l ∈ (Finset.Icc 1 (n - k)).filter Odd,
          ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
              (fun a ↦ ∀ i, 0 < a i),
            (((n - k).factorial : ℚ) / (∏ i : Fin l, ((a i).factorial : ℚ))) *
              ∏ i : Fin l,
                (((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + k - 1 : ℚ) ^ (2 * a i))) := by
    have hinner (l : ℕ) (hl : 1 ≤ l) :
        ∑ c ∈ chains k n l, ∏ j : Fin l, sTildeFirst (c j.succ) (c j.castSucc) =
          ((-1 : ℚ) ^ (n - k) / (2 ^ (n - k) * ((n - k).factorial : ℚ))) *
            ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
                (fun a ↦ ∀ i, 0 < a i),
              (((n - k).factorial : ℚ) / (∏ i : Fin l, ((a i).factorial : ℚ))) *
                ∏ i : Fin l,
                  (((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + k - 1 : ℚ) ^ (2 * a i)) := by
      rw [← Finset.sum_coe_sort (chains k n l), ← Finset.sum_coe_sort
        ((Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter (fun a ↦ ∀ i, 0 < a i)),
        Finset.mul_sum]
      refine Fintype.sum_equiv (chainAntidiagEquiv k n l hl) _ _ fun c ↦ ?_
      rcases mem_chains_iff.mp c.2 with ⟨h0, hlast, hmono⟩
      set a : Fin l → ℕ := fun j ↦ c.1 j.succ - c.1 j.castSucc
      have hsum_a : ∑ j : Fin l, a j = n - k :=
        (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp ((chainAntidiagEquiv k n l hl) c).2).1).1
      have hterm (j : Fin l) :
          sTildeFirst (c.1 j.succ) (c.1 j.castSucc) =
            ((-1 : ℚ) ^ (a j) / ((2 : ℚ) ^ (a j) * ((a j).factorial : ℚ))) *
              (((∑ r ∈ Finset.univ.filter (· ≤ j), a r) + k - 1 : ℚ) ^ (2 * a j)) := by
        have hlt : c.1 j.castSucc < c.1 j.succ := hmono (@Fin.castSucc_lt_succ l j)
        have hpos_low : 0 < c.1 j.castSucc := by
          have hle0 : c.1 0 ≤ c.1 j.castSucc := hmono.monotone (Fin.zero_le _)
          omega
        have hne0 : c.1 j.succ ≠ 0 := by omega
        have hite1 :
            (if c.1 j.succ = 0 ∧ c.1 j.castSucc = 0 then (1 : ℚ)
              else if 0 < c.1 j.castSucc ∧ c.1 j.castSucc ≤ c.1 j.succ then
                ((c.1 j.succ - 1 : ℚ) ^ (2 * (c.1 j.succ - c.1 j.castSucc))) /
                  (2 ^ (c.1 j.succ - c.1 j.castSucc) *
                    ((c.1 j.succ - c.1 j.castSucc).factorial : ℚ))
              else 0) =
            ((c.1 j.succ - 1 : ℚ) ^ (2 * (c.1 j.succ - c.1 j.castSucc))) /
              (2 ^ (c.1 j.succ - c.1 j.castSucc) *
                ((c.1 j.succ - c.1 j.castSucc).factorial : ℚ)) := by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne0,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpos_low, le_of_lt hlt⟩ h]
        rw [sTildeFirst_def, rTildeCoeff_def, hite1]
        have hpref : c.1 j.succ = k + ∑ r ∈ Finset.univ.filter (· ≤ j), a r := by
          have := congr_fun
            (congr_arg Subtype.val ((chainAntidiagEquiv k n l hl).symm_apply_apply c)) j.succ
          dsimp [chainAntidiagEquiv] at this
          have hfilt : Finset.univ.filter (fun r : Fin l ↦ r.castSucc < j.succ) =
              Finset.univ.filter (· ≤ j) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]
            dsimp
            omega
          simp only [hfilt] at this
          exact this.symm
        have hbase : (c.1 j.succ : ℚ) - 1 =
            ((∑ r ∈ Finset.univ.filter (· ≤ j), a r : ℕ) : ℚ) + (k : ℚ) - 1 := by
          rw [hpref, Nat.cast_add]
          ring
        change (-1 : ℚ) ^ (a j) *
            (((c.1 j.succ : ℚ) - 1) ^ (2 * a j) / ((2 : ℚ) ^ (a j) * ((a j).factorial : ℚ))) = _
        rw [hbase]
        ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_div_distrib,
        Finset.prod_pow_eq_pow_sum, hsum_a]
      have hfac_ne : (∏ j : Fin l, ((a j).factorial : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2_ne : ((2 : ℚ) ^ (n - k)) ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp [hfac_ne, hnk_ne, h2_ne]
      change (∏ x, (↑(∑ i with i ≤ x, a i) + (k : ℚ) - 1) ^ (2 * a x)) *
          (2 : ℚ) ^ (n - k) * (∏ i, ((a i).factorial : ℚ)) =
        (∏ x, (2 : ℚ) ^ a x * ((a x).factorial : ℚ)) *
          ∏ x, (↑(∑ j with j ≤ x, a j) + (k : ℚ) - 1) ^ (2 * a x)
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_a]
      ring
    have heven :
        ∑ l ∈ (Finset.Icc 1 (n - k)).filter Even, (-1 : ℚ) ^ l *
          ∑ c ∈ chains k n l, ∏ j : Fin l, sTildeFirst (c j.succ) (c j.castSucc) =
        ((-1 : ℚ) ^ (n - k) / (2 ^ (n - k) * ((n - k).factorial : ℚ))) *
          ∑ l ∈ (Finset.Icc 1 (n - k)).filter Even,
            ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
                (fun a ↦ ∀ i, 0 < a i),
              (((n - k).factorial : ℚ) / (∏ i : Fin l, ((a i).factorial : ℚ))) *
                ∏ i : Fin l,
                  (((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + k - 1 : ℚ) ^ (2 * a i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rcases Finset.mem_filter.mp hl with ⟨hmem, hev⟩
      rw [hinner l (Finset.mem_Icc.mp hmem).1, hev.neg_one_pow, one_mul]
    have hodd :
        ∑ l ∈ (Finset.Icc 1 (n - k)).filter (fun l ↦ ¬ Even l), (-1 : ℚ) ^ l *
          ∑ c ∈ chains k n l, ∏ j : Fin l, sTildeFirst (c j.succ) (c j.castSucc) =
        -(((-1 : ℚ) ^ (n - k) / (2 ^ (n - k) * ((n - k).factorial : ℚ))) *
          ∑ l ∈ (Finset.Icc 1 (n - k)).filter Odd,
            ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
                (fun a ↦ ∀ i, 0 < a i),
              (((n - k).factorial : ℚ) / (∏ i : Fin l, ((a i).factorial : ℚ))) *
                ∏ i : Fin l,
                  (((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + k - 1 : ℚ) ^ (2 * a i))) := by
      have hfilt : (Finset.Icc 1 (n - k)).filter (fun l ↦ ¬ Even l) =
          (Finset.Icc 1 (n - k)).filter Odd :=
        Finset.filter_congr fun l _ ↦ Nat.not_even_iff_odd
      rw [hfilt, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rcases Finset.mem_filter.mp hl with ⟨hmem, hodd_l⟩
      rw [hinner l (Finset.mem_Icc.mp hmem).1, hodd_l.neg_one_pow]
      ring
    rw [heven, hodd, ← sub_eq_add_neg, ← mul_sub]
  rw [hparity]
  ring

/-! ### 6. Corollary: Upper Bound on `|G^e_{n, k}| + |G^o_{n, k}|` -/

/-- Corollary (lines 224–228): for `1 ≤ k < n`,
`|G^e_{n, k}| + |G^o_{n, k}| ≤ (n - 1)^{2(n - k)} S_{n - k}(n - k) / (2^{n - k} (n - k)!)`. -/
theorem cor_2312a {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    CategoryTheory.Groupoid.ratCard (@Ge_nk n k ⟨by omega⟩) +
        CategoryTheory.Groupoid.ratCard (@Go_nk n k ⟨by omega⟩) ≤
      ((n - 1 : ℚ) ^ (2 * (n - k)) * (powerSum (n - k) (n - k) : ℚ)) /
        (2 ^ (n - k) * ((n - k).factorial : ℚ)) := by
  have : NeZero k := ⟨by omega⟩
  rw [ratCard_Ge_nk hk hkn, ratCard_Go_nk hk hkn, ← mul_add]
  have hodd : (Finset.Icc 1 (n - k)).filter Odd =
      (Finset.Icc 1 (n - k)).filter (fun l ↦ ¬ Even l) :=
    Finset.filter_congr fun l _ ↦ Nat.not_even_iff_odd.symm
  rw [hodd, Finset.sum_filter_add_sum_filter_not, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hle :
      ∑ l ∈ Finset.Icc 1 (n - k),
        ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
            (fun a ↦ ∀ i, 0 < a i),
          (((n - k).factorial : ℚ) / (∏ i : Fin l, ((a i).factorial : ℚ))) *
            ∏ i : Fin l,
              (((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + k - 1 : ℚ) ^ (2 * a i)) ≤
      ∑ l ∈ Finset.Icc 1 (n - k),
        (n - 1 : ℚ) ^ (2 * (n - k)) * (l : ℚ) ^ (n - k) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    calc ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
            (fun a ↦ ∀ i, 0 < a i),
          (((n - k).factorial : ℚ) / (∏ i : Fin l, ((a i).factorial : ℚ))) *
            ∏ i : Fin l,
              (((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + k - 1 : ℚ) ^ (2 * a i))
        ≤ ∑ a ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k)).filter
            (fun a ↦ ∀ i, 0 < a i),
          (Nat.multinomial Finset.univ a : ℚ) * (n - 1 : ℚ) ^ (2 * (n - k)) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have hsum : ∑ i : Fin l, a i = n - k :=
            (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp ha).1).1
          have hspec : (∏ i : Fin l, ((a i).factorial : ℚ)) *
              (Nat.multinomial Finset.univ a : ℚ) = ((n - k).factorial : ℚ) := by
            exact_mod_cast (by rw [Nat.multinomial_spec, hsum] :
              (∏ i : Fin l, (a i).factorial) * Nat.multinomial Finset.univ a = (n - k).factorial)
          have hprod_ne : (∏ i : Fin l, ((a i).factorial : ℚ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hmult : ((n - k).factorial : ℚ) / (∏ i : Fin l, ((a i).factorial : ℚ)) =
              (Nat.multinomial Finset.univ a : ℚ) :=
            (eq_div_of_mul_eq hprod_ne (by linarith)).symm
          rw [hmult]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hpow : ∏ i : Fin l,
              (((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + k - 1 : ℚ) ^ (2 * a i)) ≤
              ∏ i : Fin l, (n - 1 : ℚ) ^ (2 * a i) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
            · have h0 :
                  (0 : ℚ) ≤ ((∑ j ∈ Finset.univ.filter (· ≤ i), a j : ℕ) : ℚ) + (k : ℚ) - 1 := by
                have hk1 : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr hk
                have hnonneg : (0 : ℚ) ≤ ((∑ j ∈ Finset.univ.filter (· ≤ i), a j : ℕ) : ℚ) :=
                  Nat.cast_nonneg _
                linarith
              exact pow_nonneg h0 (2 * a i)
            · gcongr
              · have hk1 : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr hk
                have hnonneg : (0 : ℚ) ≤ ((∑ j ∈ Finset.univ.filter (· ≤ i), a j : ℕ) : ℚ) :=
                  Nat.cast_nonneg _
                linarith
              · have hle_sum : ∑ j ∈ Finset.univ.filter (· ≤ i), a j ≤ n - k :=
                  (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq hsum
                have hle_cast :
                    ((∑ j ∈ Finset.univ.filter (· ≤ i), a j : ℕ) : ℚ) ≤ ((n - k : ℕ) : ℚ) :=
                  Nat.cast_le.mpr hle_sum
                rw [Nat.cast_sub (le_of_lt hkn)] at hle_cast
                linarith
          have hprod_pow : ∏ i : Fin l, (n - 1 : ℚ) ^ (2 * a i) =
              (n - 1 : ℚ) ^ (∑ i : Fin l, 2 * a i) :=
            Finset.prod_pow_eq_pow_sum _ _ _
          rw [hprod_pow, ← Finset.mul_sum, hsum] at hpow
          exact hpow
      _ ≤ ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin l)) (n - k),
          (Nat.multinomial Finset.univ a : ℚ) * (n - 1 : ℚ) ^ (2 * (n - k)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ ?_
          have hn1 : (0 : ℚ) ≤ (n - 1 : ℚ) := by
            have : (1 : ℚ) ≤ (n : ℚ) := Nat.one_le_cast.mpr (by omega)
            linarith
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hn1 _)
      _ = (n - 1 : ℚ) ^ (2 * (n - k)) * (l : ℚ) ^ (n - k) := by
          rw [← Finset.sum_mul, mul_comm]
          congr 1
          have hbin := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin l))
            (fun _ : Fin l ↦ (1 : ℚ)) (n - k)
          simp only [one_pow, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul] at hbin
          exact hbin.symm
  rw [powerSum_def, Nat.cast_sum, Finset.mul_sum]
  refine le_trans hle (Finset.sum_le_sum fun l _ ↦ ?_)
  simp only [Nat.cast_pow, le_refl]

/-! ### 7. Remark: Continuous Power Integral and Asymptotics of `S_k(n)` -/

/-- Continuous power integral evaluation (Remark, line 239):
for `0 ≤ x` and `0 ≤ y`, `S(x, y) = ∫_0^x t^y dt = x^{y + 1} / (y + 1)`. -/
theorem powerIntegral_eq {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) :
    powerIntegral x y = x ^ (y + 1) / (y + 1) := by
  rw [powerIntegral_def, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith),
    sub_zero]

private lemma powerSum_bounds (k n : ℕ) :
    n ^ (k + 1) ≤ (k + 1) * powerSum k n ∧ (k + 1) * powerSum k n ≤ (n + 1) ^ (k + 1) := by
  rw [powerSum_def]
  constructor
  · have hstep (l : ℕ) (hl : 1 ≤ l) : l ^ (k + 1) - (l - 1) ^ (k + 1) ≤ (k + 1) * l ^ k := by
      have hgeom :
          (∑ j ∈ Finset.range (k + 1), (l : ℤ) ^ j * ((l - 1 : ℕ) : ℤ) ^ (k - j)) *
            ((l : ℤ) - ((l - 1 : ℕ) : ℤ)) =
          (l : ℤ) ^ (k + 1) - ((l - 1 : ℕ) : ℤ) ^ (k + 1) := by
        simpa [Nat.add_sub_cancel] using
          geom_sum₂_mul (l : ℤ) ((l - 1 : ℕ) : ℤ) (k + 1)
      have hdiff : (l : ℤ) - ((l - 1 : ℕ) : ℤ) = 1 := by omega
      rw [hdiff, mul_one] at hgeom
      have hsum_le : ∑ j ∈ Finset.range (k + 1), (l : ℤ) ^ j * ((l - 1 : ℕ) : ℤ) ^ (k - j) ≤
          ∑ _j ∈ Finset.range (k + 1), (l : ℤ) ^ k := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        calc (l : ℤ) ^ j * ((l - 1 : ℕ) : ℤ) ^ (k - j)
            ≤ (l : ℤ) ^ j * (l : ℤ) ^ (k - j) := by
              gcongr
              omega
          _ = (l : ℤ) ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one] at hsum_le
      have hle_sub : (l - 1) ^ (k + 1) ≤ l ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
      zify [hle_sub]
      linarith
    have htel : ∑ l ∈ Finset.Icc 1 n, (l ^ (k + 1) - (l - 1) ^ (k + 1)) = n ^ (k + 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
        have hle : n ^ (k + 1) ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ n) _
        simp only [Nat.add_sub_cancel]
        omega
    calc n ^ (k + 1)
        = ∑ l ∈ Finset.Icc 1 n, (l ^ (k + 1) - (l - 1) ^ (k + 1)) := htel.symm
      _ ≤ ∑ l ∈ Finset.Icc 1 n, (k + 1) * l ^ k :=
          Finset.sum_le_sum fun l hl ↦ hstep l (Finset.mem_Icc.mp hl).1
      _ = (k + 1) * ∑ l ∈ Finset.Icc 1 n, l ^ k := (Finset.mul_sum _ _ _).symm
  · have hstep (l : ℕ) : (k + 1) * l ^ k ≤ (l + 1) ^ (k + 1) - l ^ (k + 1) := by
      have hgeom :
          (∑ j ∈ Finset.range (k + 1), ((l + 1 : ℕ) : ℤ) ^ j * (l : ℤ) ^ (k - j)) *
            (((l + 1 : ℕ) : ℤ) - (l : ℤ)) =
          ((l + 1 : ℕ) : ℤ) ^ (k + 1) - (l : ℤ) ^ (k + 1) := by
        simpa [Nat.add_sub_cancel] using
          geom_sum₂_mul ((l + 1 : ℕ) : ℤ) (l : ℤ) (k + 1)
      have hdiff : ((l + 1 : ℕ) : ℤ) - (l : ℤ) = 1 := by omega
      rw [hdiff, mul_one, Nat.cast_add_one] at hgeom
      have hle_sum : ∑ _j ∈ Finset.range (k + 1), (l : ℤ) ^ k ≤
          ∑ j ∈ Finset.range (k + 1), ((l + 1 : ℕ) : ℤ) ^ j * (l : ℤ) ^ (k - j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        calc (l : ℤ) ^ k
            = (l : ℤ) ^ j * (l : ℤ) ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjk]
          _ ≤ ((l + 1 : ℕ) : ℤ) ^ j * (l : ℤ) ^ (k - j) := by
              gcongr
              omega
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one] at hle_sum
      have hle_sub : l ^ (k + 1) ≤ (l + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ l) _
      zify [hle_sub]
      linarith
    have htel :
        ∑ l ∈ Finset.Icc 1 n, ((l + 1) ^ (k + 1) - l ^ (k + 1)) = (n + 1) ^ (k + 1) - 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
        have h1 : 1 ≤ (n + 1) ^ (k + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have h2 : (n + 1) ^ (k + 1) ≤ (n + 1 + 1) ^ (k + 1) :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
        omega
    calc (k + 1) * ∑ l ∈ Finset.Icc 1 n, l ^ k
        = ∑ l ∈ Finset.Icc 1 n, (k + 1) * l ^ k := Finset.mul_sum _ _ _
      _ ≤ ∑ l ∈ Finset.Icc 1 n, ((l + 1) ^ (k + 1) - l ^ (k + 1)) :=
          Finset.sum_le_sum fun l _ ↦ hstep l
      _ = (n + 1) ^ (k + 1) - 1 := htel
      _ ≤ (n + 1) ^ (k + 1) := Nat.sub_le _ _

/-- Asymptotic ratio of discrete power sum to continuous power integral (Remark, lines 242–244):
for `1 ≤ k`, `lim_{n → ∞} S_k(n) / S(n, k) = 1`. -/
theorem tendsto_powerSum_div_powerIntegral {k : ℕ} (_hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ (powerSum k n : ℝ) / powerIntegral (n : ℝ) (k : ℝ))
      Filter.atTop (nhds 1) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hrew : ∀ n : ℕ, 1 ≤ n →
      (powerSum k n : ℝ) / powerIntegral (n : ℝ) (k : ℝ) =
        (((k : ℝ) + 1) * (powerSum k n : ℝ)) / (n : ℝ) ^ (k + 1) := by
    intro n _
    rw [powerIntegral_eq (Nat.cast_nonneg n) hk0, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
      div_div_eq_mul_div, mul_comm _ ((k : ℝ) + 1)]
  have hlower : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) ≤ (powerSum k n : ℝ) / powerIntegral (n : ℝ) (k : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [hrew n hn]
    have hnpos : (0 : ℝ) < (n : ℝ) ^ (k + 1) := pow_pos (Nat.cast_pos.mpr hn) _
    rw [one_le_div hnpos]
    exact_mod_cast (powerSum_bounds k n).1
  have hupper : ∀ᶠ n : ℕ in Filter.atTop,
      (powerSum k n : ℝ) / powerIntegral (n : ℝ) (k : ℝ) ≤
        ((1 : ℝ) + 1 / (n : ℝ)) ^ (k + 1) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [hrew n hn]
    have hnpos : (0 : ℝ) < (n : ℝ) ^ (k + 1) := pow_pos (Nat.cast_pos.mpr hn) _
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : ((1 : ℝ) + 1 / (n : ℝ)) ^ (k + 1) =
        ((n + 1 : ℕ) : ℝ) ^ (k + 1) / (n : ℝ) ^ (k + 1) := by
      rw [Nat.cast_add, Nat.cast_one, ← div_pow]
      congr 1
      field_simp [hne]
    rw [hdiv, div_le_div_iff_of_pos_right hnpos]
    exact_mod_cast (powerSum_bounds k n).2
  have ht_upper : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 1 / (n : ℝ)) ^ (k + 1))
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).add h0).pow (k + 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_upper hlower hupper

end Papers.arxiv_2401_10004

end
