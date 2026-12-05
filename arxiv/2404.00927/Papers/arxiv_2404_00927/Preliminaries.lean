module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bidushi Sharma, Dhiren Kumar Basnet,
   "Construction of Permutation Polynomials over Finite Fields with the help of SCR
   polynomials", arXiv:2404.00927, https://arxiv.org/abs/2404.00927. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.GCD.Basic

/-!
# Preliminaries on Finite Field Frobenius and `(q + 1)`-th Roots of Unity

This module establishes the foundational finite-field infrastructure for permutation polynomials
over quadratic extensions `E / F` of finite fields (`[E : F] = 2`, `q = Fintype.card F`).

## Main declarations

- `Papers.«arxiv-2404.00927».frobq`: the relative `q`-Frobenius endomorphism `x ↦ x ^ q` on `E`.
- `Papers.«arxiv-2404.00927».mu`: the set `{x : E | x ^ (Fintype.card F + 1) = 1}` of
  `(q + 1)`-th roots of unity in `E`.
- `Papers.«arxiv-2404.00927».permutes_mul_pow_comp_iff`: characterization of when
  `x ↦ x ^ r * B.eval (x ^ (q - 1))` permutes `E` (`\label{2.1}`).
- `Papers.«arxiv-2404.00927».bijOn_mu_iff_no_root_and_recip`: characterization of when
  `x ↦ x ^ r * B.eval x ^ (q - 1)` permutes `mu F E` (`\label{2.2}`).

## Source correspondence

- `main.tex` (`arXiv:2404.00927v1`), Section 2:
  `\label{2.1}` and `\label{2.2}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00927

open Polynomial Finset

section BasicDefs

variable (F E : Type*) [Fintype F]

/-- The cardinality `q = Fintype.card F` of the base finite field `F`. -/
abbrev qCard : ℕ := Fintype.card F

/-- Unfolding lemma for `qCard F`. -/
theorem qCard_def : qCard F = Fintype.card F := rfl

/-- In a quadratic extension `E / F` of finite fields, `Fintype.card E = q ^ 2`. -/
theorem card_ext_eq_sq [Field F] [Field E] [Fintype E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) :
    Fintype.card E = (qCard F) ^ 2 := by
  rw [Module.card_eq_pow_finrank (K := F) (V := E), hdeg]

/-- The set `μ_{q+1}` of `(q + 1)`-th roots of unity in `E`. -/
def mu [Field E] : Set E := {x : E | x ^ (qCard F + 1) = 1}

@[simp]
theorem mem_mu_iff [Field E] (x : E) : x ∈ mu F E ↔ x ^ (qCard F + 1) = 1 := Iff.rfl

/-- Elements of `mu F E` are nonzero. -/
theorem ne_zero_of_mem_mu [Field E] {x : E} (hx : x ∈ mu F E) : x ≠ 0 := by
  intro h0
  rw [mem_mu_iff, h0, zero_pow (Nat.succ_ne_zero _)] at hx
  exact zero_ne_one hx

/-- `1` lies in `mu F E`. -/
theorem one_mem_mu [Field E] : (1 : E) ∈ mu F E := one_pow _

/-- `-1` lies in `mu F E`. -/
theorem neg_one_mem_mu [Field F] [Field E] [Algebra F E] : (-1 : E) ∈ mu F E := by
  rw [mem_mu_iff]
  rcases Nat.even_or_odd (qCard F) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hodd : Odd (qCard F + 1) := ⟨k, by omega⟩
    rw [hodd.neg_one_pow]
    have h2 : (2 : E) = 0 := by
      have hcard2 : ringChar F = 2 := by
        obtain ⟨p, _⟩ := CharP.exists F
        have hp : p.Prime := CharP.char_is_prime F p
        obtain ⟨m, _, hcard⟩ := FiniteField.card F p
        have hchar : ringChar F = p := ringChar.eq F p
        by_cases hp2 : p = 2
        · exact hchar.trans hp2
        · exfalso
          have hodd_p : Odd p := hp.odd_of_ne_two hp2
          have hodd_q : Odd (qCard F) := by
            rw [qCard, hcard]
            exact Odd.pow hodd_p
          exact Nat.not_odd_iff_even.mpr ⟨k, hk⟩ hodd_q
      have : CharP E 2 := by
        have : CharP F 2 := hcard2 ▸ ringChar.charP F
        exact charP_of_injective_algebraMap' F 2
      exact CharP.cast_eq_zero E 2
    calc (-1 : E) = -1 + 2 := by rw [h2, add_zero]
      _ = 1 := by ring
  · have heven : Even (qCard F + 1) := ⟨k + 1, by omega⟩
    exact heven.neg_one_pow

/-- `mu F E` is closed under multiplication. -/
theorem mul_mem_mu [Field E] {x y : E} (hx : x ∈ mu F E) (hy : y ∈ mu F E) :
    x * y ∈ mu F E := by
  rw [mem_mu_iff, mul_pow, (mem_mu_iff F E x).mp hx, (mem_mu_iff F E y).mp hy, mul_one]

/-- `mu F E` is closed under inversion. -/
theorem inv_mem_mu [Field E] {x : E} (hx : x ∈ mu F E) : x⁻¹ ∈ mu F E := by
  rw [mem_mu_iff, inv_pow, (mem_mu_iff F E x).mp hx, inv_one]

/-- The `q`-power map `x ↦ x ^ Fintype.card F` on `E` as a ring endomorphism. -/
noncomputable def frobq [Field F] [Field E] [Algebra F E] : E →+* E where
  toFun x := x ^ qCard F
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow Fintype.card_pos.ne'
  map_add' x y := by
    obtain ⟨p, _⟩ := CharP.exists F
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    have : CharP E p := charP_of_injective_algebraMap' F p
    have : Algebra (ZMod p) F := ZMod.algebra F p
    have hcard : qCard F = p ^ Module.finrank (ZMod p) F := by
      rw [qCard, Module.card_eq_pow_finrank (K := ZMod p) (V := F), ZMod.card]
    rw [hcard, add_pow_char_pow]

@[simp]
theorem frobq_apply [Field F] [Field E] [Algebra F E] (x : E) :
    frobq F E x = x ^ qCard F := rfl

end BasicDefs

section QuadraticSetup

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Applying the relative `q`-Frobenius twice in a quadratic extension `E / F` is the identity. -/
theorem frobq_frobq [Finite E] (hdeg : Module.finrank F E = 2) (x : E) :
    frobq F E (frobq F E x) = x := by
  have : Fintype E := Fintype.ofFinite E
  simp only [frobq_apply, ← pow_mul, ← sq, ← card_ext_eq_sq F E hdeg]
  exact FiniteField.pow_card x

/-- Elements of the base field `F` are fixed by `frobq F E`. -/
theorem frobq_algebraMap (a : F) : frobq F E (algebraMap F E a) = algebraMap F E a := by
  rw [frobq_apply, ← map_pow, FiniteField.pow_card]

/-- An element of `E` is fixed by `frobq F E` if and only if it lies in the image of `F`. -/
theorem frobq_eq_self_iff (x : E) :
    frobq F E x = x ↔ x ∈ Set.range (algebraMap F E) := by
  constructor
  · intro hx
    classical
    have hne : (X ^ qCard F - X : E[X]) ≠ 0 :=
      X_pow_sub_X_ne_zero Fintype.one_lt_card
    let T : Finset E := (X ^ qCard F - X : E[X]).roots.toFinset
    have hsubT : Finset.univ.image (algebraMap F E) ⊆ T := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
      dsimp only [T]
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X,
        sub_eq_zero, ← frobq_apply, frobq_algebraMap]
    have hcardT : T.card ≤ qCard F :=
      (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (natDegree_X_pow_sub_X Fintype.one_lt_card).le)
    have hcard_img : (Finset.univ.image (algebraMap F E)).card = qCard F := by
      rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
    have himg_eq_T : Finset.univ.image (algebraMap F E) = T :=
      Finset.eq_of_subset_of_card_le hsubT (by omega)
    have hxT : x ∈ T := by
      dsimp only [T]
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
      simpa [frobq_apply] using hx
    rw [← himg_eq_T] at hxT
    rcases Finset.mem_image.mp hxT with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact frobq_algebraMap F E a

end QuadraticSetup

/-- There exists an element in a quadratic extension `E / F` outside the image of `F`. -/
theorem exists_not_mem_range (F E : Type*) [Field F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) :
    ∃ δ : E, δ ∉ Set.range (algebraMap F E) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  have : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  have : Fintype F := Fintype.ofFinite F
  by_contra! hall
  have hcard : Fintype.card E ≤ qCard F := by
    have hsub : (Finset.univ : Finset E) ⊆ Finset.univ.image (algebraMap F E) := by
      intro x _
      obtain ⟨a, rfl⟩ := hall x
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    calc Fintype.card E = (Finset.univ : Finset E).card := rfl
      _ ≤ (Finset.univ.image (algebraMap F E)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset F).card := Finset.card_image_le
      _ = qCard F := rfl
  rw [card_ext_eq_sq F E hdeg] at hcard
  have hq : 2 ≤ qCard F := Fintype.one_lt_card
  nlinarith

section QuadraticSetup

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]

/-- On `mu F E`, inversion coincides with `frobq F E`. -/
theorem inv_eq_frobq_of_mem_mu {x : E} (hx : x ∈ mu F E) : x⁻¹ = frobq F E x := by
  have hx0 : x ≠ 0 := ne_zero_of_mem_mu F E hx
  apply mul_left_cancel₀ hx0
  rw [mul_inv_cancel₀ hx0, frobq_apply, ← pow_succ']
  exact hx.symm

/-- For any nonzero `x : E`, `x ^ (q - 1)` lies in `mu F E`. -/
theorem pow_sub_one_mem_mu [Finite E] (hdeg : Module.finrank F E = 2) {x : E} (hx : x ≠ 0) :
    x ^ (qCard F - 1) ∈ mu F E := by
  have : Fintype E := Fintype.ofFinite E
  rw [mem_mu_iff, ← pow_mul]
  have hq : 1 ≤ qCard F := Fintype.card_pos
  have hmul : (qCard F - 1) * (qCard F + 1) = (qCard F) ^ 2 - 1 := by
    zify [hq, Nat.one_le_pow 2 (qCard F) hq]
    ring
  rw [hmul, ← card_ext_eq_sq F E hdeg]
  exact FiniteField.pow_card_sub_one_eq_one x hx

/-- Helper: in any finite field `K`, if `d ∣ Fintype.card K - 1` and `0 < d`, the set
`{x : K | x ^ d = 1}` has cardinality `d`. -/
private theorem card_pow_eq_one_of_dvd {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} (hd0 : 0 < d) (hd : d ∣ Fintype.card K - 1) :
    (Finset.univ.filter (fun x : K ↦ x ^ d = 1)).card = d := by
  have hne : (X ^ d - 1 : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hd0 1
  have hsub : Finset.univ.filter (fun x : K ↦ x ^ d = 1) ⊆
      (X ^ d - 1 : K[X]).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
      sub_eq_zero]
    exact (Finset.mem_filter.mp hx).2
  have hdeg : (X ^ d - 1 : K[X]).natDegree = d := natDegree_X_pow_sub_C (a := (1 : K))
  have hle : (Finset.univ.filter (fun x : K ↦ x ^ d = 1)).card ≤ d :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by omega)))
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  let N := Fintype.card K - 1
  have hdN : d ∣ N := hd
  have hN_eq : (N / d) * d = N := Nat.div_mul_cancel hdN
  have hNd_pos : 0 < N / d := by
    have hN_pos : 0 < N := Nat.sub_pos_of_lt Fintype.one_lt_card
    exact Nat.div_pos (Nat.le_of_dvd hN_pos hdN) hd0
  let emb : Fin d → K := fun i ↦ ((g ^ ((N / d) * i.val) : Kˣ) : K)
  have hle_eq : ∀ {a b : Fin d}, emb a = emb b → a.val ≤ b.val → a = b := by
    intro a b hab hle_ab
    have hunit : g ^ ((N / d) * a.val) = g ^ ((N / d) * b.val) := Units.val_injective hab
    have hdiff_pow : g ^ ((N / d) * (b.val - a.val)) = 1 := by
      have hmul_eq : g ^ ((N / d) * a.val) * g ^ ((N / d) * (b.val - a.val)) =
          g ^ ((N / d) * a.val) * 1 := by
        rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hle_ab, mul_one, hunit]
      exact mul_left_cancel hmul_eq
    have hdvd_N : Fintype.card K - 1 ∣ (N / d) * (b.val - a.val) := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hdiff_pow
    have hdvd_diff : d ∣ b.val - a.val := by
      rcases hdvd_N with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : (N / d) * (b.val - a.val) = (N / d) * (d * k) := by
        calc (N / d) * (b.val - a.val) = (Fintype.card K - 1) * k := hk
          _ = N * k := rfl
          _ = ((N / d) * d) * k := by rw [hN_eq]
          _ = (N / d) * (d * k) := by ring
      exact Nat.eq_of_mul_eq_mul_left hNd_pos h1
    have hdiff_lt : b.val - a.val < d := by omega
    have hdiff_zero : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hdiff_lt
    ext; omega
  have hemb_inj : Function.Injective emb := by
    intro i j hij
    rcases le_total i.val j.val with hle_ij | hji
    · exact hle_eq hij hle_ij
    · exact (hle_eq hij.symm hji).symm
  have hemb_mem : ∀ i : Fin d, emb i ∈ Finset.univ.filter (fun x : K ↦ x ^ d = 1) := by
    intro i
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [emb, ← Units.val_pow_eq_pow_val, ← pow_mul]
    have hmul : (N / d) * i.val * d = (Fintype.card K - 1) * i.val := by
      calc (N / d) * i.val * d = ((N / d) * d) * i.val := by ring
        _ = N * i.val := by rw [hN_eq]
        _ = (Fintype.card K - 1) * i.val := rfl
    rw [hmul, pow_mul, ← hord, pow_orderOf_eq_one, one_pow, Units.val_one]
  have hge : d ≤ (Finset.univ.filter (fun x : K ↦ x ^ d = 1)).card := by
    calc d = (Finset.univ : Finset (Fin d)).card := (Finset.card_fin d).symm
      _ = ((Finset.univ : Finset (Fin d)).image emb).card :=
        (Finset.card_image_of_injective _ hemb_inj).symm
      _ ≤ (Finset.univ.filter (fun x : K ↦ x ^ d = 1)).card :=
        Finset.card_le_card (fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          exact hemb_mem i)
  exact le_antisymm hle hge

/-- The cardinality of `mu F E` is `q + 1`. -/
theorem card_mu [Fintype E] [DecidableEq E] (hdeg : Module.finrank F E = 2) :
    (Finset.univ.filter (fun x : E ↦ x ^ (qCard F + 1) = 1)).card = qCard F + 1 := by
  have hdvd : qCard F + 1 ∣ Fintype.card E - 1 := by
    rw [card_ext_eq_sq F E hdeg]
    have hq : 1 ≤ qCard F := Fintype.card_pos
    refine ⟨qCard F - 1, ?_⟩
    zify [hq, Nat.one_le_pow 2 (qCard F) hq]
    ring
  exact card_pow_eq_one_of_dvd (K := E) (Nat.succ_pos _) hdvd

/-- The map `x ↦ x ^ (q - 1)` surjects from `E \ {0}` onto `mu F E`. -/
theorem surjOn_pow_sub_one_mu [Finite E] (hdeg : Module.finrank F E = 2) :
    Set.SurjOn (fun x : E ↦ x ^ (qCard F - 1)) {x : E | x ≠ 0} (mu F E) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  let U : Finset E := Finset.univ.filter (· ≠ 0)
  let M : Finset E := Finset.univ.filter (fun x : E ↦ x ^ (qCard F + 1) = 1)
  have hU_card : U.card = (qCard F) ^ 2 - 1 := by
    have hU : U = Finset.univ.erase 0 := by ext x; simp [U]
    rw [hU, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_ext_eq_sq F E hdeg]
  have hmaps : ∀ x ∈ U, x ^ (qCard F - 1) ∈ M := by
    intro x hx
    dsimp only [M]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, pow_sub_one_mem_mu F E hdeg (Finset.mem_filter.mp hx).2⟩
  have hfib : ∀ y ∈ M,
      (U.filter (fun x ↦ x ^ (qCard F - 1) = y)).card ≤ qCard F - 1 := by
    intro y _
    have hq_pos : 0 < qCard F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    have hne : (X ^ (qCard F - 1) - C y : E[X]) ≠ 0 :=
      X_pow_sub_C_ne_zero hq_pos y
    have hsub : U.filter (fun x ↦ x ^ (qCard F - 1) = y) ⊆
        (X ^ (qCard F - 1) - C y : E[X]).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, eval_C,
        sub_eq_zero]
      exact (Finset.mem_filter.mp hx).2
    have hdegX : (X ^ (qCard F - 1) - C y : E[X]).natDegree = qCard F - 1 :=
      natDegree_X_pow_sub_C (a := y)
    calc (U.filter (fun x ↦ x ^ (qCard F - 1) = y)).card
        ≤ (X ^ (qCard F - 1) - C y : E[X]).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (X ^ (qCard F - 1) - C y : E[X]).roots.card := Multiset.toFinset_card_le _
      _ ≤ (X ^ (qCard F - 1) - C y : E[X]).natDegree := card_roots' _
      _ = qCard F - 1 := hdegX
  have hq_pos : 0 < qCard F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hU_mul : U.card = (qCard F + 1) * (qCard F - 1) := by
    rw [hU_card]
    have hq : 1 ≤ qCard F := Fintype.card_pos
    zify [hq, Nat.one_le_pow 2 (qCard F) hq]
    ring
  have hle2 : U.card ≤ (U.image (fun x ↦ x ^ (qCard F - 1))).card * (qCard F - 1) := by
    rw [mul_comm]
    exact Finset.card_le_mul_card_image_of_maps_to
      (fun x hx ↦ Finset.mem_image_of_mem _ hx)
      (qCard F - 1)
      (fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact hfib _ (hmaps x hx))
  have hM_card : M.card = qCard F + 1 := card_mu F E hdeg
  have hcard_ge : M.card ≤ (U.image (fun x ↦ x ^ (qCard F - 1))).card := by
    have hmul_le : (qCard F + 1) * (qCard F - 1) ≤
        (U.image (fun x ↦ x ^ (qCard F - 1))).card * (qCard F - 1) := by
      rwa [← hU_mul]
    rw [hM_card]
    exact Nat.le_of_mul_le_mul_right hmul_le hq_pos
  have himg_eq : U.image (fun x ↦ x ^ (qCard F - 1)) = M :=
    Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hmaps x hx) hcard_ge
  intro y hy
  have hy' : y ∈ U.image (fun x ↦ x ^ (qCard F - 1)) := by
    rw [himg_eq]
    dsimp only [M]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hy⟩
  rcases Finset.mem_image.mp hy' with ⟨x, hx, rfl⟩
  exact ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩

/-- An element `c : E` with `c ≠ 0` satisfies `c ^ (q - 1) = 1` if and only if
`c ∈ Set.range (algebraMap F E)`. -/
theorem pow_sub_one_eq_one_iff {c : E} (hc : c ≠ 0) :
    c ^ (qCard F - 1) = 1 ↔ c ∈ Set.range (algebraMap F E) := by
  have hq : 1 ≤ qCard F := Fintype.card_pos
  rw [← frobq_eq_self_iff F E, frobq_apply]
  constructor
  · intro h
    calc c ^ qCard F = c ^ (qCard F - 1 + 1) := by congr 1; omega
      _ = c ^ (qCard F - 1) * c := pow_succ _ _
      _ = c := by rw [h, one_mul]
  · intro h
    apply mul_right_cancel₀ hc
    rw [one_mul, ← pow_succ, show qCard F - 1 + 1 = qCard F by omega, h]

/-- Helper: if `s ≡ r [MOD n]` and `x ^ n = 1`, then `x ^ s = x ^ r`. -/
private theorem pow_eq_of_modEq {K : Type*} [Field K] {x : K} {n r s : ℕ}
    (hsr : s ≡ r [MOD n]) (hxn : x ^ n = 1) : x ^ s = x ^ r := by
  obtain hk | hk := le_total s r
  · have hdvd : n ∣ r - s := (Nat.modEq_iff_dvd' hk).mp hsr
    rcases hdvd with ⟨c, hc⟩
    have hr : r = s + n * c := by omega
    rw [hr, pow_add, pow_mul, hxn, one_pow, mul_one]
  · have hdvd : n ∣ s - r := (Nat.modEq_iff_dvd' hk).mp hsr.symm
    rcases hdvd with ⟨c, hc⟩
    have hs : s = r + n * c := by omega
    rw [hs, pow_add, pow_mul, hxn, one_pow, mul_one]

/-- For a positive integer `r` and `B : E[X]`, the polynomial `X ^ r * B(X ^ (q - 1))`
permutes `E` if and only if `Nat.Coprime r (q - 1)` and `x ↦ x ^ r * (B.eval x) ^ (q - 1)`
permutes `mu F E`. -/
theorem permutes_mul_pow_comp_iff [Finite E] (hdeg : Module.finrank F E = 2) {r : ℕ} (hr : 0 < r)
    (B : E[X]) :
    Function.Bijective (fun x : E ↦ x ^ r * B.eval (x ^ (qCard F - 1))) ↔
      Nat.Coprime r (qCard F - 1) ∧
        Set.BijOn (fun x : E ↦ x ^ r * (B.eval x) ^ (qCard F - 1)) (mu F E) (mu F E) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  let f : E → E := fun x ↦ x ^ r * B.eval (x ^ (qCard F - 1))
  let g0 : E → E := fun x ↦ x ^ r * (B.eval x) ^ (qCard F - 1)
  have hf0 : f 0 = 0 := by simp [f, zero_pow hr.ne']
  constructor
  · intro hbij
    have hcop : Nat.Coprime r (qCard F - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set d := Nat.gcd r (qCard F - 1)
      by_contra hd1
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hr
      have hd_dvd_q : d ∣ qCard F - 1 := Nat.gcd_dvd_right _ _
      have hd_dvd_r : d ∣ r := Nat.gcd_dvd_left _ _
      have hcard_d : (Finset.univ.filter (fun x : F ↦ x ^ d = 1)).card = d :=
        card_pow_eq_one_of_dvd hd_pos hd_dvd_q
      have h1_mem : (1 : F) ∈ Finset.univ.filter (fun x : F ↦ x ^ d = 1) := by
        simp
      have herase_pos : 0 < ((Finset.univ.filter (fun x : F ↦ x ^ d = 1)).erase 1).card := by
        rw [Finset.card_erase_of_mem h1_mem, hcard_d]
        omega
      obtain ⟨ζ, hζ_mem⟩ := Finset.card_pos.mp herase_pos
      rcases Finset.mem_erase.mp hζ_mem with ⟨hζ1, hζd_mem⟩
      have hζd : ζ ^ d = 1 := (Finset.mem_filter.mp hζd_mem).2
      let u : E := algebraMap F E ζ
      have hu1 : u ≠ 1 := by
        intro h
        exact hζ1 ((algebraMap F E).injective (by simpa [u] using h))
      have hud : u ^ d = 1 := by
        rw [← map_pow, hζd, map_one]
      have hur : u ^ r = 1 := by
        rcases hd_dvd_r with ⟨k, hk⟩
        rw [hk, pow_mul, hud, one_pow]
      have huq : u ^ (qCard F - 1) = 1 := by
        rcases hd_dvd_q with ⟨k, hk⟩
        rw [hk, pow_mul, hud, one_pow]
      have hfu : f u = f 1 := by
        simp [f, hur, huq]
      exact hu1 (hbij.injective hfu)
    refine ⟨hcop, ?_⟩
    have hB_ne : ∀ ζ ∈ mu F E, B.eval ζ ≠ 0 := by
      intro ζ hζ
      obtain ⟨x, hx0, rfl⟩ := surjOn_pow_sub_one_mu F E hdeg hζ
      intro hB0
      have hfx : f x = 0 := by simp [f, hB0]
      exact hx0 (hbij.injective (hfx.trans hf0.symm))
    have hmaps : Set.MapsTo g0 (mu F E) (mu F E) := by
      intro ζ hζ
      obtain ⟨x, hx0, rfl⟩ := surjOn_pow_sub_one_mu F E hdeg hζ
      have hfx0 : f x ≠ 0 := fun h ↦ hx0 (hbij.injective (h.trans hf0.symm))
      have heq : g0 (x ^ (qCard F - 1)) = (f x) ^ (qCard F - 1) := by
        simp only [g0, f, mul_pow, ← pow_mul, mul_comm r (qCard F - 1)]
      rw [heq]
      exact pow_sub_one_mem_mu F E hdeg hfx0
    have hinj : Set.InjOn g0 (mu F E) := by
      intro ζ₁ hζ₁ ζ₂ hζ₂ hEq
      obtain ⟨x₁, hx₁0, rfl⟩ := surjOn_pow_sub_one_mu F E hdeg hζ₁
      obtain ⟨x₂, hx₂0, rfl⟩ := surjOn_pow_sub_one_mu F E hdeg hζ₂
      have hfx₁0 : f x₁ ≠ 0 := fun h ↦ hx₁0 (hbij.injective (h.trans hf0.symm))
      have hfx₂0 : f x₂ ≠ 0 := fun h ↦ hx₂0 (hbij.injective (h.trans hf0.symm))
      have hpow : (f x₁ / f x₂) ^ (qCard F - 1) = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hfx₂0)]
        have h1 : g0 (x₁ ^ (qCard F - 1)) = (f x₁) ^ (qCard F - 1) := by
          simp only [g0, f, mul_pow, ← pow_mul, mul_comm r (qCard F - 1)]
        have h2 : g0 (x₂ ^ (qCard F - 1)) = (f x₂) ^ (qCard F - 1) := by
          simp only [g0, f, mul_pow, ← pow_mul, mul_comm r (qCard F - 1)]
        rw [← h1, ← h2, hEq]
      obtain ⟨c, hc⟩ := (pow_sub_one_eq_one_iff F E (div_ne_zero hfx₁0 hfx₂0)).mp hpow
      have hc0 : c ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hc
        exact div_ne_zero hfx₁0 hfx₂0 hc.symm
      have hbez : ∃ a b : ℤ, (r : ℤ) * a + ((qCard F - 1 : ℕ) : ℤ) * b = 1 :=
        ⟨Nat.gcdA r (qCard F - 1), Nat.gcdB r (qCard F - 1), by
          have := Nat.gcd_eq_gcd_ab r (qCard F - 1)
          rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at this
          exact this.symm⟩
      rcases hbez with ⟨a, b, hab⟩
      have hpow_bij : Function.Bijective (fun u : F ↦ u ^ r) := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
        intro u₁ u₂ hu
        dsimp only at hu
        rcases eq_or_ne u₁ 0 with rfl | hu₁0
        · rw [zero_pow hr.ne'] at hu
          exact (eq_zero_of_pow_eq_zero hu.symm).symm
        · rcases eq_or_ne u₂ 0 with rfl | hu₂0
          · rw [zero_pow hr.ne'] at hu
            exact eq_zero_of_pow_eq_zero hu
          · have hu_r : (Units.mk0 u₁ hu₁0) ^ r = (Units.mk0 u₂ hu₂0) ^ r := by ext; exact hu
            have hu_q : (Units.mk0 u₁ hu₁0) ^ (qCard F - 1) =
                (Units.mk0 u₂ hu₂0) ^ (qCard F - 1) := by
              ext
              simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
              rw [FiniteField.pow_card_sub_one_eq_one u₁ hu₁0,
                FiniteField.pow_card_sub_one_eq_one u₂ hu₂0]
            have hz_eq : Units.mk0 u₁ hu₁0 = Units.mk0 u₂ hu₂0 := by
              calc Units.mk0 u₁ hu₁0 = (Units.mk0 u₁ hu₁0) ^ (1 : ℤ) := (zpow_one _).symm
                _ = (Units.mk0 u₁ hu₁0) ^ ((r : ℤ) * a + ((qCard F - 1 : ℕ) : ℤ) * b) := by
                  rw [hab]
                _ = ((Units.mk0 u₁ hu₁0) ^ r) ^ a * ((Units.mk0 u₁ hu₁0) ^ (qCard F - 1)) ^ b := by
                  rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
                _ = ((Units.mk0 u₂ hu₂0) ^ r) ^ a * ((Units.mk0 u₂ hu₂0) ^ (qCard F - 1)) ^ b := by
                  rw [hu_r, hu_q]
                _ = (Units.mk0 u₂ hu₂0) ^ ((r : ℤ) * a + ((qCard F - 1 : ℕ) : ℤ) * b) := by
                  rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
                _ = (Units.mk0 u₂ hu₂0) ^ (1 : ℤ) := by rw [hab]
                _ = Units.mk0 u₂ hu₂0 := zpow_one _
            exact congr_arg Units.val hz_eq
      obtain ⟨u, hu⟩ := hpow_bij.surjective c
      dsimp only at hu
      have hu0 : u ≠ 0 := by
        intro h0
        rw [h0, zero_pow hr.ne'] at hu
        exact hc0 hu.symm
      have huE0 : algebraMap F E u ≠ 0 := by
        intro h0
        exact hu0 ((algebraMap F E).injective (by simpa using h0))
      have huroot : (algebraMap F E u) ^ (qCard F - 1) = 1 :=
        (pow_sub_one_eq_one_iff F E huE0).mpr ⟨u, rfl⟩
      have hfu_eq : f (algebraMap F E u * x₂) = f x₁ := by
        have h1 : f (algebraMap F E u * x₂) = (f x₁ / f x₂) * f x₂ := by
          simp only [f, mul_pow, huroot, one_mul, ← map_pow, hu, hc]
          ring
        rwa [div_mul_cancel₀ _ hfx₂0] at h1
      have hx_eq : algebraMap F E u * x₂ = x₁ := hbij.injective hfu_eq
      dsimp only
      rw [← hx_eq, mul_pow, huroot, one_mul]
    let M : Finset E := Finset.univ.filter (fun x : E ↦ x ∈ mu F E)
    have hM_coe : (↑M : Set E) = mu F E := by ext x; simp [M]
    have hM_maps : ∀ x ∈ M, g0 x ∈ M := by
      intro x hx
      dsimp only [M] at hx ⊢
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hmaps hx.2⟩
    have hM_inj : Set.InjOn g0 ↑M := by
      intro x hx y hy h
      rw [hM_coe] at hx hy
      exact hinj hx hy h
    have himg_M : M.image g0 = M :=
      Finset.eq_of_subset_of_card_le
        (fun y hy ↦ by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hM_maps x hx)
        (Finset.card_image_of_injOn hM_inj).ge
    refine ⟨hmaps, hinj, ?_⟩
    intro y hy
    have hyM : y ∈ M.image g0 := by
      rw [himg_M, ← Finset.mem_coe, hM_coe]
      exact hy
    rcases Finset.mem_image.mp hyM with ⟨x, hx, rfl⟩
    exact ⟨x, by rwa [← hM_coe, Finset.mem_coe], rfl⟩
  · rintro ⟨hcop, hbij_mu⟩
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩
    have hB_ne : ∀ ζ ∈ mu F E, B.eval ζ ≠ 0 := by
      intro ζ hζ hB0
      have hg0 : g0 ζ = 0 := by
        simp [g0, hB0, zero_pow (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)]
      have hmem := hbij_mu.mapsTo hζ
      change g0 ζ ∈ mu F E at hmem
      rw [hg0] at hmem
      exact ne_zero_of_mem_mu F E hmem rfl
    intro x y hxy
    rcases eq_or_ne x 0 with rfl | hx0
    · rcases eq_or_ne y 0 with rfl | hy0
      · rfl
      · exfalso
        rw [hf0] at hxy
        have hBy := hB_ne _ (pow_sub_one_mem_mu F E hdeg hy0)
        exact mul_ne_zero (pow_ne_zero r hy0) hBy hxy.symm
    · rcases eq_or_ne y 0 with rfl | hy0
      · exfalso
        rw [hf0] at hxy
        have hBx := hB_ne _ (pow_sub_one_mem_mu F E hdeg hx0)
        exact mul_ne_zero (pow_ne_zero r hx0) hBx hxy
      · have hgx : g0 (x ^ (qCard F - 1)) = (f x) ^ (qCard F - 1) := by
          simp only [g0, f, mul_pow, ← pow_mul, mul_comm r (qCard F - 1)]
        have hgy : g0 (y ^ (qCard F - 1)) = (f y) ^ (qCard F - 1) := by
          simp only [g0, f, mul_pow, ← pow_mul, mul_comm r (qCard F - 1)]
        have hpow_eq : x ^ (qCard F - 1) = y ^ (qCard F - 1) :=
          hbij_mu.injOn (pow_sub_one_mem_mu F E hdeg hx0)
            (pow_sub_one_mem_mu F E hdeg hy0) (by
              change g0 (x ^ (qCard F - 1)) = g0 (y ^ (qCard F - 1))
              rw [hgx, hgy, hxy])
        have hBx := hB_ne _ (pow_sub_one_mem_mu F E hdeg hx0)
        have hxr : x ^ r = y ^ r := by
          apply mul_right_cancel₀ hBx
          calc x ^ r * B.eval (x ^ (qCard F - 1)) = f x := rfl
            _ = f y := hxy
            _ = y ^ r * B.eval (x ^ (qCard F - 1)) := by simp only [f, hpow_eq]
        have hu_eq : (Units.mk0 x hx0) ^ r = (Units.mk0 y hy0) ^ r := by ext; exact hxr
        have hu_pow : (Units.mk0 x hx0) ^ (qCard F - 1) = (Units.mk0 y hy0) ^ (qCard F - 1) := by
          ext; exact hpow_eq
        have hbez : ∃ a b : ℤ, (r : ℤ) * a + ((qCard F - 1 : ℕ) : ℤ) * b = 1 :=
          ⟨Nat.gcdA r (qCard F - 1), Nat.gcdB r (qCard F - 1), by
            have := Nat.gcd_eq_gcd_ab r (qCard F - 1)
            rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at this
            exact this.symm⟩
        rcases hbez with ⟨a, b, hab⟩
        have hz_eq : Units.mk0 x hx0 = Units.mk0 y hy0 := by
          calc Units.mk0 x hx0 = (Units.mk0 x hx0) ^ (1 : ℤ) := (zpow_one _).symm
            _ = (Units.mk0 x hx0) ^ ((r : ℤ) * a + ((qCard F - 1 : ℕ) : ℤ) * b) := by rw [hab]
            _ = ((Units.mk0 x hx0) ^ r) ^ a * ((Units.mk0 x hx0) ^ (qCard F - 1)) ^ b := by
              rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
            _ = ((Units.mk0 y hy0) ^ r) ^ a * ((Units.mk0 y hy0) ^ (qCard F - 1)) ^ b := by
              rw [hu_eq, hu_pow]
            _ = (Units.mk0 y hy0) ^ ((r : ℤ) * a + ((qCard F - 1 : ℕ) : ℤ) * b) := by
              rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
            _ = (Units.mk0 y hy0) ^ (1 : ℤ) := by rw [hab]
            _ = Units.mk0 y hy0 := zpow_one _
        exact congr_arg Units.val hz_eq

/-- When `B : E[X]` has no roots in `mu F E` and `s ≡ r [MOD q + 1]`,
`x ↦ x ^ r * (B.eval x) ^ (q - 1)` agrees on `mu F E` with
`x ↦ x ^ s * (B.map (frobq F E)).eval x⁻¹ / B.eval x`, and permutes `mu F E` if and only if
`B` has no root in `mu F E` and the reciprocal ratio permutes `mu F E`. -/
theorem bijOn_mu_iff_no_root_and_recip {r s : ℕ} (hsr : s ≡ r [MOD qCard F + 1]) (B : E[X]) :
    Set.BijOn (fun x : E ↦ x ^ r * (B.eval x) ^ (qCard F - 1)) (mu F E) (mu F E) ↔
      (∀ ζ ∈ mu F E, B.eval ζ ≠ 0) ∧
        Set.BijOn (fun x : E ↦ x ^ s * (B.map (frobq F E)).eval x⁻¹ / B.eval x)
          (mu F E) (mu F E) := by
  let g0 : E → E := fun x ↦ x ^ r * (B.eval x) ^ (qCard F - 1)
  let g : E → E := fun x ↦ x ^ s * (B.map (frobq F E)).eval x⁻¹ / B.eval x
  have heq_on : ∀ (hno : ∀ ζ ∈ mu F E, B.eval ζ ≠ 0) {x : E} (hx : x ∈ mu F E),
      g0 x = g x := by
    intro hno x hx
    have hBx : B.eval x ≠ 0 := hno x hx
    have hxs : x ^ s = x ^ r := pow_eq_of_modEq hsr hx
    have hBq : (B.map (frobq F E)).eval x⁻¹ = (B.eval x) ^ qCard F := by
      rw [inv_eq_frobq_of_mem_mu F E hx, eval_map_apply, ← frobq_apply]
    simp only [g0, g, hxs, hBq]
    apply mul_right_cancel₀ hBx
    have hq : 1 ≤ qCard F := Fintype.card_pos
    rw [div_mul_cancel₀ _ hBx, mul_assoc, ← pow_succ, show qCard F - 1 + 1 = qCard F by omega]
  constructor
  · intro hbij
    have hno : ∀ ζ ∈ mu F E, B.eval ζ ≠ 0 := by
      intro ζ hζ hB0
      have hg0 : g0 ζ = 0 := by
        simp [g0, hB0, zero_pow (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)]
      have hmem := hbij.mapsTo hζ
      change g0 ζ ∈ mu F E at hmem
      rw [hg0] at hmem
      exact ne_zero_of_mem_mu F E hmem rfl
    refine ⟨hno, hbij.congr (fun x hx ↦ heq_on hno hx)⟩
  · rintro ⟨hno, hbij_g⟩
    exact hbij_g.congr (fun x hx ↦ (heq_on hno hx).symm)

end QuadraticSetup

end Papers.arxiv_2404_00927
