module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Lande and Anil Khairnar,
   "Generalized zero-divisor graph of *-rings", arXiv:2403.10161 (2024-03-15),
   https://arxiv.org/abs/2403.10161. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2403_10161.Defs
public import Papers.arxiv_2403_10161.Neighborhoods

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Generalized Zero-Divisor Graphs: Structure, Diameter, and Matrix Rings

Formalization of finite reduced ring structure, Theorem `\label{thm 1}`,
Theorem `\label{thm 2.10}`, and Example `\label{ex 1}` from Section 2 of Anita Lande and
Anil Khairnar, *Generalized zero-divisor graph of $*$-rings*
(`Generalized_zero_divisor_graph_of_star_rings.tex`,
`arXiv:2403.10161`), strictly inside `namespace Papers.arxiv_2403_10161`:

## Main declarations

* Finite reduced ring structure and shared helpers:
  `Papers.arxiv_2403_10161.exists_twoSidedOne_of_finite_sq_eq_zero`,
  `Papers.arxiv_2403_10161.subsingleton_or_exists_twoSidedOne_of_finite_sq_eq_zero`,
  `Papers.arxiv_2403_10161.exists_ringEquiv_pi_field_of_finite_isReduced`,
  `Papers.arxiv_2403_10161.mkRingOfTwoSidedOne`,
  `Papers.arxiv_2403_10161.mem_nonZeroTwoSidedZeroDivisors_pi_iff`,
  `Papers.arxiv_2403_10161.mem_nonZeroTwoSidedZeroDivisors_matrix_two_iff`,
  `Papers.arxiv_2403_10161.matTwoZModTwoEquiv`,
  `Papers.arxiv_2403_10161.egirth_eq_three_of_triangle`.
* Diameter (`\label{thm 1}`, repaired):
  `Papers.arxiv_2403_10161.connected_and_ediam_le_two_genZeroDivisorGraph_of_not_isReduced`,
  `Papers.arxiv_2403_10161.connected_and_ediam_le_two_genZeroDivisorGraph_of_ringEquiv_prod`,
  `Papers.arxiv_2403_10161.ediam_le_two_genZeroDivisorGraph_of_ringEquiv_pi_le_two`,
  `Papers.arxiv_2403_10161.preconnected_and_ediam_le_three_genZeroDivisorGraph`,
  `Papers.arxiv_2403_10161.connected_and_ediam_le_three_genZeroDivisorGraph`,
  `Papers.arxiv_2403_10161.connected_and_ediam_le_three_genZeroDivisorGraph_zmod_six`.
* Full matrix rings over $\mathbb{Z}_m$ (`\label{thm 2.10}`, repaired with $2 \le n, m$):
  `Papers.arxiv_2403_10161.connected_genZeroDivisorGraph_matrix_zmod`,
  `Papers.arxiv_2403_10161.ediam_genZeroDivisorGraph_matrix_zmod`,
  `Papers.arxiv_2403_10161.diam_genZeroDivisorGraph_matrix_zmod`,
  `Papers.arxiv_2403_10161.egirth_genZeroDivisorGraph_matrix_zmod`,
  `Papers.arxiv_2403_10161.girth_genZeroDivisorGraph_matrix_zmod`,
  `Papers.arxiv_2403_10161.matrix_zmod_transpose_summary`.
* Separating example $M_2(\mathbb{Z}_2)$:
  `Papers.arxiv_2403_10161.card_nonZeroTwoSidedZeroDivisors_mat_two_zmod_two`,
  `Papers.arxiv_2403_10161.connected_genZeroDivisorGraph_mat_two_zmod_two`,
  `Papers.arxiv_2403_10161.not_connected_starZeroDivisorGraph_mat_two_zmod_two`.

## Formalization Notes

1. Theorem `\label{thm 1}` (`lines 221–227`) omits nonemptiness of $Z^*(R)$ (failing for finite
   fields and the zero ring) and claims diameter $2$ for all reduced finite commutative rings,
   whereas $\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2$ has diameter $3$ and
   $\mathbb{Z}_2 \times \mathbb{Z}_2$ has diameter $1$.
2. Theorem `\label{thm 2.10}` (`lines 228–236`) omits $2 \le n$ and $2 \le m$ (failing for
   $n = 1$ or $m = 1$).
-/

public section

universe u

namespace Papers.arxiv_2403_10161

open SimpleGraph

/-! ### 1. Finite Reduced Ring Structure and Shared API -/

section FiniteReducedStructure

private lemma eq_zero_of_posPow_eq_zero_of_sq_eq_zero {R : Type*} [NonUnitalRing R]
    (hred : ∀ z : R, z * z = 0 → z = 0) {x : R} :
    ∀ k : ℕ+, posPow x k = 0 → x = 0 := by
  have hstrong : ∀ m : ℕ, ∀ n : ℕ+, n.val = m → posPow x n = 0 → x = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro n hnm hn0
      rcases eq_or_ne n 1 with rfl | hn1
      · simpa using hn0
      · have hn_ge : 2 ≤ n.val := by
          have := n.pos
          by_contra hlt
          exact hn1 (Subtype.ext (show n.val = 1 by omega))
        let half : ℕ+ := ⟨(n.val + 1) / 2, by omega⟩
        have hsq : posPow x half * posPow x half = 0 := by
          rw [← posPow_add]
          have hd : (half + half).val = n.val ∨ (half + half).val = n.val + 1 := by
            change (n.val + 1) / 2 + (n.val + 1) / 2 = n.val ∨
              (n.val + 1) / 2 + (n.val + 1) / 2 = n.val + 1
            omega
          rcases hd with h | h
          · rw [show half + half = n from Subtype.ext h, hn0]
          · rw [show half + half = n + 1 from Subtype.ext h, posPow_succ, hn0, zero_mul]
        exact ih half.val (by change (n.val + 1) / 2 < m; omega) half rfl (hred _ hsq)
  exact fun k hk ↦ hstrong k.val k rfl hk

private lemma exists_idempotent_posPow_of_finite {R : Type*} [NonUnitalRing R] [Finite R]
    {x : R} (hx : x ≠ 0) (hred : ∀ z : R, z * z = 0 → z = 0) :
    ∃ e : R, e ≠ 0 ∧ e * e = e ∧ ∀ r : R, r * x = 0 → r * e = 0 := by
  obtain ⟨m, n, hne, hpow⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ+ ↦ posPow x k)
  wlog hlt : m < n generalizing m n
  · exact this n m hne.symm hpow.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let d : ℕ+ := ⟨n.val - m.val, Nat.sub_pos_of_lt hlt⟩
  have hmd : m + d = n := Subtype.ext (Nat.add_sub_of_le (le_of_lt hlt))
  have hstep : ∀ a : ℕ+, m ≤ a → posPow x (a + d) = posPow x a := by
    intro a ha
    rcases eq_or_lt_of_le ha with rfl | ham
    · rw [hmd, hpow]
    · let r : ℕ+ := ⟨a.val - m.val, Nat.sub_pos_of_lt ham⟩
      have har : m + r = a := Subtype.ext (Nat.add_sub_of_le (le_of_lt ham))
      calc posPow x (a + d)
          = posPow x ((m + d) + r) := by rw [← har, add_assoc, add_comm r d, ← add_assoc]
        _ = posPow x m * posPow x r := by rw [posPow_add, hmd, hpow]
        _ = posPow x a := by rw [← posPow_add, har]
  have hmul_step : ∀ k a : ℕ+, m ≤ a → posPow x (a + k * d) = posPow x a := by
    intro k
    induction k using PNat.recOn with
    | one => intro a ha; rw [one_mul]; exact hstep a ha
    | succ k ih =>
      intro a ha
      rw [add_mul, one_mul, ← add_assoc,
        hstep (a + k * d) (le_trans ha (Nat.le_add_right a.val (k * d).val))]
      exact ih a ha
  let t : ℕ+ := m * d
  refine ⟨posPow x t, fun h0 ↦ hx (eq_zero_of_posPow_eq_zero_of_sq_eq_zero hred t h0), ?_, ?_⟩
  · rw [← posPow_add]
    exact hmul_step m t (Nat.le_mul_of_pos_right m.val d.pos)
  · intro r hr
    induction t using PNat.recOn with
    | one => simpa using hr
    | succ k _ => rw [posPow_succ', ← mul_assoc, hr, zero_mul]

private lemma mul_comm_of_isIdempotent_of_sq_eq_zero {R : Type*} [NonUnitalRing R]
    (hred : ∀ z : R, z * z = 0 → z = 0) {e : R} (he : e * e = e) (x : R) : e * x = x * e := by
  have hleft : e * x - e * x * e = 0 := hred _ (by
    calc (e * x - e * x * e) * (e * x - e * x * e)
        = (e * x * e * x - e * x * e * x * e) -
            (e * x * (e * e) * x - e * x * (e * e) * x * e) := by
          rw [sub_mul, mul_sub, mul_sub]; simp only [mul_assoc]
      _ = 0 := by rw [he, sub_self])
  have hright : x * e - e * x * e = 0 := hred _ (by
    calc (x * e - e * x * e) * (x * e - e * x * e)
        = (x * e * x * e - x * (e * e) * x * e) -
            (e * x * e * x * e - e * x * (e * e) * x * e) := by
          rw [sub_mul, mul_sub, mul_sub]; simp only [mul_assoc]
      _ = 0 := by rw [he, sub_self, sub_self, sub_zero])
  exact (sub_eq_zero.mp hleft).trans (sub_eq_zero.mp hright).symm

/-- Every finite non-unital ring with no nonzero square-zero elements admits a two-sided
multiplicative identity `one : R`. -/
theorem exists_twoSidedOne_of_finite_sq_eq_zero {R : Type*} [NonUnitalRing R] [Finite R]
    (hred : ∀ z : R, z * z = 0 → z = 0) :
    ∃ one : R, ∀ x : R, one * x = x ∧ x * one = x := by
  classical
  cases nonempty_fintype R
  have hjoin : ∀ T : Finset R, (∀ f ∈ T, f * f = f) →
      ∃ e : R, e * e = e ∧ ∀ f ∈ T, e * f = f := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, zero_mul 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert a s _ ih =>
      intro hT
      have ha : a * a = a := hT a (Finset.mem_insert_self a s)
      obtain ⟨e, he, hes⟩ := ih fun f hf ↦ hT f (Finset.mem_insert_of_mem hf)
      have hcomm : e * a = a * e := mul_comm_of_isIdempotent_of_sq_eq_zero hred he a
      let e' : R := e + a - e * a
      have he'a : e' * a = a := by
        calc (e + a - e * a) * a
            = e * a + a * a - e * (a * a) := by rw [sub_mul, add_mul, mul_assoc]
          _ = a := by rw [ha, add_sub_cancel_left]
      have he'e : e' * e = e := by
        calc (e + a - e * a) * e
            = e * e + a * e - e * (a * e) := by rw [sub_mul, add_mul, mul_assoc]
          _ = e + e * a - e * (e * a) := by rw [he, hcomm]
          _ = e + e * a - e * a := by rw [← mul_assoc, he]
          _ = e := add_sub_cancel_right _ _
      refine ⟨e', ?_, fun f hf ↦ ?_⟩
      · calc e' * e'
            = e' * e + e' * a - (e' * e) * a := by
              dsimp [e']; rw [mul_sub, mul_add, mul_assoc]
          _ = e + a - e * a := by rw [he'e, he'a]
      · rcases Finset.mem_insert.mp hf with rfl | hfs
        · exact he'a
        · rw [← hes f hfs, ← mul_assoc, he'e]
  obtain ⟨one, hone_idem, hone_abs⟩ :=
    hjoin (Finset.univ.filter fun f : R ↦ f * f = f) fun _ hf ↦ (Finset.mem_filter.mp hf).2
  refine ⟨one, fun x ↦ ?_⟩
  have hx : one * x = x := by
    let y : R := x - one * x
    have hoy : one * y = 0 := by rw [mul_sub, ← mul_assoc, hone_idem, sub_self]
    have hy0 : y = 0 := by
      by_contra hyne
      obtain ⟨f, hf0, hfid, hrf⟩ := exists_idempotent_posPow_of_finite hyne hred
      exact hf0 ((hone_abs f (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfid⟩)).symm.trans
        (hrf one hoy))
    exact (sub_eq_zero.mp hy0).symm
  exact ⟨hx, (mul_comm_of_isIdempotent_of_sq_eq_zero hred hone_idem x).symm.trans hx⟩

/-- Every finite non-unital ring without nonzero square-zero elements is either `Subsingleton`
or admits a nonzero two-sided multiplicative identity `one`. -/
theorem subsingleton_or_exists_twoSidedOne_of_finite_sq_eq_zero {R : Type*} [NonUnitalRing R]
    [Finite R] (hred : ∀ z : R, z * z = 0 → z = 0) :
    Subsingleton R ∨ ∃ one : R, one ≠ 0 ∧ ∀ x : R, one * x = x ∧ x * one = x := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Or.inl hsub
  · obtain ⟨one, hone⟩ := exists_twoSidedOne_of_finite_sq_eq_zero hred
    obtain ⟨a, ha⟩ := exists_ne (0 : R)
    exact Or.inr ⟨one, fun h0 ↦ ha (by simpa [h0] using (hone a).1.symm), hone⟩

/-- Wedderburn–Artin structure theorem for finite reduced rings: every finite reduced unital
ring `R` is ring-isomorphic to a finite direct product `∀ i : Fin n, F i` of finite fields. -/
theorem exists_ringEquiv_pi_field_of_finite_isReduced {R : Type u} [Ring R] [Finite R]
    [IsReduced R] :
    ∃ (n : ℕ) (F : Fin n → Type u) (_ : ∀ i, Field (F i)) (_ : ∀ i, Finite (F i)),
      Nonempty (R ≃+* ∀ i, F i) := by
  classical
  have : IsArtinianRing R := isArtinian_of_finite
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson R
  have hjac : Ring.jacobson R = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxpow : x ^ k ∈ Ring.jacobson R ^ k := Ideal.pow_mem_pow hx k
    rw [hk] at hxpow
    exact Ideal.mem_bot.mpr (IsReduced.eq_zero x ⟨k, hxpow⟩)
  have : IsSemisimpleRing R := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hjac
  obtain ⟨n, D, d, hdiv, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  have hfin_pi : Finite (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
    Finite.of_equiv R e.toEquiv
  have hfinD : ∀ i, Finite (D i) := fun i ↦ by
    let emb : D i → ∀ j, Matrix (Fin (d j)) (Fin (d j)) (D j) :=
      fun a j ↦ if h : j = i then fun _ _ ↦ cast (congrArg D h.symm) a else 0
    exact Finite.of_injective emb fun a b hab ↦ by
      simpa [emb] using congrFun (congrFun (congrFun hab i) 0) 0
  have hd_eq : ∀ i, d i = 1 := fun i ↦ by
    have hpos : 0 < d i := (hd i).pos
    by_contra hne1
    have h2 : 2 ≤ d i := by omega
    let i0 : Fin (d i) := ⟨0, by omega⟩
    let i1 : Fin (d i) := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
    let M : Matrix (Fin (d i)) (Fin (d i)) (D i) := Matrix.single i0 i1 1
    let A : ∀ j, Matrix (Fin (d j)) (Fin (d j)) (D j) := fun j ↦
      if h : j = i then
        cast (congrArg (fun t ↦ Matrix (Fin (d t)) (Fin (d t)) (D t)) h.symm) M
      else 0
    have hA_sq : A ^ 2 = 0 := by
      ext j r c
      by_cases hj : j = i
      · subst hj
        have hM2 : M * M = 0 := by simp [M, h01.symm]
        simp [sq, A, hM2]
      · simp [sq, A, hj]
    have hA0 : A = 0 := by
      have hr0 : e.symm A = 0 :=
        IsReduced.eq_zero (e.symm A) ⟨2, by rw [← e.symm.map_pow, hA_sq, e.symm.map_zero]⟩
      simpa [e.apply_symm_apply] using congrArg e hr0
    have hM01 := congrFun (congrFun (congrFun hA0 i) i0) i1
    simp [A, M, i0, i1] at hM01
  let e' : R ≃+* ∀ i, D i :=
    { toFun := fun x i ↦ e x i 0 0
      invFun := fun f ↦ e.symm (fun i ↦ Matrix.of fun (_ _ : Fin (d i)) ↦ f i)
      left_inv := fun x ↦ by
        dsimp only
        have hmat : (fun i ↦ Matrix.of fun (_ _ : Fin (d i)) ↦ e x i 0 0) = e x := by
          ext i r c
          have hr0 : r = 0 :=
            Fin.ext (by rw [Fin.val_zero]; have := r.isLt; have := hd_eq i; omega)
          have hc0 : c = 0 :=
            Fin.ext (by rw [Fin.val_zero]; have := c.isLt; have := hd_eq i; omega)
          rw [hr0, hc0]; rfl
        rw [hmat, e.symm_apply_apply]
      right_inv := fun f ↦ funext fun i ↦ by
        change (e (e.symm fun j ↦ Matrix.of fun (_ _ : Fin (d j)) ↦ f j)) i 0 0 = f i
        rw [e.apply_symm_apply]; rfl
      map_mul' := fun x y ↦ funext fun i ↦ by
        have hmul : e (x * y) i 0 0 = (e x i * e y i) 0 0 :=
          congrFun (congrFun (congrFun (e.map_mul x y) i) 0) 0
        rw [hmul, Matrix.mul_apply, Fintype.sum_eq_single (0 : Fin (d i))]
        · rfl
        · intro j hj
          exact absurd
            (Fin.ext (by rw [Fin.val_zero]; have := j.isLt; have := hd_eq i; omega)) hj
      map_add' := fun x y ↦ funext fun i ↦
        congrFun (congrFun (congrFun (e.map_add x y) i) 0) 0 }
  exact ⟨n, D, fun i ↦ littleWedderburn (D i), hfinD, ⟨e'⟩⟩

/-- Promote a `NonUnitalRing R` equipped with a two-sided multiplicative identity `one` to a
unital `Ring R` extending the same underlying `NonUnitalRing` operations. -/
@[expose, instance_reducible]
def mkRingOfTwoSidedOne {R : Type u} [NonUnitalRing R] (one : R)
    (hone : ∀ x : R, one * x = x ∧ x * one = x) : Ring R :=
  { ‹NonUnitalRing R› with
    one := one, one_mul := fun x ↦ (hone x).1, mul_one := fun x ↦ (hone x).2,
    npow := fun n x ↦ Nat.rec one (fun _ acc ↦ acc * x) n,
    npow_zero := fun _ ↦ rfl, npow_succ := fun _ _ ↦ rfl, zsmul := fun z x ↦ z • x,
    zsmul_zero' := zero_zsmul, zsmul_succ' := fun n x ↦ by
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm],
    zsmul_neg' := fun n x ↦ by
      rw [Int.negSucc_eq, neg_smul, ← Nat.cast_one, ← Nat.cast_add, natCast_zsmul],
    natCast := fun n ↦ n • one, natCast_zero := zero_nsmul one,
    natCast_succ := fun n ↦ succ_nsmul one n, intCast := fun z ↦ z • one,
    intCast_ofNat := fun n ↦ natCast_zsmul one n, intCast_negSucc := fun n ↦ by
      change Int.negSucc n • one = -((n + 1) • one)
      rw [Int.negSucc_eq, neg_smul, ← Nat.cast_one, ← Nat.cast_add, natCast_zsmul] }

/-- Characterization of nonzero two-sided zero divisors in a direct product of division rings. -/
theorem mem_nonZeroTwoSidedZeroDivisors_pi_iff {ι : Type*} {F : ι → Type*}
    [∀ i, DivisionRing (F i)] {x : ∀ i, F i} :
    x ∈ nonZeroTwoSidedZeroDivisors (∀ i, F i) ↔ (∃ i, x i ≠ 0) ∧ (∃ i, x i = 0) := by
  have hex : ∀ z : ∀ i, F i, z ≠ 0 → ∃ i, z i ≠ 0 := fun z hz ↦
    by_contra fun h ↦ hz (funext fun i ↦ by push Not at h; exact h i)
  rw [mem_nonZeroTwoSidedZeroDivisors_iff]
  constructor
  · rintro ⟨hx0, y, hy0, hxy | hyx⟩
    · obtain ⟨j, hj⟩ := hex y hy0
      exact ⟨hex x hx0, j, (mul_eq_zero.mp (congrFun hxy j)).resolve_right hj⟩
    · obtain ⟨j, hj⟩ := hex y hy0
      exact ⟨hex x hx0, j, (mul_eq_zero.mp (congrFun hyx j)).resolve_left hj⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    classical
    refine ⟨fun hx ↦ hi (congrFun hx i), Pi.single j (1 : F j), ?_, Or.inl ?_⟩
    · intro h; have h1 := congrFun h j; simp at h1
    · ext k; by_cases hk : k = j
      · subst hk; simp [hj]
      · simp [hk]

/-- Characterization of nonzero two-sided zero divisors in $M_2(F)$ over a field `F`. -/
theorem mem_nonZeroTwoSidedZeroDivisors_matrix_two_iff {F : Type*} [Field F]
    {A : Matrix (Fin 2) (Fin 2) F} :
    A ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) F) ↔ A ≠ 0 ∧ A.det = 0 := by
  constructor
  · intro hA
    refine ⟨hA.1, by_contra fun hdet ↦ not_isUnit_of_mem_twoSidedZeroDivisors hA.2
      ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet))⟩
  · rintro ⟨hA0, hdet⟩
    rw [mem_nonZeroTwoSidedZeroDivisors_iff]
    refine ⟨hA0, ?_⟩
    by_cases hrow : A 0 0 = 0 ∧ A 0 1 = 0
    · refine ⟨Matrix.single 0 0 1, fun h ↦ by
        have h0 := congrFun (congrFun h 0) 0; simp at h0, Or.inr ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hrow.1, hrow.2]
    · let B : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦
        if j = 0 then (if i = 0 then A 0 1 else -A 0 0) else 0
      refine ⟨B, fun h ↦ hrow ⟨by simpa [B] using congrFun (congrFun h 1) 0,
        by simpa [B] using congrFun (congrFun h 0) 0⟩, Or.inl ?_⟩
      have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by rwa [← Matrix.det_fin_two A]
      ext i j; fin_cases i <;> fin_cases j
      · simp [B, Matrix.mul_apply]; ring
      · simp [B, Matrix.mul_apply]
      · simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.zero_apply]
        change A 1 0 * A 0 1 + A 1 1 * -A 0 0 = 0
        have hcalc : A 1 0 * A 0 1 + A 1 1 * -A 0 0 = -(A 0 0 * A 1 1 - A 0 1 * A 1 0) := by ring
        rw [hcalc, hd, neg_zero]
      · simp [B, Matrix.mul_apply]

/-- Explicit coordinate equivalence between $2 \times 2$ matrices over `ZMod 2` and 4-tuples. -/
def matTwoZModTwoEquiv :
    Matrix (Fin 2) (Fin 2) (ZMod 2) ≃ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) where
  toFun A := (A 0 0, A 0 1, A 1 0, A 1 1)
  invFun p := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then p.1 else p.2.1) else (if j = 0 then p.2.2.1 else p.2.2.2)
  left_inv A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv _ := rfl

/-- Evaluation of `matTwoZModTwoEquiv` as a 4-tuple of matrix entries. -/
@[simp]
theorem matTwoZModTwoEquiv_apply (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    matTwoZModTwoEquiv A = (A 0 0, A 0 1, A 1 0, A 1 1) := by
  rfl

/-- Evaluation of `matTwoZModTwoEquiv.symm` as a `Matrix.of` $2 \times 2$ matrix. -/
@[simp]
theorem matTwoZModTwoEquiv_symm_apply (p : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :
    matTwoZModTwoEquiv.symm p = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then p.1 else p.2.1) else (if j = 0 then p.2.2.1 else p.2.2.2) := by
  rfl

/-- Entrywise characterization of `A = 0` in $M_2(\mathbb{Z}_2)$. -/
theorem matTwoZModTwo_eq_zero_iff (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    A = 0 ↔ A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h00, h01, h10, h11⟩ ↦ ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Cardinality of a subtype of $M_2(\mathbb{Z}_2)$ via `matTwoZModTwoEquiv` and `Finset.filter`.
-/
theorem matTwoZModTwo_card_of_pred
    (P : Matrix (Fin 2) (Fin 2) (ZMod 2) → Prop)
    (Q : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 → Prop) [DecidablePred Q]
    (hPQ : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), P A ↔ Q (matTwoZModTwoEquiv A)) :
    Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 2) // P A} = (Finset.univ.filter Q).card := by
  let e : {A // P A} ≃ Finset.univ.filter Q :=
    { toFun := fun ⟨A, hA⟩ ↦
        ⟨matTwoZModTwoEquiv A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ A).mp hA⟩⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨matTwoZModTwoEquiv.symm p, (hPQ _).mpr (by
        simpa [matTwoZModTwoEquiv.apply_symm_apply] using (Finset.mem_filter.mp hp).2)⟩
      left_inv := fun ⟨A, _⟩ ↦ Subtype.ext (matTwoZModTwoEquiv.left_inv A)
      right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (matTwoZModTwoEquiv.right_inv p) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma isCycle_three_of_adj {V : Type*} {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h31 : G.Adj v₃ v₁) :
    (Walk.cons h12 (Walk.cons h23 (Walk.cons h31 Walk.nil))).IsCycle :=
  Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨Walk.IsPath.mk' (by simp [Walk.support_cons, h12.ne.symm, h23.ne, h31.ne]), by simp⟩

/-- A simple graph containing a triangle has extended girth `egirth = 3`. -/
theorem egirth_eq_three_of_triangle {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ v₃ : V} (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h31 : G.Adj v₃ v₁) : G.egirth = 3 :=
  le_antisymm (by simpa using (isCycle_three_of_adj h12 h23 h31).egirth_le_length) three_le_egirth

end FiniteReducedStructure

/-! ### 2. Diameter of Finite Trivial-Involution $*$-Rings -/

section ThmOneDiameter

private lemma not_isReduced_iff_exists_ne_zero_isNilpotent {R : Type*} [Ring R] :
    ¬ IsReduced R ↔ ∃ x : R, x ≠ 0 ∧ IsNilpotent x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx0, hxnil⟩ hred ↦ hx0 (IsReduced.eq_zero x hxnil)⟩
  by_contra hall
  push Not at hall
  exact h ⟨fun x hx ↦ by_contra fun hx0 ↦ hall x hx0 hx⟩

/-- If a unital $*$-ring `R` is not reduced, then $\Gamma'(R)$ is connected and has extended
diameter at most `2`. -/
theorem connected_and_ediam_le_two_genZeroDivisorGraph_of_not_isReduced
    {R : Type*} [Ring R] [StarRing R] (h : ¬ IsReduced R) :
    (genZeroDivisorGraph R).Connected ∧ (genZeroDivisorGraph R).ediam ≤ 2 :=
  connected_genZeroDivisorGraph_of_exists_isNilpotent
    (not_isReduced_iff_exists_ne_zero_isNilpotent.mp h)

/-- If a unital $*$-ring `R` with trivial involution is ring-isomorphic to a product
`D₁ × D₂` of two division rings (in particular fields), then $\Gamma'(R)$ is connected and has
extended diameter at most `2`. -/
theorem connected_and_ediam_le_two_genZeroDivisorGraph_of_ringEquiv_prod
    {R D₁ D₂ : Type*} [Ring R] [StarRing R] [TrivialStar R] [DivisionRing D₁] [DivisionRing D₂]
    (e : R ≃+* D₁ × D₂) :
    (genZeroDivisorGraph R).Connected ∧ (genZeroDivisorGraph R).ediam ≤ 2 := by
  have hpart : ∀ x : nonZeroTwoSidedZeroDivisors R,
      ((e x.1).1 ≠ 0 ∧ (e x.1).2 = 0) ∨ ((e x.1).1 = 0 ∧ (e x.1).2 ≠ 0) := by
    intro x
    by_cases h1 : (e x.1).1 = 0
    · refine Or.inr ⟨h1, fun h2 ↦ x.2.1 (e.injective (by rw [map_zero]; exact Prod.ext h1 h2))⟩
    · refine Or.inl ⟨h1, ?_⟩
      by_contra h2
      have hu : IsUnit x.1 := ⟨⟨x.1, e.symm ((e x.1).1⁻¹, (e x.1).2⁻¹),
        e.injective (by
          rw [map_mul, e.apply_symm_apply, map_one]
          exact Prod.ext (mul_inv_cancel₀ h1) (mul_inv_cancel₀ h2)),
        e.injective (by
          rw [map_mul, e.apply_symm_apply, map_one]
          exact Prod.ext (inv_mul_cancel₀ h1) (inv_mul_cancel₀ h2))⟩, rfl⟩
      exact not_isUnit_of_mem_twoSidedZeroDivisors x.2.2 hu
  have hne10 : e.symm (1, 0) ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : D₁) ≠ 0) (by simpa using congrArg (fun z ↦ (e z).1) h0)
  have hne01 : e.symm (0, 1) ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : D₂) ≠ 0) (by simpa using congrArg (fun z ↦ (e z).2) h0)
  let v₁ : nonZeroTwoSidedZeroDivisors R :=
    ⟨e.symm (1, 0), hne10, e.symm (0, 1), hne01, Or.inl (e.injective (by simp))⟩
  let v₂ : nonZeroTwoSidedZeroDivisors R :=
    ⟨e.symm (0, 1), hne01, e.symm (1, 0), hne10, Or.inl (e.injective (by simp))⟩
  have hadj_cross : ∀ x y : nonZeroTwoSidedZeroDivisors R,
      (e x.1).2 = 0 → (e y.1).1 = 0 → (genZeroDivisorGraph R).Adj x y := by
    intro x y hx2 hy1
    have hx1 : (e x.1).1 ≠ 0 :=
      fun h ↦ x.2.1 (e.injective (by rw [map_zero]; exact Prod.ext h hx2))
    rw [genZeroDivisorGraph_adj]
    refine ⟨fun heq ↦ hx1 (by rw [heq]; exact hy1), 1, Or.inl ?_⟩
    rw [posPow_one, star_trivial]
    exact e.injective
      (by rw [map_mul, map_zero]; exact Prod.ext (by simp [hy1]) (by simp [hx2]))
  have hadj_le2 : ∀ u w v : nonZeroTwoSidedZeroDivisors R,
      (genZeroDivisorGraph R).Adj u w → (genZeroDivisorGraph R).Adj w v →
      (genZeroDivisorGraph R).edist u v ≤ 2 := fun u w v huw hwv ↦
    le_trans (genZeroDivisorGraph R).edist_triangle
      (add_le_add (edist_le_one_iff_adj_or_eq.mpr (Or.inl huw))
        (edist_le_one_iff_adj_or_eq.mpr (Or.inl hwv)))
  have hed : ∀ u v : nonZeroTwoSidedZeroDivisors R, (genZeroDivisorGraph R).edist u v ≤ 2 := by
    intro u v
    rcases hpart u with ⟨_, hu2⟩ | ⟨hu1, _⟩ <;> rcases hpart v with ⟨_, hv2⟩ | ⟨hv1, _⟩
    · exact hadj_le2 u v₂ v (hadj_cross u v₂ hu2 (by simp [v₂]))
        (hadj_cross v v₂ hv2 (by simp [v₂])).symm
    · exact le_trans (edist_le_one_iff_adj_or_eq.mpr (Or.inl (hadj_cross u v hu2 hv1)))
        (by decide)
    · exact le_trans (edist_le_one_iff_adj_or_eq.mpr (Or.inl (hadj_cross v u hv2 hu1).symm))
        (by decide)
    · exact hadj_le2 u v₁ v (hadj_cross v₁ u (by simp [v₁]) hu1).symm
        (hadj_cross v₁ v (by simp [v₁]) hv1)
  have hdiam : (genZeroDivisorGraph R).ediam ≤ 2 := ediam_le_of_edist_le hed
  have : Nonempty (nonZeroTwoSidedZeroDivisors R) := ⟨v₁⟩
  exact ⟨connected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide) hdiam), hdiam⟩

/-- For a unital $*$-ring with trivial involution isomorphic to `∀ i : Fin n, F i` (`n ≤ 2`
fields), `(genZeroDivisorGraph R).ediam ≤ 2`. -/
theorem ediam_le_two_genZeroDivisorGraph_of_ringEquiv_pi_le_two
    {R : Type*} [Ring R] [StarRing R] [TrivialStar R] {n : ℕ} {F : Fin n → Type*}
    [∀ i, Field (F i)] (e : R ≃+* ∀ i, F i) (hn : n ≤ 2) :
    (genZeroDivisorGraph R).ediam ≤ 2 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · have hn0' : n = 0 := by omega
    subst hn0'
    have hemp : IsEmpty (nonZeroTwoSidedZeroDivisors R) := ⟨fun x ↦
      Fin.elim0 (mem_nonZeroTwoSidedZeroDivisors_pi_iff.mp
        ((mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.toMulEquiv).mpr x.2)).1.choose⟩
    rw [ediam_le_iff]; intro u; exact hemp.elim u
  · have hemp : IsEmpty (nonZeroTwoSidedZeroDivisors R) := ⟨fun x ↦ by
      have hpi := mem_nonZeroTwoSidedZeroDivisors_pi_iff.mp
        ((mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.toMulEquiv).mpr x.2)
      obtain ⟨i, hi⟩ := hpi.1
      obtain ⟨j, hj⟩ := hpi.2
      rw [Fin.eq_zero i] at hi
      rw [Fin.eq_zero j] at hj
      exact hi hj⟩
    rw [ediam_le_iff]; intro u; exact hemp.elim u
  · have hn2 : n = 2 := by omega
    subst hn2
    let e2 : R ≃+* F 0 × F 1 := e.trans {
      toFun := fun f ↦ (f 0, f 1),
      invFun := fun p i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2,
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl,
      right_inv := fun _ ↦ Prod.ext rfl rfl,
      map_mul' := fun _ _ ↦ Prod.ext rfl rfl,
      map_add' := fun _ _ ↦ Prod.ext rfl rfl }
    exact (connected_and_ediam_le_two_genZeroDivisorGraph_of_ringEquiv_prod e2).2

/-- Repaired Theorem `\label{thm 1}`: for every finite unital $*$-ring with trivial involution,
$\Gamma'(R)$ is preconnected and has extended diameter at most `3`. -/
theorem preconnected_and_ediam_le_three_genZeroDivisorGraph
    {R : Type*} [Ring R] [StarRing R] [TrivialStar R] [Finite R] :
    (genZeroDivisorGraph R).Preconnected ∧ (genZeroDivisorGraph R).ediam ≤ 3 := by
  by_cases hred : IsReduced R
  · obtain ⟨n, F, _, _, ⟨e⟩⟩ := exists_ringEquiv_pi_field_of_finite_isReduced (R := R)
    classical
    have single_mem : ∀ (u : nonZeroTwoSidedZeroDivisors R) (i0 : Fin n),
        (e u.1) i0 = 0 → e.symm (Pi.single i0 1) ∈ nonZeroTwoSidedZeroDivisors R := by
      intro u i0 hi0
      refine (mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.symm.toMulEquiv).mpr ?_
      rw [mem_nonZeroTwoSidedZeroDivisors_pi_iff]
      obtain ⟨ia, hia⟩ := (mem_nonZeroTwoSidedZeroDivisors_pi_iff.mp
        ((mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.toMulEquiv).mpr u.2)).1
      exact ⟨⟨i0, by simp⟩, ⟨ia, by simp [show ia ≠ i0 from fun h ↦ hia (h ▸ hi0)]⟩⟩
    have edist_single_le :
        ∀ (u : nonZeroTwoSidedZeroDivisors R) (i0 : Fin n) (hi0 : (e u.1) i0 = 0),
          (genZeroDivisorGraph R).edist u
            ⟨e.symm (Pi.single i0 1), single_mem u i0 hi0⟩ ≤ 1 := by
      intro u i0 hi0
      let u₀ : nonZeroTwoSidedZeroDivisors R := ⟨e.symm (Pi.single i0 1), single_mem u i0 hi0⟩
      by_cases hne : u = u₀
      · change (genZeroDivisorGraph R).edist u u₀ ≤ 1
        rw [hne, edist_self]
        exact zero_le
      · refine edist_le_one_iff_adj_or_eq.mpr (Or.inl ?_)
        rw [genZeroDivisorGraph_adj]
        refine ⟨hne, 1, Or.inl ?_⟩
        rw [posPow_one, star_trivial]
        apply e.injective
        rw [map_mul, map_zero]
        ext k; by_cases hk : k = i0
        · subst hk; simp [hi0]
        · simp [hk]
    have hed : ∀ u v : nonZeroTwoSidedZeroDivisors R, (genZeroDivisorGraph R).edist u v ≤ 3 := by
      intro u v
      obtain ⟨i0, hi0⟩ := (mem_nonZeroTwoSidedZeroDivisors_pi_iff.mp
        ((mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.toMulEquiv).mpr u.2)).2
      obtain ⟨j0, hj0⟩ := (mem_nonZeroTwoSidedZeroDivisors_pi_iff.mp
        ((mulEquiv_mem_nonZeroTwoSidedZeroDivisors_iff e.toMulEquiv).mpr v.2)).2
      let u₀ : nonZeroTwoSidedZeroDivisors R := ⟨e.symm (Pi.single i0 1), single_mem u i0 hi0⟩
      let v₀ : nonZeroTwoSidedZeroDivisors R := ⟨e.symm (Pi.single j0 1), single_mem v j0 hj0⟩
      have hv0_v : (genZeroDivisorGraph R).edist v₀ v ≤ 1 :=
        (SimpleGraph.edist_comm (G := genZeroDivisorGraph R) (u := v₀) (v := v)).trans_le
          (edist_single_le v j0 hj0)
      have hu0v0 : (genZeroDivisorGraph R).edist u₀ v₀ ≤ 1 := by
        rcases eq_or_ne i0 j0 with rfl | hij
        · simp [u₀, v₀]
        · refine edist_le_one_iff_adj_or_eq.mpr (Or.inl ?_)
          rw [genZeroDivisorGraph_adj]
          refine ⟨fun h ↦ ?_, 1, Or.inl ?_⟩
          · have hval := congrArg (fun z : nonZeroTwoSidedZeroDivisors R ↦ (e z.1) i0) h
            simp [u₀, v₀, hij] at hval
          · rw [posPow_one, star_trivial]
            apply e.injective
            rw [map_mul, map_zero]
            ext k; by_cases hk : k = i0
            · subst hk; simp [u₀, v₀, hij]
            · simp [u₀, v₀, hk]
      calc (genZeroDivisorGraph R).edist u v
          ≤ (genZeroDivisorGraph R).edist u u₀ +
              ((genZeroDivisorGraph R).edist u₀ v₀ + (genZeroDivisorGraph R).edist v₀ v) :=
            le_trans (genZeroDivisorGraph R).edist_triangle
              (add_le_add_right (genZeroDivisorGraph R).edist_triangle _)
        _ ≤ 1 + (1 + 1) := add_le_add (edist_single_le u i0 hi0) (add_le_add hu0v0 hv0_v)
        _ = 3 := by decide
    have hdiam : (genZeroDivisorGraph R).ediam ≤ 3 := ediam_le_of_edist_le hed
    exact ⟨preconnected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide) hdiam), hdiam⟩
  · obtain ⟨hc, hd⟩ := connected_and_ediam_le_two_genZeroDivisorGraph_of_not_isReduced hred
    exact ⟨hc.preconnected, le_trans hd (by decide)⟩

/-- Connected form of repaired Theorem `\label{thm 1}`: assuming `Z^*(R)` is nonempty,
$\Gamma'(R)$ is connected with extended diameter at most `3`. -/
theorem connected_and_ediam_le_three_genZeroDivisorGraph
    {R : Type*} [Ring R] [StarRing R] [TrivialStar R] [Finite R]
    (hne : (nonZeroTwoSidedZeroDivisors R).Nonempty) :
    (genZeroDivisorGraph R).Connected ∧ (genZeroDivisorGraph R).ediam ≤ 3 :=
  have ⟨hpre, hd⟩ := preconnected_and_ediam_le_three_genZeroDivisorGraph (R := R)
  have : Nonempty (nonZeroTwoSidedZeroDivisors R) := hne.coe_sort
  ⟨⟨hpre⟩, hd⟩

section ZModSixSanity

open scoped Papers.arxiv_2403_10161.ZModStar

/-- Joint non-vacuity check for `connected_and_ediam_le_three_genZeroDivisorGraph` on
`ZMod 6` with the trivial involution (`2 ∈ Z^*(ZMod 6)`). -/
theorem connected_and_ediam_le_three_genZeroDivisorGraph_zmod_six :
    (nonZeroTwoSidedZeroDivisors (ZMod 6)).Nonempty ∧
      (genZeroDivisorGraph (ZMod 6)).Connected ∧
      (genZeroDivisorGraph (ZMod 6)).ediam ≤ 3 := by
  have hne : (nonZeroTwoSidedZeroDivisors (ZMod 6)).Nonempty :=
    ⟨2, by decide, 3, by decide, Or.inl (by decide)⟩
  exact ⟨hne, connected_and_ediam_le_three_genZeroDivisorGraph hne⟩

end ZModSixSanity

end ThmOneDiameter

/-! ### 3. Full Matrix Rings over $\mathbb{Z}_m$ -/

section MatrixZMod

open scoped Papers.arxiv_2403_10161.ZModStar

private lemma one_ne_zero_zmod {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one (by omega)
    ((ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h))

private lemma star_matrix_single {n : Type*} [DecidableEq n] {α : Type*}
    [AddCommMonoid α] [StarAddMonoid α] (i j : n) (a : α) :
    star (Matrix.single i j a) = Matrix.single j i (star a) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]

private lemma single_mul_single_eq_zero {n : ℕ} {α : Type*} [Semiring α]
    {i j k l : Fin n} (hjk : j ≠ k) (a b : α) :
    Matrix.single i j a * Matrix.single k l b = 0 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp_all

private lemma matrix_zmod_connected_and_ediam_le_two {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).Connected ∧
      (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).ediam ≤ 2 := by
  have : NeZero m := ⟨by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
  let E01 : Matrix (Fin n) (Fin n) (ZMod m) := Matrix.single i0 i1 1
  have hE01_ne : E01 ≠ 0 := fun h ↦
    one_ne_zero_zmod hm (by simpa [E01] using congrFun (congrFun h i0) i1)
  have hE01_sq : E01 ^ 2 = 0 := by rw [sq]; exact single_mul_single_eq_zero h01.symm 1 1
  exact connected_genZeroDivisorGraph_of_exists_isNilpotent ⟨E01, hE01_ne, ⟨2, hE01_sq⟩⟩

/-- Repaired Theorem `\label{thm 2.10}` (connectivity): for $n, m \ge 2$ with the transpose
involution (`ZModStar`), $\Gamma'(M_n(\mathbb{Z}_m))$ is connected. -/
theorem connected_genZeroDivisorGraph_matrix_zmod {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).Connected :=
  (matrix_zmod_connected_and_ediam_le_two hn hm).1

/-- Repaired Theorem `\label{thm 2.10}` (extended diameter): for $n, m \ge 2$ with the
transpose involution (`ZModStar`), $\mathrm{ediam}(\Gamma'(M_n(\mathbb{Z}_m))) = 2$. -/
theorem ediam_genZeroDivisorGraph_matrix_zmod {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).ediam = 2 := by
  have : NeZero m := ⟨by omega⟩
  refine le_antisymm (matrix_zmod_connected_and_ediam_le_two hn hm).2 ?_
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
  have h10 : (1 : ZMod m) ≠ 0 := one_ne_zero_zmod hm
  let E00 : Matrix (Fin n) (Fin n) (ZMod m) := Matrix.single i0 i0 1
  let E01 : Matrix (Fin n) (Fin n) (ZMod m) := Matrix.single i0 i1 1
  let E11 : Matrix (Fin n) (Fin n) (ZMod m) := Matrix.single i1 i1 1
  have hE11_ne : E11 ≠ 0 := fun h ↦ h10 (by simpa [E11] using congrFun (congrFun h i1) i1)
  let u : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) (ZMod m)) :=
    ⟨E00, fun h ↦ h10 (by simpa [E00] using congrFun (congrFun h i0) i0), E11, hE11_ne,
      Or.inl (single_mul_single_eq_zero h01 1 1)⟩
  let v : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) (ZMod m)) :=
    ⟨E00 + E01, fun h ↦ h10 (by simpa [E00, E01, h01.symm] using congrFun (congrFun h i0) i0),
      E11, hE11_ne, Or.inr (by rw [mul_add, single_mul_single_eq_zero h01.symm 1 1,
        single_mul_single_eq_zero h01.symm 1 1, add_zero])⟩
  have huv_ne : u ≠ v := fun h ↦ h10 (by
    simpa [u, v, E00, E01, h01] using (congrFun (congrFun (congrArg Subtype.val h) i0) i1).symm)
  have hu_idem : E00 * E00 = E00 := by simp [E00]
  have hv_idem : (E00 + E01) * (E00 + E01) = E00 + E01 := by
    rw [add_mul, mul_add, mul_add, hu_idem, show E00 * E01 = E01 by simp [E00, E01],
      single_mul_single_eq_zero h01.symm 1 1, single_mul_single_eq_zero h01.symm 1 1,
      add_zero, add_zero]
  have idem_pow : ∀ (A : Matrix (Fin n) (Fin n) (ZMod m)), A * A = A →
      ∀ k : ℕ, 1 ≤ k → A ^ k = A := fun A hA k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [pow_succ, ih (by omega), hA]
  have hnadj : ¬ (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).Adj u v := by
    rw [genZeroDivisorGraph_adj_iff_pow]
    rintro ⟨_, k, hk1, hmul | hmul⟩
    · have hmul' : E00 * star (E00 + E01) = 0 := by
        simpa [u, v, idem_pow E00 hu_idem k hk1] using hmul
      have hprod : E00 * star (E00 + E01) = E00 := by
        rw [star_add]
        dsimp [E00, E01]
        rw [star_matrix_single, star_matrix_single, star_trivial, mul_add,
          single_mul_single_eq_zero h01 1 1, add_zero]
        simp
      rw [hprod] at hmul'
      exact h10 (by simpa [E00] using congrFun (congrFun hmul' i0) i0)
    · have hmul' : (E00 + E01) * star E00 = 0 := by
        simpa [u, v, idem_pow (E00 + E01) hv_idem k hk1] using hmul
      have hprod : (E00 + E01) * star E00 = E00 := by
        dsimp [E00, E01]
        rw [star_matrix_single, star_trivial, add_mul,
          single_mul_single_eq_zero h01.symm 1 1, add_zero]
        simp
      rw [hprod] at hmul'
      exact h10 (by simpa [E00] using congrFun (congrFun hmul' i0) i0)
  have hgt : 1 < (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).edist u v := by
    by_contra hle
    push Not at hle
    exact (edist_le_one_iff_adj_or_eq.mp hle).elim hnadj huv_ne
  exact le_trans (Order.add_one_le_of_lt hgt) edist_le_ediam

/-- Repaired Theorem `\label{thm 2.10}` (diameter): for $n, m \ge 2$ with the transpose
involution (`ZModStar`), $\mathrm{diam}(\Gamma'(M_n(\mathbb{Z}_m))) = 2$. -/
theorem diam_genZeroDivisorGraph_matrix_zmod {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).diam = 2 := by
  rw [diam, ediam_genZeroDivisorGraph_matrix_zmod hn hm]; rfl

/-- Repaired Theorem `\label{thm 2.10}` (extended girth): for $n, m \ge 2$ with the transpose
involution (`ZModStar`), $\mathrm{egirth}(\Gamma'(M_n(\mathbb{Z}_m))) = 3$. -/
theorem egirth_genZeroDivisorGraph_matrix_zmod {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).egirth = 3 := by
  have : NeZero m := ⟨by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
  have h10 : (1 : ZMod m) ≠ 0 := one_ne_zero_zmod hm
  let E01 : Matrix (Fin n) (Fin n) (ZMod m) := Matrix.single i0 i1 1
  let E10 : Matrix (Fin n) (Fin n) (ZMod m) := Matrix.single i1 i0 1
  let E00 : Matrix (Fin n) (Fin n) (ZMod m) := Matrix.single i0 i0 1
  have hE01_sq : E01 ^ 2 = 0 := by rw [sq]; exact single_mul_single_eq_zero h01.symm 1 1
  have hE10_sq : E10 ^ 2 = 0 := by rw [sq]; exact single_mul_single_eq_zero h01 1 1
  have hE01_ne : E01 ≠ 0 := fun h ↦ h10 (by simpa [E01] using congrFun (congrFun h i0) i1)
  have hE10_ne : E10 ≠ 0 := fun h ↦ h10 (by simpa [E10] using congrFun (congrFun h i1) i0)
  have hE00_ne : E00 ≠ 0 := fun h ↦ h10 (by simpa [E00] using congrFun (congrFun h i0) i0)
  let v₁ : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) (ZMod m)) :=
    ⟨E01, isNilpotent_mem_nonZeroTwoSidedZeroDivisors hE01_ne ⟨2, hE01_sq⟩⟩
  let v₂ : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) (ZMod m)) :=
    ⟨E10, isNilpotent_mem_nonZeroTwoSidedZeroDivisors hE10_ne ⟨2, hE10_sq⟩⟩
  let v₃ : nonZeroTwoSidedZeroDivisors (Matrix (Fin n) (Fin n) (ZMod m)) :=
    ⟨E00, ⟨hE00_ne, E10, hE10_ne, Or.inl (single_mul_single_eq_zero h01 1 1)⟩⟩
  have h12_ne : v₁ ≠ v₂ := fun h ↦ h10 (by
    simpa [v₁, v₂, E01, E10, h01] using congrFun (congrFun (congrArg Subtype.val h) i0) i1)
  have h23_ne : v₂ ≠ v₃ := fun h ↦ h10 (by
    simpa [v₂, v₃, E10, E00, h01] using congrFun (congrFun (congrArg Subtype.val h) i1) i0)
  have h31_ne : v₃ ≠ v₁ := fun h ↦ h10 (by
    simpa [v₃, v₁, E00, E01, h01.symm] using congrFun (congrFun (congrArg Subtype.val h) i0) i0)
  exact egirth_eq_three_of_triangle
    (IsNilpotent.isUniversal_genZeroDivisorGraph ⟨2, hE01_sq⟩ h12_ne)
    (IsNilpotent.isUniversal_genZeroDivisorGraph ⟨2, hE10_sq⟩ h23_ne)
    (IsNilpotent.isUniversal_genZeroDivisorGraph ⟨2, hE01_sq⟩ h31_ne.symm).symm

/-- Repaired Theorem `\label{thm 2.10}` (girth): for $n, m \ge 2$ with the transpose involution
(`ZModStar`), $\mathrm{gr}(\Gamma'(M_n(\mathbb{Z}_m))) = 3$. -/
theorem girth_genZeroDivisorGraph_matrix_zmod {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).girth = 3 := by
  rw [girth, egirth_genZeroDivisorGraph_matrix_zmod hn hm]; rfl

/-- Transpose specialization of Theorem `\label{thm 2.10}` under `ZModStar`: for $n, m \ge 2$,
`star` on $M_n(\mathbb{Z}_m)$ is matrix transpose, $\Gamma'(M_n(\mathbb{Z}_m))$ is connected,
`ediam = 2`, `diam = 2`, `egirth = 3`, and `girth = 3`. -/
theorem matrix_zmod_transpose_summary {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (∀ A : Matrix (Fin n) (Fin n) (ZMod m), star A = A.transpose) ∧
      (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).Connected ∧
      (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).ediam = 2 ∧
      (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).diam = 2 ∧
      (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).egirth = 3 ∧
      (genZeroDivisorGraph (Matrix (Fin n) (Fin n) (ZMod m))).girth = 3 :=
  ⟨fun A ↦ by ext i j; simp [Matrix.star_apply, star_trivial],
    connected_genZeroDivisorGraph_matrix_zmod hn hm,
    ediam_genZeroDivisorGraph_matrix_zmod hn hm,
    diam_genZeroDivisorGraph_matrix_zmod hn hm,
    egirth_genZeroDivisorGraph_matrix_zmod hn hm,
    girth_genZeroDivisorGraph_matrix_zmod hn hm⟩

end MatrixZMod

/-! ### 4. Separating Example $M_2(\mathbb{Z}_2)$ -/

section ExOneMatrixZModTwo

section ZModTwoStar

open scoped Papers.arxiv_2403_10161.ZModStar

/-- Example `\label{ex 1}`: `M_2(ZMod 2)` has exactly `9` nonzero zero divisors. -/
theorem card_nonZeroTwoSidedZeroDivisors_mat_two_zmod_two :
    Nat.card (nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2))) = 9 := by
  rw [matTwoZModTwo_card_of_pred
    (P := fun A ↦ A ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)))
    (Q := fun p ↦ (p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2.1 ≠ 0 ∨ p.2.2.2 ≠ 0) ∧
      p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = 0)]
  · decide
  · intro A
    rw [mem_nonZeroTwoSidedZeroDivisors_matrix_two_iff, ne_eq, matTwoZModTwo_eq_zero_iff,
      Matrix.det_fin_two]
    simp only [matTwoZModTwoEquiv_apply]
    tauto

/-- Example `\label{ex 1}`: $\Gamma'(M_2(\mathbb{Z}_2))$ is connected. -/
theorem connected_genZeroDivisorGraph_mat_two_zmod_two :
    (genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).Connected :=
  connected_genZeroDivisorGraph_matrix_zmod (n := 2) (m := 2) le_rfl le_rfl

/-- Example `\label{ex 1}`: $\Gamma^*(M_2(\mathbb{Z}_2))$ with transpose involution is
disconnected. -/
theorem not_connected_starZeroDivisorGraph_mat_two_zmod_two :
    ¬ (starZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).Connected := by
  intro hc
  let A5 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let A1 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hA5_mem : A5 ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    mem_nonZeroTwoSidedZeroDivisors_matrix_two_iff.mpr
      ⟨fun h ↦ by have h0 := congrFun (congrFun h 0) 0; simp [A5] at h0,
       by simp [A5, Matrix.det_fin_two]⟩
  have hA1_mem : A1 ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    mem_nonZeroTwoSidedZeroDivisors_matrix_two_iff.mpr
      ⟨fun h ↦ by have h0 := congrFun (congrFun h 0) 0; simp [A1] at h0,
       by simp [A1, Matrix.det_fin_two]⟩
  obtain ⟨w⟩ := hc ⟨A5, hA5_mem⟩ ⟨A1, hA1_mem⟩
  have hclopen : ∀ u v : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      (∀ i : Fin 2, u.1 i 0 = u.1 i 1) →
      (starZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).Adj u v →
      (∀ j : Fin 2, v.1 j 0 = v.1 j 1) := by
    intro u v hu hadj j
    rw [starZeroDivisorGraph_adj] at hadj
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, u.1 i₀ 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply u.2.1
      ext i k
      rcases eq_or_ne k 0 with rfl | hk1
      · exact hall i
      · have hk : k = 1 := by fin_cases k <;> simp_all
        rw [hk, ← hu i]
        exact hall i
    have h0_one : u.1 i₀ 0 = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hi₀
    have h1_one : u.1 i₀ 1 = 1 := by rw [← hu i₀, h0_one]
    have hij := congrFun (congrFun hadj.2 i₀) j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_trivial,
      Matrix.zero_apply, h0_one, h1_one, one_mul] at hij
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hij
  have hwalk : ∀ {a b : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2))},
      (starZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).Walk a b →
      (∀ i : Fin 2, a.1 i 0 = a.1 i 1) → ∀ j : Fin 2, b.1 j 0 = b.1 j 1 := fun p ↦ by
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hclopen _ _ ha hadj)
  have hA1_prop := hwalk w (fun i ↦ by fin_cases i <;> simp [A5]) 0
  simp [A1] at hA1_prop

end ZModTwoStar

end ExOneMatrixZModTwo

end Papers.arxiv_2403_10161
