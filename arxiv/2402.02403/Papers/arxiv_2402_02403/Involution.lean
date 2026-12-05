module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement

/-!
# Involution Decomposition of Permutations (Lemma `lem:permutation_decom`)

This module formalizes Lemma 1 (`lem:permutation_decom`, Section 2 of arXiv:2402.02403):
every permutation `π` on a finite set decomposes as `π = σ₁ * σ₂`, where `σ₁` and `σ₂` are
involutions (`σ₁ * σ₁ = 1` and `σ₂ * σ₂ = 1`, termed *transpositions* in Section 2 of the paper).

On `Fin n`, we provide an explicit constructive factorization (`involutionDecompLeft`,
`involutionDecompRight`) that is also reused for the polynomial-time NP-hardness reduction in
Appendix A.
-/

public section

namespace Papers.arxiv_2402_02403

/-- A permutation `π` is an involution (`π * π = 1`), called a *transposition* in Section 2 of
arXiv:2402.02403 (a product of pairwise disjoint 2-cycles). -/
def IsInvolution {α : Type*} (π : Equiv.Perm α) : Prop :=
  π * π = 1

/-- Unfolding characterization of `IsInvolution` in terms of `π * π = 1`. -/
theorem isInvolution_iff_mul_self {α : Type*} {π : Equiv.Perm α} :
    IsInvolution π ↔ π * π = 1 :=
  Iff.rfl

/-- Characterization of involutions pointwise: `π * π = 1 ↔ ∀ x, π (π x) = x`. -/
theorem isInvolution_iff {α : Type*} {π : Equiv.Perm α} :
    IsInvolution π ↔ ∀ x, π (π x) = x := by
  constructor
  · intro h x
    simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun h x
  · intro h
    ext x
    exact h x

/-- The identity permutation is an involution. -/
theorem isInvolution_one {α : Type*} : IsInvolution (1 : Equiv.Perm α) :=
  mul_one 1

/-- Every involution equals its own inverse. -/
theorem IsInvolution.inv_eq {α : Type*} {π : Equiv.Perm α} (h : IsInvolution π) : π⁻¹ = π :=
  inv_eq_of_mul_eq_one_right h

/-- Conjugation by an equivalence preserves involutions. -/
theorem IsInvolution.conj {α β : Type*} (e : α ≃ β) {π : Equiv.Perm α} (h : IsInvolution π) :
    IsInvolution (e.permCongr π) := by
  rw [IsInvolution]
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.Perm.coe_one, id_eq]
  rw [isInvolution_iff.mp h, Equiv.apply_symm_apply]

section InvolutionDecomp

/-- The orbit list `[x, π x, …, π^(n-1) x]` of `x` under `π : Equiv.Perm (Fin n)`. -/
@[expose] def orbitList {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : List (Fin n) :=
  (List.range n).map fun k ↦ (π ^ k) x

private theorem mem_orbitList_of_pow {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) :
    (π ^ k) x ∈ orbitList π x := by
  suffices ∃ r < n, (π ^ r) x = (π ^ k) x by
    rcases this with ⟨r, hr, hEq⟩
    simp only [orbitList, List.mem_map, List.mem_range]
    exact ⟨r, hr, hEq⟩
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun j ↦
    ∃ i < j, (π ^ i) x = (π ^ j) x
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hinj : Set.InjOn (fun i : ℕ ↦ (π ^ i) x) (Finset.range (n + 1) : Set ℕ) := by
      intro i hi j hj hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso
        have : j ∈ S := Finset.mem_filter.mpr ⟨hj, i, hlt, hij⟩
        rw [hne] at this
        exact Finset.notMem_empty j this
      · rfl
      · exfalso
        have : i ∈ S := Finset.mem_filter.mpr ⟨hi, j, hgt, hij.symm⟩
        rw [hne] at this
        exact Finset.notMem_empty i this
    have hcard := Finset.card_image_of_injOn hinj
    have hle : ((Finset.range (n + 1)).image fun i ↦ (π ^ i) x).card ≤ n :=
      (Finset.card_le_univ _).trans (by simp)
    rw [hcard, Finset.card_range] at hle
    omega
  obtain ⟨j, hj⟩ := hS
  have hjR : j < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  obtain ⟨i, hij, heq⟩ := (Finset.mem_filter.mp hj).2
  have hper : (π ^ (j - i)) x = x := by
    have h1 : (π ^ i) ((π ^ (j - i)) x) = (π ^ i) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hij), ← heq]
    exact (π ^ i).injective h1
  have hdpos : 0 < j - i := Nat.sub_pos_of_lt hij
  have hmod : (π ^ (k % (j - i))) x = (π ^ k) x := by
    have hmul : ∀ q : ℕ, (π ^ ((j - i) * q)) x = x := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
    conv_rhs =>
      rw [← Nat.div_add_mod k (j - i), Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  exact ⟨k % (j - i), lt_of_lt_of_le (Nat.mod_lt k hdpos) (by omega), hmod⟩

/-- The canonical minimum element in the `π`-orbit of `x : Fin n`. -/
@[expose] def cycleRep {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  (orbitList π x).foldl min x

private theorem cycleRep_le_of_mem {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    ∀ y, y ∈ orbitList π x → cycleRep π x ≤ y := by
  have hfold : ∀ (l : List (Fin n)) (a : Fin n),
      l.foldl min a ≤ a ∧ ∀ y ∈ l, l.foldl min a ≤ y := by
    intro l
    induction l with
    | nil => intro a; exact ⟨le_rfl, fun _ h ↦ nomatch h⟩
    | cons b t ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (min a b)
      refine ⟨h1.trans (min_le_left a b), fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | ht
      · exact h1.trans (min_le_right a y)
      · exact h2 y ht
  intro y hy
  exact (hfold (orbitList π x) x).2 y hy

private theorem cycleRep_mem_orbitList {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    cycleRep π x ∈ orbitList π x := by
  have hfold : ∀ (l : List (Fin n)) (a : Fin n),
      l.foldl min a = a ∨ l.foldl min a ∈ l := by
    intro l
    induction l with
    | nil => intro a; exact Or.inl rfl
    | cons b t ih =>
      intro a
      rcases ih (min a b) with h | h
      · rw [List.foldl_cons, h]
        rcases le_total a b with hab | hba
        · exact Or.inl (min_eq_left hab)
        · exact Or.inr (by rw [min_eq_right hba]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem b h)
  rcases hfold (orbitList π x) x with h | h
  · rw [cycleRep, h]
    simpa using mem_orbitList_of_pow π x 0
  · exact h

private theorem cycleRep_pow {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) :
    cycleRep π ((π ^ k) x) = cycleRep π x := by
  have hmem : ∀ a b : Fin n, (∃ m : ℕ, (π ^ m) a = b) → cycleRep π b ≤ cycleRep π a := by
    rintro a b ⟨m, rfl⟩
    have hm : cycleRep π a ∈ orbitList π a := cycleRep_mem_orbitList π a
    simp only [orbitList, List.mem_map, List.mem_range] at hm
    rcases hm with ⟨r, _, hr⟩
    have hpos : 0 < orderOf π := orderOf_pos π
    have hcyc : (π ^ (orderOf π * m + r - m)) ((π ^ m) a) = (π ^ r) a := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have hge : m ≤ orderOf π * m := Nat.le_mul_of_pos_left m hpos
      rw [Nat.sub_add_cancel (le_trans hge (Nat.le_add_right _ _)), pow_add, pow_mul,
        pow_orderOf_eq_one, one_pow, one_mul]
    rw [← hr, ← hcyc]
    exact cycleRep_le_of_mem π ((π ^ m) a) _ (mem_orbitList_of_pow π _ _)
  apply le_antisymm
  · exact hmem x ((π ^ k) x) ⟨k, rfl⟩
  · have hpos : 0 < orderOf π := orderOf_pos π
    refine hmem ((π ^ k) x) x ⟨orderOf π * k - k, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hpos), pow_mul, pow_orderOf_eq_one, one_pow]
    rfl

/-- The length of the cycle of `x` under `π : Equiv.Perm (Fin n)`. -/
@[expose] def cycleLen {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : ℕ :=
  ((List.range n).find? fun k ↦ decide ((π ^ (k + 1)) x = x)).getD (n - 1) + 1

private theorem cycleLen_spec {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < cycleLen π x ∧ (π ^ cycleLen π x) x = x ∧
      ∀ k, 0 < k → k < cycleLen π x → (π ^ k) x ≠ x := by
  have hex : ∃ k ∈ List.range n, decide ((π ^ (k + 1)) x = x) = true := by
    have hmem := mem_orbitList_of_pow π x (orderOf π - 1)
    have hpos : 0 < orderOf π := orderOf_pos π
    simp only [orbitList, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨r, hr, hEq⟩
    refine ⟨r, List.mem_range.mpr hr, decide_eq_true ?_⟩
    calc (π ^ (r + 1)) x = π ((π ^ r) x) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
      _ = π ((π ^ (orderOf π - 1)) x) := by rw [hEq]
      _ = (π ^ orderOf π) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos]
      _ = x := by rw [pow_orderOf_eq_one]; rfl
  rcases Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex) with ⟨k₀, hk₀⟩
  have hlen : cycleLen π x = k₀ + 1 := by simp [cycleLen, hk₀]
  rw [hlen]
  have hsome := List.find?_some hk₀
  have hpred : (π ^ (k₀ + 1)) x = x := of_decide_eq_true hsome
  refine ⟨Nat.succ_pos k₀, hpred, fun k hk0 hklt hEq ↦ ?_⟩
  rcases List.find?_eq_some_iff_append.mp hk₀ with ⟨_, as, bs, hrange, hnone⟩
  have hlen_as : as.length = k₀ := by
    have hlt_n : as.length < n := by
      have := congrArg List.length hrange
      simp at this
      omega
    have hget := congrArg (·[as.length]?) hrange
    simpa [hlt_n] using hget
  have hmem_as : k - 1 ∈ as := by
    have hget := congrArg (·[k - 1]?) hrange
    have hk_lt_as : k - 1 < as.length := by omega
    have hk_lt_n : k - 1 < n := by
      have := congrArg List.length hrange
      simp at this
      omega
    rw [List.getElem?_range hk_lt_n, List.getElem?_append_left hk_lt_as,
      List.getElem?_eq_getElem hk_lt_as] at hget
    have hval : as[k - 1]'hk_lt_as = k - 1 := Option.some.inj hget.symm
    rw [← hval]
    exact List.getElem_mem hk_lt_as
  have hfalse := hnone (k - 1) hmem_as
  rw [Nat.sub_add_cancel hk0] at hfalse
  simp [hEq] at hfalse

private theorem cycleLen_pow {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) (m : ℕ) :
    cycleLen π ((π ^ m) x) = cycleLen π x := by
  obtain ⟨hpos1, hper1, hmin1⟩ := cycleLen_spec π x
  obtain ⟨hpos2, hper2, hmin2⟩ := cycleLen_spec π ((π ^ m) x)
  have heq_iff : ∀ k, (π ^ k) ((π ^ m) x) = (π ^ m) x ↔ (π ^ k) x = x := by
    intro k
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm k m, pow_add, Equiv.Perm.mul_apply]
    exact (π ^ m).injective.eq_iff
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin1 (cycleLen π ((π ^ m) x)) hpos2 hlt ((heq_iff _).mp hper2)
  · exact hmin2 (cycleLen π x) hpos1 hgt ((heq_iff _).mpr hper1)

/-- The index `i < cycleLen π x` such that `(π ^ i) (cycleRep π x) = x`. -/
@[expose] def cyclePos {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : ℕ :=
  ((List.range (cycleLen π x)).find? fun k ↦ decide ((π ^ k) (cycleRep π x) = x)).getD 0

private theorem cyclePos_spec {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    cyclePos π x < cycleLen π x ∧ (π ^ cyclePos π x) (cycleRep π x) = x := by
  have hrep : cycleRep π x ∈ orbitList π x := cycleRep_mem_orbitList π x
  simp only [orbitList, List.mem_map, List.mem_range] at hrep
  rcases hrep with ⟨r, _, hr⟩
  obtain ⟨hpos, hper, _⟩ := cycleLen_spec π x
  have hmul_per : ∀ q, (π ^ (cycleLen π x * q)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
  have hBack : ∃ k < cycleLen π x, (π ^ k) (cycleRep π x) = x := by
    let k := (cycleLen π x - r % cycleLen π x) % cycleLen π x
    refine ⟨k, Nat.mod_lt _ hpos, ?_⟩
    rw [← hr, ← Equiv.Perm.mul_apply, ← pow_add]
    have hdiv : cycleLen π x ∣ k + r := by
      have h1 : k + r % cycleLen π x ≡ 0 [MOD cycleLen π x] := by
        change (k + r % cycleLen π x) % cycleLen π x = 0 % cycleLen π x
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.sub_add_cancel (le_of_lt (Nat.mod_lt r hpos)), Nat.mod_self, Nat.zero_mod]
      have h2 : k + r ≡ k + r % cycleLen π x [MOD cycleLen π x] :=
        Nat.ModEq.add_left k (Nat.mod_modEq r _).symm
      exact Nat.dvd_of_mod_eq_zero (h2.trans h1)
    rcases hdiv with ⟨q, hq⟩
    rw [hq]
    exact hmul_per q
  have hex : ∃ k ∈ List.range (cycleLen π x), decide ((π ^ k) (cycleRep π x) = x) = true := by
    rcases hBack with ⟨k, hk, hEq⟩
    exact ⟨k, List.mem_range.mpr hk, decide_eq_true hEq⟩
  rcases Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex) with ⟨k₀, hk₀⟩
  have hpos_eq : cyclePos π x = k₀ := by simp [cyclePos, hk₀]
  have hsome := List.find?_some hk₀
  rw [hpos_eq]
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hk₀), of_decide_eq_true hsome⟩

private theorem cycleRep_of_pow_rep {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) (i : ℕ) :
    cycleRep π ((π ^ i) (cycleRep π x)) = cycleRep π x := by
  have hrep_mem := cycleRep_mem_orbitList π x
  simp only [orbitList, List.mem_map, List.mem_range] at hrep_mem
  rcases hrep_mem with ⟨r, _, hr⟩
  rw [cycleRep_pow]
  conv_lhs => rw [← hr]
  rw [cycleRep_pow]

private theorem cycleLen_of_pow_rep {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) (i : ℕ) :
    cycleLen π ((π ^ i) (cycleRep π x)) = cycleLen π x := by
  have hrep_mem := cycleRep_mem_orbitList π x
  simp only [orbitList, List.mem_map, List.mem_range] at hrep_mem
  rcases hrep_mem with ⟨r, _, hr⟩
  rw [cycleLen_pow, ← hr, cycleLen_pow]

private theorem cyclePos_pow_rep {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) {i : ℕ}
    (hi : i < cycleLen π x) :
    cyclePos π ((π ^ i) (cycleRep π x)) = i := by
  have hlen_rep : cycleLen π (cycleRep π x) = cycleLen π x := by
    simpa using cycleLen_of_pow_rep π x 0
  have hlen_y : cycleLen π ((π ^ i) (cycleRep π x)) = cycleLen π x :=
    cycleLen_of_pow_rep π x i
  have hrep_y : cycleRep π ((π ^ i) (cycleRep π x)) = cycleRep π x :=
    cycleRep_of_pow_rep π x i
  obtain ⟨hlt, hpow⟩ := cyclePos_spec π ((π ^ i) (cycleRep π x))
  rw [hlen_y] at hlt
  rw [hrep_y] at hpow
  obtain ⟨_, _, hmin⟩ := cycleLen_spec π (cycleRep π x)
  rw [hlen_rep] at hmin
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have hdiff : (π ^ (i - cyclePos π ((π ^ i) (cycleRep π x)))) (cycleRep π x) = cycleRep π x := by
      apply (π ^ cyclePos π ((π ^ i) (cycleRep π x))).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt h1), hpow]
    exact hmin _ (Nat.sub_pos_of_lt h1) (by omega) hdiff
  · have hdiff : (π ^ (cyclePos π ((π ^ i) (cycleRep π x)) - i)) (cycleRep π x) = cycleRep π x := by
      apply (π ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt h2), hpow]
    exact hmin _ (Nat.sub_pos_of_lt h2) (by omega) hdiff

/-- Right involution factor `σ₂` of `π : Equiv.Perm (Fin n)`: on each cycle of length `L` with
minimum element `m`, maps `π^i m ↦ π^(L - 1 - i) m`. -/
@[expose] def involutionDecompRightFun {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  (π ^ (cycleLen π x - 1 - cyclePos π x)) (cycleRep π x)

/-- Left involution factor `σ₁` of `π : Equiv.Perm (Fin n)`: on each cycle of length `L` with
minimum element `m`, maps `π^i m ↦ π^((L - i) % L) m`. -/
@[expose] def involutionDecompLeftFun {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  (π ^ ((cycleLen π x - cyclePos π x) % cycleLen π x)) (cycleRep π x)

private theorem cycle_invariants_pow_rep {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) {j : ℕ}
    (hj : j < cycleLen π x) :
    cycleRep π ((π ^ j) (cycleRep π x)) = cycleRep π x ∧
      cycleLen π ((π ^ j) (cycleRep π x)) = cycleLen π x ∧
      cyclePos π ((π ^ j) (cycleRep π x)) = j :=
  ⟨cycleRep_of_pow_rep π x j, cycleLen_of_pow_rep π x j, cyclePos_pow_rep π x hj⟩

private theorem involutionDecompRightFun_involutive {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Involutive (involutionDecompRightFun π) := by
  intro x
  obtain ⟨hlt, hpow⟩ := cyclePos_spec π x
  set j := cycleLen π x - 1 - cyclePos π x
  obtain ⟨hrep_y, hlen_y, hpos_y⟩ := cycle_invariants_pow_rep π x (show j < cycleLen π x by omega)
  simp only [involutionDecompRightFun]
  rw [hlen_y, hpos_y, hrep_y]
  have hsub : cycleLen π x - 1 - j = cyclePos π x := by omega
  rw [hsub, hpow]

private theorem involutionDecompLeftFun_involutive {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Involutive (involutionDecompLeftFun π) := by
  intro x
  obtain ⟨hlt, hpow⟩ := cyclePos_spec π x
  have hLpos : 0 < cycleLen π x := (cycleLen_spec π x).1
  set j := (cycleLen π x - cyclePos π x) % cycleLen π x
  obtain ⟨hrep_y, hlen_y, hpos_y⟩ := cycle_invariants_pow_rep π x (Nat.mod_lt _ hLpos)
  simp only [involutionDecompLeftFun]
  rw [hlen_y, hpos_y, hrep_y]
  have hsub : (cycleLen π x - j) % cycleLen π x = cyclePos π x := by
    by_cases h0 : cyclePos π x = 0
    · simp [j, h0]
    · have hj_eq : j = cycleLen π x - cyclePos π x :=
        Nat.mod_eq_of_lt (by omega)
      rw [hj_eq, Nat.sub_sub_self (le_of_lt hlt), Nat.mod_eq_of_lt hlt]
  rw [hsub, hpow]

/-- Left involution factor `σ₁` of `π : Equiv.Perm (Fin n)`. -/
def involutionDecompLeft {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (involutionDecompLeftFun_involutive π).toPerm (involutionDecompLeftFun π)

/-- Right involution factor `σ₂` of `π : Equiv.Perm (Fin n)`. -/
def involutionDecompRight {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (involutionDecompRightFun_involutive π).toPerm (involutionDecompRightFun π)

/-- List characterization of `orbitList`. -/
theorem orbitList_eq_map {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    orbitList π x = (List.range n).map fun k ↦ (π ^ k) x := by rfl

/-- Fold characterization of `cycleRep`. -/
theorem cycleRep_eq_foldl {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    cycleRep π x = (orbitList π x).foldl min x := by rfl

/-- Search characterization of `cycleLen`. -/
theorem cycleLen_eq_find {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    cycleLen π x =
      ((List.range n).find? fun k ↦ decide ((π ^ (k + 1)) x = x)).getD (n - 1) + 1 := by rfl

/-- Search characterization of `cyclePos`. -/
theorem cyclePos_eq_find {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    cyclePos π x =
      ((List.range (cycleLen π x)).find? fun k ↦ decide ((π ^ k) (cycleRep π x) = x)).getD 0 := by
  rfl

/-- Pointwise evaluation of `involutionDecompLeft π`. -/
theorem involutionDecompLeft_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    involutionDecompLeft π x =
      (π ^ ((cycleLen π x - cyclePos π x) % cycleLen π x)) (cycleRep π x) := by rfl

/-- Pointwise evaluation of `involutionDecompRight π`. -/
theorem involutionDecompRight_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    involutionDecompRight π x =
      (π ^ (cycleLen π x - 1 - cyclePos π x)) (cycleRep π x) := by rfl

/-- `cyclePos π x` is strictly smaller than `cycleLen π x`. -/
theorem cyclePos_lt_cycleLen {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    cyclePos π x < cycleLen π x :=
  (cyclePos_spec π x).1

/-- `involutionDecompLeft π` is an involution. -/
theorem isInvolution_involutionDecompLeft {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsInvolution (involutionDecompLeft π) :=
  isInvolution_iff.mpr (involutionDecompLeftFun_involutive π)

/-- `involutionDecompRight π` is an involution. -/
theorem isInvolution_involutionDecompRight {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsInvolution (involutionDecompRight π) :=
  isInvolution_iff.mpr (involutionDecompRightFun_involutive π)

/-- Explicit factorization `π = σ₁ * σ₂` into two involutions on `Fin n`
(Lemma `lem:permutation_decom`, constructive form). -/
theorem involutionDecomp_mul {n : ℕ} (π : Equiv.Perm (Fin n)) :
    involutionDecompLeft π * involutionDecompRight π = π := by
  apply Equiv.ext
  intro x
  change involutionDecompLeftFun π (involutionDecompRightFun π x) = π x
  obtain ⟨hlt, hpow⟩ := cyclePos_spec π x
  set j := cycleLen π x - 1 - cyclePos π x
  obtain ⟨hrep_y, hlen_y, hpos_y⟩ := cycle_invariants_pow_rep π x (show j < cycleLen π x by omega)
  simp only [involutionDecompLeftFun, involutionDecompRightFun]
  rw [hlen_y, hpos_y, hrep_y]
  have hstep : cycleLen π x - j = cyclePos π x + 1 := by omega
  rw [hstep]
  by_cases hlast : cyclePos π x + 1 = cycleLen π x
  · rw [hlast, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq]
    have hper_rep : (π ^ cycleLen π x) (cycleRep π x) = cycleRep π x := by
      have hlen_rep : cycleLen π (cycleRep π x) = cycleLen π x := by
        simpa using cycleLen_of_pow_rep π x 0
      rw [← hlen_rep]
      exact (cycleLen_spec π (cycleRep π x)).2.1
    rw [← hper_rep, ← hlast, pow_succ', Equiv.Perm.mul_apply, hpow]
  · have hlt' : cyclePos π x + 1 < cycleLen π x := by omega
    rw [Nat.mod_eq_of_lt hlt', pow_succ', Equiv.Perm.mul_apply, hpow]

end InvolutionDecomp

/-- **Lemma 1** (`lem:permutation_decom`, Pinter 2010): any permutation `π` of a finite set
decomposes as `π = σ₁ * σ₂`, where `σ₁` and `σ₂` are involutions (`σ₁² = σ₂² = 1`). -/
theorem exists_involution_mul_involution {α : Type*} [Finite α] (π : Equiv.Perm α) :
    ∃ σ₁ σ₂ : Equiv.Perm α, IsInvolution σ₁ ∧ IsInvolution σ₂ ∧ π = σ₁ * σ₂ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let π' : Equiv.Perm (Fin n) := e.permCongr π
  refine ⟨e.symm.permCongr (involutionDecompLeft π'),
    e.symm.permCongr (involutionDecompRight π'),
    (isInvolution_involutionDecompLeft π').conj e.symm,
    (isInvolution_involutionDecompRight π').conj e.symm, ?_⟩
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply]
  have hmul := DFunLike.congr_fun (involutionDecomp_mul π') (e x)
  simp only [Equiv.Perm.mul_apply, π', Equiv.permCongr_apply, Equiv.symm_apply_apply] at hmul
  rw [hmul, Equiv.symm_apply_apply]

end Papers.arxiv_2402_02403
