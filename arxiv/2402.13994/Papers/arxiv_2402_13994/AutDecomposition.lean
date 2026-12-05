module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, Jacek Horecki, Konrad Deka, Jan
   Tulowiecki, "Clifford circuits over non-cyclic abelian groups", arXiv:2402.13994,
   https://arxiv.org/abs/2402.13994. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factors
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_13994.AbelianStructure

/-!
# Decomposition of Multi-Qudit Automorphisms into One- and Two-Qudit Automorphisms

This module proves that every automorphism of $G^n = (\mathrm{Fin}\,n \to G)$, for any finite
abelian group $G$, decomposes into at most $3 \lfloor \log_2 |G| \rfloor \cdot n^2$ one-qudit
and two-qudit automorphisms. This supplies the automorphism factorization needed for the repaired
multi-qudit Clifford decomposition (Theorem `main-theorem-2`) in `MultiQudit.lean`.

## Main definitions

- `LocalAutStep`: a single one-qudit automorphism on wire $j$ or two-qudit automorphism on distinct
  wires $(j, k)$ of $G^n$.
- `evalLocalAutStep`: realization of a `LocalAutStep` as an element of $\mathrm{Aut}(G^n)$.
- `evalLocalAutList`: product of a list of `LocalAutStep`s in $\mathrm{Aut}(G^n)$.

## Main results

- `aut_decompose_local`: every $\tau \in \mathrm{Aut}(G^n)$ equals `evalLocalAutList L` for some
  list `L` of length at most $3 \lfloor \log_2 |G| \rfloor \cdot n^2$.

## References

- Milo Moses, Jacek Horecki, Konrad Deka, and Jan Tułowiecki,
  *Clifford circuits over non-cyclic abelian groups*, `arXiv:2402.13994`, Section 3.
-/

public section

namespace Papers.arxiv_2402_13994

/-! ### One-qudit and two-qudit automorphism steps on $G^n$ -/

/-- A local automorphism step on $G^n = (\mathrm{Fin}\,n \to G)$: either a one-qudit automorphism
on a single wire $j$, or a two-qudit automorphism on two distinct wires $(j, k)$. -/
public inductive LocalAutStep (G : Type*) [CommGroup G] (n : ℕ)
  | oneQudit (j : Fin n) (α : G ≃* G)
  | twoQudit (j k : Fin n) (hjk : j ≠ k) (β : (G × G) ≃* (G × G))

/-- Realize a single `LocalAutStep G n` as an automorphism of `Fin n → G`. -/
public def evalLocalAutStep {G : Type*} [CommGroup G] {n : ℕ} :
    LocalAutStep G n → ((Fin n → G) ≃* (Fin n → G))
  | .oneQudit j α =>
    { toFun := fun x ↦ Function.update x j (α (x j))
      invFun := fun x ↦ Function.update x j (α.symm (x j))
      left_inv := fun x ↦ by
        ext r; by_cases hr : r = j
        · subst hr; simp
        · simp [hr]
      right_inv := fun x ↦ by
        ext r; by_cases hr : r = j
        · subst hr; simp
        · simp [hr]
      map_mul' := fun x y ↦ by
        ext r; by_cases hr : r = j
        · subst hr; simp [map_mul]
        · simp [hr] }
  | .twoQudit j k hjk β =>
    { toFun := fun x ↦
        Function.update (Function.update x j (β (x j, x k)).1) k (β (x j, x k)).2
      invFun := fun x ↦
        Function.update (Function.update x j (β.symm (x j, x k)).1) k (β.symm (x j, x k)).2
      left_inv := fun x ↦ by
        ext r
        by_cases hrk : r = k
        · subst hrk
          simp [Function.update_of_ne hjk]
        · by_cases hrj : r = j
          · subst hrj
            simp [Function.update_of_ne hjk]
          · simp [hrj, hrk]
      right_inv := fun x ↦ by
        ext r
        by_cases hrk : r = k
        · subst hrk
          simp [Function.update_of_ne hjk]
        · by_cases hrj : r = j
          · subst hrj
            simp [Function.update_of_ne hjk]
          · simp [hrj, hrk]
      map_mul' := fun x y ↦ by
        ext r
        have hmul : β (x j * y j, x k * y k) = β (x j, x k) * β (y j, y k) :=
          map_mul β (x j, x k) (y j, y k)
        by_cases hrk : r = k
        · subst hrk; simp [hmul]
        · by_cases hrj : r = j
          · subst hrj; simp [hrk, hmul]
          · simp [hrj, hrk] }

@[simp]
public theorem evalLocalAutStep_oneQudit_apply {G : Type*} [CommGroup G] {n : ℕ}
    (j : Fin n) (α : G ≃* G) (x : Fin n → G) (r : Fin n) :
    evalLocalAutStep (.oneQudit j α) x r = if r = j then α (x j) else x r := by
  change Function.update x j (α (x j)) r = _
  by_cases hr : r = j
  · subst hr; simp
  · simp [hr]

@[simp]
public theorem evalLocalAutStep_twoQudit_apply {G : Type*} [CommGroup G] {n : ℕ}
    (j k : Fin n) (hjk : j ≠ k) (β : (G × G) ≃* (G × G)) (x : Fin n → G) (r : Fin n) :
    evalLocalAutStep (.twoQudit j k hjk β) x r =
      if r = k then (β (x j, x k)).2 else if r = j then (β (x j, x k)).1 else x r := by
  change Function.update (Function.update x j (β (x j, x k)).1) k (β (x j, x k)).2 r = _
  by_cases hrk : r = k
  · subst hrk; simp
  · by_cases hrj : r = j
    · subst hrj; simp [hrk]
    · simp [hrk, hrj]

/-- Evaluate a list of local automorphism steps as their composition in $\mathrm{Aut}(G^n)$. -/
public def evalLocalAutList {G : Type*} [CommGroup G] {n : ℕ}
    (L : List (LocalAutStep G n)) : (Fin n → G) ≃* (Fin n → G) :=
  (L.map evalLocalAutStep).prod

@[simp]
public theorem evalLocalAutList_nil {G : Type*} [CommGroup G] {n : ℕ} :
    evalLocalAutList ([] : List (LocalAutStep G n)) = 1 := by
  rfl

@[simp]
public theorem evalLocalAutList_cons {G : Type*} [CommGroup G] {n : ℕ}
    (s : LocalAutStep G n) (L : List (LocalAutStep G n)) :
    evalLocalAutList (s :: L) = evalLocalAutStep s * evalLocalAutList L := by
  rfl

@[simp]
public theorem evalLocalAutList_append {G : Type*} [CommGroup G] {n : ℕ}
    (L₁ L₂ : List (LocalAutStep G n)) :
    evalLocalAutList (L₁ ++ L₂) = evalLocalAutList L₁ * evalLocalAutList L₂ := by
  simp [evalLocalAutList]

/-- Inverse of a single `LocalAutStep`. -/
private def invLocalAutStep {G : Type*} [CommGroup G] {n : ℕ} :
    LocalAutStep G n → LocalAutStep G n
  | .oneQudit j α => .oneQudit j α.symm
  | .twoQudit j k hjk β => .twoQudit j k hjk β.symm

private theorem evalLocalAutStep_inv {G : Type*} [CommGroup G] {n : ℕ} (s : LocalAutStep G n) :
    evalLocalAutStep (invLocalAutStep s) = (evalLocalAutStep s)⁻¹ := by
  cases s <;> (apply MulEquiv.ext; intro x; funext r; rfl)

private theorem evalLocalAutList_inv {G : Type*} [CommGroup G] {n : ℕ}
    (L : List (LocalAutStep G n)) :
    evalLocalAutList (L.reverse.map invLocalAutStep) = (evalLocalAutList L)⁻¹ := by
  induction L with
  | nil => simp
  | cons s rest ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      evalLocalAutList_append, evalLocalAutList_cons, evalLocalAutList_nil, mul_one,
      evalLocalAutStep_inv, ih, mul_inv_rev]

/-- Transport a `LocalAutStep H n` along a group isomorphism `e : G ≃* H`. -/
private def transportLocalAutStep {G H : Type*} [CommGroup G] [CommGroup H] {n : ℕ}
    (e : G ≃* H) : LocalAutStep H n → LocalAutStep G n
  | .oneQudit j α => .oneQudit j (e.trans (α.trans e.symm))
  | .twoQudit j k hjk β =>
    .twoQudit j k hjk ((MulEquiv.prodCongr e e).trans (β.trans (MulEquiv.prodCongr e.symm e.symm)))

private theorem evalLocalAutStep_transport {G H : Type*} [CommGroup G] [CommGroup H] {n : ℕ}
    (e : G ≃* H) (s : LocalAutStep H n) (x : Fin n → G) (r : Fin n) :
    evalLocalAutStep (transportLocalAutStep e s) x r =
      e.symm (evalLocalAutStep s (fun i ↦ e (x i)) r) := by
  cases s with
  | oneQudit j α =>
    simp only [transportLocalAutStep, evalLocalAutStep_oneQudit_apply, MulEquiv.trans_apply]
    split_ifs <;> simp
  | twoQudit j k hjk β =>
    simp only [transportLocalAutStep, evalLocalAutStep_twoQudit_apply, MulEquiv.trans_apply]
    have hpc : (MulEquiv.prodCongr e e) (x j, x k) = (e (x j), e (x k)) := rfl
    have hpcs : ∀ p : H × H, (MulEquiv.prodCongr e.symm e.symm) p = (e.symm p.1, e.symm p.2) :=
      fun _ ↦ rfl
    rw [hpc, hpcs]
    split_ifs <;> simp

private theorem evalLocalAutList_transport {G H : Type*} [CommGroup G] [CommGroup H] {n : ℕ}
    (e : G ≃* H) (L : List (LocalAutStep H n)) (x : Fin n → G) (r : Fin n) :
    evalLocalAutList (L.map (transportLocalAutStep e)) x r =
      e.symm (evalLocalAutList L (fun i ↦ e (x i)) r) := by
  induction L generalizing x r with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, evalLocalAutList_cons]
    change evalLocalAutStep (transportLocalAutStep e s)
        (evalLocalAutList (rest.map (transportLocalAutStep e)) x) r =
      e.symm (evalLocalAutStep s (evalLocalAutList rest (fun i ↦ e (x i))) r)
    rw [evalLocalAutStep_transport]
    have hfun : (fun i ↦ e (evalLocalAutList (rest.map (transportLocalAutStep e)) x i)) =
        evalLocalAutList rest (fun i ↦ e (x i)) := by
      funext i
      rw [ih x i, MulEquiv.apply_symm_apply]
    rw [hfun]

/-- Lift a `LocalAutStep H n` to `LocalAutStep (A × H) n` acting as the identity on `A`. -/
private def liftRightLocalAutStep {A H : Type*} [CommGroup A] [CommGroup H] {n : ℕ} :
    LocalAutStep H n → LocalAutStep (A × H) n
  | .oneQudit j α => .oneQudit j (MulEquiv.prodCongr (MulEquiv.refl A) α)
  | .twoQudit j k hjk β =>
    let swap : (A × H) × (A × H) ≃* (A × A) × (H × H) :=
      { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    .twoQudit j k hjk (swap.trans ((MulEquiv.prodCongr (MulEquiv.refl (A × A)) β).trans swap.symm))

private theorem evalLocalAutStep_liftRight {A H : Type*} [CommGroup A] [CommGroup H] {n : ℕ}
    (s : LocalAutStep H n) (x : Fin n → A × H) (r : Fin n) :
    evalLocalAutStep (liftRightLocalAutStep s) x r =
      ((x r).1, evalLocalAutStep s (fun i ↦ (x i).2) r) := by
  cases s with
  | oneQudit j α =>
    simp only [liftRightLocalAutStep, evalLocalAutStep_oneQudit_apply]
    by_cases hr : r = j
    · subst hr; simp; rfl
    · simp [hr]
  | twoQudit j k hjk β =>
    simp only [liftRightLocalAutStep, evalLocalAutStep_twoQudit_apply]
    by_cases hrk : r = k
    · subst hrk; simp only [↓reduceIte]; exact Prod.ext rfl rfl
    · by_cases hrj : r = j
      · subst hrj; simp only [hrk, ↓reduceIte]; exact Prod.ext rfl rfl
      · simp [hrk, hrj]

private theorem evalLocalAutList_liftRight {A H : Type*} [CommGroup A] [CommGroup H] {n : ℕ}
    (L : List (LocalAutStep H n)) (x : Fin n → A × H) (r : Fin n) :
    evalLocalAutList (L.map liftRightLocalAutStep) x r =
      ((x r).1, evalLocalAutList L (fun i ↦ (x i).2) r) := by
  induction L generalizing x r with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, evalLocalAutList_cons]
    change evalLocalAutStep (liftRightLocalAutStep s)
        (evalLocalAutList (rest.map liftRightLocalAutStep) x) r =
      ((x r).1, evalLocalAutStep s (evalLocalAutList rest (fun i ↦ (x i).2)) r)
    rw [evalLocalAutStep_liftRight]
    have hfst : (evalLocalAutList (rest.map liftRightLocalAutStep) x r).1 = (x r).1 := by
      rw [ih x r]
    have hsnd : (fun i ↦ (evalLocalAutList (rest.map liftRightLocalAutStep) x i).2) =
        evalLocalAutList rest (fun i ↦ (x i).2) := by
      funext i; rw [ih x i]
    rw [hfst, hsnd]

/-! ### Elementary order-combining lemma -/

/-- In any finite abelian group, for every pair of elements $g, s \in G$ there exists $m \in
\mathbb{N}$ such that $\mathrm{ord}(g^m s) = \mathrm{lcm}(\mathrm{ord}(g), \mathrm{ord}(s))$. -/
private theorem exists_pow_mul_orderOf_eq_lcm {G : Type*} [CommGroup G] [Finite G] (g s : G) :
    ∃ m : ℕ, orderOf (g ^ m * s) = Nat.lcm (orderOf g) (orderOf s) := by
  classical
  set L := Nat.lcm (orderOf g) (orderOf s)
  have hg_pos : 0 < orderOf g := orderOf_pos g
  have hs_pos : 0 < orderOf s := orderOf_pos s
  have hL_pos : 0 < L := Nat.lcm_pos hg_pos hs_pos
  have hg_L : g ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
  have hs_L : s ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
  let S : Finset ℕ := L.primeFactors.filter (fun p ↦ s ^ (L / p) ≠ 1)
  let m : ℕ := ∏ p ∈ S, p
  refine ⟨m, ?_⟩
  have hpow : (g ^ m * s) ^ L = 1 := by
    rw [mul_pow, ← pow_mul, mul_comm m L, pow_mul, hg_L, one_pow, hs_L, mul_one]
  have hdvd : orderOf (g ^ m * s) ∣ L := orderOf_dvd_of_pow_eq_one hpow
  by_contra hne
  have hlt : orderOf (g ^ m * s) < L := lt_of_le_of_ne (Nat.le_of_dvd hL_pos hdvd) hne
  obtain ⟨r, hr⟩ := hdvd
  have hr_gt : 1 < r := by
    by_contra hle
    have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; omega
    have hr1 : r = 1 := by omega
    rw [hr1, mul_one] at hr; omega
  obtain ⟨p, hp_prime, hp_dvd_r⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
  have hp_dvd_L : p ∣ L := dvd_trans hp_dvd_r ⟨orderOf (g ^ m * s), by linarith⟩
  have hord_dvd_Lp : orderOf (g ^ m * s) ∣ L / p := by
    obtain ⟨t, ht⟩ := hp_dvd_r
    refine ⟨t, ?_⟩
    have : L = orderOf (g ^ m * s) * t * p := by rw [hr, ht]; ring
    rw [this, Nat.mul_div_cancel _ hp_prime.pos]
  have hpow_Lp : (g ^ m * s) ^ (L / p) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_Lp
  by_cases hs_p : s ^ (L / p) = 1
  · have hg_Lp_ne : g ^ (L / p) ≠ 1 := by
      intro hg_Lp
      have hdg : orderOf g ∣ L / p := orderOf_dvd_of_pow_eq_one hg_Lp
      have hds : orderOf s ∣ L / p := orderOf_dvd_of_pow_eq_one hs_p
      have hL_dvd : L ∣ L / p := Nat.lcm_dvd hdg hds
      have hle : L ≤ L / p := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hL_pos hp_dvd_L)
        hp_prime.pos) hL_dvd
      have hlt_Lp : L / p < L := Nat.div_lt_self hL_pos hp_prime.one_lt
      omega
    have hgm : (g ^ (L / p)) ^ m = 1 := by
      rw [mul_pow, hs_p, mul_one, ← pow_mul, mul_comm m (L / p), pow_mul] at hpow_Lp
      exact hpow_Lp
    have hgp : (g ^ (L / p)) ^ p = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hp_dvd_L, hg_L]
    have hcop : Nat.Coprime p m := by
      rw [Nat.Prime.coprime_iff_not_dvd hp_prime]
      intro hp_dvd_m
      have hp_mem : ∃ r ∈ S, p ∣ r := by
        have haux : ∀ T : Finset ℕ, p ∣ (∏ x ∈ T, x) → ∃ x ∈ T, p ∣ x := by
          intro T
          induction T using Finset.induction with
          | empty => intro h; exact absurd (Nat.dvd_one.mp h) hp_prime.ne_one
          | insert a T ha ih =>
            intro h
            rw [Finset.prod_insert ha] at h
            rcases hp_prime.dvd_mul.mp h with hpa | hpT
            · exact ⟨a, Finset.mem_insert_self _ _, hpa⟩
            · obtain ⟨x, hxT, hpx⟩ := ih hpT
              exact ⟨x, Finset.mem_insert_of_mem hxT, hpx⟩
        exact haux S hp_dvd_m
      obtain ⟨r', hr'S, hp_dvd_r'⟩ := hp_mem
      have hr'mem := Finset.mem_filter.mp hr'S
      have hr'_prime : Nat.Prime r' := Nat.prime_of_mem_primeFactors hr'mem.1
      have hpr' : p = r' := (Nat.prime_dvd_prime_iff_eq hp_prime hr'_prime).mp hp_dvd_r'
      exact hr'mem.2 (hpr' ▸ hs_p)
    have hord1 : orderOf (g ^ (L / p)) ∣ Nat.gcd p m :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hgp) (orderOf_dvd_of_pow_eq_one hgm)
    rw [hcop.gcd_eq_one] at hord1
    exact hg_Lp_ne (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord1))
  · have hpS : p ∈ S := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_L, hL_pos.ne'⟩, hs_p⟩
    have hp_dvd_m : p ∣ m := Finset.dvd_prod_of_mem _ hpS
    obtain ⟨t, ht⟩ := hp_dvd_m
    have hgm : (g ^ m) ^ (L / p) = 1 := by
      have hmul : m * (L / p) = t * L := by
        rw [ht, mul_assoc, mul_left_comm, Nat.mul_div_cancel' hp_dvd_L]
      rw [← pow_mul, hmul, mul_comm, pow_mul, hg_L, one_pow]
    rw [mul_pow, hgm, one_mul] at hpow_Lp
    exact hs_p hpow_Lp

/-- The order of a tuple $v : \mathrm{Fin}\,n \to G$ equals the $\mathrm{lcm}$ of the
orders of its coordinates. -/
private theorem orderOf_pi_eq_lcm {G : Type*} [CommGroup G] [Finite G] {n : ℕ}
    (v : Fin n → G) :
    orderOf v = Finset.univ.lcm (fun r : Fin n ↦ orderOf (v r)) := by
  have hpos : ∀ r : Fin n, 0 < orderOf (v r) := fun r ↦ orderOf_pos (v r)
  have hlcm_pos : 0 < Finset.univ.lcm (fun r : Fin n ↦ orderOf (v r)) := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨r, _, hr⟩ := h0
    exact (hpos r).ne' hr
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    ext r
    simp only [Pi.pow_apply, Pi.one_apply]
    exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm (Finset.mem_univ r))
  · apply Finset.lcm_dvd
    intro r _
    apply orderOf_dvd_of_pow_eq_one
    have := congrFun (pow_orderOf_eq_one v) r
    simpa using this

/-! ### Prefix-fixing invariant and the five elimination steps on $(\mathbb{Z}_q \times H)^n$ -/

/-- Canonical $\mathbb{Z}_q$-generator on wire `r` of $(\mathbb{Z}_q \times H)^n$. -/
private def zmodUnitVec {H : Type*} [CommGroup H] (q : ℕ) {n : ℕ} (r : Fin n) :
    Fin n → Multiplicative (ZMod q) × H :=
  Function.update 1 r (Multiplicative.ofAdd (1 : ZMod q), 1)

/-- Prefix-fixing invariant: `τ` fixes `zmodUnitVec q r` for all `r < k`, and preserves the
subspace of vectors whose first $k$ wires have trivial $\mathbb{Z}_q$-component. -/
private def FixesPrefix {H : Type*} [CommGroup H] (q : ℕ) {n : ℕ}
    (τ : (Fin n → Multiplicative (ZMod q) × H) ≃* (Fin n → Multiplicative (ZMod q) × H))
    (k : ℕ) : Prop :=
  (∀ r : Fin n, r.1 < k → τ (zmodUnitVec q r) = zmodUnitVec q r) ∧
  (∀ x : Fin n → Multiplicative (ZMod q) × H,
    (∀ r : Fin n, r.1 < k → (x r).1 = 1) → ∀ r : Fin n, r.1 < k → (τ x r).1 = 1)

private theorem fixesPrefix_comp {H : Type*} [CommGroup H] (q : ℕ) {n : ℕ} {k : ℕ}
    {σ τ : (Fin n → Multiplicative (ZMod q) × H) ≃* (Fin n → Multiplicative (ZMod q) × H)}
    (hσ : FixesPrefix q σ k) (hτ : FixesPrefix q τ k) :
    FixesPrefix q (σ * τ) k := by
  refine ⟨fun r hr ↦ ?_, fun x hx r hr ↦ ?_⟩
  · change σ (τ (zmodUnitVec q r)) = zmodUnitVec q r
    rw [hτ.1 r hr, hσ.1 r hr]
  · change (σ (τ x) r).1 = 1
    exact hσ.2 (τ x) (hτ.2 x hx) r hr

/-- Helper: constructing a two-qudit shear automorphism `((a, b) ↦ (a, f a * b))` from any
homomorphism `f : M →* M`. -/
private def shearAut {M : Type*} [CommGroup M] (f : M →* M) : (M × M) ≃* (M × M) where
  toFun p := (p.1, f p.1 * p.2)
  invFun p := (p.1, (f p.1)⁻¹ * p.2)
  left_inv := fun ⟨a, b⟩ ↦ by simp
  right_inv := fun ⟨a, b⟩ ↦ by simp
  map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
    apply Prod.ext
    · rfl
    · change f (a₁ * a₂) * (b₁ * b₂) = f a₁ * b₁ * (f a₂ * b₂)
      rw [map_mul]; ac_rfl

/-- Step 1 (order folding): fold the orders of all wires `r ≠ i` into wire `i` using at most
`n - 1` two-qudit automorphisms on the left, preserving `FixesPrefix q _ i.1`. -/
private theorem step1_fold_order {H : Type*} [CommGroup H] [Finite H]
    (q : ℕ) [NeZero q] (hq : 1 < q) {n : ℕ} (i : Fin n)
    (τ : (Fin n → Multiplicative (ZMod q) × H) ≃* (Fin n → Multiplicative (ZMod q) × H))
    (hfix : FixesPrefix q τ i.1) :
    ∃ L : List (LocalAutStep (Multiplicative (ZMod q) × H) n),
      L.length ≤ n - 1 ∧
      FixesPrefix q (evalLocalAutList L * τ) i.1 ∧
      orderOf ((evalLocalAutList L * τ) (zmodUnitVec q i) i) = q := by
  let M := Multiplicative (ZMod q) × H
  have hu_ord : orderOf (zmodUnitVec q (H := H) i) = q := by
    rw [orderOf_pi_eq_lcm]
    have hord_gen : orderOf ((Multiplicative.ofAdd (1 : ZMod q), (1 : H)) : M) = q := by
      rw [orderOf_eq_iff (by omega)]
      refine ⟨Prod.ext (by apply Multiplicative.toAdd.injective; simp) (one_pow q), ?_⟩
      intro m hmlt hm0 hpow
      have h1 : (Multiplicative.ofAdd (1 : ZMod q)) ^ m = 1 := congrArg Prod.fst hpow
      have h2 : (m : ZMod q) = 0 := by
        have := congrArg Multiplicative.toAdd h1
        simpa [← ofAdd_nsmul] using this
      have := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt hmlt, ZMod.val_zero] at this
      omega
    have hlcm : Finset.univ.lcm (fun r : Fin n ↦ orderOf (zmodUnitVec q (H := H) i r)) = q := by
      apply Nat.dvd_antisymm
      · apply Finset.lcm_dvd; intro r _
        by_cases hr : r = i
        · subst hr; simp [zmodUnitVec, hord_gen]
        · simp [zmodUnitVec, hr]
      · have hmem := Finset.dvd_lcm (f := fun r : Fin n ↦ orderOf (zmodUnitVec q (H := H) i r))
          (Finset.mem_univ i)
        simpa [zmodUnitVec, hord_gen] using hmem
    exact hlcm
  have hv_ord : orderOf (τ (zmodUnitVec q i)) = q := by
    rw [MulEquiv.orderOf_eq, hu_ord]
  have haux : ∀ (S : Finset (Fin n)), i ∉ S →
      ∃ L : List (LocalAutStep M n),
        L.length ≤ S.card ∧
        FixesPrefix q (evalLocalAutList L) i.1 ∧
        (∀ r : Fin n, r ≠ i → (evalLocalAutList L (τ (zmodUnitVec q i))) r =
          (τ (zmodUnitVec q i)) r) ∧
        orderOf ((evalLocalAutList L (τ (zmodUnitVec q i))) i) =
          (insert i S).lcm (fun r : Fin n ↦ orderOf ((τ (zmodUnitVec q i)) r)) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨[], by simp, ⟨fun _ _ ↦ rfl, fun _ hx r hr ↦ hx r hr⟩, fun _ _ ↦ rfl, by simp⟩
    | insert a S ha ih =>
      intro hiS
      have hai : a ≠ i := fun h ↦ hiS (h ▸ Finset.mem_insert_self _ _)
      have hiS' : i ∉ S := fun h ↦ hiS (Finset.mem_insert_of_mem h)
      obtain ⟨L₀, hL₀_len, hL₀_fix, hL₀_other, hL₀_ord⟩ := ih hiS'
      let v₀ := evalLocalAutList L₀ (τ (zmodUnitVec q i))
      have hv₀_a : v₀ a = (τ (zmodUnitVec q i)) a := hL₀_other a hai
      obtain ⟨m, hm⟩ := exists_pow_mul_orderOf_eq_lcm (v₀ a) (v₀ i)
      let f_step : M →* M :=
        if a.1 < i.1 then
          { toFun := fun p ↦ ((1 : Multiplicative (ZMod q)), p.2) ^ m
            map_one' := by exact one_pow m
            map_mul' := fun x y ↦ by
              rw [← mul_pow]
              exact congrArg (· ^ m) (Prod.ext (one_mul 1).symm rfl) }
        else
          { toFun := fun p ↦ p ^ m
            map_one' := one_pow m
            map_mul' := fun x y ↦ mul_pow x y m }
      let step : LocalAutStep M n := .twoQudit a i hai (shearAut f_step)
      have hstep_fix : FixesPrefix q (evalLocalAutStep step) i.1 := by
        refine ⟨fun r hr ↦ ?_, fun x hx r hr ↦ ?_⟩
        · funext s
          simp only [step, evalLocalAutStep_twoQudit_apply, shearAut, MulEquiv.coe_mk,
            Equiv.coe_fn_mk]
          by_cases hsi : s = i
          · subst hsi
            have hri : r ≠ s := by omega
            have hfu : f_step (zmodUnitVec q r a) = 1 := by
              by_cases hal : a.1 < s.1
              · simp only [f_step, hal, ↓reduceIte, MonoidHom.coe_mk, OneHom.coe_mk]
                have h2 : (zmodUnitVec q (H := H) r a).2 = 1 := by
                  by_cases har : a = r
                  · subst har; simp [zmodUnitVec]
                  · simp [zmodUnitVec, har]
                rw [h2]; exact one_pow m
              · simp only [f_step, hal, ↓reduceIte, MonoidHom.coe_mk, OneHom.coe_mk]
                have har : a ≠ r := by omega
                simp [zmodUnitVec, har]
            simp [hfu]
          · by_cases hsa : s = a
            · subst hsa; simp [hsi]
            · simp [hsi, hsa]
        · have hri : r ≠ i := by omega
          simp only [step, evalLocalAutStep_twoQudit_apply, hri, ↓reduceIte, shearAut,
            MulEquiv.coe_mk, Equiv.coe_fn_mk]
          split_ifs with hra
          · subst hra; exact hx r hr
          · exact hx r hr
      refine ⟨step :: L₀, by simp [Finset.card_insert_of_notMem ha]; omega,
        fixesPrefix_comp q hstep_fix hL₀_fix, ?_, ?_⟩
      · intro r hr
        change evalLocalAutStep step v₀ r = (τ (zmodUnitVec q i)) r
        simp only [step, evalLocalAutStep_twoQudit_apply, hr, ↓reduceIte, shearAut,
          MulEquiv.coe_mk, Equiv.coe_fn_mk]
        split_ifs with hra
        · subst hra; exact hv₀_a
        · exact hL₀_other r hr
      · change orderOf (evalLocalAutStep step v₀ i) = _
        have hf_val : f_step (v₀ a) = (v₀ a) ^ m := by
          by_cases hal : a.1 < i.1
          · simp only [f_step, hal, ↓reduceIte, MonoidHom.coe_mk, OneHom.coe_mk]
            have hfst1 : (v₀ a).1 = 1 := by
              have hu_pre : ∀ r : Fin n, r.1 < i.1 → (zmodUnitVec q (H := H) i r).1 = 1 := by
                intro r hr
                have hri : r ≠ i := by omega
                simp [zmodUnitVec, hri]
              exact (fixesPrefix_comp q hL₀_fix hfix).2 (zmodUnitVec q i) hu_pre a hal
            congr 1
            exact Prod.ext hfst1.symm rfl
          · simp [f_step, hal]
        have hval_i : evalLocalAutStep step v₀ i = (v₀ a) ^ m * v₀ i := by
          simp only [step, evalLocalAutStep_twoQudit_apply, ↓reduceIte, shearAut,
            MulEquiv.coe_mk, Equiv.coe_fn_mk, hf_val]
        rw [hval_i, hm, hL₀_ord, hv₀_a]
        conv_rhs => rw [← Finset.insert_comm a i S, Finset.lcm_insert]
        rfl
  obtain ⟨L, hL_len, hL_fix, _, hL_ord⟩ :=
    haux (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ)
  have hcard_er : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hins : insert i (Finset.univ.erase i) = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ i)
  rw [hins, ← orderOf_pi_eq_lcm, hv_ord] at hL_ord
  refine ⟨L, by omega, fixesPrefix_comp q hL_fix hfix, hL_ord⟩

/-- Step 3 (clear off-diagonal wires): given `τ` with `FixesPrefix q τ i.1` and
`(τ (zmodUnitVec q i)) i = (ofAdd 1, 1)`, clear all wires `r ≠ i` of `τ (zmodUnitVec q i)`
in at most `n - 1` two-qudit automorphisms on the left. -/
private theorem step3_clear_column {H : Type*} [CommGroup H]
    (q : ℕ) [NeZero q] (hq : 1 < q) (hexp : Monoid.exponent H ∣ q) {n : ℕ} (i : Fin n)
    (τ : (Fin n → Multiplicative (ZMod q) × H) ≃* (Fin n → Multiplicative (ZMod q) × H))
    (hfix : FixesPrefix q τ i.1)
    (hdiag : τ (zmodUnitVec q i) i = (Multiplicative.ofAdd (1 : ZMod q), 1)) :
    ∃ L : List (LocalAutStep (Multiplicative (ZMod q) × H) n),
      L.length ≤ n - 1 ∧
      FixesPrefix q (evalLocalAutList L * τ) i.1 ∧
      (evalLocalAutList L * τ) (zmodUnitVec q i) = zmodUnitVec q i := by
  let M := Multiplicative (ZMod q) × H
  have hexpM : ∀ x : M, x ^ q = 1 := fun ⟨a, h⟩ ↦
    Prod.ext (by change a ^ q = 1; apply Multiplicative.toAdd.injective; simp)
      (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp h)
  have hval1 : (1 : ZMod q).val = 1 := ZMod.val_one'' (by omega)
  let v := τ (zmodUnitVec q i)
  have hv_pre : ∀ r : Fin n, r.1 < i.1 → (v r).1 = 1 := by
    intro r hr
    have hu_pre : ∀ s : Fin n, s.1 < i.1 → (zmodUnitVec q (H := H) i s).1 = 1 := by
      intro s hs
      have hsi : s ≠ i := by omega
      simp [zmodUnitVec, hsi]
    exact hfix.2 (zmodUnitVec q i) hu_pre r hr
  have haux : ∀ (S : Finset (Fin n)), i ∉ S →
      ∃ L : List (LocalAutStep M n),
        L.length ≤ S.card ∧
        FixesPrefix q (evalLocalAutList L) i.1 ∧
        (evalLocalAutList L v) i = (Multiplicative.ofAdd (1 : ZMod q), 1) ∧
        (∀ r ∈ S, (evalLocalAutList L v) r = 1) ∧
        (∀ r ∉ S, (evalLocalAutList L v) r = v r) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨[], by simp, ⟨fun _ _ ↦ rfl, fun _ hx r hr ↦ hx r hr⟩, hdiag,
        fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ ↦ rfl⟩
    | insert a S ha ih =>
      intro hiS
      have hai : a ≠ i := fun h ↦ hiS (h ▸ Finset.mem_insert_self _ _)
      have hiS' : i ∉ S := fun h ↦ hiS (Finset.mem_insert_of_mem h)
      obtain ⟨L₀, hL₀_len, hL₀_fix, hL₀_i, hL₀_in, hL₀_out⟩ := ih hiS'
      let f_a : M →* M :=
        { toFun := fun p ↦ (v a)⁻¹ ^ (Multiplicative.toAdd p.1).val
          map_one' := by simp
          map_mul' := fun x y ↦ by
            change (v a)⁻¹ ^ (Multiplicative.toAdd x.1 + Multiplicative.toAdd y.1).val =
              (v a)⁻¹ ^ (Multiplicative.toAdd x.1).val * (v a)⁻¹ ^ (Multiplicative.toAdd y.1).val
            rw [ZMod.val_add, ← pow_add]
            have hmod : ∀ m : ℕ, (v a)⁻¹ ^ (m % q) = (v a)⁻¹ ^ m := fun m ↦ by
              conv_rhs => rw [← Nat.div_add_mod m q]
              rw [pow_add, pow_mul, hexpM _, one_pow, one_mul]
            exact hmod _ }
      let step : LocalAutStep M n := .twoQudit i a hai.symm (shearAut f_a)
      have hstep_fix : FixesPrefix q (evalLocalAutStep step) i.1 := by
        refine ⟨fun r hr ↦ ?_, fun x hx r hr ↦ ?_⟩
        · funext s
          simp only [step, evalLocalAutStep_twoQudit_apply, shearAut, MulEquiv.coe_mk,
            Equiv.coe_fn_mk]
          have hir : i ≠ r := by omega
          have hfi : f_a (zmodUnitVec q r i) = 1 := by simp [zmodUnitVec, hir]
          by_cases hsa : s = a
          · subst hsa; simp [hfi]
          · by_cases hsi : s = i
            · subst hsi; simp [hsa]
            · simp [hsa, hsi]
        · simp only [step, evalLocalAutStep_twoQudit_apply, shearAut, MulEquiv.coe_mk,
            Equiv.coe_fn_mk]
          by_cases hra : r = a
          · subst hra
            simp only [↓reduceIte]
            have hfa1 : (f_a (x i)).1 = 1 := by
              change MonoidHom.fst (Multiplicative (ZMod q)) H
                ((v r)⁻¹ ^ (Multiplicative.toAdd (x i).1).val) = 1
              rw [map_pow, map_inv]
              change (v r).1⁻¹ ^ (Multiplicative.toAdd (x i).1).val = 1
              rw [hv_pre r hr, inv_one, one_pow]
            change (f_a (x i)).1 * (x r).1 = 1
            rw [hfa1, one_mul, hx r hr]
          · by_cases hri : r = i
            · omega
            · simp [hra, hri, hx r hr]
      refine ⟨step :: L₀, by simp [Finset.card_insert_of_notMem ha]; omega,
        fixesPrefix_comp q hstep_fix hL₀_fix, ?_, ?_, ?_⟩
      · change evalLocalAutStep step (evalLocalAutList L₀ v) i = _
        simp [step, hai.symm, shearAut, hL₀_i]
      · intro r hr
        change evalLocalAutStep step (evalLocalAutList L₀ v) r = 1
        rcases Finset.mem_insert.mp hr with rfl | hrS
        · simp only [step, evalLocalAutStep_twoQudit_apply, ↓reduceIte, shearAut,
            MulEquiv.coe_mk, Equiv.coe_fn_mk, hL₀_i, hL₀_out r ha]
          change (v r)⁻¹ ^ (1 : ZMod q).val * v r = 1
          rw [hval1, pow_one, inv_mul_cancel]
        · have hra : r ≠ a := fun h ↦ ha (h ▸ hrS)
          have hri : r ≠ i := fun h ↦ hiS' (h ▸ hrS)
          simp [step, hra, hri, hL₀_in r hrS]
      · intro r hr
        have hra : r ≠ a := fun h ↦ hr (h ▸ Finset.mem_insert_self _ _)
        have hrS : r ∉ S := fun h ↦ hr (Finset.mem_insert_of_mem h)
        change evalLocalAutStep step (evalLocalAutList L₀ v) r = v r
        simp only [step, evalLocalAutStep_twoQudit_apply, hra, ↓reduceIte, shearAut,
          MulEquiv.coe_mk, Equiv.coe_fn_mk]
        split_ifs with hri
        · subst hri; exact hL₀_out r hrS
        · exact hL₀_out r hrS
  obtain ⟨L, hL_len, hL_fix, hL_i, hL_in, _⟩ :=
    haux (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ)
  have hcard_er : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  refine ⟨L, by omega, fixesPrefix_comp q hL_fix hfix, ?_⟩
  funext r
  change evalLocalAutList L v r = zmodUnitVec q i r
  by_cases hri : r = i
  · subst hri; simpa [zmodUnitVec] using hL_i
  · have hmem : r ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hri, Finset.mem_univ _⟩
    simpa [zmodUnitVec, hri] using hL_in r hmem

/-- Single-coordinate vector placing `x` on wire `r` and `1` elsewhere. -/
private def singleVec {M : Type*} [One M] {n : ℕ} (r : Fin n) (x : M) : Fin n → M :=
  Function.update 1 r x

/-- Step 4+5 (clear row `i`): given `FixesPrefix q τ i.1` and
`τ (zmodUnitVec q i) = zmodUnitVec q i`,
clear the $\mathbb{Z}_q$-coordinate of wire `i` on the complementary subspace using at most `n`
local automorphisms on the right, establishing `FixesPrefix q (τ * evalLocalAutList L) (i.1 + 1)`.
-/
private theorem step45_clear_row {H : Type*} [CommGroup H]
    (q : ℕ) [NeZero q] {n : ℕ} (i : Fin n)
    (τ : (Fin n → Multiplicative (ZMod q) × H) ≃* (Fin n → Multiplicative (ZMod q) × H))
    (hfix : FixesPrefix q τ i.1)
    (hfix_i : τ (zmodUnitVec q i) = zmodUnitVec q i) :
    ∃ L : List (LocalAutStep (Multiplicative (ZMod q) × H) n),
      L.length ≤ n ∧
      FixesPrefix q (τ * evalLocalAutList L) (i.1 + 1) := by
  let M := Multiplicative (ZMod q) × H
  have hsingle_one : ∀ r : Fin n, singleVec r (1 : M) = (1 : Fin n → M) := fun r ↦ by
    funext s; by_cases h : s = r <;> simp [singleVec, h]
  have hsingle_mul : ∀ (r : Fin n) (x y : M),
      singleVec r (x * y) = singleVec r x * singleVec r y := fun r x y ↦ by
    funext s; by_cases h : s = r
    · subst h; simp [singleVec]
    · simp [singleVec, h]
  have hτ_zmod : ∀ a : Multiplicative (ZMod q),
      τ (singleVec i (a, (1 : H))) = singleVec i (a, (1 : H)) := by
    intro a
    have ha : singleVec i (a, (1 : H)) = (zmodUnitVec q i) ^ (Multiplicative.toAdd a).val := by
      funext r
      by_cases hri : r = i
      · subst hri
        simp only [singleVec, zmodUnitVec, Pi.pow_apply, Function.update_self]
        apply Prod.ext
        · change a = (Multiplicative.ofAdd (1 : ZMod q)) ^ (Multiplicative.toAdd a).val
          apply Multiplicative.toAdd.injective; simp [← ofAdd_nsmul]
        · exact (one_pow _).symm
      · simp [singleVec, zmodUnitVec, hri]
    rw [ha, map_pow, hfix_i]
  let ρ_i : H →* Multiplicative (ZMod q) :=
    { toFun := fun h ↦ (τ (singleVec i (1, h)) i).1
      map_one' := by
        change (τ (singleVec i (1 : M)) i).1 = 1
        rw [hsingle_one, map_one]; rfl
      map_mul' := fun h₁ h₂ ↦ by
        have hm : singleVec i ((1 : Multiplicative (ZMod q)), h₁ * h₂) =
            singleVec i (1, h₁) * singleVec i (1, h₂) := by
          rw [← hsingle_mul]; congr 1; exact Prod.ext (one_mul 1).symm rfl
        change (τ (singleVec i (1, h₁ * h₂)) i).1 = _
        rw [hm, map_mul]; rfl }
  let δ : M ≃* M :=
    { toFun := fun p ↦ (p.1 * (ρ_i p.2)⁻¹, p.2)
      invFun := fun p ↦ (p.1 * ρ_i p.2, p.2)
      left_inv := fun ⟨a, h⟩ ↦ by simp
      right_inv := fun ⟨a, h⟩ ↦ by simp
      map_mul' := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ ↦ by
        apply Prod.ext
        · change a₁ * a₂ * (ρ_i (h₁ * h₂))⁻¹ = a₁ * (ρ_i h₁)⁻¹ * (a₂ * (ρ_i h₂)⁻¹)
          rw [map_mul, mul_inv]; ac_rfl
        · rfl }
  let step4 : LocalAutStep M n := .oneQudit i δ
  have hstep4_fix_all : ∀ r : Fin n, r.1 ≤ i.1 →
      evalLocalAutStep step4 (zmodUnitVec q r) = zmodUnitVec q r := by
    intro r _
    funext s
    simp only [step4, evalLocalAutStep_oneQudit_apply, δ, MulEquiv.coe_mk, Equiv.coe_fn_mk]
    by_cases hsi : s = i
    · subst hsi
      by_cases hrs : r = s
      · subst hrs; simp [zmodUnitVec]
      · simp [zmodUnitVec, Ne.symm hrs]; rfl
    · simp [hsi]
  have hstep4_pre : FixesPrefix q (evalLocalAutStep step4) i.1 :=
    ⟨fun r hr ↦ hstep4_fix_all r (by omega), fun x hx r hr ↦ by
      have hri : r ≠ i := by omega
      simp [step4, hri, hx r hr]⟩
  let τ₄ : (Fin n → M) ≃* (Fin n → M) := τ * evalLocalAutStep step4
  have hτ₄_pre : FixesPrefix q τ₄ i.1 := fixesPrefix_comp q hfix hstep4_pre
  have hτ₄_i : τ₄ (zmodUnitVec q i) = zmodUnitVec q i := by
    change τ (evalLocalAutStep step4 (zmodUnitVec q i)) = zmodUnitVec q i
    rw [hstep4_fix_all i le_rfl, hfix_i]
  have hτ₄_wire_i : ∀ h : H, (τ₄ (singleVec i (1, h)) i).1 = 1 := by
    intro h
    change (τ (evalLocalAutStep step4 (singleVec i (1, h))) i).1 = 1
    have hsplit : evalLocalAutStep step4 (singleVec i ((1 : Multiplicative (ZMod q)), h)) =
        singleVec i ((ρ_i h)⁻¹, (1 : H)) * singleVec i (1, h) := by
      funext r
      simp only [step4, evalLocalAutStep_oneQudit_apply, δ, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        singleVec]
      by_cases hri : r = i
      · subst hri; simp
      · simp [hri]
    rw [hsplit, map_mul, hτ_zmod]
    simp only [Pi.mul_apply, Prod.fst_mul, singleVec, Function.update_self]
    exact inv_mul_cancel _
  have hτ₄_zmod : ∀ a : Multiplicative (ZMod q),
      τ₄ (singleVec i (a, (1 : H))) = singleVec i (a, (1 : H)) := by
    intro a
    change τ (evalLocalAutStep step4 (singleVec i (a, (1 : H)))) = _
    have h1 : evalLocalAutStep step4 (singleVec i (a, (1 : H))) = singleVec i (a, (1 : H)) := by
      funext r
      by_cases hri : r = i
      · subst hri; simp [step4, δ, singleVec]
      · simp [step4, hri, singleVec]
    rw [h1, hτ_zmod]
  have haux : ∀ (S : Finset (Fin n)), i ∉ S →
      ∃ L : List (LocalAutStep M n),
        L.length ≤ S.card ∧
        FixesPrefix q (evalLocalAutList L) i.1 ∧
        (evalLocalAutList L) (zmodUnitVec q i) = zmodUnitVec q i ∧
        (∀ h : H, evalLocalAutList L (singleVec i (1, h)) = singleVec i (1, h)) ∧
        (∀ r ∈ S, ∀ x : M, (r.1 < i.1 → x.1 = 1) →
          ((τ₄ * evalLocalAutList L) (singleVec r x) i).1 = 1) ∧
        (∀ r ∉ S, r ≠ i → ∀ x : M,
          evalLocalAutList L (singleVec r x) = singleVec r x) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨[], by simp, ⟨fun _ _ ↦ rfl, fun _ hx r hr ↦ hx r hr⟩, rfl, fun _ ↦ rfl,
        fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ _ _ ↦ rfl⟩
    | insert a S ha ih =>
      intro hiS
      have hai : a ≠ i := fun h ↦ hiS (h ▸ Finset.mem_insert_self _ _)
      have hiS' : i ∉ S := fun h ↦ hiS (Finset.mem_insert_of_mem h)
      obtain ⟨L₀, hL₀_len, hL₀_fix, hL₀_i, hL₀_hi, hL₀_in, hL₀_out⟩ := ih hiS'
      let ρ_a : M →* Multiplicative (ZMod q) :=
        if a.1 < i.1 then
          { toFun := fun p ↦ (τ₄ (singleVec a (1, p.2)) i).1
            map_one' := by
              change (τ₄ (singleVec a (1 : M)) i).1 = 1
              rw [hsingle_one, map_one]; rfl
            map_mul' := fun x y ↦ by
              have hm : singleVec a ((1 : Multiplicative (ZMod q)), x.2 * y.2) =
                  singleVec a (1, x.2) * singleVec a (1, y.2) := by
                rw [← hsingle_mul]; congr 1; exact Prod.ext (one_mul 1).symm rfl
              change (τ₄ (singleVec a (1, x.2 * y.2)) i).1 = _
              rw [hm, map_mul]; rfl }
        else
          { toFun := fun p ↦ (τ₄ (singleVec a p) i).1
            map_one' := by
              change (τ₄ (singleVec a (1 : M)) i).1 = 1
              rw [hsingle_one, map_one]; rfl
            map_mul' := fun x y ↦ by
              change (τ₄ (singleVec a (x * y)) i).1 = _
              rw [hsingle_mul, map_mul]; rfl }
      let f_a : M →* M :=
        { toFun := fun p ↦ ((ρ_a p)⁻¹, (1 : H))
          map_one' := by apply Prod.ext <;> simp
          map_mul' := fun x y ↦ by
            apply Prod.ext
            · change (ρ_a (x * y))⁻¹ = (ρ_a x)⁻¹ * (ρ_a y)⁻¹
              rw [map_mul, mul_inv]
            · exact (one_mul 1).symm }
      let step : LocalAutStep M n := .twoQudit a i hai (shearAut f_a)
      have hstep_fix : FixesPrefix q (evalLocalAutStep step) i.1 := by
        refine ⟨fun r hr ↦ ?_, fun x hx r hr ↦ ?_⟩
        · funext s
          simp only [step, evalLocalAutStep_twoQudit_apply, shearAut, MulEquiv.coe_mk,
            Equiv.coe_fn_mk]
          have hρu : ρ_a (zmodUnitVec q r a) = 1 := by
            by_cases hal : a.1 < i.1
            · simp only [ρ_a, hal, ↓reduceIte, MonoidHom.coe_mk, OneHom.coe_mk]
              have h2 : (zmodUnitVec q (H := H) r a).2 = 1 := by
                by_cases har : a = r
                · subst har; simp [zmodUnitVec]
                · simp [zmodUnitVec, har]
              rw [h2]
              change (τ₄ (singleVec a (1 : M)) i).1 = 1
              rw [hsingle_one, map_one]; rfl
            · have har : a ≠ r := by omega
              simp only [ρ_a, hal, ↓reduceIte, MonoidHom.coe_mk, OneHom.coe_mk, zmodUnitVec,
                Function.update_of_ne har, Pi.one_apply]
              rw [hsingle_one, map_one]; rfl
          by_cases hsi : s = i
          · subst hsi
            have hfa : f_a (zmodUnitVec q r a) = 1 := by
              apply Prod.ext <;> simp [f_a, hρu]
            simp [hfa]
          · by_cases hsa : s = a
            · subst hsa; simp [hsi]
            · simp [hsi, hsa]
        · have hri : r ≠ i := by omega
          simp only [step, evalLocalAutStep_twoQudit_apply, hri, ↓reduceIte, shearAut,
            MulEquiv.coe_mk, Equiv.coe_fn_mk]
          split_ifs with hra
          · subst hra; exact hx r hr
          · exact hx r hr
      have hstep_u_i : evalLocalAutStep step (zmodUnitVec q i) = zmodUnitVec q i := by
        funext s
        simp only [step, evalLocalAutStep_twoQudit_apply, shearAut, MulEquiv.coe_mk,
          Equiv.coe_fn_mk, zmodUnitVec]
        have hu_a : Function.update (1 : Fin n → M) i
            (Multiplicative.ofAdd (1 : ZMod q), (1 : H)) a = 1 := by simp [hai]
        rw [hu_a, map_one, one_mul]
        split_ifs with hsi hsa
        · subst hsi; rfl
        · subst hsa; exact hu_a.symm
        · rfl
      have hstep_other : ∀ r : Fin n, r ≠ a → ∀ x : M,
          evalLocalAutStep step (singleVec r x) = singleVec r x := by
        intro r hra x
        funext s
        simp only [step, evalLocalAutStep_twoQudit_apply, shearAut, MulEquiv.coe_mk,
          Equiv.coe_fn_mk, singleVec]
        have hxa : Function.update (1 : Fin n → M) r x a = 1 := by simp [hra.symm]
        rw [hxa, map_one, one_mul]
        split_ifs with hsi hsa
        · subst hsi; rfl
        · subst hsa; exact hxa.symm
        · rfl
      refine ⟨L₀ ++ [step], by simp [Finset.card_insert_of_notMem ha]; omega,
        by rw [evalLocalAutList_append, evalLocalAutList_cons, evalLocalAutList_nil, mul_one]
           exact fixesPrefix_comp q hL₀_fix hstep_fix, ?_, ?_, ?_, ?_⟩
      · rw [evalLocalAutList_append, evalLocalAutList_cons, evalLocalAutList_nil, mul_one]
        change evalLocalAutList L₀ (evalLocalAutStep step (zmodUnitVec q i)) = zmodUnitVec q i
        rw [hstep_u_i, hL₀_i]
      · intro h
        rw [evalLocalAutList_append, evalLocalAutList_cons, evalLocalAutList_nil, mul_one]
        change evalLocalAutList L₀ (evalLocalAutStep step (singleVec i (1, h))) = _
        rw [hstep_other i hai.symm, hL₀_hi h]
      · intro r hr x hx
        rw [evalLocalAutList_append, evalLocalAutList_cons, evalLocalAutList_nil, mul_one]
        rcases Finset.mem_insert.mp hr with rfl | hrS
        · change (τ₄ (evalLocalAutList L₀ (evalLocalAutStep step (singleVec r x))) i).1 = 1
          have hstep_r : evalLocalAutStep step (singleVec r x) =
              singleVec i ((ρ_a x)⁻¹, (1 : H)) * singleVec r x := by
            funext s
            simp only [step, evalLocalAutStep_twoQudit_apply, shearAut, MulEquiv.coe_mk,
              Equiv.coe_fn_mk, f_a, MonoidHom.coe_mk, OneHom.coe_mk, singleVec]
            by_cases hsi : s = i
            · subst hsi; simp [hai.symm]
            · by_cases hsr : s = r
              · subst hsr; simp [hsi]
              · simp [hsi, hsr]
          have hL₀_z : evalLocalAutList L₀ (singleVec i ((ρ_a x)⁻¹, (1 : H))) =
              singleVec i ((ρ_a x)⁻¹, (1 : H)) := by
            have ha' : singleVec i ((ρ_a x)⁻¹, (1 : H)) =
                (zmodUnitVec q i) ^ (Multiplicative.toAdd (ρ_a x)⁻¹).val := by
              funext s
              by_cases hsi : s = i
              · subst hsi
                simp only [singleVec, zmodUnitVec, Pi.pow_apply, Function.update_self]
                apply Prod.ext
                · change (ρ_a x)⁻¹ =
                    (Multiplicative.ofAdd (1 : ZMod q)) ^ (Multiplicative.toAdd (ρ_a x)⁻¹).val
                  apply Multiplicative.toAdd.injective; simp [← ofAdd_nsmul]
                · exact (one_pow _).symm
              · simp [singleVec, zmodUnitVec, hsi]
            rw [ha', map_pow, hL₀_i]
          rw [hstep_r, map_mul, hL₀_z, hL₀_out r ha hai, map_mul, hτ₄_zmod]
          have hmul_fst : ((singleVec i ((ρ_a x)⁻¹, (1 : H)) * τ₄ (singleVec r x)) i).1 =
              (ρ_a x)⁻¹ * (τ₄ (singleVec r x) i).1 := by
            simp only [Pi.mul_apply, Prod.fst_mul, singleVec, Function.update_self]
          rw [hmul_fst]
          have hρ_eq : ρ_a x = (τ₄ (singleVec r x) i).1 := by
            by_cases hrl : r.1 < i.1
            · simp only [ρ_a, hrl, ↓reduceIte, MonoidHom.coe_mk, OneHom.coe_mk]
              have hx1 : (1, x.2) = x := Prod.ext (hx hrl).symm rfl
              rw [hx1]
            · simp [ρ_a, hrl]
          rw [hρ_eq, inv_mul_cancel]
        · have hra : r ≠ a := fun h ↦ ha (h ▸ hrS)
          change (τ₄ (evalLocalAutList L₀ (evalLocalAutStep step (singleVec r x))) i).1 = 1
          rw [hstep_other r hra]
          exact hL₀_in r hrS x hx
      · intro r hr hri x
        have hra : r ≠ a := fun h ↦ hr (h ▸ Finset.mem_insert_self _ _)
        have hrS : r ∉ S := fun h ↦ hr (Finset.mem_insert_of_mem h)
        rw [evalLocalAutList_append, evalLocalAutList_cons, evalLocalAutList_nil, mul_one]
        change evalLocalAutList L₀ (evalLocalAutStep step (singleVec r x)) = _
        rw [hstep_other r hra, hL₀_out r hrS hri]
  obtain ⟨L₅, hL₅_len, hL₅_fix, hL₅_i, hL₅_hi, hL₅_in, _⟩ :=
    haux (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ)
  have hcard_er : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  refine ⟨step4 :: L₅, by simp; omega, ?_⟩
  rw [evalLocalAutList_cons, ← mul_assoc]
  change FixesPrefix q (τ₄ * evalLocalAutList L₅) (i.1 + 1)
  have hpre_i : FixesPrefix q (τ₄ * evalLocalAutList L₅) i.1 :=
    fixesPrefix_comp q hτ₄_pre hL₅_fix
  refine ⟨fun r hr ↦ ?_, fun x hx r hr ↦ ?_⟩
  · by_cases hlt : r.1 < i.1
    · exact hpre_i.1 r hlt
    · have hri : r = i := Fin.ext (by omega)
      subst hri
      change τ₄ (evalLocalAutList L₅ (zmodUnitVec q r)) = zmodUnitVec q r
      rw [hL₅_i, hτ₄_i]
  · by_cases hlt : r.1 < i.1
    · exact hpre_i.2 x (fun s hs ↦ hx s (by omega)) r hlt
    · have hri : r = i := Fin.ext (by omega)
      subst hri
      have hx_prod : x = ∏ j : Fin n, singleVec j (x j) := by
        funext s
        rw [Finset.prod_apply, Finset.prod_eq_single s]
        · simp [singleVec]
        · intro j _ hjs; simp [singleVec, Ne.symm hjs]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [hx_prod, map_prod, Finset.prod_apply]
      change MonoidHom.fst (Multiplicative (ZMod q)) H
        (∏ j : Fin n, (τ₄ * evalLocalAutList L₅) (singleVec j (x j)) r) = 1
      rw [map_prod]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      by_cases hjr : j = r
      · subst hjr
        have hxj : x j = (1, (x j).2) := Prod.ext (hx j (by omega)) rfl
        rw [hxj]
        change (τ₄ (evalLocalAutList L₅ (singleVec j (1, (x j).2))) j).1 = 1
        rw [hL₅_hi (x j).2, hτ₄_wire_i (x j).2]
      · have hmem : j ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hjr, Finset.mem_univ _⟩
        exact hL₅_in j hmem (x j) (fun hlt' ↦ hx j (by omega))

/-- Full reduction on $M^n = (\mathbb{Z}_q \times H)^n$: eliminate all $n$ copies of $\mathbb{Z}_q$
using at most $2 n^2$ local steps on the left and $n^2$ local steps on the right, leaving an
automorphism of $H^n$. -/
private theorem reduce_zmod_factor {H : Type*} [CommGroup H] [Finite H]
    (q : ℕ) [NeZero q] (hq : 1 < q) (hexp : Monoid.exponent H ∣ q) (n : ℕ)
    (τ : (Fin n → Multiplicative (ZMod q) × H) ≃* (Fin n → Multiplicative (ZMod q) × H)) :
    ∃ (L_left L_right : List (LocalAutStep (Multiplicative (ZMod q) × H) n))
      (σ : (Fin n → H) ≃* (Fin n → H)),
      L_left.length ≤ 2 * n * n ∧
      L_right.length ≤ n * n ∧
      ∀ x : Fin n → Multiplicative (ZMod q) × H,
        (evalLocalAutList L_left * τ * evalLocalAutList L_right) x =
          fun j ↦ ((x j).1, σ (fun r ↦ (x r).2) j) := by
  let M := Multiplicative (ZMod q) × H
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ (L_l L_r : List (LocalAutStep M n)),
        L_l.length ≤ 2 * k * n ∧
        L_r.length ≤ k * n ∧
        FixesPrefix q (evalLocalAutList L_l * τ * evalLocalAutList L_r) k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], [], by simp, by simp, ?_⟩
      exact ⟨fun r hr ↦ absurd hr (Nat.not_lt_zero _), fun _ _ r hr ↦ absurd hr (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨L_l, L_r, hLl_len, hLr_len, hfix⟩ := ih (by omega)
      let i : Fin n := ⟨k, hk⟩
      let τ₀ := evalLocalAutList L_l * τ * evalLocalAutList L_r
      obtain ⟨L₁, hL₁_len, hfix₁, hord₁⟩ := step1_fold_order q hq i τ₀ hfix
      let τ₁ := evalLocalAutList L₁ * τ₀
      obtain ⟨γ, hγ⟩ :=
        exists_aut_map_maximal_order q (by omega) hexp (τ₁ (zmodUnitVec q i) i) hord₁
      let step₂ : LocalAutStep M n := .oneQudit i γ
      have hstep₂_fix : FixesPrefix q (evalLocalAutStep step₂) i.1 := by
        refine ⟨fun r hr ↦ ?_, fun x hx r hr ↦ ?_⟩
        · funext s
          have hri : r ≠ i := by omega
          simp only [step₂, evalLocalAutStep_oneQudit_apply]
          by_cases hsi : s = i
          · subst hsi; simp [zmodUnitVec, hri.symm]
          · simp [hsi]
        · have hri : r ≠ i := by omega
          simp [step₂, hri, hx r hr]
      let τ₂ := evalLocalAutStep step₂ * τ₁
      have hfix₂ : FixesPrefix q τ₂ i.1 := fixesPrefix_comp q hstep₂_fix hfix₁
      have hdiag₂ : τ₂ (zmodUnitVec q i) i = (Multiplicative.ofAdd (1 : ZMod q), 1) := by
        change evalLocalAutStep step₂ (τ₁ (zmodUnitVec q i)) i = _
        simp [step₂, hγ]
      obtain ⟨L₃, hL₃_len, hfix₃, hu₃⟩ := step3_clear_column q hq hexp i τ₂ hfix₂ hdiag₂
      let τ₃ := evalLocalAutList L₃ * τ₂
      obtain ⟨L₄₅, hL₄₅_len, hfix₄₅⟩ := step45_clear_row q i τ₃ hfix₃ hu₃
      refine ⟨L₃ ++ [step₂] ++ L₁ ++ L_l, L_r ++ L₄₅, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        have hstep_len : L₃.length + 1 + L₁.length ≤ 2 * n := by omega
        nlinarith
      · simp only [List.length_append]
        nlinarith
      · have heq : evalLocalAutList (L₃ ++ [step₂] ++ L₁ ++ L_l) * τ *
            evalLocalAutList (L_r ++ L₄₅) = τ₃ * evalLocalAutList L₄₅ := by
          simp only [τ₃, τ₂, τ₁, τ₀, evalLocalAutList_append, evalLocalAutList_cons,
            evalLocalAutList_nil, mul_one, mul_assoc]
        rw [heq]
        exact hfix₄₅
  obtain ⟨L_l, L_r, hLl_len, hLr_len, hfix_all⟩ := hind n le_rfl
  let ψ := evalLocalAutList L_l * τ * evalLocalAutList L_r
  have hψ_zmod : ∀ (a : Fin n → Multiplicative (ZMod q)),
      ψ (fun r ↦ (a r, 1)) = fun r ↦ (a r, 1) := by
    intro a
    have ha_prod : (fun r : Fin n ↦ (a r, (1 : H))) =
        ∏ r : Fin n, (zmodUnitVec q r) ^ (Multiplicative.toAdd (a r)).val := by
      funext s
      rw [Finset.prod_apply, Finset.prod_eq_single s]
      · simp only [zmodUnitVec, Pi.pow_apply, Function.update_self]
        apply Prod.ext
        · change a s = (Multiplicative.ofAdd (1 : ZMod q)) ^ (Multiplicative.toAdd (a s)).val
          apply Multiplicative.toAdd.injective; simp [← ofAdd_nsmul]
        · exact (one_pow _).symm
      · intro r _ hrs; simp [zmodUnitVec, Ne.symm hrs]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [ha_prod, map_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [map_pow, hfix_all.1 r r.2]
  have hψ_inv_pre : ∀ x : Fin n → M, (∀ r : Fin n, (x r).1 = 1) →
      ∀ r : Fin n, (ψ.symm x r).1 = 1 := by
    intro x hx r
    have hsplit : ψ.symm x = (fun s ↦ ((ψ.symm x s).1, (1 : H))) *
        (fun s ↦ ((1 : Multiplicative (ZMod q)), (ψ.symm x s).2)) := by
      funext s; exact Prod.ext (mul_one _).symm (one_mul _).symm
    have happly := congrArg ψ hsplit
    rw [MulEquiv.apply_symm_apply, map_mul, hψ_zmod] at happly
    have hr := congrArg (fun f : Fin n → M ↦ (f r).1) happly
    have h2 : (ψ (fun s ↦ (1, (ψ.symm x s).2)) r).1 = 1 :=
      hfix_all.2 _ (fun _ _ ↦ rfl) r r.2
    simp only [Pi.mul_apply, Prod.fst_mul, h2, mul_one, hx r] at hr
    exact hr.symm
  let σ : (Fin n → H) ≃* (Fin n → H) :=
    { toFun := fun y r ↦ (ψ (fun s ↦ (1, y s)) r).2
      invFun := fun y r ↦ (ψ.symm (fun s ↦ (1, y s)) r).2
      left_inv := fun y ↦ by
        funext r
        dsimp only
        have h1 : (fun s ↦ ((1 : Multiplicative (ZMod q)), (ψ (fun t ↦ (1, y t)) s).2)) =
            ψ (fun t ↦ (1, y t)) := by
          funext s
          exact Prod.ext (hfix_all.2 _ (fun _ _ ↦ rfl) s s.2).symm rfl
        rw [h1, MulEquiv.symm_apply_apply]
      right_inv := fun y ↦ by
        funext r
        dsimp only
        have h1 : (fun s ↦ ((1 : Multiplicative (ZMod q)), (ψ.symm (fun t ↦ (1, y t)) s).2)) =
            ψ.symm (fun t ↦ (1, y t)) := by
          funext s
          exact Prod.ext (hψ_inv_pre _ (fun _ ↦ rfl) s).symm rfl
        rw [h1, MulEquiv.apply_symm_apply]
      map_mul' := fun y₁ y₂ ↦ by
        funext r
        dsimp only [Pi.mul_apply]
        have hm : (fun s ↦ ((1 : Multiplicative (ZMod q)), y₁ s * y₂ s)) =
            (fun s ↦ (1, y₁ s)) * (fun s ↦ (1, y₂ s)) := by
          funext s; exact Prod.ext (one_mul 1).symm rfl
        rw [hm, map_mul]; rfl }
  refine ⟨L_l, L_r, σ, hLl_len, hLr_len, fun x ↦ ?_⟩
  have hsplit : x = (fun s ↦ ((x s).1, (1 : H))) * (fun s ↦ (1, (x s).2)) := by
    funext s; exact Prod.ext (mul_one _).symm (one_mul _).symm
  have hψx : ψ x = (fun s ↦ ((x s).1, (1 : H))) * ψ (fun s ↦ (1, (x s).2)) := by
    conv_lhs => rw [hsplit]
    rw [map_mul, hψ_zmod]
  funext r
  apply Prod.ext
  · change (ψ x r).1 = (x r).1
    have h1 := congrArg (fun f : Fin n → M ↦ (f r).1) hψx
    have h2 : (ψ (fun s ↦ (1, (x s).2)) r).1 = 1 := hfix_all.2 _ (fun _ _ ↦ rfl) r r.2
    simpa [h2] using h1
  · change (ψ x r).2 = (ψ (fun s ↦ (1, (x s).2)) r).2
    have h1 := congrArg (fun f : Fin n → M ↦ (f r).2) hψx
    simpa using h1

/-! ### Main automorphism decomposition theorem -/

/-- Strong-induction worker for `aut_decompose_local`. -/
private theorem aut_decompose_local_aux :
    ∀ (m : ℕ) (G : Type*) [CommGroup G] [Fintype G], Fintype.card G = m →
      ∀ (n : ℕ) (τ : (Fin n → G) ≃* (Fin n → G)),
        ∃ L : List (LocalAutStep G n),
          L.length ≤ 3 * Nat.log 2 (Fintype.card G) * n ^ 2 ∧
          evalLocalAutList L = τ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G _ _ hcard n τ
    by_cases htriv : m ≤ 1
    · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ htriv)
      refine ⟨[], by simp, ?_⟩
      apply MulEquiv.ext; intro x; ext r
      exact Subsingleton.elim _ _
    · have hexp_gt : 1 < Monoid.exponent G := by
        by_contra hle
        have h1 : Monoid.exponent G = 1 :=
          le_antisymm (not_lt.mp hle) (Nat.pos_of_ne_zero
            (Monoid.ExponentExists.of_finite (G := G)).exponent_ne_zero)
        have : Subsingleton G := ⟨fun a b ↦ by
          have ha : a = 1 := by simpa [h1] using Monoid.pow_exponent_eq_one a
          have hb : b = 1 := by simpa [h1] using Monoid.pow_exponent_eq_one b
          rw [ha, hb]⟩
        have := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton G)
        omega
      obtain ⟨s, hs⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := G))
      obtain ⟨H, eG, _, _⟩ := split_maximal_order_element s hs
      classical
      set q₀ := orderOf s
      have hq₀_gt : 1 < q₀ := by rw [← hs] at hexp_gt; exact hexp_gt
      have : NeZero q₀ := ⟨by omega⟩
      have hexpH : Monoid.exponent H ∣ q₀ := by
        change Monoid.exponent H ∣ orderOf s
        have hord_s : orderOf s = Monoid.exponent G := hs
        rw [hord_s]
        exact Monoid.exponent_dvd_of_monoidHom H.subtype Subtype.val_injective
      have hcard_eq : Fintype.card G = q₀ * Fintype.card H := by
        rw [Fintype.card_congr eG.toEquiv, Fintype.card_prod]; simp [ZMod.card, q₀]
      have hH_pos : 0 < Fintype.card H := Fintype.card_pos
      have hH_lt : Fintype.card H < m := by
        rw [← hcard, hcard_eq]; exact lt_mul_of_one_lt_left hH_pos hq₀_gt
      have hlog_step : Nat.log 2 (Fintype.card H) + 1 ≤ Nat.log 2 (Fintype.card G) := by
        have hge : 2 * Fintype.card H ≤ Fintype.card G := by
          rw [hcard_eq]; exact Nat.mul_le_mul_right _ hq₀_gt
        have h1 : Nat.log 2 (Fintype.card H) + 1 = Nat.log 2 (2 * Fintype.card H) := by
          rw [mul_comm 2, Nat.log_mul_base (by norm_num) hH_pos.ne']
        exact h1 ▸ Nat.log_mono_right hge
      let M := Multiplicative (ZMod q₀) × H
      let ePi : (Fin n → G) ≃* (Fin n → M) := MulEquiv.piCongrRight (fun _ ↦ eG)
      let τM : (Fin n → M) ≃* (Fin n → M) := ePi.symm.trans (τ.trans ePi)
      obtain ⟨L_l, L_r, σ, hLl_len, hLr_len, hred⟩ := reduce_zmod_factor q₀ hq₀_gt hexpH n τM
      obtain ⟨L_H, hLH_len, hLH_eq⟩ := ih (Fintype.card H) hH_lt H rfl n σ
      let L_M : List (LocalAutStep M n) :=
        (L_l.reverse.map invLocalAutStep) ++ (L_H.map liftRightLocalAutStep) ++
          (L_r.reverse.map invLocalAutStep)
      refine ⟨L_M.map (transportLocalAutStep eG), ?_, ?_⟩
      · simp only [L_M, List.length_map, List.length_append, List.length_reverse]
        have hsq : n * n = n ^ 2 := (sq n).symm
        nlinarith
      · have hLM_eq : evalLocalAutList L_M = τM := by
          simp only [L_M, evalLocalAutList_append, evalLocalAutList_inv]
          have hlift : evalLocalAutList (L_H.map liftRightLocalAutStep) =
              evalLocalAutList L_l * τM * evalLocalAutList L_r := by
            apply MulEquiv.ext; intro x; funext r
            rw [evalLocalAutList_liftRight, hLH_eq, hred]
          rw [hlift]
          group
        apply MulEquiv.ext; intro x; ext r
        rw [evalLocalAutList_transport, hLM_eq]
        change eG.symm (eG (τ (fun i ↦ eG.symm (eG (x i))) r)) = τ x r
        have hx : (fun i ↦ eG.symm (eG (x i))) = x := by ext i; simp
        rw [hx, MulEquiv.symm_apply_apply]

/-- Every automorphism $\tau \in \mathrm{Aut}(G^n)$ of an $n$-fold product of a finite abelian
group $G$ decomposes into at most $3 \lfloor \log_2 |G| \rfloor \cdot n^2$ one-qudit and
two-qudit automorphisms. -/
public theorem aut_decompose_local {G : Type*} [CommGroup G] [Fintype G] (n : ℕ)
    (τ : (Fin n → G) ≃* (Fin n → G)) :
    ∃ L : List (LocalAutStep G n),
      L.length ≤ 3 * Nat.log 2 (Fintype.card G) * n ^ 2 ∧
      evalLocalAutList L = τ :=
  aut_decompose_local_aux (Fintype.card G) G rfl n τ

end Papers.arxiv_2402_13994
