module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17505.Circuits
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime Circuits, Cyclic Equivalence Classes, and Divisor Sum Formula

This module formalizes Definition 2.1 (`Definition \ref{defofnbws}`, prime circuits),
Definition 2.2 (`Definition \ref{primecircuitequi}`, cyclic equivalence), unique prime power
factorization, Lemma 2.2 (`Lemma \ref{primecir}`, eq. `\eqref{lpcr}`), and the Möbius inversion
formula (`main.tex:197–204`, eq. `\eqref{primeandcr}`) of Gong, Li, and Liu (*Discrete trace
formulas and holomorphic functional calculus for the adjacency matrix of regular graphs*,
`arXiv:2406.17505v3`) on `TauCeti.SerreGraph` under standard Lean axioms:

- Circuit powers (`circuitPow`), length casts (`circuitCast`), and primality (`IsPrimeCircuit`).
- Cyclic rotation of circuits (`rotateCircuit`) and rotation invariance of primality
  (`isPrimeCircuit_rotateCircuit_iff`).
- Unique prime power factorization of circuits (`existsUnique_primeCircuit_pow`).
- Cyclic equivalence classes (`PrimeCircuit`, `CircuitEquiv`, `PrimeCircuitClass`), orbit length
  `classLength` ($\ell_\gamma$), and the divisor sum formula
  `circuitCount_eq_sum_primeCircuitClass`.
- Prime circuit class count `primeCircuitClassCount` ($\pi_G(r)$), divisor grouping identity
  `circuitCount_eq_sum_divisors_mul_primeCircuitClassCount`, corrected Möbius inversion formulas
  `mul_primeCircuitClassCount_eq_sum_moebius_mul_circuitCount` and
  `primeCircuitClassCount_eq_inv_mul_sum_moebius_mul_circuitCount`, and a counterexample
  `primeandcr_printed_c_r_false` refuting the literal printed `$c_r(G)$` typo in
  `\eqref{primeandcr}`.
-/

public section

namespace Papers.arxiv_2406_17505

open TauCeti TauCeti.SerreGraph
open scoped BigOperators

section PrimeCircuits

private theorem isCircuitList_flatten_replicate {Γ : SerreGraph} {L : List Γ.E}
    (hL : IsCircuitList Γ L) {k : ℕ} (hk : 1 ≤ k) :
    IsCircuitList Γ (List.flatten (List.replicate k L)) := by
  have hhead_rep : ∀ m : ℕ, 1 ≤ m →
      (List.flatten (List.replicate m L)).head? = L.head? := by
    intro m hm
    cases m with
    | zero => omega
    | succ m => simp [List.replicate_succ, List.head?_append_of_ne_nil _ hL.1.1]
  have hlast_rep : ∀ m : ℕ, 1 ≤ m →
      (List.flatten (List.replicate m L)).getLast? = L.getLast? := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ihm =>
      have hne_m : List.flatten (List.replicate m L) ≠ [] := by
        intro hnil
        rw [hnil, List.getLast?_nil, eq_comm, List.getLast?_eq_none_iff] at ihm
        exact hL.1.1 ihm
      rw [List.replicate_succ, List.flatten_cons, List.getLast?_append_of_ne_nil _ hne_m, ihm]
  induction k, hk using Nat.le_induction with
  | base => simpa using hL
  | succ k hk ih =>
    rw [List.replicate_succ, List.flatten_cons]
    have hne_rep : List.flatten (List.replicate k L) ≠ [] := ih.1.1
    refine ⟨⟨List.append_ne_nil_of_left_ne_nil hL.1.1 _, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_append]
      refine ⟨hL.1.2.1, ih.1.2.1, fun x hx y hy => ?_⟩
      rw [hhead_rep k hk] at hy
      exact ⟨hL.1.2.2 y hy x hx, hL.2 y hy x hx⟩
    · intro x hx y hy
      rw [List.head?_append_of_ne_nil _ hL.1.1] at hx
      rw [List.getLast?_append_of_ne_nil _ hne_rep, hlast_rep k hk] at hy
      exact hL.1.2.2 x hx y hy
    · intro x hx y hy
      rw [List.head?_append_of_ne_nil _ hL.1.1] at hx
      rw [List.getLast?_append_of_ne_nil _ hne_rep, hlast_rep k hk] at hy
      exact hL.2 x hx y hy

/-- The `k`-fold concatenation $\gamma^k$ (`k ≥ 1`) of a circuit $\gamma$ of length `r`. -/
noncomputable def circuitPow {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r)
    (k : ℕ) (hk : 1 ≤ k) : Circuit Γ (k * r) :=
  circuitOfDarts (List.flatten (List.replicate k (circuitDarts γ)))
    (by simp [length_circuitDarts])
    (isCircuitList_flatten_replicate (isCircuitList_circuitDarts γ) hk)

/-- The dart list of a `k`-fold circuit power `γ^k` is the `k`-fold concatenation of `γ`'s darts. -/
@[simp] theorem circuitDarts_circuitPow {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r)
    (k : ℕ) (hk : 1 ≤ k) :
    circuitDarts (circuitPow γ k hk) = List.flatten (List.replicate k (circuitDarts γ)) :=
  circuitDarts_circuitOfDarts _ _ _

/-- Length-cast of a circuit along an equality `r₁ = r₂`. -/
@[expose] noncomputable def circuitCast {Γ : SerreGraph} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (γ : Circuit Γ r₁) : Circuit Γ r₂ :=
  h ▸ γ

private theorem circuitDarts_circuitCast {Γ : SerreGraph} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (γ : Circuit Γ r₁) : circuitDarts (circuitCast h γ) = circuitDarts γ := by
  subst h; rfl

/-- A circuit `γ` is prime if it is not a proper power `γ₀ ^ k` (`k ≥ 2`) of another circuit. -/
@[expose] def IsPrimeCircuit {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) : Prop :=
  ∀ (d : ℕ) (γ₀ : Circuit Γ d) (k : ℕ) (hk : 1 ≤ k) (hdr : k * d = r),
    circuitCast hdr (circuitPow γ₀ k hk) = γ → k = 1

private theorem isCircuitList_rotate {Γ : SerreGraph} {L : List Γ.E}
    (hL : IsCircuitList Γ L) (m : ℕ) : IsCircuitList Γ (L.rotate m) := by
  have hmod : L.rotate m = L.drop (m % L.length) ++ L.take (m % L.length) :=
    List.rotate_eq_drop_append_take_mod
  rw [hmod]
  set k := m % L.length
  have hk_lt : k < L.length := Nat.mod_lt m (List.length_pos_of_ne_nil hL.1.1)
  have hk_le : k ≤ L.length := Nat.le_of_lt hk_lt
  have hsplit : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · simp [hk0, hL]
  · have htake_ne : L.take k ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_take_of_le hk_le]; exact hk_pos)
    have hdrop_ne : L.drop k ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
    have hch := hL.1.2.1
    rw [hsplit, List.isChain_append] at hch
    have hhead_L : L.head? = (L.take k).head? := by
      conv_lhs => rw [hsplit, List.head?_append_of_ne_nil _ htake_ne]
    have hlast_L : L.getLast? = (L.drop k).getLast? := by
      conv_lhs => rw [hsplit, List.getLast?_append_of_ne_nil _ hdrop_ne]
    refine ⟨⟨List.append_ne_nil_of_left_ne_nil hdrop_ne _, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_append]
      refine ⟨hch.2.1, hch.1, fun x hx y hy => ?_⟩
      rw [← hlast_L] at hx; rw [← hhead_L] at hy
      exact ⟨hL.1.2.2 y hy x hx, hL.2 y hy x hx⟩
    · intro x hx y hy
      rw [List.head?_append_of_ne_nil _ hdrop_ne] at hx
      rw [List.getLast?_append_of_ne_nil _ htake_ne] at hy
      exact (hch.2.2 y hy x hx).1
    · intro x hx y hy
      rw [List.head?_append_of_ne_nil _ hdrop_ne] at hx
      rw [List.getLast?_append_of_ne_nil _ htake_ne] at hy
      exact (hch.2.2 y hy x hx).2

/-- Cyclic rotation of a circuit by `m` steps (`rot_m(γ)`). -/
noncomputable def rotateCircuit {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) (m : ℕ) :
    Circuit Γ r :=
  circuitOfDarts ((circuitDarts γ).rotate m)
    (by rw [List.length_rotate, length_circuitDarts])
    (isCircuitList_rotate (isCircuitList_circuitDarts γ) m)

/-- The dart sequence of `rotateCircuit γ m` is `(circuitDarts γ).rotate m`. -/
@[simp] theorem circuitDarts_rotateCircuit {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) (m : ℕ) :
    circuitDarts (rotateCircuit γ m) = (circuitDarts γ).rotate m :=
  circuitDarts_circuitOfDarts _ _ _

/-- Rotating a circuit by `0` steps returns the circuit unchanged. -/
@[simp] theorem rotateCircuit_zero {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) :
    rotateCircuit γ 0 = γ :=
  Circuit.ext_darts (by simp)

/-- Iterated cyclic rotations add: `rotateCircuit (rotateCircuit γ m) n = rotateCircuit γ (m + n)`.
-/
@[simp] theorem rotateCircuit_rotateCircuit {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r)
    (m n : ℕ) :
    rotateCircuit (rotateCircuit γ m) n = rotateCircuit γ (m + n) :=
  Circuit.ext_darts (by simp [List.rotate_rotate])

/-- Rotating a length-`r` circuit by `r` steps returns the circuit unchanged. -/
@[simp] theorem rotateCircuit_length {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) :
    rotateCircuit γ r = γ := by
  apply Circuit.ext_darts
  rw [circuitDarts_rotateCircuit]
  conv_lhs => arg 2; rw [← length_circuitDarts γ]
  exact List.rotate_length _

private theorem list_rotate_add_sub_mod {α : Type*} (L : List α) (m : ℕ) :
    (L.rotate m).rotate (L.length - m % L.length) = L := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · obtain rfl := List.length_eq_zero_iff.mp h0; simp
  · rw [List.rotate_rotate, ← List.rotate_mod]
    have hlt := Nat.mod_lt m hpos
    have hdiv : L.length * (m / L.length) + m % L.length = m := Nat.div_add_mod m L.length
    have hsum : m + (L.length - m % L.length) = L.length * (m / L.length + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hsum, Nat.mul_mod_right, List.rotate_zero]

/-- Complement rotation `r - m % r` inverts `rotateCircuit γ m`. -/
theorem rotateCircuit_add_sub_mod {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) (m : ℕ) :
    rotateCircuit (rotateCircuit γ m) (r - m % r) = γ := by
  apply Circuit.ext_darts
  rw [circuitDarts_rotateCircuit, circuitDarts_rotateCircuit]
  conv_lhs => arg 2; rw [← length_circuitDarts γ]
  exact list_rotate_add_sub_mod (circuitDarts γ) m

/-- Primality of a circuit is invariant under cyclic rotation. -/
theorem isPrimeCircuit_rotateCircuit_iff {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) (m : ℕ) :
    IsPrimeCircuit (rotateCircuit γ m) ↔ IsPrimeCircuit γ := by
  suffices h : ∀ {r : ℕ} (γ : Circuit Γ r) (m : ℕ),
      IsPrimeCircuit γ → IsPrimeCircuit (rotateCircuit γ m) from
    ⟨fun hm => rotateCircuit_add_sub_mod γ m ▸ h (rotateCircuit γ m) (r - m % r) hm, h γ m⟩
  intro r γ m hγ d γ₀ k hk hdr hpow
  apply hγ d (rotateCircuit γ₀ (d - m % d)) k hk hdr
  apply Circuit.ext_darts
  have hpow' : List.flatten (List.replicate k (circuitDarts γ₀)) = (circuitDarts γ).rotate m := by
    have h1 := (circuitDarts_circuitCast hdr (circuitPow γ₀ k hk)).symm.trans
      (congrArg circuitDarts hpow)
    rwa [circuitDarts_circuitPow, circuitDarts_rotateCircuit] at h1
  rw [circuitDarts_circuitCast, circuitDarts_circuitPow]
  have hrot_one : ∀ (L : List Γ.E),
      (List.flatten (List.replicate k L)).rotate 1 =
        List.flatten (List.replicate k (L.rotate 1)) := by
    intro L
    cases k with
    | zero => omega
    | succ k =>
      rcases L with _ | ⟨a, as⟩
      · simp
      · simp only [List.replicate_succ, List.flatten_cons, List.cons_append,
          List.rotate_cons_succ, List.append_assoc]
        clear hk hdr hpow hpow'
        induction k with
        | zero => simp
        | succ k ihk =>
          simp only [List.replicate_succ, List.flatten_cons, List.rotate_zero,
            List.append_assoc] at ihk ⊢
          exact congrArg (fun l => as ++ ([a] ++ l)) ihk
  have hrot_pow : ∀ (L : List Γ.E) (n : ℕ),
      (List.flatten (List.replicate k L)).rotate n =
        List.flatten (List.replicate k (L.rotate n)) := by
    intro L n
    induction n with
    | zero => simp
    | succ n ihn => rw [← List.rotate_rotate, ihn, hrot_one, List.rotate_rotate]
  have hrot_back : ((circuitDarts γ).rotate m).rotate (r - m % r) = circuitDarts γ := by
    conv_lhs => arg 2; rw [← length_circuitDarts γ]
    exact list_rotate_add_sub_mod (circuitDarts γ) m
  have hrot_d : ((circuitDarts γ₀).rotate (d - m % d)).rotate m = circuitDarts γ₀ := by
    rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate]
    conv_lhs => arg 2; rw [← length_circuitDarts γ₀]
    exact list_rotate_add_sub_mod (circuitDarts γ₀) m
  let L₁ := List.flatten (List.replicate k ((circuitDarts γ₀).rotate (d - m % d)))
  have hL₁_len : L₁.length = r := by
    simp [L₁, length_circuitDarts, hdr]
  have hL₁_rot : L₁.rotate m = (circuitDarts γ).rotate m := by
    dsimp only [L₁]
    rw [hrot_pow, hrot_d, hpow']
  have hL₁_back : (L₁.rotate m).rotate (r - m % r) = L₁ := by
    rw [← hL₁_len]
    exact list_rotate_add_sub_mod L₁ m
  calc List.flatten (List.replicate k (circuitDarts (rotateCircuit γ₀ (d - m % d))))
      = L₁ := by dsimp only [L₁]; rw [circuitDarts_rotateCircuit]
    _ = (L₁.rotate m).rotate (r - m % r) := hL₁_back.symm
    _ = ((circuitDarts γ).rotate m).rotate (r - m % r) := by rw [hL₁_rot]
    _ = circuitDarts γ := hrot_back

private theorem rotate_gcd_eq_self {α : Type*} (L : List α) {a b : ℕ}
    (ha : L.rotate a = L) (hb : L.rotate b = L) :
    L.rotate (Nat.gcd a b) = L := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b ha_pos ih =>
    rw [Nat.gcd_rec a b]
    apply ih _ ha
    have hmul : ∀ m : ℕ, L.rotate (a * m) = L := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [Nat.mul_succ, ← List.rotate_rotate, ihm, ha]
    have hdiv : a * (b / a) + b % a = b := Nat.div_add_mod b a
    calc L.rotate (b % a)
        = (L.rotate (a * (b / a))).rotate (b % a) := by rw [hmul]
      _ = L.rotate (a * (b / a) + b % a) := List.rotate_rotate L _ _
      _ = L := by rw [hdiv, hb]

private theorem flatten_replicate_take_of_rotate_eq {α : Type*} (L : List α) {g m : ℕ}
    (hrot : L.rotate g = L) (hlen : m * g = L.length) :
    List.flatten (List.replicate m (L.take g)) = L := by
  induction m generalizing L with
  | zero =>
    simp at hlen
    exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hg_ge : L.length ≤ g := by omega
      simp [List.take_of_length_le hg_ge]
    · have hg_le : g ≤ L.length := by
        rw [← hlen]; exact Nat.le_mul_of_pos_left g (Nat.succ_pos m)
      have hsub_len : L.length - g = m * g := by
        rw [← hlen, Nat.succ_mul, Nat.add_sub_cancel]
      have hg_le_drop : g ≤ (L.drop g).length := by
        rw [List.length_drop, hsub_len]; exact Nat.le_mul_of_pos_left g hm_pos
      have htake_drop : (L.drop g).take g = L.take g := by
        have h1 : (L.drop g ++ L.take g).take g = L.take g := by
          rw [← List.rotate_eq_drop_append_take hg_le, hrot]
        rwa [List.take_append_of_le_length hg_le_drop] at h1
      have hdrop_rot : (L.drop g).rotate g = L.drop g := by
        have h2 : (L.drop g ++ L.take g).drop g = L.drop g := by
          rw [← List.rotate_eq_drop_append_take hg_le, hrot]
        rw [List.drop_append_of_le_length hg_le_drop] at h2
        rw [List.rotate_eq_drop_append_take hg_le_drop, htake_drop, h2]
      rw [List.replicate_succ, List.flatten_cons, ← htake_drop,
        ih (L.drop g) hdrop_rot (by rw [List.length_drop, hsub_len]),
        htake_drop, List.take_append_drop]

private theorem isCircuitList_take_of_pow {Γ : SerreGraph} {L : List Γ.E}
    (hL : IsCircuitList Γ L) {g m : ℕ} (hg : 1 ≤ g) (hm : 1 ≤ m)
    (hpow : List.flatten (List.replicate m (L.take g)) = L) :
    IsCircuitList Γ (L.take g) := by
  rcases le_or_gt L.length g with hlen_le | hlt
  · rwa [List.take_of_length_le hlen_le]
  · have hg_le : g ≤ L.length := Nat.le_of_lt hlt
    have htake_ne : L.take g ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_take_of_le hg_le]; exact hg)
    have hsplit : L = L.take g ++ L.drop g := (List.take_append_drop g L).symm
    have hch := hL.1.2.1
    rw [hsplit, List.isChain_append] at hch
    have hhead_L : L.head? = (L.take g).head? := by
      conv_lhs => rw [hsplit, List.head?_append_of_ne_nil _ htake_ne]
    have hlast_L : L.getLast? = (L.take g).getLast? := by
      have hm_split : m = (m - 1) + 1 := by omega
      have hpow' : List.flatten (List.replicate (m - 1) (L.take g)) ++ L.take g = L := by
        conv_rhs =>
          rw [← hpow, hm_split, List.replicate_succ', List.flatten_append, List.flatten_singleton]
      conv_lhs => rw [← hpow', List.getLast?_append_of_ne_nil _ htake_ne]
    refine ⟨⟨htake_ne, hch.1, fun x hx y hy => ?_⟩, fun x hx y hy => ?_⟩
    · rw [← hhead_L] at hx; rw [← hlast_L] at hy; exact hL.1.2.2 x hx y hy
    · rw [← hhead_L] at hx; rw [← hlast_L] at hy; exact hL.2 x hx y hy

private theorem list_rotate_flatten_replicate_length {α : Type*} (L : List α) {k : ℕ}
    (_hk : 1 ≤ k) :
    (List.flatten (List.replicate k L)).rotate L.length =
      List.flatten (List.replicate k L) := by
  have happ_comm : ∀ m : ℕ,
      List.flatten (List.replicate m L) ++ L = L ++ List.flatten (List.replicate m L) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      simp only [List.replicate_succ, List.flatten_cons]
      rw [List.append_assoc, ihm, ← List.append_assoc]
  cases k with
  | zero => simp
  | succ k =>
    rw [List.replicate_succ, List.flatten_cons, List.rotate_append_length_eq, happ_comm]

/-- Unique prime power factorization of every circuit: $\sigma = \gamma^k$ with $\gamma$ prime
and $k \ge 1$. -/
theorem existsUnique_primeCircuit_pow {Γ : SerreGraph} {r : ℕ} (σ : Circuit Γ r) :
    ∃! p : Σ d : ℕ, {γ : Circuit Γ d // IsPrimeCircuit γ} × {k : ℕ // 1 ≤ k ∧ k * d = r},
      circuitDarts (circuitPow p.2.1.1 p.2.2.1 p.2.2.2.1) = circuitDarts σ := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : Σ d : ℕ, {γ : Circuit Γ d // IsPrimeCircuit γ} ×
      {k : ℕ // 1 ≤ k ∧ k * d = r},
      circuitDarts (circuitPow p.2.1.1 p.2.2.1 p.2.2.2.1) = circuitDarts σ := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases hprime : IsPrimeCircuit σ
      · exact ⟨⟨r, ⟨σ, hprime⟩, ⟨1, le_rfl, one_mul r⟩⟩, by rw [circuitDarts_circuitPow]; simp⟩
      · simp only [IsPrimeCircuit, not_forall] at hprime
        obtain ⟨d, γ₀, k, hk, hdr, hpow_eq, hk_ne⟩ := hprime
        have hpow : circuitDarts (circuitPow γ₀ k hk) = circuitDarts σ :=
          (circuitDarts_circuitCast hdr (circuitPow γ₀ k hk)).symm.trans
            (congrArg circuitDarts hpow_eq)
        have hd_lt : d < r := by
          have := γ₀.length_pos
          have : 2 ≤ k := by omega
          nlinarith
        obtain ⟨⟨d', ⟨γ, hγ⟩, ⟨m, hm, hmd⟩⟩, hpow'⟩ := ih d hd_lt γ₀
        refine ⟨⟨d', ⟨γ, hγ⟩, ⟨k * m, Nat.mul_pos hk hm, by rw [mul_assoc, hmd, hdr]⟩⟩, ?_⟩
        rw [circuitDarts_circuitPow, ← hpow, circuitDarts_circuitPow, ← hpow',
          circuitDarts_circuitPow]
        dsimp only
        clear hpow hpow' hk hdr hpow_eq hk_ne
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Nat.succ_mul, List.replicate_add, List.flatten_append, ihk,
            List.replicate_succ', List.flatten_append, List.flatten_singleton]
  refine ⟨p, hp, ?_⟩
  · intro p₁ h₁
    rcases p₁ with ⟨d₁, ⟨γ₁, hγ₁⟩, ⟨k₁, hk₁, hkd₁⟩⟩
    rcases p with ⟨d₂, ⟨γ₂, hγ₂⟩, ⟨k₂, hk₂, hkd₂⟩⟩
    have hrot₁ : (circuitDarts σ).rotate d₁ = circuitDarts σ := by
      rw [← h₁, circuitDarts_circuitPow]
      conv_lhs => arg 2; rw [← length_circuitDarts γ₁]
      exact list_rotate_flatten_replicate_length (circuitDarts γ₁) hk₁
    have hrot₂ : (circuitDarts σ).rotate d₂ = circuitDarts σ := by
      rw [← hp, circuitDarts_circuitPow]
      conv_lhs => arg 2; rw [← length_circuitDarts γ₂]
      exact list_rotate_flatten_replicate_length (circuitDarts γ₂) hk₂
    set g := Nat.gcd d₁ d₂
    have hrot_g : (circuitDarts σ).rotate g = circuitDarts σ :=
      rotate_gcd_eq_self (circuitDarts σ) hrot₁ hrot₂
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₂ γ₁.length_pos
    have hσ_cl := isCircuitList_circuitDarts σ
    obtain ⟨m₁, hm₁⟩ := Nat.gcd_dvd_left d₁ d₂
    obtain ⟨m₂, hm₂⟩ := Nat.gcd_dvd_right d₁ d₂
    have hm₁_pos : 1 ≤ m₁ := by
      rcases Nat.eq_zero_or_pos m₁ with rfl | h
      · simp at hm₁; have := γ₁.length_pos; omega
      · exact h
    have hm₂_pos : 1 ≤ m₂ := by
      rcases Nat.eq_zero_or_pos m₂ with rfl | h
      · simp at hm₂; have := γ₂.length_pos; omega
      · exact h
    have hγ₁_take : circuitDarts γ₁ = (circuitDarts σ).take d₁ := by
      rw [← h₁, circuitDarts_circuitPow]
      cases k₁ with
      | zero => omega
      | succ k₁ =>
        rw [List.replicate_succ, List.flatten_cons, List.take_left' (length_circuitDarts γ₁)]
    have hγ₂_take : circuitDarts γ₂ = (circuitDarts σ).take d₂ := by
      rw [← hp, circuitDarts_circuitPow]
      cases k₂ with
      | zero => omega
      | succ k₂ =>
        rw [List.replicate_succ, List.flatten_cons, List.take_left' (length_circuitDarts γ₂)]
    have hσ_take_g : IsCircuitList Γ ((circuitDarts σ).take g) :=
      isCircuitList_take_of_pow hσ_cl hg_pos (Nat.mul_pos hk₁ hm₁_pos)
        (flatten_replicate_take_of_rotate_eq (m := k₁ * m₁) (circuitDarts σ) hrot_g
          (by rw [length_circuitDarts, ← hkd₁, hm₁]; dsimp only [g]; ring))
    let γg : Circuit Γ g :=
      circuitOfDarts ((circuitDarts σ).take g)
        (List.length_take_of_le (by rw [length_circuitDarts, ← hkd₁, hm₁]; nlinarith))
        hσ_take_g
    have hγg_darts : circuitDarts γg = (circuitDarts σ).take g :=
      circuitDarts_circuitOfDarts _ _ _
    have hm₁_eq : m₁ = 1 := by
      apply hγ₁ g γg m₁ hm₁_pos (by rw [hm₁, mul_comm])
      apply Circuit.ext_darts
      rw [circuitDarts_circuitCast, circuitDarts_circuitPow, hγ₁_take, hγg_darts]
      have h2 := flatten_replicate_take_of_rotate_eq (m := k₁ * m₁) (circuitDarts σ) hrot_g
        (by rw [length_circuitDarts, ← hkd₁, hm₁]; dsimp only [g]; ring)
      have h3 := congrArg (List.take d₁) h2
      have h4 : List.flatten (List.replicate m₁ ((circuitDarts σ).take g)) =
          (List.flatten (List.replicate (k₁ * m₁) ((circuitDarts σ).take g))).take d₁ := by
        have hg_le₁ : g ≤ (circuitDarts σ).length := by
          rw [length_circuitDarts, ← hkd₁, hm₁]; nlinarith
        have hlen_m₁ :
            (List.flatten (List.replicate m₁ ((circuitDarts σ).take g))).length = d₁ := by
          rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
            List.length_take_of_le hg_le₁, hm₁, mul_comm]
        have hsplit_rep : k₁ * m₁ = m₁ + (k₁ - 1) * m₁ := by
          cases k₁ with
          | zero => omega
          | succ k₁ => simp [Nat.add_mul, add_comm]
        rw [hsplit_rep, List.replicate_add, List.flatten_append, List.take_left' hlen_m₁]
      rw [h4, h3]
    have hm₂_eq : m₂ = 1 := by
      apply hγ₂ g γg m₂ hm₂_pos (by rw [hm₂, mul_comm])
      apply Circuit.ext_darts
      rw [circuitDarts_circuitCast, circuitDarts_circuitPow, hγ₂_take, hγg_darts]
      have h2 := flatten_replicate_take_of_rotate_eq (m := k₂ * m₂) (circuitDarts σ) hrot_g
        (by rw [length_circuitDarts, ← hkd₂, hm₂]; dsimp only [g]; ring)
      have h3 := congrArg (List.take d₂) h2
      have h4 : List.flatten (List.replicate m₂ ((circuitDarts σ).take g)) =
          (List.flatten (List.replicate (k₂ * m₂) ((circuitDarts σ).take g))).take d₂ := by
        have hg_le₂ : g ≤ (circuitDarts σ).length := by
          rw [length_circuitDarts, ← hkd₂, hm₂]; nlinarith
        have hlen_m₂ :
            (List.flatten (List.replicate m₂ ((circuitDarts σ).take g))).length = d₂ := by
          rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
            List.length_take_of_le hg_le₂, hm₂, mul_comm]
        have hsplit_rep : k₂ * m₂ = m₂ + (k₂ - 1) * m₂ := by
          cases k₂ with
          | zero => omega
          | succ k₂ => simp [Nat.add_mul, add_comm]
        rw [hsplit_rep, List.replicate_add, List.flatten_append, List.take_left' hlen_m₂]
      rw [h4, h3]
    have hd_eq : d₁ = d₂ := calc
      d₁ = g * m₁ := hm₁
      _ = g * 1 := by rw [hm₁_eq]
      _ = g * m₂ := by rw [hm₂_eq]
      _ = d₂ := hm₂.symm
    subst hd_eq
    have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right γ₁.length_pos (hkd₁.trans hkd₂.symm)
    have hγ_eq : γ₁ = γ₂ := Circuit.ext_darts (hγ₁_take.trans hγ₂_take.symm)
    subst hk_eq hγ_eq
    rfl

/-- A prime circuit of unspecified positive length. -/
structure PrimeCircuit (Γ : SerreGraph) where
  /-- Length of the prime circuit. -/
  len : ℕ
  /-- Underlying circuit of length `len`. -/
  circuit : Circuit Γ len
  /-- Primality witness. -/
  isPrime : IsPrimeCircuit circuit

/-- Cyclic rotation equivalence between prime circuits (`Definition \ref{primecircuitequi}`). -/
@[expose] def CircuitEquiv (Γ : SerreGraph) (γ₁ γ₂ : PrimeCircuit Γ) : Prop :=
  ∃ m : ℕ, (circuitDarts γ₁.circuit).rotate m = circuitDarts γ₂.circuit

/-- `CircuitEquiv Γ` is an equivalence relation on prime circuits of `Γ`. -/
theorem circuitEquiv_equivalence (Γ : SerreGraph) : Equivalence (CircuitEquiv Γ) where
  refl γ := ⟨0, List.rotate_zero _⟩
  symm {γ₁ γ₂} := by
    rintro ⟨m, hm⟩
    refine ⟨(circuitDarts γ₂.circuit).length - m % (circuitDarts γ₂.circuit).length, ?_⟩
    exact (List.rotate_eq_iff.mp hm).symm
  trans {γ₁ γ₂ γ₃} := by
    rintro ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [← List.rotate_rotate, hm, hn]⟩

/-- Setoid of prime circuits modulo cyclic rotation. -/
@[expose] def circuitSetoid (Γ : SerreGraph) : Setoid (PrimeCircuit Γ) where
  r := CircuitEquiv Γ
  iseqv := circuitEquiv_equivalence Γ

/-- The set $\mathcal{P}(\Gamma)$ of cyclic equivalence classes of prime circuits. -/
abbrev PrimeCircuitClass (Γ : SerreGraph) : Type _ :=
  Quotient (circuitSetoid Γ)

/-- Length $\ell_\gamma$ of any prime circuit in the equivalence class `c`. -/
@[expose] def classLength {Γ : SerreGraph} (c : PrimeCircuitClass Γ) : ℕ :=
  Quotient.lift (fun γ : PrimeCircuit Γ => γ.len)
    (fun γ₁ γ₂ (h : CircuitEquiv Γ γ₁ γ₂) => by
      rcases h with ⟨m, hm⟩; simpa using congrArg List.length hm)
    c

/-- Length of the cyclic equivalence class of a prime circuit `γ` equals `γ.len`. -/
@[simp] theorem classLength_mk {Γ : SerreGraph} (γ : PrimeCircuit Γ) :
    classLength (Quotient.mk (circuitSetoid Γ) γ) = γ.len := rfl

private theorem list_rotate_period_of_eq {α : Type*} {L : List α} {a b : ℕ}
    (ha : a < L.length) (hb : b < L.length) (hab : a < b)
    (hrot : L.rotate a = L.rotate b) : L.rotate (b - a) = L := by
  have h1 := congrArg (fun l => l.rotate (L.length - a)) hrot
  rw [List.rotate_rotate, List.rotate_rotate] at h1
  have hkr : L.rotate (a + (L.length - a)) = L := by
    rw [show a + (L.length - a) = L.length by omega, List.rotate_length]
  rw [hkr] at h1
  have hmod : (b + (L.length - a)) % L.length = b - a := by
    rw [show b + (L.length - a) = L.length + (b - a) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  rw [← List.rotate_mod, hmod] at h1
  exact h1.symm

/-- Each prime circuit class `c` has size equal to its length $\ell_c$. -/
theorem card_primeCircuitClass_eq_length {Γ : SerreGraph} (c : PrimeCircuitClass Γ) :
    Finite {γ : PrimeCircuit Γ // Quotient.mk (circuitSetoid Γ) γ = c} ∧
      Nat.card {γ : PrimeCircuit Γ // Quotient.mk (circuitSetoid Γ) γ = c} = classLength c := by
  induction c using Quotient.inductionOn with
  | h γ₀ =>
    let pickShift : {γ : PrimeCircuit Γ //
        Quotient.mk (circuitSetoid Γ) γ = Quotient.mk (circuitSetoid Γ) γ₀} → ℕ :=
      fun γ => (Quotient.exact (s := circuitSetoid Γ) γ.2).choose
    have hpickShift : ∀ γ : {γ : PrimeCircuit Γ //
        Quotient.mk (circuitSetoid Γ) γ = Quotient.mk (circuitSetoid Γ) γ₀},
        (circuitDarts γ.1.circuit).rotate (pickShift γ) = circuitDarts γ₀.circuit :=
      fun γ => (Quotient.exact (s := circuitSetoid Γ) γ.2).choose_spec
    let rotElem : Fin γ₀.len → {γ : PrimeCircuit Γ //
        Quotient.mk (circuitSetoid Γ) γ = Quotient.mk (circuitSetoid Γ) γ₀} := fun m =>
      ⟨⟨γ₀.len, rotateCircuit γ₀.circuit m.1,
        (isPrimeCircuit_rotateCircuit_iff γ₀.circuit m.1).mpr γ₀.isPrime⟩,
        Quotient.sound ⟨γ₀.len - m.1 % γ₀.len, by
          have hlen₀ : (circuitDarts γ₀.circuit).length = γ₀.len :=
            length_circuitDarts γ₀.circuit
          simpa [circuitDarts_rotateCircuit, hlen₀] using
            list_rotate_add_sub_mod (circuitDarts γ₀.circuit) m.1⟩⟩
    have heq : Fin γ₀.len ≃ {γ : PrimeCircuit Γ //
        Quotient.mk (circuitSetoid Γ) γ = Quotient.mk (circuitSetoid Γ) γ₀} :=
      { toFun := rotElem
        invFun := fun γ =>
          ⟨(γ₀.len - pickShift γ % γ₀.len) % γ₀.len, Nat.mod_lt _ γ₀.circuit.length_pos⟩
        left_inv := fun m => by
          ext; dsimp only
          set s := pickShift (rotElem m)
          set k := (γ₀.len - s % γ₀.len) % γ₀.len
          have hk_lt : k < γ₀.len := Nat.mod_lt _ γ₀.circuit.length_pos
          have hk_eq : ((circuitDarts γ₀.circuit).rotate m.1).rotate s =
              circuitDarts γ₀.circuit := by
            have h0 := hpickShift (rotElem m)
            simpa [rotElem, circuitDarts_rotateCircuit] using h0
          have hs_eq : (circuitDarts γ₀.circuit).rotate s =
              (circuitDarts γ₀.circuit).rotate (γ₀.len - m.1) := by
            have h1 := congrArg (fun l => l.rotate (γ₀.len - m.1)) hk_eq
            rw [List.rotate_rotate, List.rotate_rotate,
              show m.1 + (s + (γ₀.len - m.1)) = γ₀.len + s by omega,
              ← List.rotate_rotate] at h1
            conv_lhs at h1 => arg 1; arg 2; rw [← length_circuitDarts γ₀.circuit]
            rw [List.rotate_length] at h1
            exact h1
          have hk_rot : (circuitDarts γ₀.circuit).rotate k =
              (circuitDarts γ₀.circuit).rotate m.1 := by
            have h2 : (circuitDarts γ₀.circuit).rotate k =
                (circuitDarts γ₀.circuit).rotate (γ₀.len - s % γ₀.len) := by
              dsimp only [k]
              conv_rhs => rw [← List.rotate_mod]
              conv_rhs => arg 2; rw [length_circuitDarts γ₀.circuit]
            have h3 : ((circuitDarts γ₀.circuit).rotate s).rotate (γ₀.len - s % γ₀.len) =
                circuitDarts γ₀.circuit := by
              conv_lhs => arg 2; rw [← length_circuitDarts γ₀.circuit]
              exact list_rotate_add_sub_mod (circuitDarts γ₀.circuit) s
            rw [hs_eq] at h3
            have h4 := congrArg (fun l => l.rotate m.1) h3
            rw [List.rotate_rotate, List.rotate_rotate,
              show γ₀.len - m.1 + ((γ₀.len - s % γ₀.len) + m.1) =
                γ₀.len + (γ₀.len - s % γ₀.len) by omega,
              ← List.rotate_rotate] at h4
            conv_lhs at h4 => arg 1; arg 2; rw [← length_circuitDarts γ₀.circuit]
            rw [List.rotate_length] at h4
            exact h2.trans h4
          by_contra hne
          have hlen : (circuitDarts γ₀.circuit).length = γ₀.len := length_circuitDarts γ₀.circuit
          have hperiod : ∃ p : ℕ, 1 ≤ p ∧ p < γ₀.len ∧
              (circuitDarts γ₀.circuit).rotate p = circuitDarts γ₀.circuit := by
            rcases Nat.lt_trichotomy k m.1 with hlt | heq_km | hgt
            · exact ⟨m.1 - k, by omega, by omega,
                list_rotate_period_of_eq (hlen.symm ▸ hk_lt) (hlen.symm ▸ m.2) hlt hk_rot⟩
            · exact absurd heq_km hne
            · exact ⟨k - m.1, by omega, by omega,
                list_rotate_period_of_eq (hlen.symm ▸ m.2) (hlen.symm ▸ hk_lt) hgt hk_rot.symm⟩
          obtain ⟨p, hp1, hpr, hrot_p⟩ := hperiod
          have hrot_r : (circuitDarts γ₀.circuit).rotate γ₀.len = circuitDarts γ₀.circuit := by
            conv_lhs => arg 2; rw [← length_circuitDarts γ₀.circuit]
            exact List.rotate_length _
          set g := Nat.gcd p γ₀.len
          have hrot_g := rotate_gcd_eq_self (circuitDarts γ₀.circuit) hrot_p hrot_r
          have hg_le_p : g ≤ p := Nat.gcd_le_left γ₀.len hp1
          have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left γ₀.len hp1
          obtain ⟨q', hq'⟩ := Nat.gcd_dvd_right p γ₀.len
          have hq'_ge : 2 ≤ q' := by
            rcases Nat.lt_trichotomy q' 1 with h0 | rfl | h2
            · simp only [Nat.lt_one_iff] at h0; subst h0; simp at hq'
              have := γ₀.circuit.length_pos; omega
            · simp at hq'; omega
            · exact h2
          have hcl_g := isCircuitList_take_of_pow (isCircuitList_circuitDarts γ₀.circuit)
            hg_pos (by omega)
            (flatten_replicate_take_of_rotate_eq (m := q') (circuitDarts γ₀.circuit) hrot_g
              (by rw [length_circuitDarts, hq']; dsimp only [g]; ring))
          let γg : Circuit Γ g :=
            circuitOfDarts ((circuitDarts γ₀.circuit).take g)
              (List.length_take_of_le (by rw [length_circuitDarts]; omega)) hcl_g
          have hq'_eq1 : q' = 1 := by
            apply γ₀.isPrime g γg q' (by omega) (by rw [hq', mul_comm])
            apply Circuit.ext_darts
            rw [circuitDarts_circuitCast, circuitDarts_circuitPow]
            dsimp only [γg]
            rw [circuitDarts_circuitOfDarts]
            exact flatten_replicate_take_of_rotate_eq (m := q') (circuitDarts γ₀.circuit) hrot_g
              (by rw [length_circuitDarts, hq']; dsimp only [g]; ring)
          omega
        right_inv := fun γ => by
          dsimp only [rotElem]
          have hlen_eq : γ.1.len = γ₀.len := by
            have := congrArg List.length (hpickShift γ); simpa using this
          have hrot_spec := hpickShift γ
          rcases γ with ⟨⟨l, c, hp⟩, hq⟩
          dsimp only [pickShift] at hlen_eq hrot_spec
          subst l
          refine Subtype.ext ?_
          dsimp only
          congr 1
          apply Circuit.ext_darts
          rw [circuitDarts_rotateCircuit]
          dsimp only [pickShift]
          have hback := congrArg (fun l => l.rotate (γ₀.len -
            (Quotient.exact (s := circuitSetoid Γ) hq).choose % γ₀.len)) hrot_spec
          conv_lhs at hback => arg 2; arg 1; rw [← length_circuitDarts c]
          conv_lhs at hback => arg 2; arg 2; arg 2; rw [← length_circuitDarts c]
          rw [list_rotate_add_sub_mod, ← List.rotate_mod] at hback
          conv_rhs at hback => arg 2; arg 2; rw [length_circuitDarts γ₀.circuit]
          exact hback.symm }
    have hfin : Finite {γ : PrimeCircuit Γ //
        Quotient.mk (circuitSetoid Γ) γ = Quotient.mk (circuitSetoid Γ) γ₀} :=
      Finite.of_equiv (Fin γ₀.len) heq
    refine ⟨hfin, ?_⟩
    rw [← Nat.card_congr heq, Nat.card_fin]
    exact (classLength_mk γ₀).symm

/-- Divisor sum formula for circuit counts (`Lemma \ref{primecir}`, eq. `\eqref{lpcr}`):
$$c_r(G) = \sum_{\gamma \in \mathcal{P}(G),\, \ell_\gamma \mid r} \ell_\gamma.$$ -/
theorem circuitCount_eq_sum_primeCircuitClass {Γ : SerreGraph} {r : ℕ}
    [Fintype {c : PrimeCircuitClass Γ // classLength c ∣ r}] (hr : 1 ≤ r) :
    circuitCount Γ r =
      ∑ c : {c : PrimeCircuitClass Γ // classLength c ∣ r}, classLength c.1 := by
  let P_r := {γ : PrimeCircuit Γ // γ.len ∣ r}
  have hdiv_pos : ∀ γ : P_r, 1 ≤ r / γ.1.len := fun γ =>
    Nat.div_pos (Nat.le_of_dvd hr γ.2) γ.1.circuit.length_pos
  have heq : Circuit Γ r ≃ P_r :=
    { toFun := fun σ =>
        let ex := existsUnique_primeCircuit_pow σ
        ⟨⟨ex.exists.choose.1, ex.exists.choose.2.1.1, ex.exists.choose.2.1.2⟩,
          ⟨ex.exists.choose.2.2.1, ex.exists.choose.2.2.2.2.symm.trans (mul_comm _ _)⟩⟩
      invFun := fun γ => circuitCast (Nat.div_mul_cancel γ.2)
        (circuitPow γ.1.circuit (r / γ.1.len) (hdiv_pos γ))
      left_inv := fun σ => by
        dsimp only
        let ex := existsUnique_primeCircuit_pow σ
        have hk_div : r / ex.exists.choose.1 = ex.exists.choose.2.2.1 := by
          calc r / ex.exists.choose.1
              = (ex.exists.choose.2.2.1 * ex.exists.choose.1) / ex.exists.choose.1 := by
                rw [ex.exists.choose.2.2.2.2]
            _ = ex.exists.choose.2.2.1 :=
                Nat.mul_div_cancel _ ex.exists.choose.2.1.1.length_pos
        have hcongr : ∀ {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂), k₁ = k₂ →
            circuitDarts (circuitPow ex.exists.choose.2.1.1 k₁ hk₁) =
              circuitDarts (circuitPow ex.exists.choose.2.1.1 k₂ hk₂) := by
          rintro _ _ _ _ rfl; rfl
        apply Circuit.ext_darts
        rw [circuitDarts_circuitCast, hcongr _ _ hk_div]
        exact ex.exists.choose_spec
      right_inv := fun γ => by
        dsimp only
        generalize hσ : circuitCast (Nat.div_mul_cancel γ.2)
          (circuitPow γ.1.circuit (r / γ.1.len) (hdiv_pos γ)) = σ
        let pγ : Σ d : ℕ, {γ' : Circuit Γ d // IsPrimeCircuit γ'} ×
            {k : ℕ // 1 ≤ k ∧ k * d = r} :=
          ⟨γ.1.len, ⟨γ.1.circuit, γ.1.isPrime⟩,
            ⟨r / γ.1.len, hdiv_pos γ, Nat.div_mul_cancel γ.2⟩⟩
        have h2 : circuitDarts (circuitPow pγ.2.1.1 pγ.2.2.1 pγ.2.2.2.1) = circuitDarts σ := by
          rw [← hσ]
          exact (circuitDarts_circuitCast (Nat.div_mul_cancel γ.2)
            (circuitPow γ.1.circuit (r / γ.1.len) (hdiv_pos γ))).symm
        have huniq : (existsUnique_primeCircuit_pow σ).exists.choose = pγ :=
          (existsUnique_primeCircuit_pow σ).unique
            (existsUnique_primeCircuit_pow σ).exists.choose_spec h2
        apply Subtype.ext
        have hd_eq : (existsUnique_primeCircuit_pow σ).exists.choose.1 = γ.1.len :=
          congrArg Sigma.fst huniq
        rcases γ with ⟨⟨l, c, hp⟩, hdvd⟩
        dsimp only [pγ] at hd_eq huniq
        clear h2 pγ hσ
        subst l
        have h2' := eq_of_heq (Sigma.mk.inj_iff.mp huniq).2
        exact congrArg (fun x => (⟨_, x.1.1, x.1.2⟩ : PrimeCircuit Γ)) h2' }
  have hfib_equiv : P_r ≃ Σ c : {c : PrimeCircuitClass Γ // classLength c ∣ r},
      {γ : PrimeCircuit Γ // Quotient.mk (circuitSetoid Γ) γ = c.1} :=
    { toFun := fun γ => ⟨⟨Quotient.mk (circuitSetoid Γ) γ.1, γ.2⟩, ⟨γ.1, rfl⟩⟩
      invFun := fun p => ⟨p.2.1, by
        have hcl : classLength (Quotient.mk (circuitSetoid Γ) p.2.1) = classLength p.1.1 :=
          congrArg classLength p.2.2
        rw [classLength_mk] at hcl; rw [hcl]; exact p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨c, hc⟩, ⟨γ, hγ⟩⟩
        dsimp only at hγ; subst hγ; rfl }
  have : ∀ c : {c : PrimeCircuitClass Γ // classLength c ∣ r},
      Finite {γ : PrimeCircuit Γ // Quotient.mk (circuitSetoid Γ) γ = c.1} :=
    fun c => (card_primeCircuitClass_eq_length c.1).1
  rw [circuitCount_def, Nat.card_congr heq, Nat.card_congr hfib_equiv, Nat.card_sigma]
  exact Finset.sum_congr rfl fun c _ => (card_primeCircuitClass_eq_length c.1).2

private lemma one_le_classLength_aux {Γ : SerreGraph} (c : PrimeCircuitClass Γ) :
    1 ≤ classLength c :=
  Quotient.inductionOn c fun γ => γ.circuit.length_pos

private lemma primeCircuit_eq_of_len_darts {Γ : SerreGraph} {γ₁ γ₂ : PrimeCircuit Γ}
    (hlen : γ₁.len = γ₂.len) (hd : circuitDarts γ₁.circuit = circuitDarts γ₂.circuit) :
    γ₁ = γ₂ := by
  rcases γ₁ with ⟨l₁, c₁, p₁⟩
  rcases γ₂ with ⟨l₂, c₂, p₂⟩
  dsimp only at hlen hd
  subst hlen
  obtain rfl : c₁ = c₂ := Circuit.ext_darts hd
  rfl

/-- Finiteness of prime circuit classes whose length divides `r` (`1 ≤ r`) on a finite
locally finite Serre graph. -/
theorem finite_primeCircuitClass_of_dvd {Γ : SerreGraph} [Finite Γ.V]
    (hΓ : IsLocallyFinite Γ) {r : ℕ} (hr : 1 ≤ r) :
    Finite {c : PrimeCircuitClass Γ // classLength c ∣ r} := by
  have : Finite (Circuit Γ r) := finite_circuit hΓ r
  let f : {c : PrimeCircuitClass Γ // classLength c ∣ r} → Circuit Γ r := fun c =>
    let γ : PrimeCircuit Γ := Quotient.out c.1
    have hlen : γ.len = classLength c.1 := by rw [← classLength_mk γ, Quotient.out_eq]
    have hdvd : γ.len ∣ r := hlen ▸ c.2
    circuitCast (Nat.div_mul_cancel hdvd)
      (circuitPow γ.circuit (r / γ.len)
        (Nat.div_pos (Nat.le_of_dvd hr hdvd) γ.circuit.length_pos))
  refine Finite.of_injective f fun c₁ c₂ heq => ?_
  let γ₁ : PrimeCircuit Γ := Quotient.out c₁.1
  let γ₂ : PrimeCircuit Γ := Quotient.out c₂.1
  have hlen₁ : γ₁.len = classLength c₁.1 := by rw [← classLength_mk γ₁, Quotient.out_eq]
  have hlen₂ : γ₂.len = classLength c₂.1 := by rw [← classLength_mk γ₂, Quotient.out_eq]
  have hdvd₁ : γ₁.len ∣ r := hlen₁ ▸ c₁.2
  have hdvd₂ : γ₂.len ∣ r := hlen₂ ▸ c₂.2
  let k₁ : ℕ := r / γ₁.len
  let k₂ : ℕ := r / γ₂.len
  have hk₁ : 1 ≤ k₁ := Nat.div_pos (Nat.le_of_dvd hr hdvd₁) γ₁.circuit.length_pos
  have hk₂ : 1 ≤ k₂ := Nat.div_pos (Nat.le_of_dvd hr hdvd₂) γ₂.circuit.length_pos
  let p₁ : Σ d : ℕ, {γ : Circuit Γ d // IsPrimeCircuit γ} × {k : ℕ // 1 ≤ k ∧ k * d = r} :=
    ⟨γ₁.len, ⟨γ₁.circuit, γ₁.isPrime⟩, ⟨k₁, hk₁, Nat.div_mul_cancel hdvd₁⟩⟩
  let p₂ : Σ d : ℕ, {γ : Circuit Γ d // IsPrimeCircuit γ} × {k : ℕ // 1 ≤ k ∧ k * d = r} :=
    ⟨γ₂.len, ⟨γ₂.circuit, γ₂.isPrime⟩, ⟨k₂, hk₂, Nat.div_mul_cancel hdvd₂⟩⟩
  have hp₁ : circuitDarts (circuitPow p₁.2.1.1 p₁.2.2.1 p₁.2.2.2.1) = circuitDarts (f c₁) := by
    dsimp only [p₁, k₁, f]
    exact (circuitDarts_circuitCast (Nat.div_mul_cancel hdvd₁) _).symm
  have hp₂ : circuitDarts (circuitPow p₂.2.1.1 p₂.2.2.1 p₂.2.2.2.1) = circuitDarts (f c₁) := by
    rw [heq]
    dsimp only [p₂, k₂, f]
    exact (circuitDarts_circuitCast (Nat.div_mul_cancel hdvd₂) _).symm
  have hp_eq : p₁ = p₂ := (existsUnique_primeCircuit_pow (f c₁)).unique hp₁ hp₂
  have hd_eq : γ₁.len = γ₂.len := congrArg Sigma.fst hp_eq
  have hdarts_eq : circuitDarts γ₁.circuit = circuitDarts γ₂.circuit :=
    congrArg (fun p : Σ d : ℕ, {γ : Circuit Γ d // IsPrimeCircuit γ} ×
      {k : ℕ // 1 ≤ k ∧ k * d = r} => circuitDarts p.2.1.1) hp_eq
  have hγ_eq : γ₁ = γ₂ := primeCircuit_eq_of_len_darts hd_eq hdarts_eq
  apply Subtype.ext
  calc c₁.1 = Quotient.mk (circuitSetoid Γ) γ₁ := (Quotient.out_eq c₁.1).symm
    _ = Quotient.mk (circuitSetoid Γ) γ₂ := congrArg _ hγ_eq
    _ = c₂.1 := Quotient.out_eq c₂.1

/-- Number of cyclic equivalence classes of prime circuits of length `r` in `Γ`: $\pi_G(r)$. -/
@[expose] noncomputable def primeCircuitClassCount (Γ : SerreGraph) (r : ℕ) : ℕ :=
  Nat.card {c : PrimeCircuitClass Γ // classLength c = r}

/-- There are no prime circuit classes of length `0`: $\pi_G(0) = 0$. -/
@[simp] theorem primeCircuitClassCount_zero (Γ : SerreGraph) :
    primeCircuitClassCount Γ 0 = 0 := by
  have hemp : IsEmpty {c : PrimeCircuitClass Γ // classLength c = 0} :=
    ⟨fun c => by have := one_le_classLength_aux c.1; omega⟩
  rw [primeCircuitClassCount, Nat.card_eq_zero.mpr (Or.inl hemp)]

/-- Grouping `circuitCount_eq_sum_primeCircuitClass` (`Lemma \ref{primecir}`, eq. `\eqref{lpcr}`)
by class length $d \mid r$ gives
$$c_r(G) = \sum_{d \mid r} d \, \pi_G(d).$$
At `r = 0`, both sides equal `0` since `c_0(G) = 0` and `(0 : ℕ).divisors = ∅`. -/
theorem circuitCount_eq_sum_divisors_mul_primeCircuitClassCount {Γ : SerreGraph} [Finite Γ.V]
    (hΓ : IsLocallyFinite Γ) (r : ℕ) :
    circuitCount Γ r = ∑ d ∈ r.divisors, d * primeCircuitClassCount Γ d := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [circuitCount_zero, Nat.divisors_zero, Finset.sum_empty]
  · classical
    have hfin : Finite {c : PrimeCircuitClass Γ // classLength c ∣ r} :=
      finite_primeCircuitClass_of_dvd hΓ hr
    let _ := Fintype.ofFinite {c : PrimeCircuitClass Γ // classLength c ∣ r}
    let s : Finset {c : PrimeCircuitClass Γ // classLength c ∣ r} := Finset.univ
    have hmaps : ∀ c ∈ s, classLength c.1 ∈ r.divisors :=
      fun c _ => Nat.mem_divisors.mpr ⟨c.2, by omega⟩
    calc circuitCount Γ r
        = ∑ c : {c : PrimeCircuitClass Γ // classLength c ∣ r}, classLength c.1 :=
          circuitCount_eq_sum_primeCircuitClass hr
      _ = ∑ c ∈ s, (fun x : ℕ => x) (classLength c.1) := rfl
      _ = ∑ d ∈ r.divisors, ∑ _c ∈ s with classLength _c.1 = d, d :=
          (Finset.sum_fiberwise_of_maps_to' hmaps (fun x : ℕ => x)).symm
      _ = ∑ d ∈ r.divisors, d * primeCircuitClassCount Γ d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Fintype.card_coe,
            ← Nat.card_eq_fintype_card, primeCircuitClassCount]
          refine congrArg (d * ·) (Nat.card_congr ?_)
          exact
            { toFun := fun c => ⟨c.1.1, (Finset.mem_filter.mp c.2).2⟩
              invFun := fun c =>
                ⟨⟨c.1, by rw [c.2]; exact Nat.dvd_of_mem_divisors hd⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }

/-- Integer Möbius inversion formula for prime circuit class counts (`main.tex:197–204`,
corrected from $c_r(G)$ to $c_d(G)$ in `\eqref{primeandcr}`): for every `r ≥ 1`,
$$r \, \pi_G(r) = \sum_{d \mid r} \mu(r/d) \, c_d(G).$$ -/
theorem mul_primeCircuitClassCount_eq_sum_moebius_mul_circuitCount {Γ : SerreGraph}
    [Finite Γ.V] (hΓ : IsLocallyFinite Γ) {r : ℕ} (hr : 1 ≤ r) :
    (r : ℤ) * (primeCircuitClassCount Γ r : ℤ) =
      ∑ d ∈ r.divisors, ArithmeticFunction.moebius (r / d) * (circuitCount Γ d : ℤ) := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (R := ℤ)
    (f := fun d => (d : ℤ) * (primeCircuitClassCount Γ d : ℤ))
    (g := fun d => (circuitCount Γ d : ℤ))).mp
    (fun n _ => by
      have h := congrArg (Nat.cast : ℕ → ℤ)
        (circuitCount_eq_sum_divisors_mul_primeCircuitClassCount hΓ n)
      simp only [Nat.cast_sum, Nat.cast_mul] at h
      exact h.symm)
    r hr
  simp_rw [zsmul_eq_mul, Int.cast_id] at hinv
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y =>
    ArithmeticFunction.moebius x * (circuitCount Γ y : ℤ))] at hinv
  exact hinv.symm

/-- Divided Möbius inversion formula for prime circuit class counts (`main.tex:197–204`,
corrected from $c_r(G)$ to $c_d(G)$ in `\eqref{primeandcr}`): for every `r ≥ 1`,
$$\pi_G(r) = \frac{1}{r} \sum_{d \mid r} \mu\!\left(\frac{r}{d}\right) c_d(G).$$ -/
theorem primeCircuitClassCount_eq_inv_mul_sum_moebius_mul_circuitCount {Γ : SerreGraph}
    [Finite Γ.V] (hΓ : IsLocallyFinite Γ) {r : ℕ} (hr : 1 ≤ r) :
    (primeCircuitClassCount Γ r : ℝ) =
      (r : ℝ)⁻¹ *
        ∑ d ∈ r.divisors,
          (ArithmeticFunction.moebius (r / d) : ℝ) * (circuitCount Γ d : ℝ) := by
  have hint := congrArg (Int.cast : ℤ → ℝ)
    (mul_primeCircuitClassCount_eq_sum_moebius_mul_circuitCount hΓ hr)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum] at hint
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (primeCircuitClassCount Γ r : ℝ)
      = (r : ℝ)⁻¹ * ((r : ℝ) * (primeCircuitClassCount Γ r : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
    _ = (r : ℝ)⁻¹ * ∑ d ∈ r.divisors,
          (ArithmeticFunction.moebius (r / d) : ℝ) * (circuitCount Γ d : ℝ) := by
          rw [hint]

/-- Counterexample refuting the literal printed `\eqref{primeandcr}` formula (`main.tex:199`)
$$\pi_G(r) = \frac{1}{r} \sum_{d \mid r} \mu\!\left(\frac{r}{d}\right) c_r(G)$$
containing $c_r(G)$ instead of $c_d(G)$ inside the divisor sum: on the finite $3$-regular graph
$K_4$ (`q = 2`) at length `r = 3`, $\pi_{K_4}(3) > 0$ whereas the printed right-hand side evaluates
to $0$. -/
theorem primeandcr_printed_c_r_false :
    ∃ (Γ : SerreGraph.{0, 0}) (_ : Finite Γ.V) (_ : Nonempty Γ.V)
      (q : ℕ) (_hReg : IsRegular Γ (q + 1)) (_ : 1 ≤ q) (r : ℕ),
      1 ≤ r ∧
      (primeCircuitClassCount Γ r : ℝ) ≠
        (r : ℝ)⁻¹ *
          ∑ d ∈ r.divisors,
            (ArithmeticFunction.moebius (r / d) : ℝ) * (circuitCount Γ r : ℝ) := by
  let Γ : SerreGraph.{0, 0} := (⊤ : SimpleGraph (Fin 4)).toSerreGraph
  have hdeg3 : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree (2 + 1) := by
    rw [show (2 + 1 : ℕ) = Fintype.card (Fin 4) - 1 by rw [Fintype.card_fin]]
    exact SimpleGraph.IsRegularOfDegree.top
  have hReg : IsRegular Γ (2 + 1) := SimpleGraph.isRegular_toSerreGraph hdeg3
  have instF : Finite Γ.V := inferInstanceAs (Finite (Fin 4))
  have instN : Nonempty Γ.V := inferInstanceAs (Nonempty (Fin 4))
  let e₀₁ : (⊤ : SimpleGraph (Fin 4)).Dart := ⟨(0, 1), (SimpleGraph.top_adj 0 1).mpr (by decide)⟩
  let e₁₂ : (⊤ : SimpleGraph (Fin 4)).Dart := ⟨(1, 2), (SimpleGraph.top_adj 1 2).mpr (by decide)⟩
  let e₂₀ : (⊤ : SimpleGraph (Fin 4)).Dart := ⟨(2, 0), (SimpleGraph.top_adj 2 0).mpr (by decide)⟩
  have h12 : (e₁₂ : Γ.E) ≠ Γ.rev e₀₁ := by
    intro h
    have h2 : (2 : Fin 4) = 0 := congrArg (fun d : (⊤ : SimpleGraph (Fin 4)).Dart => d.snd) h
    exact absurd h2 (by decide)
  have h20 : (e₂₀ : Γ.E) ≠ Γ.rev e₁₂ := by
    intro h
    have h2 : (0 : Fin 4) = 1 := congrArg (fun d : (⊤ : SimpleGraph (Fin 4)).Dart => d.snd) h
    exact absurd h2 (by decide)
  have h01 : (e₀₁ : Γ.E) ≠ Γ.rev e₂₀ := by
    intro h
    have h2 : (1 : Fin 4) = 2 := congrArg (fun d : (⊤ : SimpleGraph (Fin 4)).Dart => d.snd) h
    exact absurd h2 (by decide)
  have hcl : IsCircuitList Γ [e₀₁, e₁₂, e₂₀] := by
    refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_cons_cons]
      refine ⟨⟨rfl, h12⟩, ?_⟩
      rw [List.isChain_cons_cons]
      exact ⟨⟨rfl, h20⟩, List.isChain_singleton _⟩
    · intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hy
      subst hx hy
      rfl
    · intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hy
      subst hx hy
      exact h01
  let γ₃ : Circuit Γ 3 := circuitOfDarts [e₀₁, e₁₂, e₂₀] rfl hcl
  have hprime₃ : IsPrimeCircuit γ₃ := by
    intro d γ₀ k hk hdr _
    rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
    · have := γ₀.length_pos
      omega
    · obtain ⟨e₀, he₀⟩ := List.length_eq_one_iff.mp (length_circuitDarts γ₀)
      have hloop := (isCircuitList_circuitDarts γ₀).1.2.2 e₀ (by simp [he₀]) e₀ (by simp [he₀])
      change e₀.snd = e₀.fst at hloop
      exact absurd hloop.symm (SimpleGraph.Dart.fst_ne_snd e₀)
    · have : k * 2 ≤ 3 := by nlinarith
      omega
  let c₃ : {c : PrimeCircuitClass Γ // classLength c = 3} :=
    ⟨Quotient.mk (circuitSetoid Γ) ⟨3, γ₃, hprime₃⟩, rfl⟩
  have hfin_dvd : Finite {c : PrimeCircuitClass Γ // classLength c ∣ 3} :=
    finite_primeCircuitClass_of_dvd hReg.isLocallyFinite (by omega)
  have hfin₃ : Finite {c : PrimeCircuitClass Γ // classLength c = 3} :=
    Finite.of_injective (fun c : {c : PrimeCircuitClass Γ // classLength c = 3} =>
      (⟨c.1, by rw [c.2]⟩ : {c : PrimeCircuitClass Γ // classLength c ∣ 3}))
      (fun _ _ h => Subtype.ext
        (congrArg (fun x : {c : PrimeCircuitClass Γ // classLength c ∣ 3} => x.1) h))
  have hpos : 0 < primeCircuitClassCount Γ 3 := by
    rw [primeCircuitClassCount, Nat.card_pos_iff]
    exact ⟨⟨c₃⟩, hfin₃⟩
  have hsum_mu :
      ∑ d ∈ (3 : ℕ).divisors, (ArithmeticFunction.moebius (3 / d) : ℝ) = 0 := by
    rw [Nat.Prime.divisors Nat.prime_three, Finset.sum_pair (by decide),
      show (3 : ℕ) / 1 = 3 from rfl, show (3 : ℕ) / 3 = 1 from rfl,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three,
      ArithmeticFunction.moebius_apply_one]
    norm_num
  refine ⟨Γ, instF, instN, 2, hReg, by omega, 3, by omega, ?_⟩
  intro heq
  rw [← Finset.sum_mul, hsum_mu, zero_mul, mul_zero] at heq
  exact (Nat.cast_pos.mpr hpos).ne' heq

end PrimeCircuits

end Papers.arxiv_2406_17505
