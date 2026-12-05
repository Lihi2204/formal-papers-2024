module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Hyčko, "An algorithm for counting
   number of all (normal) fuzzy subgroups in $U_{6n}$", arXiv:2402.12543v1,
   https://arxiv.org/abs/2402.12543v1. Original paper copyright (c) 2024 Marek Hyčko, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Tactic.Ring

/-!
# The Metacyclic Group $U_{6n}$: Presentation, Canonical Form, and Power Calculus

This module formalizes the family of finite metacyclic groups
$$U_{6n} = \langle a, b \mid a^{2n} = b^3 = 1,\; b a b = a \rangle$$
for positive integers $n \ge 1$ (`[NeZero n]`), realized concretely as the split cyclic-by-cyclic
metacyclic semidirect product
$(\mathbb{Z}/3\mathbb{Z}) \rtimes_{\sigma_{-1}} (\mathbb{Z}/2n\mathbb{Z})$ via
`SplitMetacyclicGroup`:

- **Group realization and presentation** (`U6n`, `U6n.a`, `U6n.b`, `U6nRelators`,
  `u6nPresentedEquiv`): explicit group isomorphism
  `PresentedGroup (U6nRelators n) ≃* U6n n`, defining relations $a^{2n} = 1$, $b^3 = 1$,
  $b a b = a$, commutation identities $b a = a b^2$ and $b^2 a = a b$, cardinality $|U_{6n}| = 6n$,
  and the quotient projection `U6n.projA : U6n n →* Multiplicative (ZMod (2 * n))`.
- **Canonical forms** (`U6n.canonical_eq_iff`, `U6n.exists_unique_canonical`,
  `U6n.exists_unique_canonical_pos`, `U6n.canonical_mul_even`, `U6n.canonical_mul_odd`,
  `U6n.inv_canonical`): unique representation of every element as $a^s b^t$ with
  $0 \le s < 2n$ (or $1 \le s \le 2n$) and $0 \le t < 3$, together with canonical multiplication
  and inversion laws.
- **Power formulas** (`U6n.canonical_pow_of_b_zero`, `U6n.canonical_pow_of_even`,
  `U6n.canonical_pow_of_odd_even`, `U6n.canonical_pow_of_odd_odd`): all four exponentiation laws
  for $(a^s b^t)^k$.

## Main declarations

- `Papers.arxiv_2402_12543.U6n`, `Papers.arxiv_2402_12543.U6n.a`,
  `Papers.arxiv_2402_12543.U6n.b`, `Papers.arxiv_2402_12543.U6nRelators`,
  `Papers.arxiv_2402_12543.u6nPresentedEquiv`.
- `Papers.arxiv_2402_12543.U6n.nat_card`, `Papers.arxiv_2402_12543.U6n.card`,
  `Papers.arxiv_2402_12543.U6n.projA`, `Papers.arxiv_2402_12543.U6n.exists_unique_canonical`,
  `Papers.arxiv_2402_12543.U6n.exists_unique_canonical_pos`.
- `Papers.arxiv_2402_12543.U6n.canonical_pow_of_b_zero`,
  `Papers.arxiv_2402_12543.U6n.canonical_pow_of_even`,
  `Papers.arxiv_2402_12543.U6n.canonical_pow_of_odd_even`,
  `Papers.arxiv_2402_12543.U6n.canonical_pow_of_odd_odd`.

## Source correspondence

Formalizes Section 1 (Preliminaries: presentation, canonical forms, and power formulas for $U_{6n}$)
of Marek Hyčko, *"An algorithm for counting number of all (normal) fuzzy subgroups in $U_{6n}$"*,
`arXiv:2402.12543v1` (`main.tex`, lines 68–88).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_12543

private lemma negOne_pow_two_mul (n : ℕ) : (-1 : (ZMod 3)ˣ) ^ (2 * n) = 1 := by
  rw [pow_mul, (by decide : (-1 : (ZMod 3)ˣ) ^ 2 = 1), one_pow]

/-- The finite metacyclic group $U_{6n} = \langle a, b \mid a^{2n} = b^3 = 1,\, bab = a \rangle$,
realized as $(\mathbb{Z}/3\mathbb{Z}) \rtimes_{\sigma_{-1}} (\mathbb{Z}/2n\mathbb{Z})$. -/
abbrev U6n (n : ℕ) : Type :=
  SplitMetacyclicGroup 3 (2 * n) (-1)
    (by rw [pow_mul, (by decide : (-1 : (ZMod 3)ˣ) ^ 2 = 1), one_pow])

namespace U6n

/-- Canonical generator $a$ of order $2n$ in $U_{6n}$. -/
@[expose] def a (n : ℕ) : U6n n :=
  SplitMetacyclicGroup.s 3 (2 * n) (-1) _

/-- Unfolding equation for `U6n.a`. -/
theorem a_def (n : ℕ) :
    a n = SplitMetacyclicGroup.s 3 (2 * n) (-1)
      (by rw [pow_mul, (by decide : (-1 : (ZMod 3)ˣ) ^ 2 = 1), one_pow]) :=
  rfl

/-- Canonical generator $b$ of order $3$ in $U_{6n}$. -/
@[expose] def b (n : ℕ) : U6n n :=
  SplitMetacyclicGroup.a 3 (2 * n) (-1) _

/-- Unfolding equation for `U6n.b`. -/
theorem b_def (n : ℕ) :
    b n = SplitMetacyclicGroup.a 3 (2 * n) (-1)
      (by rw [pow_mul, (by decide : (-1 : (ZMod 3)ˣ) ^ 2 = 1), one_pow]) :=
  rfl

@[simp] lemma left_a (n : ℕ) : (a n).left = 1 := rfl

@[simp] lemma right_a (n : ℕ) : (a n).right = Multiplicative.ofAdd (1 : ZMod (2 * n)) := rfl

@[simp] lemma left_b (n : ℕ) : (b n).left = Multiplicative.ofAdd (1 : ZMod 3) := rfl

@[simp] lemma right_b (n : ℕ) : (b n).right = 1 := rfl

instance instNontrivial (n : ℕ) : Nontrivial (U6n n) :=
  Function.Injective.nontrivial SemidirectProduct.inl_injective

instance instFintype (n : ℕ) [NeZero n] : Fintype (U6n n) := by
  have : NeZero (2 * n) := NeZero.mul
  exact Fintype.ofEquiv
    (Multiplicative (ZMod 3) × Multiplicative (ZMod (2 * n)))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun g ↦ (g.left, g.right)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

lemma b_ne_one (n : ℕ) : b n ≠ 1 := by
  intro h
  have hl := congrArg (fun z : U6n n ↦ Multiplicative.toAdd z.left) h
  simp at hl

lemma a_ne_one (n : ℕ) [NeZero n] : a n ≠ 1 := by
  have hn : n ≠ 0 := NeZero.ne n
  have h1 : (1 : ZMod (2 * n)) ≠ 0 := by
    intro h0
    rw [← Nat.cast_one, ZMod.natCast_eq_zero_iff] at h0
    have h2n : 2 * n = 1 := Nat.dvd_one.mp h0
    omega
  intro h
  have hr := congrArg (fun z : U6n n ↦ Multiplicative.toAdd z.right) h
  simp only [right_a, SemidirectProduct.one_right, toAdd_ofAdd, toAdd_one] at hr
  exact h1 hr

/-- Every power `(a n) ^ s` lies in the right factor `SemidirectProduct.inr`. -/
lemma a_pow_eq_inr (n s : ℕ) :
    (a n) ^ s = SemidirectProduct.inr (Multiplicative.ofAdd (s : ZMod (2 * n))) := by
  rw [a_def, SplitMetacyclicGroup.s_def, ← map_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [nsmul_eq_mul]

/-- Every power `(b n) ^ t` lies in the normal base factor `SemidirectProduct.inl`. -/
lemma b_pow_eq_inl (n t : ℕ) :
    (b n) ^ t = SemidirectProduct.inl (Multiplicative.ofAdd (t : ZMod 3)) := by
  rw [b_def, SplitMetacyclicGroup.a_def, ← map_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [nsmul_eq_mul]

/-- First defining relation $a^{2n} = 1$ in $U_{6n}$. -/
@[simp] theorem a_pow_two_mul (n : ℕ) : (a n) ^ (2 * n) = 1 := by
  rw [a_pow_eq_inr, ZMod.natCast_self, ofAdd_zero, map_one]

/-- Second defining relation $b^3 = 1$ in $U_{6n}$. -/
@[simp] theorem b_pow_three (n : ℕ) : (b n) ^ 3 = 1 := by
  rw [b_pow_eq_inl, (by decide : ((3 : ℕ) : ZMod 3) = 0), ofAdd_zero, map_one]

/-- Third defining relation $b a b = a$ in $U_{6n}$. -/
theorem b_mul_a_mul_b (n : ℕ) : b n * a n * b n = a n := by
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by simp)
  have hba : (b n * a n).right = Multiplicative.ofAdd (1 : ZMod (2 * n)) := by
    simp
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, hba, left_b,
    ← (Int.cast_one : ((1 : ℤ) : ZMod (2 * n)) = 1),
    SplitMetacyclicGroup.action_ofAdd_intCast]
  simp

/-- Commutation law $b a = a b^2$ in $U_{6n}$. -/
theorem b_mul_a (n : ℕ) : b n * a n = a n * (b n) ^ 2 := by
  calc b n * a n = (b n * a n * b n) * (b n) ^ 2 := by
        rw [mul_assoc (b n * a n) (b n) ((b n) ^ 2), ← pow_succ', b_pow_three, mul_one]
    _ = a n * (b n) ^ 2 := by rw [b_mul_a_mul_b]

/-- Commutation law $b^2 a = a b$ in $U_{6n}$. -/
theorem b_sq_mul_a (n : ℕ) : (b n) ^ 2 * a n = a n * b n := by
  calc (b n) ^ 2 * a n = b n * (b n * a n) := by rw [sq, mul_assoc]
    _ = b n * (a n * (b n) ^ 2) := by rw [b_mul_a]
    _ = (b n * a n * b n) * b n := by rw [sq]; group
    _ = a n * b n := by rw [b_mul_a_mul_b]

/-- Natural-number cardinality $|U_{6n}| = 6n$. -/
theorem nat_card (n : ℕ) : Nat.card (U6n n) = 6 * n := by
  rw [SplitMetacyclicGroup.nat_card]
  omega

/-- Finite cardinality $|U_{6n}| = 6n$ for positive $n$. -/
theorem card (n : ℕ) [NeZero n] : Fintype.card (U6n n) = 6 * n := by
  rw [← Nat.card_eq_fintype_card, nat_card]

/-- Quotient projection $U_{6n} \to \mathbb{Z}/2n\mathbb{Z}$ sending
$a^s b^t \mapsto s \bmod 2n$. -/
@[expose] def projA (n : ℕ) : U6n n →* Multiplicative (ZMod (2 * n)) :=
  SemidirectProduct.rightHom

/-- Unfolding equation for `U6n.projA`. -/
theorem projA_def (n : ℕ) :
    projA n = SemidirectProduct.rightHom :=
  rfl

@[simp] lemma projA_a (n : ℕ) :
    projA n (a n) = Multiplicative.ofAdd (1 : ZMod (2 * n)) :=
  rfl

@[simp] lemma projA_b (n : ℕ) : projA n (b n) = 1 :=
  rfl

@[simp] lemma projA_canonical (n s t : ℕ) :
    projA n ((a n) ^ s * (b n) ^ t) = Multiplicative.ofAdd (s : ZMod (2 * n)) := by
  rw [map_mul, map_pow, map_pow, projA_a, projA_b, one_pow, mul_one]
  apply Multiplicative.toAdd.injective
  simp [nsmul_eq_mul]

/-- Order of the generator $a$ in $U_{6n}$ for $n \ge 1$: $\mathrm{ord}(a) = 2n$. -/
theorem orderOf_a (n : ℕ) [NeZero n] : orderOf (a n) = 2 * n := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  rw [orderOf_eq_iff h2n]
  refine ⟨a_pow_two_mul n, fun m hm0 hmlt hm ↦ ?_⟩
  have hright := congrArg (fun z : U6n n ↦ Multiplicative.toAdd z.right) hm
  rw [a_pow_eq_inr, SemidirectProduct.right_inr, SemidirectProduct.one_right, toAdd_ofAdd,
    toAdd_one] at hright
  have hdvd : 2 * n ∣ m := (ZMod.natCast_eq_zero_iff m (2 * n)).mp hright
  exact absurd (Nat.le_of_dvd hmlt hdvd) (not_le_of_gt hm0)

/-- Order of the generator $b$ in $U_{6n}$: $\mathrm{ord}(b) = 3$. -/
theorem orderOf_b (n : ℕ) : orderOf (b n) = 3 := by
  rw [orderOf_eq_iff (by decide : 0 < 3)]
  refine ⟨b_pow_three n, fun m hm0 hmlt hm ↦ ?_⟩
  have hleft := congrArg (fun z : U6n n ↦ Multiplicative.toAdd z.left) hm
  rw [b_pow_eq_inl, SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd,
    toAdd_one] at hleft
  have hdvd : 3 ∣ m := (ZMod.natCast_eq_zero_iff m 3).mp hleft
  exact absurd (Nat.le_of_dvd hmlt hdvd) (not_le_of_gt hm0)

end U6n

/-! ### Group Presentation $\langle a, b \mid a^{2n} = b^3 = 1,\, bab = a \rangle \simeq* U_{6n}$ -/

/-- The three defining relators $\{a^{2n}, b^3, b a b a^{-1}\}$ in the free group on $\{a, b\}$. -/
@[expose] def U6nRelators (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ (2 * n), FreeGroup.of 1 ^ 3,
    FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹}

private lemma conj_pow_eq_of_bab {G : Type*} [Group G] {x y : G}
    (hbab : y * x * y = x) (hy3 : y ^ 3 = 1) (k : ℤ) :
    x ^ k * y * (x ^ k)⁻¹ = if Even k then y else y⁻¹ := by
  have hyinv : y ^ 2 = y⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, hy3]
  have hyx : x * y⁻¹ = y * x := by
    calc x * y⁻¹ = (y * x * y) * y⁻¹ := by rw [hbab]
      _ = y * x := by group
  have hstep1 : x * y * x⁻¹ = y⁻¹ := by
    calc x * y * x⁻¹ = (y * x * y) * y * x⁻¹ := by rw [hbab]
      _ = y * x * y ^ 2 * x⁻¹ := by rw [sq]; group
      _ = y * (x * y⁻¹) * x⁻¹ := by rw [hyinv]; group
      _ = y * (y * x) * x⁻¹ := by rw [hyx]
      _ = y ^ 2 := by rw [sq]; group
      _ = y⁻¹ := hyinv
  have hstep1_inv : x * y⁻¹ * x⁻¹ = y := by
    calc x * y⁻¹ * x⁻¹ = (x * y * x⁻¹)⁻¹ := by group
      _ = (y⁻¹)⁻¹ := by rw [hstep1]
      _ = y := inv_inv y
  have hstep_neg1 : x⁻¹ * y * x = y⁻¹ := by
    calc x⁻¹ * y * x = x⁻¹ * (y * x * y) * y⁻¹ := by group
      _ = x⁻¹ * x * y⁻¹ := by rw [hbab]
      _ = y⁻¹ := by group
  have hnat : ∀ m : ℕ, x ^ m * y * (x ^ m)⁻¹ = if Even m then y else y⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc x (x ^ m) y, mul_assoc x ((x ^ m) * y) _,
        mul_inv_rev, ← mul_assoc (x ^ m * y) (x ^ m)⁻¹ x⁻¹, ih]
      by_cases hm : Even m
      · have hm1 : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
        simp only [hm, hm1, ↓reduceIte]
        rw [← mul_assoc, hstep1]
      · have hm1 : Even (m + 1) := by simpa [Nat.even_add_one] using hm
        simp only [hm, hm1, ↓reduceIte]
        rw [← mul_assoc, hstep1_inv]
  have hnat_inv : ∀ r : ℕ, (x ^ r)⁻¹ * y * x ^ r = if Even r then y else y⁻¹ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_inv_rev, mul_assoc (x ^ r)⁻¹ x⁻¹ y, mul_assoc (x ^ r)⁻¹ (x⁻¹ * y) _,
        ← mul_assoc (x⁻¹ * y) x (x ^ r), hstep_neg1]
      by_cases hr : Even r
      · have hr1 : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using hr
        simp only [hr1, ↓reduceIte]
        have ih' : (x ^ r)⁻¹ * y⁻¹ * x ^ r = y⁻¹ := by
          calc (x ^ r)⁻¹ * y⁻¹ * x ^ r = ((x ^ r)⁻¹ * y * x ^ r)⁻¹ := by group
            _ = y⁻¹ := by simp [ih, hr]
        rw [← mul_assoc, ih']
      · have hr1 : Even (r + 1) := by simpa [Nat.even_add_one] using hr
        simp only [hr1, ↓reduceIte]
        have ih' : (x ^ r)⁻¹ * y⁻¹ * x ^ r = y := by
          calc (x ^ r)⁻¹ * y⁻¹ * x ^ r = ((x ^ r)⁻¹ * y * x ^ r)⁻¹ := by group
            _ = (y⁻¹)⁻¹ := by simp [ih, hr]
            _ = y := inv_inv y
        rw [← mul_assoc, ih']
  rcases k with m | m
  · simp [hnat m]
  · have hm_even : Even (Int.negSucc m) ↔ Even (m + 1) := by
      rw [Int.negSucc_eq, Int.even_iff, Nat.even_iff]
      omega
    rw [zpow_negSucc, inv_inv, hnat_inv (m + 1)]
    by_cases hm1 : Even (m + 1)
    · have hneg : Even (Int.negSucc m) := hm_even.mpr hm1
      simp [hm1, hneg]
    · have hneg : ¬ Even (Int.negSucc m) := fun h ↦ hm1 (hm_even.mp h)
      simp [hm1, hneg]

private lemma presented_pa_pow (n : ℕ) :
    (PresentedGroup.of (0 : Fin 2) : PresentedGroup (U6nRelators n)) ^ (2 * n) = 1 := by
  have hmem : FreeGroup.of (0 : Fin 2) ^ (2 * n) ∈ U6nRelators n := Set.mem_insert _ _
  simpa [PresentedGroup.of] using PresentedGroup.one_of_mem hmem

private lemma presented_pb_pow (n : ℕ) :
    (PresentedGroup.of (1 : Fin 2) : PresentedGroup (U6nRelators n)) ^ 3 = 1 := by
  have hmem : FreeGroup.of (1 : Fin 2) ^ 3 ∈ U6nRelators n :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  simpa [PresentedGroup.of] using PresentedGroup.one_of_mem hmem

private lemma presented_pbab (n : ℕ) :
    (PresentedGroup.of (1 : Fin 2) : PresentedGroup (U6nRelators n)) *
      PresentedGroup.of 0 * PresentedGroup.of 1 = PresentedGroup.of 0 := by
  have hmem :
      FreeGroup.of (1 : Fin 2) * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ ∈
        U6nRelators n :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h1 :
      (PresentedGroup.of (1 : Fin 2) : PresentedGroup (U6nRelators n)) *
        PresentedGroup.of 0 * PresentedGroup.of 1 * (PresentedGroup.of 0)⁻¹ = 1 := by
    simpa [PresentedGroup.of] using PresentedGroup.one_of_mem hmem
  exact eq_of_mul_inv_eq_one h1

private def presentedFromZMod3 (n : ℕ) :
    Multiplicative (ZMod 3) →* PresentedGroup (U6nRelators n) :=
  (ZMod.lift 3
    ⟨zmultiplesHom (Additive (PresentedGroup (U6nRelators n)))
      (Additive.ofMul (PresentedGroup.of 1)),
    by
      change ((3 : ℕ) : ℤ) • Additive.ofMul (PresentedGroup.of (1 : Fin 2) :
        PresentedGroup (U6nRelators n)) = 0
      rw [natCast_zsmul, ← ofMul_pow, presented_pb_pow n, ofMul_one]⟩).toMultiplicativeLeft

private def presentedFromZMod2n (n : ℕ) :
    Multiplicative (ZMod (2 * n)) →* PresentedGroup (U6nRelators n) :=
  (ZMod.lift (2 * n)
    ⟨zmultiplesHom (Additive (PresentedGroup (U6nRelators n)))
      (Additive.ofMul (PresentedGroup.of 0)),
    by
      change ((2 * n : ℕ) : ℤ) • Additive.ofMul (PresentedGroup.of (0 : Fin 2) :
        PresentedGroup (U6nRelators n)) = 0
      rw [natCast_zsmul, ← ofMul_pow, presented_pa_pow n, ofMul_one]⟩).toMultiplicativeLeft

private lemma presentedFromZMod3_ofAdd (n : ℕ) (z : ℤ) :
    presentedFromZMod3 n (Multiplicative.ofAdd (z : ZMod 3)) =
      (PresentedGroup.of (1 : Fin 2) : PresentedGroup (U6nRelators n)) ^ z := by
  simp [presentedFromZMod3]

private lemma presentedFromZMod2n_ofAdd (n : ℕ) (z : ℤ) :
    presentedFromZMod2n n (Multiplicative.ofAdd (z : ZMod (2 * n))) =
      (PresentedGroup.of (0 : Fin 2) : PresentedGroup (U6nRelators n)) ^ z := by
  simp [presentedFromZMod2n]

private lemma presented_semidirect_compat (n : ℕ)
    (y : Multiplicative (ZMod (2 * n))) (x : Multiplicative (ZMod 3)) :
    presentedFromZMod3 n
        (SplitMetacyclicGroup.action 3 (2 * n) (-1) (negOne_pow_two_mul n) y x) =
      presentedFromZMod2n n y * presentedFromZMod3 n x * (presentedFromZMod2n n y)⁻¹ := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  have hy : y = Multiplicative.ofAdd (k : ZMod (2 * n)) :=
    Multiplicative.toAdd.injective hk.symm
  have hx : x = Multiplicative.ofAdd (j : ZMod 3) :=
    Multiplicative.toAdd.injective hj.symm
  subst hy hx
  rw [SplitMetacyclicGroup.action_ofAdd_intCast, presentedFromZMod2n_ofAdd,
    presentedFromZMod3_ofAdd]
  have hconj :
      (PresentedGroup.of (0 : Fin 2) : PresentedGroup (U6nRelators n)) ^ k *
        PresentedGroup.of 1 ^ j * (PresentedGroup.of 0 ^ k)⁻¹ =
      (PresentedGroup.of 0 ^ k * PresentedGroup.of 1 * (PresentedGroup.of 0 ^ k)⁻¹) ^ j := by
    rw [conj_zpow]
  rw [hconj, conj_pow_eq_of_bab (presented_pbab n) (presented_pb_pow n) k]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm_even : Even (m + m) := ⟨m, rfl⟩
    have hu : ((((-1 : (ZMod 3)ˣ) ^ (m + m) : (ZMod 3)ˣ) : ZMod 3)) = 1 := by
      rw [← two_mul, zpow_mul, zpow_two, (by decide : (-1 : (ZMod 3)ˣ) * (-1) = 1), one_zpow,
        Units.val_one]
    simp [hm_even, hu, presentedFromZMod3_ofAdd]
  · have hm_odd : ¬ Even (2 * m + 1) := by simp
    have hu : ((((-1 : (ZMod 3)ˣ) ^ (2 * m + 1) : (ZMod 3)ˣ) : ZMod 3)) = -1 := by
      rw [zpow_add, zpow_mul, zpow_two, (by decide : (-1 : (ZMod 3)ˣ) * (-1) = 1), one_zpow,
        one_mul, zpow_one, Units.val_neg, Units.val_one]
    have hnegj : ((-1 : ZMod 3) * (j : ZMod 3)) = ((-j : ℤ) : ZMod 3) := by push_cast; ring
    simp only [hm_odd, ↓reduceIte, hu, hnegj, presentedFromZMod3_ofAdd, zpow_neg, inv_zpow]

/-- Explicit isomorphism between the finitely presented group
$\langle a, b \mid a^{2n} = b^3 = 1,\, bab = a \rangle$ and `U6n n`. -/
def u6nPresentedEquiv (n : ℕ) : PresentedGroup (U6nRelators n) ≃* U6n n :=
  let toU6n : PresentedGroup (U6nRelators n) →* U6n n :=
    PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then U6n.a n else U6n.b n) (by
      intro r hr
      rcases hr with rfl | rfl | rfl
      · simp [U6n.a_pow_two_mul]
      · simp [U6n.b_pow_three]
      · simp [U6n.b_mul_a_mul_b])
  let fromU6n : U6n n →* PresentedGroup (U6nRelators n) :=
    SemidirectProduct.lift (presentedFromZMod3 n) (presentedFromZMod2n n)
      (fun g ↦ MonoidHom.ext fun x ↦ presented_semidirect_compat n g x)
  { toFun := toU6n
    invFun := fromU6n
    map_mul' := toU6n.map_mul
    left_inv := fun x ↦ by
      have hcomp : fromU6n.comp toU6n = MonoidHom.id _ := by
        refine PresentedGroup.ext fun i ↦ ?_
        fin_cases i
        · change fromU6n (toU6n (PresentedGroup.of 0)) = PresentedGroup.of 0
          have ha : toU6n (PresentedGroup.of 0) = U6n.a n := by simp [toU6n]
          rw [ha, U6n.a_def, SplitMetacyclicGroup.s_def]
          simpa [fromU6n] using presentedFromZMod2n_ofAdd n 1
        · change fromU6n (toU6n (PresentedGroup.of 1)) = PresentedGroup.of 1
          have hb : toU6n (PresentedGroup.of 1) = U6n.b n := by simp [toU6n]
          rw [hb, U6n.b_def, SplitMetacyclicGroup.a_def]
          simpa [fromU6n] using presentedFromZMod3_ofAdd n 1
      exact DFunLike.congr_fun hcomp x
    right_inv := fun g ↦ by
      have ha : toU6n (fromU6n (U6n.a n)) = U6n.a n := by
        rw [U6n.a_def, SplitMetacyclicGroup.s_def]
        have h1 : fromU6n (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (2 * n)))) =
            PresentedGroup.of 0 := by
          simpa [fromU6n] using presentedFromZMod2n_ofAdd n 1
        rw [h1]
        simp [toU6n, U6n.a_def, SplitMetacyclicGroup.s_def]
      have hb : toU6n (fromU6n (U6n.b n)) = U6n.b n := by
        rw [U6n.b_def, SplitMetacyclicGroup.a_def]
        have h1 : fromU6n (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 3))) =
            PresentedGroup.of 1 := by
          simpa [fromU6n] using presentedFromZMod3_ofAdd n 1
        rw [h1]
        simp [toU6n, U6n.b_def, SplitMetacyclicGroup.a_def]
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd g.right)
      obtain ⟨j, hj⟩ := ZMod.intCast_surjective (Multiplicative.toAdd g.left)
      have hg : g = (U6n.b n) ^ j * (U6n.a n) ^ k := by
        refine SemidirectProduct.ext ?_ ?_
        · have hbj : ((U6n.b n) ^ j).left = Multiplicative.ofAdd (j : ZMod 3) := by
            rw [U6n.b_def, SplitMetacyclicGroup.a_def, ← map_zpow, SemidirectProduct.left_inl]
            apply Multiplicative.toAdd.injective
            simp [zsmul_eq_mul]
          have hak : ((U6n.a n) ^ k).left = 1 := by
            rw [U6n.a_def, SplitMetacyclicGroup.s_def, ← map_zpow, SemidirectProduct.left_inr]
          have hakr : ((U6n.b n) ^ j).right = 1 := by
            rw [U6n.b_def, SplitMetacyclicGroup.a_def, ← map_zpow, SemidirectProduct.right_inl]
          simp only [SemidirectProduct.mul_left, hbj, hak, hakr, map_one, mul_one]
          exact Multiplicative.toAdd.injective hj.symm
        · have hbjr : ((U6n.b n) ^ j).right = 1 := by
            rw [U6n.b_def, SplitMetacyclicGroup.a_def, ← map_zpow, SemidirectProduct.right_inl]
          have hakr : ((U6n.a n) ^ k).right = Multiplicative.ofAdd (k : ZMod (2 * n)) := by
            rw [U6n.a_def, SplitMetacyclicGroup.s_def, ← map_zpow, SemidirectProduct.right_inr]
            apply Multiplicative.toAdd.injective
            simp [zsmul_eq_mul]
          rw [SemidirectProduct.mul_right, hbjr, hakr, one_mul]
          exact Multiplicative.toAdd.injective hk.symm
      rw [hg, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, ha, hb] }

@[simp] lemma u6nPresentedEquiv_of_zero (n : ℕ) :
    u6nPresentedEquiv n (PresentedGroup.of 0) = U6n.a n := by
  simp [u6nPresentedEquiv]

@[simp] lemma u6nPresentedEquiv_of_one (n : ℕ) :
    u6nPresentedEquiv n (PresentedGroup.of 1) = U6n.b n := by
  simp [u6nPresentedEquiv]

/-! ### Canonical Form $a^s b^t$, Multiplication, Inversion, and Power Calculus -/

namespace U6n

/-- Coordinates of a canonical word `(a n) ^ s * (b n) ^ t` inside `U6n n`. -/
lemma canonical_coords (n s t : ℕ) :
    ((a n) ^ s * (b n) ^ t).left =
        Multiplicative.ofAdd ((((-1 : (ZMod 3)ˣ) ^ s : (ZMod 3)ˣ) : ZMod 3) * (t : ZMod 3)) ∧
      ((a n) ^ s * (b n) ^ t).right = Multiplicative.ofAdd (s : ZMod (2 * n)) := by
  rw [a_pow_eq_inr, b_pow_eq_inl]
  refine ⟨?_, ?_⟩
  · rw [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.left_inl, one_mul, ← Int.cast_natCast s,
      SplitMetacyclicGroup.action_ofAdd_intCast, zpow_natCast]
  · simp [SemidirectProduct.mul_right]

/-- Modulo reduction of $a$-exponents: `(a n) ^ s = (a n) ^ (s % (2 * n))`. -/
lemma a_pow_mod (n s : ℕ) : (a n) ^ s = (a n) ^ (s % (2 * n)) := by
  conv_lhs => rw [← Nat.div_add_mod s (2 * n), pow_add, pow_mul, a_pow_two_mul, one_pow, one_mul]

/-- Modulo reduction of $b$-exponents: `(b n) ^ t = (b n) ^ (t % 3)`. -/
lemma b_pow_mod (n t : ℕ) : (b n) ^ t = (b n) ^ (t % 3) := by
  conv_lhs => rw [← Nat.div_add_mod t 3, pow_add, pow_mul, b_pow_three, one_pow, one_mul]

/-- Modulo reduction of exponents in canonical form:
`(a n) ^ s * (b n) ^ t = (a n) ^ (s % (2 * n)) * (b n) ^ (t % 3)`. -/
lemma canonical_mod (n s t : ℕ) :
    (a n) ^ s * (b n) ^ t = (a n) ^ (s % (2 * n)) * (b n) ^ (t % 3) := by
  rw [a_pow_mod, b_pow_mod]

/-- Uniqueness of canonical form $a^s b^t$ for $0 \le s < 2n$ and $0 \le t < 3$. -/
theorem canonical_eq_iff (n : ℕ) [NeZero n] {s₁ s₂ : ℕ} (hs₁ : s₁ < 2 * n) (hs₂ : s₂ < 2 * n)
    {t₁ t₂ : ℕ} (ht₁ : t₁ < 3) (ht₂ : t₂ < 3) :
    (a n) ^ s₁ * (b n) ^ t₁ = (a n) ^ s₂ * (b n) ^ t₂ ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  have : NeZero (2 * n) := NeZero.mul
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hr := congrArg (fun z : U6n n ↦ Multiplicative.toAdd z.right) h
  rw [(canonical_coords n s₁ t₁).2, (canonical_coords n s₂ t₂).2, toAdd_ofAdd, toAdd_ofAdd] at hr
  have hs : s₁ = s₂ := by
    have hv := congrArg ZMod.val hr
    rwa [ZMod.val_natCast_of_lt hs₁, ZMod.val_natCast_of_lt hs₂] at hv
  subst hs
  refine ⟨rfl, ?_⟩
  have hl := congrArg (fun z : U6n n ↦ Multiplicative.toAdd z.left) h
  rw [(canonical_coords n s₁ t₁).1, (canonical_coords n s₁ t₂).1, toAdd_ofAdd, toAdd_ofAdd] at hl
  let u : ZMod 3 := ((((-1 : (ZMod 3)ˣ) ^ s₁ : (ZMod 3)ˣ) : ZMod 3))
  have hu : u * u = 1 := by
    dsimp only [u]
    rw [← Units.val_mul, ← pow_add, ← two_mul, pow_mul,
      (by decide : (-1 : (ZMod 3)ˣ) ^ 2 = 1), one_pow, Units.val_one]
  have ht_zmod : (t₁ : ZMod 3) = (t₂ : ZMod 3) := by
    calc (t₁ : ZMod 3) = (u * u) * (t₁ : ZMod 3) := by rw [hu, one_mul]
      _ = u * (u * (t₁ : ZMod 3)) := mul_assoc u u _
      _ = u * (u * (t₂ : ZMod 3)) := by rw [hl]
      _ = (u * u) * (t₂ : ZMod 3) := (mul_assoc u u _).symm
      _ = (t₂ : ZMod 3) := by rw [hu, one_mul]
  have hv := congrArg ZMod.val ht_zmod
  rwa [ZMod.val_natCast_of_lt ht₁, ZMod.val_natCast_of_lt ht₂] at hv

/-- Unique canonical representation of every $g \in U_{6n}$ as $a^s b^t$ with
$s \in \{0, \dots, 2n-1\}$ and $t \in \{0, 1, 2\}$. -/
theorem exists_unique_canonical (n : ℕ) [NeZero n] (g : U6n n) :
    ∃! p : Fin (2 * n) × Fin 3, g = (a n) ^ p.1.1 * (b n) ^ p.2.1 := by
  have : NeZero (2 * n) := NeZero.mul
  let s : ℕ := (Multiplicative.toAdd g.right).val
  have hs : s < 2 * n := (Multiplicative.toAdd g.right).val_lt
  let u : ZMod 3 := ((((-1 : (ZMod 3)ˣ) ^ s : (ZMod 3)ˣ) : ZMod 3))
  have hu : u * u = 1 := by
    dsimp only [u]
    rw [← Units.val_mul, ← pow_add, ← two_mul, pow_mul,
      (by decide : (-1 : (ZMod 3)ˣ) ^ 2 = 1), one_pow, Units.val_one]
  let tZ : ZMod 3 := u * Multiplicative.toAdd g.left
  let t : ℕ := tZ.val
  have ht : t < 3 := tZ.val_lt
  have hrep_fn : ∀ (s' t' : ℕ), s' = s → t' = t → g = (a n) ^ s' * (b n) ^ t' := by
    rintro s' t' rfl rfl
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (Multiplicative.toAdd.injective ?_)
    · rw [(canonical_coords n s t).1, toAdd_ofAdd]
      change Multiplicative.toAdd g.left = u * (t : ZMod 3)
      rw [show (t : ZMod 3) = tZ from ZMod.natCast_zmod_val tZ]
      dsimp only [tZ]
      rw [← mul_assoc, hu, one_mul]
    · rw [(canonical_coords n s t).2, toAdd_ofAdd]
      exact (ZMod.natCast_zmod_val (Multiplicative.toAdd g.right)).symm
  refine ⟨(⟨s, hs⟩, ⟨t, ht⟩), hrep_fn s t rfl rfl, ?_⟩
  rintro ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩ hg'
  have heq : (a n) ^ s' * (b n) ^ t' = (a n) ^ s * (b n) ^ t :=
    hg'.symm.trans (hrep_fn s t rfl rfl)
  obtain ⟨rfl, rfl⟩ := (canonical_eq_iff n hs' hs ht' ht).mp heq
  rfl

/-- Equivalent positive-exponent canonical representation of every $g \in U_{6n}$ as $a^s b^t$
with $s \in \{1, 2, \dots, 2n\}$ and $t \in \{0, 1, 2\}$. -/
theorem exists_unique_canonical_pos (n : ℕ) [NeZero n] (g : U6n n) :
    ∃! p : {s : ℕ // 1 ≤ s ∧ s ≤ 2 * n} × Fin 3, g = (a n) ^ p.1.1 * (b n) ^ p.2.1 := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  obtain ⟨⟨⟨s, hs⟩, t⟩, hrep, huniq⟩ := exists_unique_canonical n g
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨(⟨2 * n, h2n, le_rfl⟩, t), ?_, ?_⟩
    · simpa using hrep
    · rintro ⟨⟨s', hs'1, hs'2⟩, t'⟩ hg'
      rcases lt_or_eq_of_le hs'2 with hs'lt | rfl
      · have hzero := huniq (⟨s', hs'lt⟩, t') hg'
        have hs'0 : s' = 0 := congrArg (fun p ↦ p.1.1) hzero
        omega
      · have hg2 : g = (a n) ^ 0 * (b n) ^ t'.1 := by simpa using hg'
        have ht'eq := huniq (⟨0, h2n⟩, t') hg2
        have hteq : t' = t := congrArg Prod.snd ht'eq
        subst hteq
        rfl
  · have hspos : 1 ≤ s := Nat.pos_of_ne_zero hs0
    refine ⟨(⟨s, hspos, le_of_lt hs⟩, t), hrep, ?_⟩
    rintro ⟨⟨s', hs'1, hs'2⟩, t'⟩ hg'
    rcases lt_or_eq_of_le hs'2 with hs'lt | rfl
    · have hp := huniq (⟨s', hs'lt⟩, t') hg'
      have hseq : s' = s := congrArg (fun p ↦ p.1.1) hp
      have hteq : t' = t := congrArg Prod.snd hp
      subst hseq hteq
      rfl
    · have hg2 : g = (a n) ^ 0 * (b n) ^ t'.1 := by simpa using hg'
      have hp := huniq (⟨0, h2n⟩, t') hg2
      have hs0' : 0 = s := congrArg (fun p ↦ p.1.1) hp
      exact absurd hs0'.symm hs0

private lemma b_mul_a_pow_one (n s : ℕ) :
    b n * (a n) ^ s = (a n) ^ s * (b n) ^ (if Even s then 1 else 2) := by
  induction s with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih]
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp only [hm, hm1, ↓reduceIte, pow_one]
      rw [mul_assoc, b_mul_a, ← mul_assoc]
    · have hm1 : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp only [hm, hm1, ↓reduceIte, pow_one]
      rw [mul_assoc, b_sq_mul_a, ← mul_assoc]

private lemma b_pow_mul_a_pow (n t s : ℕ) :
    (b n) ^ t * (a n) ^ s = (a n) ^ s * (b n) ^ (if Even s then t else 2 * t) := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, b_mul_a_pow_one, ← mul_assoc, ih, mul_assoc, ← pow_add]
    by_cases hs : Even s
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte]
      rw [mul_add, mul_one]

/-- Multiplication of canonical elements when the second $a$-exponent $s_2$ is even:
$(a^{s_1} b^{t_1})(a^{s_2} b^{t_2}) = a^{s_1 + s_2} b^{t_1 + t_2}$. -/
theorem canonical_mul_even (n s₁ t₁ s₂ t₂ : ℕ) (hs₂ : Even s₂) :
    ((a n) ^ s₁ * (b n) ^ t₁) * ((a n) ^ s₂ * (b n) ^ t₂) =
      (a n) ^ (s₁ + s₂) * (b n) ^ (t₁ + t₂) := by
  calc ((a n) ^ s₁ * (b n) ^ t₁) * ((a n) ^ s₂ * (b n) ^ t₂)
      = (a n) ^ s₁ * ((b n) ^ t₁ * (a n) ^ s₂) * (b n) ^ t₂ := by group
    _ = (a n) ^ s₁ * ((a n) ^ s₂ * (b n) ^ t₁) * (b n) ^ t₂ := by
        rw [b_pow_mul_a_pow]
        simp only [hs₂, ↓reduceIte]
    _ = (a n) ^ (s₁ + s₂) * (b n) ^ (t₁ + t₂) := by
        rw [pow_add, pow_add]; group

/-- Multiplication of canonical elements when the second $a$-exponent $s_2$ is odd:
$(a^{s_1} b^{t_1})(a^{s_2} b^{t_2}) = a^{s_1 + s_2} b^{2 t_1 + t_2}$. -/
theorem canonical_mul_odd (n s₁ t₁ s₂ t₂ : ℕ) (hs₂ : Odd s₂) :
    ((a n) ^ s₁ * (b n) ^ t₁) * ((a n) ^ s₂ * (b n) ^ t₂) =
      (a n) ^ (s₁ + s₂) * (b n) ^ (2 * t₁ + t₂) := by
  have hne : ¬ Even s₂ := Nat.not_even_iff_odd.mpr hs₂
  calc ((a n) ^ s₁ * (b n) ^ t₁) * ((a n) ^ s₂ * (b n) ^ t₂)
      = (a n) ^ s₁ * ((b n) ^ t₁ * (a n) ^ s₂) * (b n) ^ t₂ := by group
    _ = (a n) ^ s₁ * ((a n) ^ s₂ * (b n) ^ (2 * t₁)) * (b n) ^ t₂ := by
        rw [b_pow_mul_a_pow]
        simp only [hne, ↓reduceIte]
    _ = (a n) ^ (s₁ + s₂) * (b n) ^ (2 * t₁ + t₂) := by
        rw [pow_add, pow_add]; group

/-- Inverse of a canonical element $a^r b^s$ in $U_{6n}$ for $n \ge 1$:
$(a^r b^s)^{-1} = b^{(3 - s \bmod 3) \bmod 3} a^{(2n - r \bmod 2n) \bmod 2n}$. -/
theorem inv_canonical (n r s : ℕ) [NeZero n] :
    ((a n) ^ r * (b n) ^ s)⁻¹ =
      (b n) ^ ((3 - s % 3) % 3) * (a n) ^ ((2 * n - r % (2 * n)) % (2 * n)) := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  rw [inv_eq_iff_mul_eq_one, canonical_mod n r s]
  set r' := r % (2 * n)
  set s' := s % 3
  have hr' : r' < 2 * n := Nat.mod_lt r h2n
  have hs' : s' < 3 := Nat.mod_lt s (by decide)
  calc ((a n) ^ r' * (b n) ^ s') *
        ((b n) ^ ((3 - s') % 3) * (a n) ^ ((2 * n - r') % (2 * n)))
      = (a n) ^ r' * ((b n) ^ s' * (b n) ^ ((3 - s') % 3)) * (a n) ^ ((2 * n - r') % (2 * n)) := by
        group
    _ = (a n) ^ r' * 1 * (a n) ^ ((2 * n - r') % (2 * n)) := by
        have hb1 : (b n) ^ s' * (b n) ^ ((3 - s') % 3) = 1 := by
          interval_cases s'
          · simp
          · norm_num; rw [← pow_succ', b_pow_three]
          · norm_num; rw [← pow_succ, b_pow_three]
        rw [hb1]
    _ = (a n) ^ (r' + (2 * n - r') % (2 * n)) := by rw [mul_one, ← pow_add]
    _ = 1 := by
        by_cases hr0 : r' = 0
        · simp [hr0]
        · have hsub : 2 * n - r' < 2 * n := Nat.sub_lt h2n (Nat.pos_of_ne_zero hr0)
          rw [Nat.mod_eq_of_lt hsub, Nat.add_sub_of_le (le_of_lt hr'), a_pow_two_mul]

/-- Power formula (1): if $t = 0$ (or $3 \mid t$), then $(a^s b^t)^k = a^{(sk) \bmod 2n}$. -/
theorem canonical_pow_of_b_zero (n s t k : ℕ) (ht : t % 3 = 0) :
    ((a n) ^ s * (b n) ^ t) ^ k = (a n) ^ ((s * k) % (2 * n)) := by
  have hb0 : (b n) ^ t = 1 := by
    rw [b_pow_mod, ht, pow_zero]
  rw [hb0, mul_one, ← pow_mul, a_pow_mod]

/-- Power formula (2): if $s$ is even, then $(a^s b^t)^k = a^{(sk) \bmod 2n} b^{(tk) \bmod 3}$. -/
theorem canonical_pow_of_even (n s t k : ℕ) (hs : Even s) :
    ((a n) ^ s * (b n) ^ t) ^ k = (a n) ^ ((s * k) % (2 * n)) * (b n) ^ ((t * k) % 3) := by
  have hpow : ((a n) ^ s * (b n) ^ t) ^ k = (a n) ^ (s * k) * (b n) ^ (t * k) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, canonical_mul_even n (s * m) (t * m) s t hs, mul_add, mul_add, mul_one,
        mul_one]
  rw [hpow, canonical_mod]

/-- Power formula (3): if $s$ is odd and $k$ is even (in particular when $t \neq 0$), then
$(a^s b^t)^k = a^{(sk) \bmod 2n}$. -/
theorem canonical_pow_of_odd_even (n s t k : ℕ) (hs : Odd s) (hk : Even k) :
    ((a n) ^ s * (b n) ^ t) ^ k = (a n) ^ ((s * k) % (2 * n)) := by
  have hsq : ((a n) ^ s * (b n) ^ t) ^ 2 = (a n) ^ (2 * s) := by
    rw [sq, canonical_mul_odd n s t s t hs]
    have hb3 : (b n) ^ (2 * t + t) = 1 := by
      rw [show 2 * t + t = 3 * t by omega, pow_mul, b_pow_three, one_pow]
    rw [hb3, mul_one, ← two_mul s]
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul, pow_mul, hsq, ← pow_mul, a_pow_mod]
  congr 2
  ring

/-- Power formula (4): if $s$ is odd and $k$ is odd (in particular when $t \neq 0$), then
$(a^s b^t)^k = a^{(sk) \bmod 2n} b^{t \bmod 3}$ (and equals $a^{(sk) \bmod 2n} b^t$). -/
theorem canonical_pow_of_odd_odd (n s t k : ℕ) (hs : Odd s) (hk : Odd k) :
    ((a n) ^ s * (b n) ^ t) ^ k = (a n) ^ ((s * k) % (2 * n)) * (b n) ^ t := by
  obtain ⟨m, rfl⟩ := hk
  have h2m : Even (2 * m) := ⟨m, two_mul m⟩
  rw [pow_succ, canonical_pow_of_odd_even n s t (2 * m) hs h2m]
  have hmod : ((a n) ^ ((s * (2 * m)) % (2 * n)) * (b n) ^ 0) * ((a n) ^ s * (b n) ^ t) =
      (a n) ^ ((s * (2 * m)) % (2 * n) + s) * (b n) ^ t := by
    simpa using canonical_mul_odd n ((s * (2 * m)) % (2 * n)) 0 s t hs
  rw [pow_zero, mul_one] at hmod
  rw [hmod, pow_add, ← a_pow_mod, ← pow_add]
  have hexp : s * (2 * m) + s = s * (2 * m + 1) := by ring
  rw [hexp, a_pow_mod]

end U6n

end Papers.arxiv_2402_12543

end
