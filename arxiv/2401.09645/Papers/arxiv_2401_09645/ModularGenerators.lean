module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fawaz Aseeri and Julian Kaspczyk, "The
   conjugacy diameters of non-abelian finite $p$-groups with cyclic maximal subgroups",
   arXiv:2401.09645 (v1), https://arxiv.org/abs/2401.09645. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09645.Defs

/-!
# Standard Generator Pairs for Modular $p$-Groups

This module formalizes the standard generator pairs for modular $p$-groups ($M_n(p)$, $p$ prime,
$n \ge 3$) from Section 2 (`\label{preliminaries}`, Definition 2.3 (iii)) of Aseeri--Kaspczyk
(`arXiv:2401.09645v1`), together with canonical generator realizations, recognition `MulEquiv`s,
and existence and uniqueness of the normal form $a^r b^s$ ($0 \le r < p^{n - 1}$, $0 \le s < p$).

## Main declarations

- `Papers.«arxiv-2401.09645».IsModularStdGenPair`,
  `Papers.«arxiv-2401.09645».isModularStdGenPair_canonical`,
  `Papers.«arxiv-2401.09645».IsModularStdGenPair.mulEquiv`,
  `Papers.«arxiv-2401.09645».IsModularStdGenPair.pow_mul_pow_inj`,
  `Papers.«arxiv-2401.09645».IsModularStdGenPair.exists_pow_mul_pow`,
  `Papers.«arxiv-2401.09645».IsModularStdGenPair.pow_mul_pow_mem_zpowers_a_iff`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{preliminaries}`), Definition 2.3 (iii) (lines 391–396) — `IsModularStdGenPair`.
-/

public section

namespace Papers.arxiv_2401_09645

section ModularStdGenPair

variable {G H : Type*} [Group G] [Group H]

private lemma pow_inj_of_lt_orderOf {a : G} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < orderOf a) (hr₂ : r₂ < orderOf a) :
    a ^ r₁ = a ^ r₂ ↔ r₁ = r₂ := by
  rw [pow_eq_pow_iff_modEq, Nat.ModEq, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂]

/-- A pair $(a, b)$ in a group $G$ is a modular standard generator pair of parameters $(p, n)$ if
$\mathrm{ord}(a) = p^{n - 1}$, $\mathrm{ord}(b) = p$, and $b^{-1} a b = a^{p^{n - 2} + 1}$. -/
@[expose] def IsModularStdGenPair (p n : ℕ) (a b : G) : Prop :=
  orderOf a = p ^ (n - 1) ∧ orderOf b = p ∧ b⁻¹ * a * b = a ^ (p ^ (n - 2) + 1)

/-- Definitional unfolding of `IsModularStdGenPair`. -/
lemma isModularStdGenPair_def (p n : ℕ) (a b : G) :
    IsModularStdGenPair p n a b =
      (orderOf a = p ^ (n - 1) ∧ orderOf b = p ∧ b⁻¹ * a * b = a ^ (p ^ (n - 2) + 1)) := rfl

/-- Logical characterization of `IsModularStdGenPair`. -/
@[simp, grind =] lemma isModularStdGenPair_iff {p n : ℕ} {a b : G} :
    IsModularStdGenPair p n a b ↔
      orderOf a = p ^ (n - 1) ∧ orderOf b = p ∧ b⁻¹ * a * b = a ^ (p ^ (n - 2) + 1) := Iff.rfl

/-- `IsModularStdGenPair` is preserved under multiplicative group isomorphisms. -/
@[grind =] theorem isModularStdGenPair_map_mulEquiv (e : G ≃* H) (p n : ℕ) (a b : G) :
    IsModularStdGenPair p n (e a) (e b) ↔ IsModularStdGenPair p n a b := by
  simp only [isModularStdGenPair_iff, MulEquiv.orderOf_eq, ← map_pow, ← map_inv, ← map_mul,
    e.injective.eq_iff]

namespace IsModularStdGenPair

/-- First component of `IsModularStdGenPair`: $\mathrm{ord}(a) = p^{n - 1}$. -/
lemma orderOf_a {p n : ℕ} {a b : G} (h : IsModularStdGenPair p n a b) :
    orderOf a = p ^ (n - 1) := h.1

/-- Second component of `IsModularStdGenPair`: $\mathrm{ord}(b) = p$. -/
lemma orderOf_b {p n : ℕ} {a b : G} (h : IsModularStdGenPair p n a b) :
    orderOf b = p := h.2.1

/-- Third component of `IsModularStdGenPair`: $b^{-1} a b = a^{p^{n - 2} + 1}$. -/
lemma conj_eq {p n : ℕ} {a b : G} (h : IsModularStdGenPair p n a b) :
    b⁻¹ * a * b = a ^ (p ^ (n - 2) + 1) := h.2.2

/-- For prime $p$ and $n \ge 3$, $b \notin \langle a \rangle$. -/
theorem b_notMem_zpowers_a {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) {a b : G}
    (h : IsModularStdGenPair p n a b) : b ∉ Subgroup.zpowers a := by
  intro hb
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  have hcomm : Commute (a ^ z)⁻¹ a := ((Commute.refl a).zpow_left z).inv_left
  have ha_eq : a ^ 1 = a ^ (p ^ (n - 2) + 1) := by
    calc a ^ 1 = a * ((a ^ z)⁻¹ * a ^ z) := by rw [pow_one, inv_mul_cancel, mul_one]
      _ = (a ^ z)⁻¹ * a * a ^ z := by rw [← mul_assoc, ← hcomm.eq]
      _ = a ^ (p ^ (n - 2) + 1) := h.conj_eq
  have hp_ge2 : 2 ≤ p ^ (n - 2) := by
    calc 2 ≤ p ^ 1 := by rw [pow_one]; exact hp.two_le
      _ ≤ p ^ (n - 2) := Nat.pow_le_pow_right hp.pos (by omega)
  have hpn1 : p ^ (n - 1) = p * p ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have hlt2 : p ^ (n - 2) + 1 < p ^ (n - 1) := by
    have h2le : 2 * p ^ (n - 2) ≤ p * p ^ (n - 2) := Nat.mul_le_mul_right _ hp.two_le
    omega
  have hlt1 : 1 < p ^ (n - 1) := by omega
  have heq := (pow_inj_of_lt_orderOf (h.orderOf_a.symm ▸ hlt1) (h.orderOf_a.symm ▸ hlt2)).mp ha_eq
  omega

/-- For prime $p$ and $n \ge 3$, $\langle a \rangle \cap \langle b \rangle = \bot$. -/
theorem zpowers_inf_eq_bot {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) {a b : G}
    (h : IsModularStdGenPair p n a b) : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
  have hdvd : Nat.card (Subgroup.zpowers a ⊓ Subgroup.zpowers b : Subgroup G) ∣ p := by
    simpa [Nat.card_zpowers, h.orderOf_b] using Subgroup.card_dvd_of_le
      (inf_le_right : Subgroup.zpowers a ⊓ Subgroup.zpowers b ≤ Subgroup.zpowers b)
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
  · exact (Subgroup.eq_bot_iff_card _).mpr h1
  · exfalso
    have : Finite (Subgroup.zpowers b) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, h.orderOf_b]; exact hp.ne_zero)
    have heq : Subgroup.zpowers a ⊓ Subgroup.zpowers b = Subgroup.zpowers b :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp_eq, Nat.card_zpowers, h.orderOf_b])
    exact h.b_notMem_zpowers_a hp hn (heq ▸ Subgroup.mem_zpowers b).1

/-- When $p$ is prime, $n \ge 3$, and $|G| = p^n$, a modular standard generator pair generates
$G$. -/
theorem closure_eq_top {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) (hcard : Nat.card G = p ^ n)
    {a b : G} (h : IsModularStdGenPair p n a b) : Subgroup.closure ({a, b} : Set G) = ⊤ :=
  closure_pair_eq_top_of_prime_pow hp (by omega) hcard h.orderOf_a (h.b_notMem_zpowers_a hp hn)

private lemma orderOf_a_aux {p n : ℕ} (hn : 3 ≤ n) {a b : G} (h : IsModularStdGenPair p n a b) :
    orderOf a = p ^ (n - 3 + 2) := by
  rw [h.orderOf_a]; congr 1; omega

private lemma orderOf_b_inv_aux {p n : ℕ} {a b : G} (h : IsModularStdGenPair p n a b) :
    orderOf b⁻¹ = p := by
  rw [orderOf_inv, h.orderOf_b]

private lemma conj_b_inv_aux {p n : ℕ} (hn : 3 ≤ n) {a b : G} (h : IsModularStdGenPair p n a b) :
    b⁻¹ * a * (b⁻¹)⁻¹ = a ^ (ZMod.cast ((ModularMaximalCyclicGroup.scaleUnit p (n - 3) :
      (ZMod (p ^ (n - 3 + 2)))ˣ) : ZMod (p ^ (n - 3 + 2))) : ℤ) := by
  rw [inv_inv, h.conj_eq, ← zpow_natCast]
  rw [zpow_eq_zpow_iff_modEq, orderOf_a_aux hn h, ← ZMod.intCast_eq_intCast_iff,
    ZMod.intCast_zmod_cast, ModularMaximalCyclicGroup.val_scaleUnit,
    show n - 3 + 1 = n - 2 by omega]
  push_cast
  exact add_comm _ _

private lemma zpowers_inf_b_inv_aux {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) {a b : G}
    (h : IsModularStdGenPair p n a b) : Subgroup.zpowers a ⊓ Subgroup.zpowers b⁻¹ = ⊥ := by
  rw [Subgroup.zpowers_inv]; exact h.zpowers_inf_eq_bot hp hn

private lemma closure_b_inv_eq_top_aux {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) {a b : G} (h : IsModularStdGenPair p n a b) :
    Subgroup.closure ({a, b⁻¹} : Set G) = ⊤ := by
  rw [eq_top_iff, ← h.closure_eq_top hp hn hcard, Subgroup.closure_le]
  rintro y (hy | hy)
  · rw [hy]; exact Subgroup.subset_closure (by simp)
  · rw [Set.mem_singleton_iff.mp hy, ← inv_inv b]
    exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))

/-- Recognition isomorphism `ModularGroupOfOrderPrimePow p n ≃* G` induced by any modular standard
generator pair $(a, b)$ in a group $G$ of order $p^n$ ($p$ prime, $n \ge 3$), sending the canonical
base generator `SplitMetacyclicGroup.a` to $a$ and `(SplitMetacyclicGroup.s)⁻¹` to $b$. -/
noncomputable def mulEquiv {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) (hcard : Nat.card G = p ^ n)
    {a b : G} (h : IsModularStdGenPair p n a b) : ModularGroupOfOrderPrimePow p n ≃* G :=
  SplitMetacyclicGroup.liftMulEquiv hp.ne_zero
    (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3))
    (orderOf_a_aux hn h) (orderOf_b_inv_aux h) (conj_b_inv_aux hn h)
    (zpowers_inf_b_inv_aux hp hn h) (closure_b_inv_eq_top_aux hp hn hcard h)

/-- `IsModularStdGenPair.mulEquiv` sends the canonical base generator to $a$. -/
@[simp, grind =] theorem mulEquiv_a {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) {a b : G} (h : IsModularStdGenPair p n a b) :
    h.mulEquiv hp hn hcard (SplitMetacyclicGroup.a _ _ _ _) = a :=
  SplitMetacyclicGroup.liftMulEquiv_a hp.ne_zero
    (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3))
    (orderOf_a_aux hn h) (orderOf_b_inv_aux h) (conj_b_inv_aux hn h)
    (zpowers_inf_b_inv_aux hp hn h) (closure_b_inv_eq_top_aux hp hn hcard h)

/-- `IsModularStdGenPair.mulEquiv` sends the canonical acting generator to $b^{-1}$. -/
@[simp, grind =] theorem mulEquiv_s {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) {a b : G} (h : IsModularStdGenPair p n a b) :
    h.mulEquiv hp hn hcard (SplitMetacyclicGroup.s _ _ _ _) = b⁻¹ :=
  SplitMetacyclicGroup.liftMulEquiv_s hp.ne_zero
    (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3))
    (orderOf_a_aux hn h) (orderOf_b_inv_aux h) (conj_b_inv_aux hn h)
    (zpowers_inf_b_inv_aux hp hn h) (closure_b_inv_eq_top_aux hp hn hcard h)

/-- `IsModularStdGenPair.mulEquiv` maps `(SplitMetacyclicGroup.s _ _ _ _)⁻¹` to `b`. -/
theorem mulEquiv_s_inv {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) {a b : G} (h : IsModularStdGenPair p n a b) :
    h.mulEquiv hp hn hcard (SplitMetacyclicGroup.s _ _ _ _)⁻¹ = b := by
  rw [map_inv, mulEquiv_s, inv_inv]

/-- Inverse of `IsModularStdGenPair.mulEquiv` on $a$. -/
@[simp, grind =] theorem mulEquiv_symm_a {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) {a b : G} (h : IsModularStdGenPair p n a b) :
    (h.mulEquiv hp hn hcard).symm a = SplitMetacyclicGroup.a _ _ _ _ := by
  rw [MulEquiv.symm_apply_eq, mulEquiv_a]

/-- Inverse of `IsModularStdGenPair.mulEquiv` on $b$. -/
@[simp, grind =] theorem mulEquiv_symm_b {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) {a b : G} (h : IsModularStdGenPair p n a b) :
    (h.mulEquiv hp hn hcard).symm b = (SplitMetacyclicGroup.s _ _ _ _)⁻¹ := by
  rw [MulEquiv.symm_apply_eq, mulEquiv_s_inv]

/-- **Uniqueness of normal form for modular standard generator pairs**: for prime $p$ and $n \ge 3$,
if $0 \le r_1, r_2 < p^{n - 1}$ and $0 \le s_1, s_2 < p$, then
$a^{r_1} b^{s_1} = a^{r_2} b^{s_2}$ holds if and only if $r_1 = r_2$ and $s_1 = s_2$. -/
theorem pow_mul_pow_inj {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) {a b : G}
    (h : IsModularStdGenPair p n a b) {r₁ r₂ s₁ s₂ : ℕ}
    (hr₁ : r₁ < p ^ (n - 1)) (hr₂ : r₂ < p ^ (n - 1)) (hs₁ : s₁ < p) (hs₂ : s₂ < p) :
    a ^ r₁ * b ^ s₁ = a ^ r₂ * b ^ s₂ ↔ r₁ = r₂ ∧ s₁ = s₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hr, hs⟩ ↦ by rw [hr, hs]⟩
  have hrel : (a ^ r₂)⁻¹ * a ^ r₁ = b ^ s₂ * (b ^ s₁)⁻¹ := by
    calc (a ^ r₂)⁻¹ * a ^ r₁ = (a ^ r₂)⁻¹ * (a ^ r₁ * b ^ s₁) * (b ^ s₁)⁻¹ := by group
      _ = (a ^ r₂)⁻¹ * (a ^ r₂ * b ^ s₂) * (b ^ s₁)⁻¹ := by rw [heq]
      _ = b ^ s₂ * (b ^ s₁)⁻¹ := by group
  have hmem : (a ^ r₂)⁻¹ * a ^ r₁ ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b :=
    ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (pow_mem (Subgroup.mem_zpowers a) r₂))
        (pow_mem (Subgroup.mem_zpowers a) r₁),
      hrel ▸ Subgroup.mul_mem _ (pow_mem (Subgroup.mem_zpowers b) s₂)
        (Subgroup.inv_mem _ (pow_mem (Subgroup.mem_zpowers b) s₁))⟩
  rw [h.zpowers_inf_eq_bot hp hn, Subgroup.mem_bot] at hmem
  have ha_eq : a ^ r₁ = a ^ r₂ := (inv_mul_eq_one.mp hmem).symm
  have hb_eq : b ^ s₁ = b ^ s₂ := (mul_inv_eq_one.mp (hrel.symm.trans hmem)).symm
  exact ⟨(pow_inj_of_lt_orderOf (h.orderOf_a.symm ▸ hr₁) (h.orderOf_a.symm ▸ hr₂)).mp ha_eq,
    (pow_inj_of_lt_orderOf (h.orderOf_b.symm ▸ hs₁) (h.orderOf_b.symm ▸ hs₂)).mp hb_eq⟩

/-- **Existence of normal form for modular standard generator pairs**: in a group $G$ of order $p^n$
($p$ prime, $n \ge 3$), every element $g \in G$ can be written as $a^r b^s$ with
$0 \le r < p^{n - 1}$ and $0 \le s < p$. -/
theorem exists_pow_mul_pow {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) (hcard : Nat.card G = p ^ n)
    {a b : G} (h : IsModularStdGenPair p n a b) (g : G) :
    ∃ r < p ^ (n - 1), ∃ s < p, g = a ^ r * b ^ s := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (n - 3 + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let e := h.mulEquiv hp hn hcard
  let x : ModularGroupOfOrderPrimePow p n := e.symm g
  let r : ℕ := (Multiplicative.toAdd x.left).val
  let s : ℕ := (-Multiplicative.toAdd x.right).val
  have hr_lt : r < p ^ (n - 1) := by
    rw [show n - 1 = n - 3 + 2 by omega]
    exact ZMod.val_lt _
  have hs_lt : s < p := ZMod.val_lt _
  refine ⟨r, hr_lt, s, hs_lt, ?_⟩
  have ha_pow : ∀ m : ℕ,
      (SplitMetacyclicGroup.a _ _ _ _ : ModularGroupOfOrderPrimePow p n) ^ m =
        SemidirectProduct.inl (Multiplicative.ofAdd (m : ZMod (p ^ (n - 3 + 2)))) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ _ m, ih, SplitMetacyclicGroup.a_def, ← map_mul, ← ofAdd_add, Nat.cast_add,
        Nat.cast_one]
  have hs_inv_pow : ∀ m : ℕ,
      ((SplitMetacyclicGroup.s _ _ _ _ : ModularGroupOfOrderPrimePow p n)⁻¹) ^ m =
        SemidirectProduct.inr (Multiplicative.ofAdd (-(m : ZMod p))) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ _ m, ih, SplitMetacyclicGroup.s_def, ← map_inv, ← ofAdd_neg, ← map_mul,
        ← ofAdd_add, Nat.cast_add, Nat.cast_one, neg_add]
  have hx_decomp : x =
      (SplitMetacyclicGroup.a _ _ _ _ : ModularGroupOfOrderPrimePow p n) ^ r *
        ((SplitMetacyclicGroup.s _ _ _ _ : ModularGroupOfOrderPrimePow p n)⁻¹) ^ s := by
    rw [ha_pow, hs_inv_pow]
    dsimp only [r, s]
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_neg]
    exact SemidirectProduct.ext (by simp) (by simp)
  calc g = e x := (e.apply_symm_apply g).symm
    _ = a ^ r * b ^ s := by
        rw [hx_decomp, map_mul, map_pow, map_pow, h.mulEquiv_a, h.mulEquiv_s_inv]

/-- For $0 \le s < p$, $a^r b^s \in \langle a \rangle$ holds if and only if $s = 0$. -/
theorem pow_mul_pow_mem_zpowers_a_iff {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) {a b : G}
    (h : IsModularStdGenPair p n a b) (r : ℕ) {s : ℕ} (hs : s < p) :
    a ^ r * b ^ s ∈ Subgroup.zpowers a ↔ s = 0 := by
  refine ⟨fun hmem ↦ ?_, fun hs0 ↦ ?_⟩
  · have hbs : b ^ s ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b := by
      refine ⟨?_, pow_mem (Subgroup.mem_zpowers b) s⟩
      have h1 := Subgroup.mul_mem _
        (Subgroup.inv_mem _ (pow_mem (Subgroup.mem_zpowers a) r)) hmem
      rwa [inv_mul_cancel_left] at h1
    rw [h.zpowers_inf_eq_bot hp hn, Subgroup.mem_bot, ← pow_zero b] at hbs
    exact (pow_inj_of_lt_orderOf (h.orderOf_b.symm ▸ hs) (by rw [h.orderOf_b]; exact hp.pos)).mp hbs
  · rw [hs0, pow_zero, mul_one]
    exact pow_mem (Subgroup.mem_zpowers a) r

end IsModularStdGenPair

/-- For every prime $p$ and $n \ge 3$, the pair `(SplitMetacyclicGroup.a ...,
(SplitMetacyclicGroup.s ...)⁻¹)` in `ModularGroupOfOrderPrimePow p n` forms a modular standard
generator pair. -/
theorem isModularStdGenPair_canonical {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) :
    IsModularStdGenPair p n
      (SplitMetacyclicGroup.a _ _ _ _ : ModularGroupOfOrderPrimePow p n)
      (SplitMetacyclicGroup.s _ _ _ _)⁻¹ := by
  let k : ℕ := n - 3
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [SplitMetacyclicGroup.a_def, orderOf_injective SemidirectProduct.inl
      SemidirectProduct.inl_injective]
    change addOrderOf (1 : ZMod (p ^ (k + 2))) = p ^ (n - 1)
    rw [ZMod.addOrderOf_one, show k + 2 = n - 1 by omega]
  · rw [orderOf_inv, SplitMetacyclicGroup.s_def, orderOf_injective SemidirectProduct.inr
      SemidirectProduct.inr_injective]
    exact ZMod.addOrderOf_one p
  · rw [inv_inv, SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.conj_s_inl, mul_one,
      ModularMaximalCyclicGroup.val_scaleUnit, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    congr 2
    rw [show n - 2 = k + 1 by omega, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    dsimp only [k]
    exact add_comm _ _

end ModularStdGenPair

end Papers.arxiv_2401_09645

end
