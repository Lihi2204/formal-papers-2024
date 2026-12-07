module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v2,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07957.Method
public import Papers.arxiv_2410_07957.CommAssoc4Defs
public import Papers.arxiv_2410_07957.Models

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nilpotent Classification and Structural Engines for 4D Complex Commutative Associative Algebras

This module establishes basis-matching equivalence constructors, Fitting-kernel idempotent
extraction, polarization identities, low-dimensional nilpotent normal-form bases, and the
classification of $4$-dimensional idempotent-free (nilpotent) complex commutative associative
algebras ($\mathcal{A}_{01}$ through $\mathcal{A}_{09}$) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».exists_model_of_span4` and
  `Papers.«arxiv-2410.07957».equivVecOfSpan4`: basis-matching model constructors.
* `Papers.«arxiv-2410.07957».lmul`,
  `Papers.«arxiv-2410.07957».exists_idempotent_of_powSucc_ne_zero`, and
  `Papers.«arxiv-2410.07957».powSucc_finrank_eq_zero_of_idempotent_free`: Fitting-kernel engine.
* `Papers.«arxiv-2410.07957».nilpotent_dim1_basis`,
  `Papers.«arxiv-2410.07957».nilpotent_dim2_basis`,
  `Papers.«arxiv-2410.07957».nilpotent_dim3_basis`, and
  `Papers.«arxiv-2410.07957».exists_commAssoc4Model_equiv_of_idempotent_free`: Theorem 3.1
  nilpotent classification (`Poisson_algebras.tex`, lines 291–317).
-/

public section

namespace Papers.arxiv_2410_07957

/-! ## Basis-Matching Equivalence Constructors -/

/-- Convert an equivalence with any tagged algebra `CommAssoc4Vec t` into an equivalence with its
canonical model `CommAssoc4Model k` (`k : Fin 30`). -/
theorem exists_model_of_tag_equiv {A : Type*} [NonUnitalCommRing A] [Module ℂ A]
    (t : CommAssoc4Tag) (e : A ≃ₙₐ[ℂ] CommAssoc4Vec t) :
    ∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) :=
  ⟨t.toCanonicalIndex, ⟨e.trans t.equivCanonicalModel⟩⟩

/-- Coordinate evaluation `ℂ`-linear map from `CommAssoc4Vec t` to `A` sending `e₁, e₂, e₃, e₄`
to `v₀, v₁, v₂, v₃`. -/
def evalVec4Linear {A : Type*} [AddCommGroup A] [Module ℂ A]
    (t : CommAssoc4Tag) (v₀ v₁ v₂ v₃ : A) : CommAssoc4Vec t →ₗ[ℂ] A where
  toFun w := w.x₁ • v₀ + w.x₂ • v₁ + w.x₃ • v₂ + w.x₄ • v₃
  map_add' x y := by
    simp only [CommAssoc4Vec.add_x₁, CommAssoc4Vec.add_x₂, CommAssoc4Vec.add_x₃,
      CommAssoc4Vec.add_x₄, add_smul]; abel
  map_smul' c x := by
    simp only [CommAssoc4Vec.smul_x₁, CommAssoc4Vec.smul_x₂, CommAssoc4Vec.smul_x₃,
      CommAssoc4Vec.smul_x₄, RingHom.id_apply, smul_add, mul_smul]

@[simp]
theorem evalVec4Linear_apply {A : Type*} [AddCommGroup A] [Module ℂ A]
    (t : CommAssoc4Tag) (v₀ v₁ v₂ v₃ : A) (w : CommAssoc4Vec t) :
    evalVec4Linear t v₀ v₁ v₂ v₃ w = w.x₁ • v₀ + w.x₂ • v₁ + w.x₃ • v₂ + w.x₄ • v₃ := by rfl

/-- Predicate stating that `(v₀, v₁, v₂, v₃)` satisfies the upper-triangular basis products of
`CommAssoc4Vec t`. -/
def MatchesTable4 {A : Type*} [NonUnitalCommRing A] [Module ℂ A]
    (t : CommAssoc4Tag) (v₀ v₁ v₂ v₃ : A) : Prop :=
  let f := evalVec4Linear t v₀ v₁ v₂ v₃
  v₀ * v₀ = f (CommAssoc4Vec.e₁ * CommAssoc4Vec.e₁) ∧
  v₀ * v₁ = f (CommAssoc4Vec.e₁ * CommAssoc4Vec.e₂) ∧
  v₀ * v₂ = f (CommAssoc4Vec.e₁ * CommAssoc4Vec.e₃) ∧
  v₀ * v₃ = f (CommAssoc4Vec.e₁ * CommAssoc4Vec.e₄) ∧
  v₁ * v₁ = f (CommAssoc4Vec.e₂ * CommAssoc4Vec.e₂) ∧
  v₁ * v₂ = f (CommAssoc4Vec.e₂ * CommAssoc4Vec.e₃) ∧
  v₁ * v₃ = f (CommAssoc4Vec.e₂ * CommAssoc4Vec.e₄) ∧
  v₂ * v₂ = f (CommAssoc4Vec.e₃ * CommAssoc4Vec.e₃) ∧
  v₂ * v₃ = f (CommAssoc4Vec.e₃ * CommAssoc4Vec.e₄) ∧
  v₃ * v₃ = f (CommAssoc4Vec.e₄ * CommAssoc4Vec.e₄)

theorem matchesTable4_iff {A : Type*} [NonUnitalCommRing A] [Module ℂ A]
    (t : CommAssoc4Tag) (v₀ v₁ v₂ v₃ : A) :
    MatchesTable4 t v₀ v₁ v₂ v₃ ↔
      let e₁ := CommAssoc4Vec.e₁; let e₂ := CommAssoc4Vec.e₂
      let e₃ := CommAssoc4Vec.e₃; let e₄ := CommAssoc4Vec.e₄
      let f := evalVec4Linear t v₀ v₁ v₂ v₃
      v₀ * v₀ = f (e₁ * e₁) ∧ v₀ * v₁ = f (e₁ * e₂) ∧ v₀ * v₂ = f (e₁ * e₃) ∧
      v₀ * v₃ = f (e₁ * e₄) ∧ v₁ * v₁ = f (e₂ * e₂) ∧ v₁ * v₂ = f (e₂ * e₃) ∧
      v₁ * v₃ = f (e₂ * e₄) ∧ v₂ * v₂ = f (e₃ * e₃) ∧ v₂ * v₃ = f (e₃ * e₄) ∧
      v₃ * v₃ = f (e₄ * e₄) := by rfl

private lemma evalVec4Linear_map_mul {A : Type*} [NonUnitalCommRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (t : CommAssoc4Tag) (v₀ v₁ v₂ v₃ : A) (hmul : MatchesTable4 t v₀ v₁ v₂ v₃)
    (x y : CommAssoc4Vec t) :
    evalVec4Linear t v₀ v₁ v₂ v₃ (x * y) =
      evalVec4Linear t v₀ v₁ v₂ v₃ x * evalVec4Linear t v₀ v₁ v₂ v₃ y := by
  rcases hmul with ⟨h00, h01, h02, h03, h11, h12, h13, h22, h23, h33⟩
  let f := evalVec4Linear t v₀ v₁ v₂ v₃
  have hsym {a b : A} {e e' : CommAssoc4Vec t} (h : a * b = f (e * e')) : b * a = f (e' * e) := by
    rw [mul_comm b a, mul_comm e' e, h]
  have h10 := hsym h01; have h20 := hsym h02; have h30 := hsym h03
  have h21 := hsym h12; have h31 := hsym h13; have h32 := hsym h23
  change f (x * y) = (x.x₁ • v₀ + x.x₂ • v₁ + x.x₃ • v₂ + x.x₄ • v₃) *
    (y.x₁ • v₀ + y.x₂ • v₁ + y.x₃ • v₂ + y.x₄ • v₃)
  conv_lhs => rw [CommAssoc4Vec.eq_sum_basis x, CommAssoc4Vec.eq_sum_basis y]
  simp only [left_distrib, right_distrib, smul_mul_assoc, mul_smul_comm,
    map_add, map_smul, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23,
    h30, h31, h32, h33, f]

/-- Construct `A ≃ₙₐ[ℂ] CommAssoc4Vec t` from a `4`-element spanning tuple matching the basis
multiplication table of `CommAssoc4Vec t`. -/
noncomputable def equivVecOfSpan4 {A : Type*} [NonUnitalCommRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (t : CommAssoc4Tag) (hdim : Module.finrank ℂ A = 4) (v₀ v₁ v₂ v₃ : A)
    (hspan : ∀ a : A, ∃ c₁ c₂ c₃ c₄ : ℂ, a = c₁ • v₀ + c₂ • v₁ + c₃ • v₂ + c₄ • v₃)
    (hmul : MatchesTable4 t v₀ v₁ v₂ v₃) : A ≃ₙₐ[ℂ] CommAssoc4Vec t := by
  have : FiniteDimensional ℂ A := Module.finite_of_finrank_pos (by omega)
  let f := evalVec4Linear t v₀ v₁ v₂ v₃
  have hsurj : Function.Surjective f := fun a => by
    obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := hspan a; exact ⟨⟨c₁, c₂, c₃, c₄⟩, rfl⟩
  have hfin : Module.finrank ℂ (CommAssoc4Vec t) = Module.finrank ℂ A := by
    rw [CommAssoc4Vec.finrank_eq_four, hdim]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  exact (nonUnitalAlgEquivOfLinearEquiv (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩)
    (evalVec4Linear_map_mul t v₀ v₁ v₂ v₃ hmul)).symm

/-- Construct `∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k)` directly from a spanning
`4`-tuple matching `CommAssoc4Vec t`. -/
theorem exists_model_of_span4 {A : Type*} [NonUnitalCommRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (t : CommAssoc4Tag) (hdim : Module.finrank ℂ A = 4) (v₀ v₁ v₂ v₃ : A)
    (hspan : ∀ a : A, ∃ c₁ c₂ c₃ c₄ : ℂ, a = c₁ • v₀ + c₂ • v₁ + c₃ • v₂ + c₄ • v₃)
    (hmul : MatchesTable4 t v₀ v₁ v₂ v₃) :
    ∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) :=
  exists_model_of_tag_equiv t (equivVecOfSpan4 t hdim v₀ v₁ v₂ v₃ hspan hmul)

private lemma exists_model_of_linIndep4 {A : Type*} [NonUnitalCommRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (t : CommAssoc4Tag) (hdim : Module.finrank ℂ A = 4) (v₀ v₁ v₂ v₃ : A)
    (hli : ∀ c₁ c₂ c₃ c₄ : ℂ,
      c₁ • v₀ + c₂ • v₁ + c₃ • v₂ + c₄ • v₃ = 0 → c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0)
    (hmul : MatchesTable4 t v₀ v₁ v₂ v₃) :
    ∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) := by
  have : FiniteDimensional ℂ A := Module.finite_of_finrank_pos (by omega)
  let f := evalVec4Linear t v₀ v₁ v₂ v₃
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw; obtain ⟨h1, h2, h3, h4⟩ := hli w.x₁ w.x₂ w.x₃ w.x₄ hw; ext <;> assumption
  have hfin : Module.finrank ℂ (CommAssoc4Vec t) = Module.finrank ℂ A := by
    rw [CommAssoc4Vec.finrank_eq_four, hdim]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  exact exists_model_of_tag_equiv t ((nonUnitalAlgEquivOfLinearEquiv
    (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩) (evalVec4Linear_map_mul t v₀ v₁ v₂ v₃ hmul)).symm)

/-! ## Square Roots and Fitting-Kernel Idempotent Construction -/

private lemma exists_sq_eq (c : ℂ) : ∃ z : ℂ, z * z = c := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < 2)
  exact ⟨z, by simpa [sq] using hz⟩

private lemma eq_zero_of_add_self {B : Type*} [AddCommGroup B] [Module ℂ B] {x : B}
    (h : x + x = 0) : x = 0 :=
  (smul_eq_zero.mp (by rwa [two_smul] : (2 : ℂ) • x = 0)).resolve_left (by norm_num)

/-- Left-multiplication `ℂ`-linear endomorphism $y \mapsto x \cdot y$ on a commutative algebra. -/
def lmul {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] (x : B) : Module.End ℂ B where
  toFun y := x * y
  map_add' := left_distrib x
  map_smul' c y := by simp [mul_smul_comm]

@[simp]
theorem lmul_apply {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] (x y : B) : lmul x y = x * y := by rfl

private lemma lmul_pow_mul {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] (x a b : B) :
    ∀ n : ℕ, ((lmul x) ^ n) (a * b) = (((lmul x) ^ n) a) * b
  | 0 => rfl
  | n + 1 => by
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, lmul_pow_mul x a b n, lmul_apply,
        lmul_apply, mul_assoc]

private lemma lmul_pow_self {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] (x : B) :
    ∀ n : ℕ, ((lmul x) ^ n) x = powSucc x n
  | 0 => rfl
  | n + 1 => by
      change ((lmul x) ^ n * lmul x) x = powSucc x n * x
      rw [mul_apply_eq_comp, lmul_apply, lmul_pow_mul, lmul_pow_self x n]

private lemma ker_pow_le_succ {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    (n : ℕ) : LinearMap.ker (f ^ n) ≤ LinearMap.ker (f ^ (n + 1)) := by
  intro v hv; rw [LinearMap.mem_ker] at hv ⊢; rw [pow_succ', mul_apply_eq_comp, hv, map_zero]

private lemma ker_pow_eq_of_eq {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    {k : ℕ} (h : LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1))) :
    ∀ m : ℕ, k ≤ m → LinearMap.ker (f ^ m) = LinearMap.ker (f ^ k) := by
  have hstep : ∀ n : ℕ, LinearMap.ker (f ^ n) = LinearMap.ker (f ^ (n + 1)) →
      LinearMap.ker (f ^ (n + 1)) = LinearMap.ker (f ^ (n + 2)) := fun n hn => by
    apply le_antisymm (ker_pow_le_succ f (n + 1))
    intro v hv; rw [LinearMap.mem_ker] at hv ⊢
    have hfv : f v ∈ LinearMap.ker (f ^ (n + 1)) := by
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ, hv]
    rw [← hn, LinearMap.mem_ker] at hfv; rw [pow_succ, mul_apply_eq_comp, hfv]
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      have hm1 : LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1)) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm; clear ih hm
        induction j with
        | zero => simpa using h
        | succ j ihj => exact hstep (k + j) ihj
      rw [← hm1, ih]

private lemma ker_pow_finrank_eq_two_mul {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) :
    LinearMap.ker (f ^ Module.finrank ℂ V) =
      LinearMap.ker (f ^ (2 * Module.finrank ℂ V)) := by
  let d := Module.finrank ℂ V
  have hchain : ∀ k : ℕ, (∀ j < k, LinearMap.ker (f ^ j) < LinearMap.ker (f ^ (j + 1))) →
      k ≤ Module.finrank ℂ (LinearMap.ker (f ^ k)) := by
    intro k; induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have h1 := ih (fun j hj => hk j (Nat.lt_succ_of_lt hj))
        have h2 := Submodule.finrank_lt_finrank_of_lt (hk k (Nat.lt_succ_self k))
        omega
  have hex : ∃ j ≤ d, LinearMap.ker (f ^ j) = LinearMap.ker (f ^ (j + 1)) := by
    by_contra hno; push Not at hno
    have h1 := hchain (d + 1) (fun j hj =>
      lt_of_le_of_ne (ker_pow_le_succ f j) (hno j (by omega)))
    have h2 : Module.finrank ℂ (LinearMap.ker (f ^ (d + 1))) ≤ d := Submodule.finrank_le _
    omega
  obtain ⟨j, hjd, hj⟩ := hex
  rw [ker_pow_eq_of_eq f hj d hjd, ker_pow_eq_of_eq f hj (2 * d) (by omega)]

/-- Any non-nilpotent element $x$ in a finite-dimensional complex commutative associative algebra
generates a nonzero idempotent $e \in x B$. -/
theorem exists_idempotent_of_powSucc_ne_zero {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] [FiniteDimensional ℂ B]
    {x : B} (hx : powSucc x (Module.finrank ℂ B) ≠ 0) :
    ∃ e : B, e ≠ 0 ∧ e * e = e ∧ ∃ w : B, e = x * w := by
  let d := Module.finrank ℂ B
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have : Subsingleton B := Module.finrank_zero_iff.mp hd0
    exact False.elim (hx (Subsingleton.elim _ _))
  let f := lmul x; let g := f ^ d
  have hker : LinearMap.ker g = LinearMap.ker (g * g) := by
    change LinearMap.ker (f ^ d) = LinearMap.ker (f ^ d * f ^ d)
    rw [← pow_add, ← two_mul]; exact ker_pow_finrank_eq_two_mul f
  let R : Submodule ℂ B := LinearMap.range g; let K : Submodule ℂ B := LinearMap.ker g
  have hRK : ∀ y : B, y ∈ R → y ∈ K → y = 0 := by
    rintro _ ⟨z, rfl⟩ hz; rw [LinearMap.mem_ker] at hz
    have hz2 : z ∈ LinearMap.ker (g * g) := by rw [LinearMap.mem_ker, mul_apply_eq_comp, hz]
    rwa [← hker, LinearMap.mem_ker] at hz2
  have hR_mul : ∀ r ∈ R, ∀ b : B, r * b ∈ R := by
    rintro _ ⟨z, rfl⟩ b
    exact ⟨z * b, by change (f ^ d) (z * b) = ((f ^ d) z) * b; exact lmul_pow_mul x z b d⟩
  have hK_mul : ∀ k ∈ K, ∀ b : B, k * b ∈ K := by
    intro k hk b; rw [LinearMap.mem_ker] at hk ⊢
    change (f ^ d) (k * b) = 0; rw [lmul_pow_mul, hk, zero_mul]
  have hRK_mul : ∀ k ∈ K, ∀ r ∈ R, k * r = 0 := fun k hk r hr =>
    hRK (k * r) (by rw [mul_comm]; exact hR_mul r hr k) (hK_mul k hk r)
  let gR : Module.End ℂ R := g.restrict (fun r hr => by obtain ⟨z, rfl⟩ := hr; exact ⟨g z, rfl⟩)
  have hgR_inj : Function.Injective gR := fun u v huv => Subtype.ext <| sub_eq_zero.mp <|
    hRK _ (R.sub_mem u.2 v.2) (by
      change g ((u : B) - (v : B)) = 0; rw [map_sub, sub_eq_zero]; exact congr_arg Subtype.val huv)
  obtain ⟨r₀, hr₀⟩ := (LinearMap.injective_iff_surjective.mp hgR_inj) ⟨g x, ⟨x, rfl⟩⟩
  have hxK : x - (r₀ : B) ∈ K := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact (congr_arg Subtype.val hr₀).symm
  let xR : B := (r₀ : B)
  have hxR_ne : xR ≠ 0 := fun h0 => hx <| by
    have hx_in_K : x ∈ K := by simpa [xR, h0] using hxK
    rw [LinearMap.mem_ker] at hx_in_K; change (f ^ d) x = 0 at hx_in_K
    rwa [lmul_pow_self] at hx_in_K
  let mR : Module.End ℂ R := (lmul xR).restrict (fun r hr => by
    rw [lmul_apply, mul_comm]; exact hR_mul r hr xR)
  have hmR_eq : ∀ r : R, (mR r : B) = x * (r : B) := fun r => by
    change xR * (r : B) = x * (r : B)
    have hx_decomp : x = xR + (x - xR) := (add_sub_cancel xR x).symm
    conv_rhs => rw [hx_decomp]
    rw [right_distrib, hRK_mul (x - xR) hxK r r.2, add_zero]
  have hmR_inj : Function.Injective mR := fun u v huv => Subtype.ext <| by
    have h0 : x * ((u : B) - (v : B)) = 0 := by
      have h1 : (mR (u - v) : B) = 0 := by rw [map_sub, huv, sub_self]; rfl
      rwa [hmR_eq] at h1
    obtain ⟨m, hd_eq⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    refine sub_eq_zero.mp (hRK _ (R.sub_mem u.2 v.2) ?_)
    change (f ^ d) ((u : B) - (v : B)) = 0
    rw [hd_eq, pow_succ, mul_apply_eq_comp]
    change (f ^ m) (x * ((u : B) - (v : B))) = 0; rw [h0, map_zero]
  obtain ⟨eR, heR⟩ := (LinearMap.injective_iff_surjective.mp hmR_inj) r₀
  let e : B := (eR : B)
  have hxRe : xR * e = xR := congr_arg Subtype.val heR
  have he_ne : e ≠ 0 := fun he0 => hxR_ne (by rw [← hxRe, he0, mul_zero])
  have he_idem : e * e = e := by
    have hzero : mR ⟨e * e - e, R.sub_mem (hR_mul e eR.2 e) eR.2⟩ = 0 := Subtype.ext <| by
      change xR * (e * e - e) = 0
      rw [sub_eq_add_neg, left_distrib, mul_neg, ← mul_assoc, hxRe, hxRe, add_neg_cancel]
    exact sub_eq_zero.mp (congr_arg Subtype.val (hmR_inj (hzero.trans (map_zero mR).symm)))
  obtain ⟨z, hz⟩ := eR.2
  obtain ⟨m, hd_eq⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨e, he_ne, he_idem, (f ^ m) z, ?_⟩
  change (eR : B) = x * ((f ^ m) z); rw [← hz]
  change (f ^ d) z = x * ((f ^ m) z); rw [hd_eq, pow_succ', mul_apply_eq_comp, lmul_apply]

/-- Every element of an idempotent-free finite-dimensional complex commutative associative algebra
satisfies $x^{\dim B + 1} = 0$. -/
theorem powSucc_finrank_eq_zero_of_idempotent_free {B : Type*} [NonUnitalCommRing B]
    [Module ℂ B] [SMulCommClass ℂ B B] [FiniteDimensional ℂ B]
    (hfree : ∀ e : B, e * e = e → e = 0) (x : B) :
    powSucc x (Module.finrank ℂ B) = 0 := by
  by_contra hx
  obtain ⟨e, he_ne, he_idem, -⟩ := exists_idempotent_of_powSucc_ne_zero hx
  exact he_ne (hfree e he_idem)

/-! ## Polarization and Low-Dimensional Nilpotent Normal Forms -/

private lemma mul_eq_zero_of_sq_eq_zero {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    (hsq : ∀ x : B, x * x = 0) (x y : B) :
    x * y = 0 := by
  have h0 : (x + y) * (x + y) = 0 := hsq (x + y)
  rw [left_distrib, right_distrib, right_distrib, hsq x, hsq y, zero_add, add_zero,
    mul_comm y x] at h0
  exact eq_zero_of_add_self h0

private lemma cube_eq_zero_of_pow3_eq_zero {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    (hcube : ∀ x : B, powSucc x 2 = 0) (x y z : B) : x * y * z = 0 := by
  have hxy2 : ∀ a b : B, a * (b * b) = 0 := fun a b => by
    have hsum : powSucc (a + b) 2 + powSucc (a - b) 2 - (2 : ℂ) • powSucc a 2 = 0 := by
      rw [hcube (a + b), hcube (a - b), hcube a, add_zero, smul_zero, sub_self]
    have hexp : powSucc (a + b) 2 + powSucc (a - b) 2 - (2 : ℂ) • powSucc a 2 =
        (6 : ℂ) • (a * (b * b)) := by
      change (a + b) * (a + b) * (a + b) + (a - b) * (a - b) * (a - b) -
        (2 : ℂ) • (a * a * a) = (6 : ℂ) • (a * (b * b))
      have h6 : (6 : ℂ) = 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
      have h2 : (2 : ℂ) = 1 + 1 := by norm_num
      rw [h6, h2]; simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg,
        neg_add_rev, neg_neg, add_smul, one_smul, mul_assoc, mul_comm b a, mul_left_comm b a]; abel
    rw [hexp] at hsum; exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)
  have hpol : x * ((y + z) * (y + z)) = 0 := hxy2 x (y + z)
  rw [left_distrib, right_distrib, right_distrib, left_distrib, left_distrib, left_distrib,
    hxy2 x y, hxy2 x z, zero_add, add_zero, mul_comm z y] at hpol
  rw [mul_assoc]; exact eq_zero_of_add_self hpol

private lemma pow3_mul_eq_zero_of_pow4_eq_zero {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (hpow4 : ∀ x : B, powSucc x 3 = 0) (x y : B) : powSucc x 2 * y = 0 := by
  have hodd : ∀ a b : B, powSucc a 2 * b + a * powSucc b 2 = 0 := fun a b => by
    have hdiff : powSucc (a + b) 3 - powSucc (a - b) 3 = 0 := by
      rw [hpow4 (a + b), hpow4 (a - b), sub_self]
    have hexp : powSucc (a + b) 3 - powSucc (a - b) 3 =
        (8 : ℂ) • (powSucc a 2 * b + a * powSucc b 2) := by
      change (a + b) * (a + b) * (a + b) * (a + b) -
        (a - b) * (a - b) * (a - b) * (a - b) = (8 : ℂ) • (a * a * a * b + a * (b * b * b))
      have h8 : (8 : ℂ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
      rw [h8]; simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_mul, mul_neg,
        neg_add_rev, neg_neg, add_smul, one_smul, mul_assoc, mul_comm b a, mul_left_comm b a]; abel
    rw [hexp] at hdiff; exact (smul_eq_zero.mp hdiff).resolve_left (by norm_num)
  have h1 := hodd x y; have hI := hodd x (Complex.I • y)
  have hI_pow : powSucc (Complex.I • y) 2 = (-Complex.I) • powSucc y 2 := by
    change (Complex.I • y) * (Complex.I • y) * (Complex.I • y) = (-Complex.I) • (y * y * y)
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1
    calc Complex.I * (Complex.I * Complex.I) = Complex.I * Complex.I ^ 2 := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  rw [hI_pow, mul_smul_comm, mul_smul_comm, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hI
  have h2 := (smul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
  refine eq_zero_of_add_self ?_
  calc powSucc x 2 * y + powSucc x 2 * y =
      (powSucc x 2 * y + x * powSucc y 2) + (powSucc x 2 * y - x * powSucc y 2) := by abel
    _ = 0 := by rw [h1, h2, add_zero]

private lemma linIndep_chain3 {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [SMulCommClass ℂ B B] {x : B}
    (hw_ne : x * x * x ≠ 0) (hx4 : x * (x * x * x) = 0) :
    LinearIndependent ℂ ![x, x * x, x * x * x] := by
  let x₂ := x * x; let w := x * x * x
  have hxw : x * w = 0 := hx4
  have hx_x2 : x * x₂ = w := by change x * (x * x) = x * x * x; rw [← mul_assoc]
  have hx2_sq : x₂ * x₂ = 0 := by
    change (x * x) * (x * x) = 0; rw [← mul_assoc, mul_comm (x * x * x) x]; exact hx4
  have hx2_w : x₂ * w = 0 := by change (x * x) * w = 0; rw [mul_assoc, hxw, mul_zero]
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc' : c 0 • x + c 1 • x₂ + c 2 • w = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hc
  have hm2 : x₂ * (c 0 • x + c 1 • x₂ + c 2 • w) = 0 := by rw [hc', mul_zero]
  have hx2x : x₂ * x = w := rfl
  simp only [left_distrib, mul_smul_comm, hx2x, hx2_sq, hx2_w, smul_zero, add_zero] at hm2
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hm2).resolve_right hw_ne
  rw [hc0, zero_smul, zero_add] at hc'
  have hm1 : x * (c 1 • x₂ + c 2 • w) = 0 := by rw [hc', mul_zero]
  simp only [left_distrib, mul_smul_comm, hx_x2, hxw, smul_zero, add_zero] at hm1
  have hc1 : c 1 = 0 := (smul_eq_zero.mp hm1).resolve_right hw_ne
  rw [hc1, zero_smul, zero_add] at hc'
  have hc2 : c 2 = 0 := (smul_eq_zero.mp hc').resolve_right hw_ne
  intro i; fin_cases i <;> assumption

/-- Normal-form basis for a `1`-dimensional idempotent-free complex commutative associative
algebra. -/
theorem nilpotent_dim1_basis {N : Type*} [NonUnitalCommRing N] [Module ℂ N]
    [SMulCommClass ℂ N N]
    (hdim : Module.finrank ℂ N = 1) (hfree : ∀ e : N, e * e = e → e = 0) :
    ∃ n₁ : N, n₁ ≠ 0 ∧ (∀ z : N, ∃ c : ℂ, z = c • n₁) ∧ n₁ * n₁ = 0 := by
  have : FiniteDimensional ℂ N := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq ℂ N hdim
  have hsq : b 0 * b 0 = 0 := by
    have hp := powSucc_finrank_eq_zero_of_idempotent_free hfree (b 0); rwa [hdim] at hp
  refine ⟨b 0, b.ne_zero 0, fun z => ⟨b.repr z 0, ?_⟩, hsq⟩
  have h := (b.sum_repr z).symm; rwa [Fin.sum_univ_one] at h

/-- Normal-form basis for a `2`-dimensional idempotent-free complex commutative associative
algebra. -/
theorem nilpotent_dim2_basis {N : Type*} [NonUnitalCommRing N] [Module ℂ N]
    [SMulCommClass ℂ N N]
    (hdim : Module.finrank ℂ N = 2) (hfree : ∀ e : N, e * e = e → e = 0) :
    ∃ n₁ n₂ : N, (∀ z : N, ∃ c₁ c₂ : ℂ, z = c₁ • n₁ + c₂ • n₂) ∧
      n₁ * n₂ = 0 ∧ n₂ * n₂ = 0 ∧ (n₁ * n₁ = 0 ∨ n₁ * n₁ = n₂) := by
  have : FiniteDimensional ℂ N := Module.finite_of_finrank_pos (by omega)
  have hpow3 : ∀ x : N, powSucc x 2 = 0 := fun x => by
    have hp := powSucc_finrank_eq_zero_of_idempotent_free hfree x; rwa [hdim] at hp
  by_cases hall : ∀ x : N, x * x = 0
  · have hmul0 := mul_eq_zero_of_sq_eq_zero hall
    let b := Module.finBasisOfFinrankEq ℂ N hdim
    refine ⟨b 0, b 1, fun z => ⟨b.repr z 0, b.repr z 1, ?_⟩, hmul0 _ _, hmul0 _ _,
      Or.inl (hmul0 _ _)⟩
    have h := (b.sum_repr z).symm; rwa [Fin.sum_univ_two] at h
  · push Not at hall; obtain ⟨n₁, hn₂_ne⟩ := hall
    let n₂ : N := n₁ * n₁
    have hn₁_pow3 : n₁ * n₂ = 0 := by change n₁ * (n₁ * n₁) = 0; rw [← mul_assoc]; exact hpow3 n₁
    have hn₂_sq : n₂ * n₂ = 0 := by change (n₁ * n₁) * n₂ = 0; rw [mul_assoc, hn₁_pow3, mul_zero]
    have hli : LinearIndependent ℂ ![n₁, n₂] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' : c 0 • n₁ + c 1 • n₂ = 0 := by simpa [Fin.sum_univ_two] using hc
      have hmul : n₁ * (c 0 • n₁ + c 1 • n₂) = 0 := by rw [hc', mul_zero]
      rw [left_distrib, mul_smul_comm, mul_smul_comm, hn₁_pow3, smul_zero, add_zero] at hmul
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hmul).resolve_right hn₂_ne
      rw [hc0, zero_smul, zero_add] at hc'
      have hc1 : c 1 = 0 := (smul_eq_zero.mp hc').resolve_right hn₂_ne
      intro i; fin_cases i <;> assumption
    let b := Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Fintype.card_fin, hdim])).ge
    refine ⟨n₁, n₂, fun z => ⟨b.repr z 0, b.repr z 1, ?_⟩, hn₁_pow3, hn₂_sq, Or.inr rfl⟩
    simpa [Fin.sum_univ_two, b, Module.Basis.mk_apply] using (b.sum_repr z).symm

private def algSq (B : Type*) [NonUnitalCommRing B] [Module ℂ B] : Submodule ℂ B :=
  Submodule.span ℂ {z : B | ∃ x y : B, x * y = z}

private lemma mem_algSq_mul {B : Type*} [NonUnitalCommRing B] [Module ℂ B] (x y : B) :
    x * y ∈ algSq B := Submodule.subset_span ⟨x, y, rfl⟩

private lemma algSq_mul_zero {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [IsScalarTower ℂ B B]
    (hcube : ∀ x y z : B, x * y * z = 0) {s : B} (hs : s ∈ algSq B) (y : B) : s * y = 0 := by
  refine Submodule.span_induction (fun _ ⟨a, b, hab⟩ => by rw [← hab]; exact hcube a b y)
    (zero_mul y) (fun _ _ _ _ h1 h2 => by rw [right_distrib, h1, h2, add_zero])
    (fun c _ _ h1 => by rw [smul_mul_assoc, h1, smul_zero]) hs

private lemma algSq_eq_span_compl {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [IsScalarTower ℂ B B]
    (hcube : ∀ x y z : B, x * y * z = 0) {Q : Submodule ℂ B} (hQ : IsCompl (algSq B) Q) :
    algSq B = Submodule.span ℂ {z : B | ∃ u ∈ Q, ∃ v ∈ Q, u * v = z} := by
  apply le_antisymm
  · rw [algSq, Submodule.span_le]; rintro _ ⟨x, y, rfl⟩
    have hx : x ∈ algSq B ⊔ Q := by rw [hQ.sup_eq_top]; trivial
    have hy : y ∈ algSq B ⊔ Q := by rw [hQ.sup_eq_top]; trivial
    obtain ⟨s₁, hs₁, q₁, hq₁, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨s₂, hs₂, q₂, hq₂, rfl⟩ := Submodule.mem_sup.mp hy
    have h1 : s₁ * (s₂ + q₂) = 0 := algSq_mul_zero hcube hs₁ _
    have h2 : q₁ * s₂ = 0 := by rw [mul_comm]; exact algSq_mul_zero hcube hs₂ q₁
    rw [right_distrib, h1, zero_add, left_distrib, h2, zero_add]
    exact Submodule.subset_span ⟨q₁, hq₁, q₂, hq₂, rfl⟩
  · rw [Submodule.span_le]; rintro _ ⟨u, _, v, _, rfl⟩; exact mem_algSq_mul u v

private lemma finrank_algSq_le_of_compl_le_one {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [FiniteDimensional ℂ B]
    (hcube : ∀ x y z : B, x * y * z = 0) {Q : Submodule ℂ B} (hQ : IsCompl (algSq B) Q)
    (h1 : Module.finrank ℂ Q ≤ 1) : Module.finrank ℂ (algSq B) ≤ 1 := by
  obtain ⟨q, hq⟩ := finrank_le_one_iff.mp (by simpa using h1)
  have hle : algSq B ≤ ℂ ∙ (q : B) * (q : B) := by
    rw [algSq_eq_span_compl hcube hQ, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨c₁, hc₁⟩ := hq ⟨u, hu⟩; obtain ⟨c₂, hc₂⟩ := hq ⟨v, hv⟩
    have hu' : u = c₁ • (q : B) := (congr_arg Subtype.val hc₁).symm
    have hv' : v = c₂ • (q : B) := (congr_arg Subtype.val hc₂).symm
    rw [hu', hv', smul_mul_assoc, mul_smul_comm, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hle1 : Module.finrank ℂ (ℂ ∙ (q : B) * (q : B)) ≤ 1 := by
    by_cases hqq : (q : B) * (q : B) = 0
    · rw [hqq, Submodule.span_zero_singleton, finrank_bot]; omega
    · rw [finrank_span_singleton hqq]
  exact (Submodule.finrank_mono hle).trans hle1

private lemma sq_all_zero_mul_zero_on {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    {Q : Submodule ℂ B}
    (hsq : ∀ u ∈ Q, u * u = 0) {x y : B} (hx : x ∈ Q) (hy : y ∈ Q) : x * y = 0 := by
  have h0 : (x + y) * (x + y) = 0 := hsq (x + y) (Q.add_mem hx hy)
  rw [left_distrib, right_distrib, right_distrib, hsq x hx, hsq y hy, zero_add, add_zero,
    mul_comm y x] at h0
  exact eq_zero_of_add_self h0

private lemma exists_sq_ne_zero_on_compl {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [IsScalarTower ℂ B B]
    (hcube : ∀ x y z : B, x * y * z = 0) {Q : Submodule ℂ B} (hQ : IsCompl (algSq B) Q)
    {w : B} (hw_in : w ∈ algSq B) (hw_ne : w ≠ 0) : ∃ u ∈ Q, u * u ≠ 0 := by
  by_contra hall; push Not at hall
  have hS0 : algSq B = ⊥ := by
    rw [algSq_eq_span_compl hcube hQ, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩; exact sq_all_zero_mul_zero_on hall hu hv
  rw [hS0, Submodule.mem_bot] at hw_in; exact hw_ne hw_in

private lemma exists_norm_sq_and_orthog {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [FiniteDimensional ℂ B]
    {Q : Submodule ℂ B} {w : B} (hw : w ≠ 0)
    (hq : ∀ x ∈ Q, ∀ y ∈ Q, ∃ c : ℂ, x * y = c • w)
    (hex : ∃ u ∈ Q, u * u ≠ 0) :
    ∃ v₁ ∈ Q, v₁ * v₁ = w ∧ ∃ Q' : Submodule ℂ B, Q' ≤ Q ∧
      (∀ q ∈ Q', v₁ * q = 0) ∧ (∀ q ∈ Q, ∃ c : ℂ, ∃ q' ∈ Q', q = c • v₁ + q') ∧
      Module.finrank ℂ Q' + 1 = Module.finrank ℂ Q := by
  obtain ⟨u, huQ, hu_ne⟩ := hex; obtain ⟨c, hcu⟩ := hq u huQ u huQ
  have hc_ne : c ≠ 0 := fun h0 => hu_ne (by rw [h0, zero_smul] at hcu; exact hcu)
  obtain ⟨s, hs⟩ := exists_sq_eq c⁻¹
  let v₁ : B := s • u
  have hv₁Q : v₁ ∈ Q := Q.smul_mem s huQ
  have hv₁_sq : v₁ * v₁ = w := by
    change (s • u) * (s • u) = w
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hs, hcu, smul_smul, inv_mul_cancel₀ hc_ne,
      one_smul]
  have hv₁_ne : v₁ ≠ 0 := fun h0 => hw (by rw [h0, zero_mul] at hv₁_sq; exact hv₁_sq.symm)
  let Q' : Submodule ℂ B :=
    { carrier := {q : B | q ∈ Q ∧ v₁ * q = 0}
      zero_mem' := ⟨Q.zero_mem, mul_zero v₁⟩
      add_mem' := fun hx hy => ⟨Q.add_mem hx.1 hy.1, by rw [left_distrib, hx.2, hy.2, add_zero]⟩
      smul_mem' := fun a _ hx => ⟨Q.smul_mem a hx.1, by rw [mul_smul_comm, hx.2, smul_zero]⟩ }
  have hspan : ∀ q ∈ Q, ∃ α : ℂ, ∃ q' ∈ Q', q = α • v₁ + q' := fun q hq_in => by
    obtain ⟨α, hα⟩ := hq v₁ hv₁Q q hq_in
    refine ⟨α, q - α • v₁, ⟨Q.sub_mem hq_in (Q.smul_mem α hv₁Q), ?_⟩,
      (add_sub_cancel (α • v₁) q).symm⟩
    rw [sub_eq_add_neg, left_distrib, mul_neg, mul_smul_comm, hv₁_sq, hα, add_neg_cancel]
  have hsup : (ℂ ∙ v₁) ⊔ Q' = Q := by
    apply le_antisymm
    · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]; exact ⟨hv₁Q, fun _ hx => hx.1⟩
    · intro q hq_in; obtain ⟨α, q', hq', rfl⟩ := hspan q hq_in
      exact Submodule.add_mem_sup (Submodule.smul_mem _ α (Submodule.mem_span_singleton_self v₁))
        hq'
  have hdisj : Disjoint (ℂ ∙ v₁) Q' := by
    rw [Submodule.disjoint_def]; intro x hx₁ hx₂
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    have h0 : v₁ * (α • v₁) = 0 := hx₂.2
    rw [mul_smul_comm, hv₁_sq] at h0; rw [(smul_eq_zero.mp h0).resolve_right hw, zero_smul]
  have hdim : Module.finrank ℂ Q' + 1 = Module.finrank ℂ Q := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ v₁) Q'
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv₁_ne] at hadd; omega
  exact ⟨v₁, hv₁Q, hv₁_sq, Q', fun _ hx => hx.1, fun _ hx => hx.2, hspan, hdim⟩

private lemma orthog_line_dim1 {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [FiniteDimensional ℂ B]
    {Q : Submodule ℂ B} (hdim : Module.finrank ℂ Q = 1) {w : B} (hw : w ≠ 0)
    (hq : ∀ x ∈ Q, ∀ y ∈ Q, ∃ c : ℂ, x * y = c • w) :
    ∃ v₁ ∈ Q, (∀ q ∈ Q, ∃ c₁ : ℂ, q = c₁ • v₁) ∧ (v₁ * v₁ = 0 ∨ v₁ * v₁ = w) := by
  by_cases hall : ∀ u ∈ Q, u * u = 0
  · let b := Module.finBasisOfFinrankEq ℂ Q hdim
    refine ⟨(b 0 : B), (b 0).2, fun q hq_in => ⟨b.repr ⟨q, hq_in⟩ 0, ?_⟩, Or.inl (hall _ (b 0).2)⟩
    have h := congr_arg Subtype.val (b.sum_repr ⟨q, hq_in⟩).symm
    rwa [Fin.sum_univ_one, Submodule.coe_smul] at h
  · push Not at hall
    obtain ⟨v₁, hv₁Q, hv₁_sq, Q', _, _, hspan, hdim'⟩ := exists_norm_sq_and_orthog hw hq hall
    have hQ'0 : Q' = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    refine ⟨v₁, hv₁Q, fun q hq_in => ?_, Or.inr hv₁_sq⟩
    obtain ⟨c₁, q', hq', rfl⟩ := hspan q hq_in
    rw [hQ'0, Submodule.mem_bot] at hq'; exact ⟨c₁, by simp [hq']⟩

private lemma orthog_line_dim2 {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [FiniteDimensional ℂ B]
    {Q : Submodule ℂ B} (hdim : Module.finrank ℂ Q = 2) {w : B} (hw : w ≠ 0)
    (hq : ∀ x ∈ Q, ∀ y ∈ Q, ∃ c : ℂ, x * y = c • w) (hex : ∃ u ∈ Q, u * u ≠ 0) :
    ∃ v₁ ∈ Q, ∃ v₂ ∈ Q, (∀ q ∈ Q, ∃ c₁ c₂ : ℂ, q = c₁ • v₁ + c₂ • v₂) ∧ v₁ * v₂ = 0 ∧
      v₁ * v₁ = w ∧ (v₂ * v₂ = 0 ∨ v₂ * v₂ = w) := by
  obtain ⟨v₁, hv₁Q, hv₁_sq, Q', hQ'le, hv₁_orth, hspan, hdim'⟩ :=
    exists_norm_sq_and_orthog hw hq hex
  obtain ⟨v₂, hv₂Q', hspan2, hv₂_sq⟩ := orthog_line_dim1 (by omega) hw
    (fun x hx y hy => hq x (hQ'le hx) y (hQ'le hy))
  refine ⟨v₁, hv₁Q, v₂, hQ'le hv₂Q', fun q hq_in => ?_, hv₁_orth v₂ hv₂Q', hv₁_sq, hv₂_sq⟩
  obtain ⟨c₁, q', hq', rfl⟩ := hspan q hq_in
  obtain ⟨c₂, rfl⟩ := hspan2 q' hq'; exact ⟨c₁, c₂, rfl⟩

private lemma orthog_line_dim3 {B : Type*} [NonUnitalCommRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [FiniteDimensional ℂ B]
    {Q : Submodule ℂ B} (hdim : Module.finrank ℂ Q = 3) {w : B} (hw : w ≠ 0)
    (hq : ∀ x ∈ Q, ∀ y ∈ Q, ∃ c : ℂ, x * y = c • w) (hex : ∃ u ∈ Q, u * u ≠ 0) :
    ∃ v₁ ∈ Q, ∃ v₂ ∈ Q, ∃ v₃ ∈ Q,
      (∀ q ∈ Q, ∃ c₁ c₂ c₃ : ℂ, q = c₁ • v₁ + c₂ • v₂ + c₃ • v₃) ∧
      v₁ * v₂ = 0 ∧ v₁ * v₃ = 0 ∧ v₂ * v₃ = 0 ∧ v₁ * v₁ = w ∧
      ((v₂ * v₂ = 0 ∧ v₃ * v₃ = 0) ∨
        (v₂ * v₂ = w ∧ v₃ * v₃ = 0) ∨ (v₂ * v₂ = w ∧ v₃ * v₃ = w)) := by
  obtain ⟨v₁, hv₁Q, hv₁_sq, Q', hQ'le, hv₁_orth, hspan, hdim'⟩ :=
    exists_norm_sq_and_orthog hw hq hex
  by_cases hall2 : ∀ u ∈ Q', u * u = 0
  · let b := Module.finBasisOfFinrankEq ℂ Q' (by omega : Module.finrank ℂ Q' = 2)
    refine ⟨v₁, hv₁Q, (b 0 : B), hQ'le (b 0).2, (b 1 : B), hQ'le (b 1).2, fun q hq_in => ?_,
      hv₁_orth _ (b 0).2, hv₁_orth _ (b 1).2, sq_all_zero_mul_zero_on hall2 (b 0).2 (b 1).2,
      hv₁_sq, Or.inl ⟨hall2 _ (b 0).2, hall2 _ (b 1).2⟩⟩
    obtain ⟨c₁, q', hq', rfl⟩ := hspan q hq_in
    let c₂ := b.repr ⟨q', hq'⟩ 0; let c₃ := b.repr ⟨q', hq'⟩ 1
    have h : q' = c₂ • (b 0 : B) + c₃ • (b 1 : B) := by
      have h0 := congr_arg Subtype.val (b.sum_repr ⟨q', hq'⟩).symm
      rwa [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul] at h0
    exact ⟨c₁, c₂, c₃, by rw [h, add_assoc]⟩
  · push Not at hall2
    obtain ⟨v₂, hv₂Q', v₃, hv₃Q', hspan2, h23, rfl, hv₃_sq⟩ := orthog_line_dim2 (by omega) hw
      (fun x hx y hy => hq x (hQ'le hx) y (hQ'le hy)) hall2
    refine ⟨v₁, hv₁Q, v₂, hQ'le hv₂Q', v₃, hQ'le hv₃Q', fun q hq_in => ?_,
      hv₁_orth v₂ hv₂Q', hv₁_orth v₃ hv₃Q', h23, hv₁_sq,
      hv₃_sq.elim (fun h0 => Or.inr (Or.inl ⟨rfl, h0⟩)) (fun hw3 => Or.inr (Or.inr ⟨rfl, hw3⟩))⟩
    obtain ⟨c₁, q', hq', rfl⟩ := hspan q hq_in
    obtain ⟨c₂, c₃, rfl⟩ := hspan2 q' hq'; exact ⟨c₁, c₂, c₃, by abel⟩

/-- Normal-form basis for a `3`-dimensional idempotent-free complex commutative associative
algebra. -/
theorem nilpotent_dim3_basis {N : Type*} [NonUnitalCommRing N] [Module ℂ N]
    [IsScalarTower ℂ N N] [SMulCommClass ℂ N N]
    (hdim : Module.finrank ℂ N = 3) (hfree : ∀ e : N, e * e = e → e = 0) :
    ∃ n₁ n₂ n₃ : N, (∀ z : N, ∃ c₁ c₂ c₃ : ℂ, z = c₁ • n₁ + c₂ • n₂ + c₃ • n₃) ∧
      n₁ * n₃ = 0 ∧ n₂ * n₃ = 0 ∧ n₃ * n₃ = 0 ∧
      ((n₁ * n₁ = 0 ∧ n₁ * n₂ = 0 ∧ n₂ * n₂ = 0) ∨
        (n₁ * n₁ = n₂ ∧ n₁ * n₂ = 0 ∧ n₂ * n₂ = 0) ∨
        (n₁ * n₁ = n₃ ∧ n₁ * n₂ = 0 ∧ n₂ * n₂ = n₃) ∨
        (n₁ * n₁ = n₂ ∧ n₁ * n₂ = n₃ ∧ n₂ * n₂ = 0)) := by
  have : FiniteDimensional ℂ N := Module.finite_of_finrank_pos (by omega)
  have hpow4 : ∀ x : N, powSucc x 3 = 0 := fun x => by
    have hp := powSucc_finrank_eq_zero_of_idempotent_free hfree x; rwa [hdim] at hp
  by_cases hex3 : ∃ x : N, powSucc x 2 ≠ 0
  · obtain ⟨x, hx3_ne⟩ := hex3
    let n₁ : N := x; let n₂ : N := x * x; let n₃ : N := x * x * x
    have hn₃_ne : n₃ ≠ 0 := by simpa [powSucc_succ, powSucc_zero] using hx3_ne
    have hx4 : n₁ * n₃ = 0 := by
      have hp := hpow4 x; simp only [powSucc_succ, powSucc_zero] at hp
      change x * (x * x * x) = 0; rw [mul_comm x (x * x * x)]; exact hp
    have h23 : n₂ * n₃ = 0 := by change (x * x) * n₃ = 0; rw [mul_assoc, hx4, mul_zero]
    have h33 : n₃ * n₃ = 0 := by change (x * x * x) * n₃ = 0; rw [mul_assoc (x * x), hx4, mul_zero]
    have h22 : n₂ * n₂ = 0 := by
      change (x * x) * (x * x) = 0; rw [← mul_assoc, mul_comm (x * x * x) x]; exact hx4
    have h12 : n₁ * n₂ = n₃ := by change x * (x * x) = x * x * x; rw [← mul_assoc]
    have hli := linIndep_chain3 hn₃_ne hx4
    let b := Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Fintype.card_fin, hdim])).ge
    refine ⟨n₁, n₂, n₃, fun z => ⟨b.repr z 0, b.repr z 1, b.repr z 2, ?_⟩,
      hx4, h23, h33, Or.inr (Or.inr (Or.inr ⟨rfl, h12, h22⟩))⟩
    simpa [Fin.sum_univ_three, b, Module.Basis.mk_apply, add_assoc] using (b.sum_repr z).symm
  · push Not at hex3
    have hcube := cube_eq_zero_of_pow3_eq_zero hex3
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (algSq N)
    have hadd : Module.finrank ℂ (algSq N) + Module.finrank ℂ Q = 3 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (algSq N) Q
      rw [hQ.sup_eq_top, hQ.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, hdim] at h
      exact h.symm
    have hS_le1 : Module.finrank ℂ (algSq N) ≤ 1 := by
      by_contra hgt; have := finrank_algSq_le_of_compl_le_one hcube hQ (by omega); omega
    rcases Nat.eq_zero_or_pos (Module.finrank ℂ (algSq N)) with hS0 | hSpos
    · have hSbot : algSq N = ⊥ := Submodule.finrank_eq_zero.mp hS0
      have hmul0 : ∀ x y : N, x * y = 0 := fun x y => by
        have hm := mem_algSq_mul x y; rwa [hSbot, Submodule.mem_bot] at hm
      let b := Module.finBasisOfFinrankEq ℂ N hdim
      refine ⟨b 0, b 1, b 2, fun z => ⟨b.repr z 0, b.repr z 1, b.repr z 2, ?_⟩,
        hmul0 _ _, hmul0 _ _, hmul0 _ _, Or.inl ⟨hmul0 _ _, hmul0 _ _, hmul0 _ _⟩⟩
      have h := (b.sum_repr z).symm; rwa [Fin.sum_univ_three] at h
    · have hS1 : Module.finrank ℂ (algSq N) = 1 := by omega
      have hQ2 : Module.finrank ℂ Q = 2 := by omega
      let bS := Module.finBasisOfFinrankEq ℂ (algSq N) hS1
      let w : N := (bS 0 : N)
      have hw_ne : w ≠ 0 := fun h => bS.ne_zero 0 (Subtype.ext h)
      have hw_in_S : w ∈ algSq N := (bS 0).2
      have hS_span : ∀ s ∈ algSq N, ∃ c : ℂ, s = c • w := fun s hs => ⟨bS.repr ⟨s, hs⟩ 0, by
        have h := congr_arg Subtype.val (bS.sum_repr ⟨s, hs⟩).symm
        rwa [Fin.sum_univ_one, Submodule.coe_smul] at h⟩
      obtain ⟨v₁, _, v₂, _, hQspan, h12, h11, hv₂_sq⟩ := orthog_line_dim2 hQ2 hw_ne
        (fun x _ y _ => hS_span (x * y) (mem_algSq_mul x y))
        (exists_sq_ne_zero_on_compl hcube hQ hw_in_S hw_ne)
      have hspan_v12w : ∀ z : N, ∃ c₁ c₂ c₃ : ℂ, z = c₁ • v₁ + c₂ • v₂ + c₃ • w := fun z => by
        have hz : z ∈ algSq N ⊔ Q := by rw [hQ.sup_eq_top]; trivial
        obtain ⟨s, hs, q, hq_in, rfl⟩ := Submodule.mem_sup.mp hz
        obtain ⟨c₃, rfl⟩ := hS_span s hs; obtain ⟨c₁, c₂, rfl⟩ := hQspan q hq_in
        exact ⟨c₁, c₂, c₃, by abel⟩
      have h1w : v₁ * w = 0 := by rw [mul_comm]; exact algSq_mul_zero hcube hw_in_S v₁
      have h2w : v₂ * w = 0 := by rw [mul_comm]; exact algSq_mul_zero hcube hw_in_S v₂
      have hww : w * w = 0 := algSq_mul_zero hcube hw_in_S w
      rcases hv₂_sq with h22 | h22
      · refine ⟨v₁, w, v₂, fun z => ?_, h12, by rw [mul_comm]; exact h2w, h22,
          Or.inr (Or.inl ⟨h11, h1w, hww⟩)⟩
        obtain ⟨c₁, c₂, c₃, rfl⟩ := hspan_v12w z; exact ⟨c₁, c₃, c₂, by abel⟩
      · exact ⟨v₁, v₂, w, hspan_v12w, h1w, h2w, hww, Or.inr (Or.inr (Or.inl ⟨h11, h12, h22⟩))⟩

/-! ## Four-Dimensional Nilpotent Classification ($\mathcal{A}_{01}$–$\mathcal{A}_{09}$) -/

private lemma exists_model_nilpotent4_pow4 {A : Type*} [NonUnitalCommRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hdim : Module.finrank ℂ A = 4) (hpow5 : ∀ x : A, powSucc x 4 = 0)
    (hex4 : ∃ x : A, powSucc x 3 ≠ 0) :
    ∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) := by
  obtain ⟨x, hx4_ne⟩ := hex4
  let v₀ : A := x; let v₁ : A := x * x; let v₂ : A := x * x * x; let v₃ : A := x * x * x * x
  have hv₃_ne : v₃ ≠ 0 := by simpa [powSucc_succ, powSucc_zero] using hx4_ne
  have hx5 : v₀ * v₃ = 0 := by
    have hp := hpow5 x; simp only [powSucc_succ, powSucc_zero] at hp
    change x * (x * x * x * x) = 0; rw [mul_comm x (x * x * x * x)]; exact hp
  have h01 : v₀ * v₁ = v₂ := (mul_assoc x x x).symm
  have h02 : v₀ * v₂ = v₃ := by
    change x * (x * x * x) = x * x * x * x; rw [← mul_assoc x (x * x) x, ← mul_assoc x x x]
  have h11 : v₁ * v₁ = v₃ := (mul_assoc (x * x) x x).symm
  have h12 : v₁ * v₂ = 0 := by change (x * x) * v₂ = 0; rw [mul_assoc, h02, hx5]
  have h13 : v₁ * v₃ = 0 := by change (x * x) * v₃ = 0; rw [mul_assoc, hx5, mul_zero]
  have h22 : v₂ * v₂ = 0 := by change (x * x * x) * v₂ = 0; rw [mul_assoc (x * x), h02, h13]
  have h23 : v₂ * v₃ = 0 := by change (x * x * x) * v₃ = 0; rw [mul_assoc (x * x), hx5, mul_zero]
  have h33 : v₃ * v₃ = 0 := by
    change (x * x * x * x) * v₃ = 0; rw [mul_assoc (x * x * x), hx5, mul_zero]
  have hli : ∀ c₁ c₂ c₃ c₄ : ℂ,
      c₁ • v₀ + c₂ • v₁ + c₃ • v₂ + c₄ • v₃ = 0 → c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
    intro c₁ c₂ c₃ c₄ hc
    have hm2 : v₂ * (c₁ • v₀ + c₂ • v₁ + c₃ • v₂ + c₄ • v₃) = 0 := by rw [hc, mul_zero]
    have h20 : v₂ * v₀ = v₃ := by rw [mul_comm, h02]
    have h21 : v₂ * v₁ = 0 := by rw [mul_comm, h12]
    simp only [left_distrib, mul_smul_comm, h20, h21, h22, h23, smul_zero, add_zero] at hm2
    have hc₁ : c₁ = 0 := (smul_eq_zero.mp hm2).resolve_right hv₃_ne
    rw [hc₁, zero_smul, zero_add] at hc
    have hm1 : v₁ * (c₂ • v₁ + c₃ • v₂ + c₄ • v₃) = 0 := by rw [hc, mul_zero]
    simp only [left_distrib, mul_smul_comm, h11, h12, h13, smul_zero, add_zero] at hm1
    have hc₂ : c₂ = 0 := (smul_eq_zero.mp hm1).resolve_right hv₃_ne
    rw [hc₂, zero_smul, zero_add] at hc
    have hm0 : v₀ * (c₃ • v₂ + c₄ • v₃) = 0 := by rw [hc, mul_zero]
    simp only [left_distrib, mul_smul_comm, h02, hx5, smul_zero, add_zero] at hm0
    have hc₃ : c₃ = 0 := (smul_eq_zero.mp hm0).resolve_right hv₃_ne
    rw [hc₃, zero_smul, zero_add] at hc
    exact ⟨hc₁, hc₂, hc₃, (smul_eq_zero.mp hc).resolve_right hv₃_ne⟩
  refine exists_model_of_linIndep4 .a09 hdim v₀ v₁ v₂ v₃ hli ?_
  rw [matchesTable4_iff]; have h00 : v₀ * v₀ = v₁ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [h00, h01, h02, hx5, h11, h12, h13, h22, h23, h33]

private lemma exists_model_nilpotent4_pow3 {A : Type*} [NonUnitalCommRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hdim : Module.finrank ℂ A = 4) (hpow4 : ∀ x : A, powSucc x 3 = 0)
    (hex3 : ∃ x : A, powSucc x 2 ≠ 0) :
    ∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) := by
  have : FiniteDimensional ℂ A := Module.finite_of_finrank_pos (by omega)
  have hpow3_mul := pow3_mul_eq_zero_of_pow4_eq_zero hpow4
  obtain ⟨x, hx3_ne⟩ := hex3
  let x₂ : A := x * x; let w : A := x * x * x
  have hw_ne : w ≠ 0 := by simpa [powSucc_succ, powSucc_zero] using hx3_ne
  have hwy : ∀ y : A, w * y = 0 := fun y => hpow3_mul x y
  have hxw : x * w = 0 := by rw [mul_comm]; exact hwy x
  have hx2_sq : x₂ * x₂ = 0 := by change (x * x) * (x * x) = 0; rw [← mul_assoc]; exact hwy x
  have hx2_w : x₂ * w = 0 := by rw [mul_comm]; exact hwy x₂
  have hx_x2 : x * x₂ = w := (mul_assoc x x x).symm
  have hxx : x * x = x₂ := rfl
  have hli3 := linIndep_chain3 hw_ne hxw
  let S : Submodule ℂ A := Submodule.span ℂ (Set.range ![x, x₂, w])
  have hmemS : ∀ a₁ a₂ a₃ : ℂ, a₁ • x + a₂ • x₂ + a₃ • w ∈ S := fun a₁ a₂ a₃ =>
    S.add_mem (S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (S.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
      (S.smul_mem _ (Submodule.subset_span ⟨2, rfl⟩))
  have hS3 : Module.finrank ℂ S = 3 := by rw [finrank_span_eq_card hli3, Fintype.card_fin]
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl S
  have hQ1 : Module.finrank ℂ Q = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S Q
    rw [hQ.sup_eq_top, hQ.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, hS3, hdim] at h
    omega
  let bQ := Module.finBasisOfFinrankEq ℂ Q hQ1
  let y₀ : A := (bQ 0 : A)
  have hy₀_not_S : y₀ ∉ S := fun h => bQ.ne_zero 0 (Subtype.ext (hQ.disjoint.le_bot ⟨h, (bQ 0).2⟩))
  have hS_span : ∀ s ∈ S, ∃ c₁ c₂ c₃ : ℂ, s = c₁ • x + c₂ • x₂ + c₃ • w := fun s hs => by
    let bS := Module.Basis.span hli3
    refine ⟨bS.repr ⟨s, hs⟩ 0, bS.repr ⟨s, hs⟩ 1, bS.repr ⟨s, hs⟩ 2, ?_⟩
    simpa [Fin.sum_univ_three, bS, Module.Basis.span_apply, add_assoc] using
      congr_arg Subtype.val (bS.sum_repr ⟨s, hs⟩).symm
  have hcoeff0 : ∀ {u : A}, u ∉ S → ∀ {a₁ a₂ a₃ d : ℂ},
      a₁ • x + a₂ • x₂ + a₃ • w + d • u = 0 → d = 0 := by
    intro u hu a₁ a₂ a₃ d hd; by_contra hd_ne; apply hu
    have hm := S.smul_mem d⁻¹ (eq_neg_of_add_eq_zero_right hd ▸ S.neg_mem (hmemS a₁ a₂ a₃))
    rwa [smul_smul, inv_mul_cancel₀ hd_ne, one_smul] at hm
  have hxS : ∀ s ∈ S, x * s ∈ S := fun s hs => by
    obtain ⟨c₁, c₂, c₃, rfl⟩ := hS_span s hs
    have h : x * (c₁ • x + c₂ • x₂ + c₃ • w) = (0 : ℂ) • x + c₁ • x₂ + c₂ • w := by
      simp [left_distrib, mul_smul_comm, hxx, hx_x2, hxw]
    rw [h]; exact hmemS 0 c₁ c₂
  have hA_span : ∀ a : A, ∃ c₁ c₂ c₃ c₄ : ℂ, a = c₁ • x + c₂ • x₂ + c₃ • w + c₄ • y₀ := fun a => by
    have ha : a ∈ S ⊔ Q := by rw [hQ.sup_eq_top]; trivial
    obtain ⟨s, hs, q, hq, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c₁, c₂, c₃, rfl⟩ := hS_span s hs
    refine ⟨c₁, c₂, c₃, bQ.repr ⟨q, hq⟩ 0, ?_⟩
    have h := congr_arg Subtype.val (bQ.sum_repr ⟨q, hq⟩).symm
    rw [Fin.sum_univ_one, Submodule.coe_smul] at h; rw [← h]
  obtain ⟨α₁, α₂, α₃, d₁, hxy0⟩ := hA_span (x * y₀)
  have hd₁ : d₁ = 0 := by
    set s₁ : A := α₁ • x + α₂ • x₂ + α₃ • w with hs₁_def; clear_value s₁
    have hs₁ : s₁ ∈ S := hs₁_def ▸ hmemS α₁ α₂ α₃
    have h2 : x * (x * y₀) = (x * s₁ + d₁ • s₁) + (d₁ * d₁) • y₀ := by
      rw [hxy0, left_distrib, mul_smul_comm, hxy0, smul_add, smul_smul, add_assoc]
    have h3 : x * (x * (x * y₀)) =
        (x * (x * s₁ + d₁ • s₁) + (d₁ * d₁) • s₁) + (d₁ * d₁ * d₁) • y₀ := by
      rw [h2, left_distrib, mul_smul_comm, hxy0, smul_add, smul_smul, add_assoc]
    have h0 : x * (x * (x * y₀)) = 0 := by rw [← mul_assoc x x, ← mul_assoc]; exact hwy y₀
    rw [h0] at h3
    have hs₃ : x * (x * s₁ + d₁ • s₁) + (d₁ * d₁) • s₁ ∈ S :=
      S.add_mem (hxS _ (S.add_mem (hxS _ hs₁) (S.smul_mem _ hs₁))) (S.smul_mem _ hs₁)
    obtain ⟨γ₁, γ₂, γ₃, hγ⟩ := hS_span _ hs₃
    rw [hγ] at h3
    have hd3 : d₁ ^ 3 = 0 := by simpa [pow_succ, pow_zero] using hcoeff0 hy₀_not_S h3.symm
    exact eq_zero_of_pow_eq_zero hd3
  rw [hd₁, zero_smul, add_zero] at hxy0
  have hα₁ : α₁ = 0 := by
    have hm : x₂ * (x * y₀) = 0 := by change (x * x) * (x * y₀) = 0; rw [← mul_assoc]; exact hwy y₀
    have hx2x : x₂ * x = w := rfl
    rw [hxy0] at hm
    simp only [left_distrib, mul_smul_comm, hx2x, hx2_sq, hx2_w, smul_zero, add_zero] at hm
    exact (smul_eq_zero.mp hm).resolve_right hw_ne
  rw [hα₁, zero_smul, zero_add] at hxy0
  let y : A := y₀ - α₂ • x - α₃ • x₂
  have hy_not_S : y ∉ S := fun hyS => hy₀_not_S <| by
    have hmem : y + (α₂ • x + α₃ • x₂ + (0 : ℂ) • w) ∈ S := S.add_mem hyS (hmemS α₂ α₃ 0)
    have heq : y + (α₂ • x + α₃ • x₂ + (0 : ℂ) • w) = y₀ := by simp only [y, zero_smul]; abel
    rwa [heq] at hmem
  have hxy : x * y = 0 := by
    change x * (y₀ - α₂ • x - α₃ • x₂) = 0
    rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, left_distrib, hxy0, mul_neg, mul_neg,
      mul_smul_comm, mul_smul_comm, hxx, hx_x2]; abel
  have hx2y : x₂ * y = 0 := by change (x * x) * y = 0; rw [mul_assoc, hxy, mul_zero]
  have hwy0 : w * y = 0 := hwy y
  have hy_y0 : y * y₀ = y * y := by
    change y * y₀ = y * (y₀ - α₂ • x - α₃ • x₂)
    have hyx : y * x = 0 := by rw [mul_comm, hxy]
    have hyx2 : y * x₂ = 0 := by rw [mul_comm, hx2y]
    rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, left_distrib, mul_neg, mul_neg,
      mul_smul_comm, mul_smul_comm, hyx, hyx2, smul_zero, smul_zero, neg_zero, add_zero, add_zero]
  obtain ⟨β₁, β₂, β₃, d₂, hysq⟩ := hA_span (y * y)
  have hy3_eq : y * (y * y) = d₂ • (y * y) := by
    conv_lhs => rw [hysq]
    have hyx : y * x = 0 := by rw [mul_comm, hxy]
    have hyx2 : y * x₂ = 0 := by rw [mul_comm, hx2y]
    have hyw : y * w = 0 := by rw [mul_comm, hwy0]
    simp only [left_distrib, mul_smul_comm, hyx, hyx2, hyw, hy_y0, smul_zero, zero_add]
  have hd₂ : d₂ = 0 := by
    by_contra hd2_ne
    have hp := hpow4 y; simp only [powSucc_succ, powSucc_zero] at hp
    have hy4 : y * (y * (y * y)) = 0 := by simp only [← mul_assoc]; exact hp
    have hd2_sq : (d₂ * d₂) • (y * y) = 0 := by
      rw [← smul_smul, ← hy3_eq, ← mul_smul_comm, ← hy3_eq, hy4]
    have hysq0 : y * y = 0 := (smul_eq_zero.mp hd2_sq).resolve_left (mul_ne_zero hd2_ne hd2_ne)
    exact hd2_ne (hcoeff0 hy₀_not_S (hysq.symm.trans hysq0))
  rw [hd₂, zero_smul, add_zero] at hysq
  have hx_ysq : x * (y * y) = 0 := by rw [← mul_assoc, hxy, zero_mul]
  rw [hysq] at hx_ysq
  simp only [left_distrib, mul_smul_comm, hxx, hx_x2, hxw, smul_zero, add_zero] at hx_ysq
  have hβ₁ : β₁ = 0 := by
    have hm : x * (β₁ • x₂ + β₂ • w) = 0 := by rw [hx_ysq, mul_zero]
    simp only [left_distrib, mul_smul_comm, hx_x2, hxw, smul_zero, add_zero] at hm
    exact (smul_eq_zero.mp hm).resolve_right hw_ne
  rw [hβ₁, zero_smul, zero_add] at hx_ysq hysq
  rw [(smul_eq_zero.mp hx_ysq).resolve_right hw_ne, zero_smul, zero_add] at hysq
  have hli_xy : ∀ u : A, u ∉ S → ∀ c₁ c₂ c₃ c₄ : ℂ,
      c₁ • x + c₂ • x₂ + c₃ • w + c₄ • u = 0 → c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
    intro u hu c₁ c₂ c₃ c₄ hc
    have hc₄ := hcoeff0 hu hc; rw [hc₄, zero_smul, add_zero] at hc
    have hl := Fintype.linearIndependent_iff.mp hli3 ![c₁, c₂, c₃]
      (by simpa [Fin.sum_univ_three, add_assoc] using hc)
    exact ⟨hl 0, hl 1, hl 2, hc₄⟩
  have hww : w * w = 0 := hwy w
  rcases eq_or_ne β₃ 0 with rfl | hβ₃_ne
  · rw [zero_smul] at hysq
    refine exists_model_of_linIndep4 .a04 hdim x x₂ w y (hli_xy y hy_not_S) ?_
    rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hxx, hx_x2, hxw, hxy, hx2_sq, hx2_w, hx2y, hww, hwy0, hysq]
  · obtain ⟨s, hs⟩ := exists_sq_eq β₃⁻¹
    have hs_ne : s ≠ 0 := fun h0 => (inv_ne_zero hβ₃_ne) (by rw [h0, zero_mul] at hs; exact hs.symm)
    let y' : A := s • y
    have hy'_not_S : y' ∉ S := fun h => hy_not_S <| by
      have hm := S.smul_mem s⁻¹ h; rwa [smul_smul, inv_mul_cancel₀ hs_ne, one_smul] at hm
    have hxy' : x * y' = 0 := by change x * (s • y) = 0; rw [mul_smul_comm, hxy, smul_zero]
    have hx2y' : x₂ * y' = 0 := by change x₂ * (s • y) = 0; rw [mul_smul_comm, hx2y, smul_zero]
    have hy'w : y' * w = 0 := by rw [mul_comm]; exact hwy y'
    have hy'_sq : y' * y' = w := by
      change (s • y) * (s • y) = w
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hs, hysq, smul_smul, inv_mul_cancel₀ hβ₃_ne,
        one_smul]
    have hli_a08 : ∀ c₁ c₂ c₃ c₄ : ℂ,
        c₁ • x + c₂ • x₂ + c₃ • y' + c₄ • w = 0 → c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
      intro c₁ c₂ c₃ c₄ hc
      obtain ⟨h1, h2, h4, h3⟩ := hli_xy y' hy'_not_S c₁ c₂ c₄ c₃ (by rw [← hc]; abel)
      exact ⟨h1, h2, h3, h4⟩
    refine exists_model_of_linIndep4 .a08 hdim x x₂ y' w hli_a08 ?_
    rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hxx, hx_x2, hxy', hxw, hx2_sq, hx2y', hx2_w, hy'_sq, hy'w, hww]

private lemma exists_model_nilpotent4_cube_zero_dimS2 {A : Type*} [NonUnitalCommRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hdim : Module.finrank ℂ A = 4) (hcube : ∀ x y z : A, x * y * z = 0)
    (hS2 : Module.finrank ℂ (algSq A) = 2) :
    ∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) := by
  have : FiniteDimensional ℂ A := Module.finite_of_finrank_pos (by omega)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (algSq A)
  have hQ2 : Module.finrank ℂ Q = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (algSq A) Q
    rw [hQ.sup_eq_top, hQ.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, hS2, hdim] at h
    omega
  let bQ := Module.finBasisOfFinrankEq ℂ Q hQ2
  let q₁ : A := (bQ 0 : A); let q₂ : A := (bQ 1 : A)
  have hQ_span : ∀ q ∈ Q, ∃ c₁ c₂ : ℂ, q = c₁ • q₁ + c₂ • q₂ := fun q hq =>
    ⟨bQ.repr ⟨q, hq⟩ 0, bQ.repr ⟨q, hq⟩ 1, by
      have h := congr_arg Subtype.val (bQ.sum_repr ⟨q, hq⟩).symm
      rwa [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul] at h⟩
  have hS_gen : algSq A ≤ Submodule.span ℂ ({q₁ * q₁, q₁ * q₂, q₂ * q₂} : Set A) := by
    rw [algSq_eq_span_compl hcube hQ, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨a₁, a₂, rfl⟩ := hQ_span u hu; obtain ⟨b₁, b₂, rfl⟩ := hQ_span v hv
    have hq21 : q₂ * q₁ = q₁ * q₂ := mul_comm q₂ q₁
    simp only [left_distrib, right_distrib, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      hq21]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_) <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  let bS := Module.finBasisOfFinrankEq ℂ (algSq A) hS2
  let φ : algSq A ≃ₗ[ℂ] (Fin 2 → ℂ) := bS.equivFun
  let mkS (x y : A) : algSq A := ⟨x * y, mem_algSq_mul x y⟩
  let det2 (a b : Fin 2 → ℂ) : ℂ := a 0 * b 1 - a 1 * b 0
  have hspan_S_of_det : ∀ s₁ s₂ : algSq A, det2 (φ s₁) (φ s₂) ≠ 0 →
      ∀ s : algSq A, ∃ c₃ c₄ : ℂ, (s : A) = c₃ • (s₁ : A) + c₄ • (s₂ : A) := by
    intro s₁ s₂ hdet s
    let a := φ s₁; let b := φ s₂; let r := φ s; let d := det2 a b
    let c₃ := (r 0 * b 1 - r 1 * b 0) * d⁻¹; let c₄ := (a 0 * r 1 - a 1 * r 0) * d⁻¹
    have hd : d * d⁻¹ = 1 := mul_inv_cancel₀ hdet
    have hsub : s = c₃ • s₁ + c₄ • s₂ := φ.injective <| by
      ext j; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases j
      · dsimp [c₃, c₄, a, b, r, d, det2]; linear_combination -r 0 * hd
      · dsimp [c₃, c₄, a, b, r, d, det2]; linear_combination -r 1 * hd
    exact ⟨c₃, c₄, by simpa using congr_arg Subtype.val hsub⟩
  have hspan_A_of_QP : ∀ p₁ p₂ : A, ∀ s₁ s₂ : algSq A,
      (∀ q ∈ Q, ∃ c₁ c₂ : ℂ, q = c₁ • p₁ + c₂ • p₂) → det2 (φ s₁) (φ s₂) ≠ 0 →
      ∀ a : A, ∃ c₁ c₂ c₃ c₄ : ℂ, a = c₁ • p₁ + c₂ • p₂ + c₃ • (s₁ : A) + c₄ • (s₂ : A) := by
    intro p₁ p₂ s₁ s₂ hp hdet a
    have ha : a ∈ algSq A ⊔ Q := by rw [hQ.sup_eq_top]; trivial
    obtain ⟨s, hs, q, hq, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c₁, c₂, rfl⟩ := hp q hq
    obtain ⟨c₃, c₄, hs_eq⟩ := hspan_S_of_det s₁ s₂ hdet ⟨s, hs⟩
    change s = c₃ • (s₁ : A) + c₄ • (s₂ : A) at hs_eq
    exact ⟨c₁, c₂, c₃, c₄, by rw [hs_eq]; abel⟩
  have hmul_S_zero : ∀ x : A, ∀ s ∈ algSq A, x * s = 0 := fun x s hs => by
    rw [mul_comm]; exact algSq_mul_zero hcube hs x
  have h_a06 : ∀ w₁ p₂ : A, w₁ * w₁ = 0 → (∀ q ∈ Q, ∃ c₁ c₂ : ℂ, q = c₁ • w₁ + c₂ • p₂) →
      det2 (φ (mkS w₁ p₂)) (φ (mkS p₂ p₂)) ≠ 0 →
      ∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) := by
    intro w₁ p₂ hw₁_sq hw_span hdet_wp
    have hdet' : det2 (φ (mkS p₂ p₂)) (φ (mkS w₁ p₂)) ≠ 0 := fun hz => hdet_wp <| by
      have : det2 (φ (mkS w₁ p₂)) (φ (mkS p₂ p₂)) = -det2 (φ (mkS p₂ p₂)) (φ (mkS w₁ p₂)) := by
        simp only [det2]; ring
      rw [this, hz, neg_zero]
    refine exists_model_of_span4 .a06 hdim w₁ p₂ (p₂ * p₂) (w₁ * p₂)
      (hspan_A_of_QP w₁ p₂ (mkS p₂ p₂) (mkS w₁ p₂) hw_span hdet') ?_
    rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hw₁_sq, hmul_S_zero _ _ (mem_algSq_mul _ _)]
  have h_from_pair : ∀ p₁ p₂ : A, (∀ q ∈ Q, ∃ c₁ c₂ : ℂ, q = c₁ • p₁ + c₂ • p₂) →
      det2 (φ (mkS p₁ p₂)) (φ (mkS p₂ p₂)) ≠ 0 →
      ∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) := by
    intro p₁ p₂ hp_span hdet_p
    obtain ⟨lam, mu, hp11⟩ := hspan_S_of_det (mkS p₁ p₂) (mkS p₂ p₂) hdet_p (mkS p₁ p₁)
    change p₁ * p₁ = lam • (p₁ * p₂) + mu • (p₂ * p₂) at hp11
    obtain ⟨t, ht⟩ := exists_sq_eq (-mu)
    set u₁ : A := p₁ + t • p₂ with hu₁_def; clear_value u₁
    have hp21 : p₂ * p₁ = p₁ * p₂ := mul_comm p₂ p₁
    have hu₁_sq : u₁ * u₁ = (lam + 2 * t) • (p₁ * p₂) := by
      rw [hu₁_def, left_distrib, right_distrib, right_distrib, hp11]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hp21]
      rw [neg_eq_iff_eq_neg.mp ht.symm, neg_smul, add_smul, two_mul, add_smul]; abel
    have hu₁_p2 : u₁ * p₂ = p₁ * p₂ + t • (p₂ * p₂) := by
      rw [hu₁_def, right_distrib, smul_mul_assoc]
    have hu₁_span : ∀ q ∈ Q, ∃ c₁ c₂ : ℂ, q = c₁ • u₁ + c₂ • p₂ := fun q hq => by
      obtain ⟨c₁, c₂, rfl⟩ := hp_span q hq
      exact ⟨c₁, c₂ - c₁ * t, by simp only [hu₁_def, smul_add, sub_smul, smul_smul]; abel⟩
    have hdet_u1p2 : det2 (φ (mkS u₁ p₂)) (φ (mkS p₂ p₂)) ≠ 0 := by
      have hmk : mkS u₁ p₂ = mkS p₁ p₂ + t • mkS p₂ p₂ := Subtype.ext hu₁_p2
      have heq : det2 (φ (mkS u₁ p₂)) (φ (mkS p₂ p₂)) =
          det2 (φ (mkS p₁ p₂)) (φ (mkS p₂ p₂)) := by
        rw [hmk, map_add, map_smul]
        simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rwa [heq]
    rcases eq_or_ne (lam + 2 * t) 0 with h0 | hne
    · rw [h0, zero_smul] at hu₁_sq; exact h_a06 u₁ p₂ hu₁_sq hu₁_span hdet_u1p2
    · set c : ℂ := lam + 2 * t; clear_value c
      have hu₁_sq' : u₁ * u₁ = c • (u₁ * p₂) - (c * t) • (p₂ * p₂) := by
        rw [hu₁_sq, eq_sub_of_add_eq hu₁_p2.symm, smul_sub, smul_smul]
      have hmul_shift : ∀ a b : ℂ,
          (u₁ + a • p₂) * (u₁ + b • p₂) = (c + a + b) • (u₁ * p₂) + (a * b - c * t) • (p₂ * p₂) :=
        fun a b => by
          have hp2u1 : p₂ * u₁ = u₁ * p₂ := mul_comm p₂ u₁
          rw [left_distrib, right_distrib, right_distrib, hu₁_sq']
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hp2u1]
          rw [mul_comm b a, add_smul, add_smul, sub_smul]; abel
      obtain ⟨r, hr⟩ := exists_sq_eq ((c / 2) * (c / 2) - c * t)
      rcases eq_or_ne r 0 with rfl | hr_ne
      · have hct : c * t = (c / 2) * (c / 2) := (sub_eq_zero.mp (by rw [← hr, zero_mul])).symm
        let w₁ : A := u₁ + (-(c / 2)) • p₂
        have hw₁_sq : w₁ * w₁ = 0 := by
          change (u₁ + (-(c / 2)) • p₂) * (u₁ + (-(c / 2)) • p₂) = 0; rw [hmul_shift, hct]
          have h1 : c + -(c / 2) + -(c / 2) = 0 := by ring
          have h2 : -(c / 2) * -(c / 2) - c / 2 * (c / 2) = 0 := by ring
          rw [h1, h2, zero_smul, zero_smul, add_zero]
        have hw₁_span : ∀ q ∈ Q, ∃ c₁ c₂ : ℂ, q = c₁ • w₁ + c₂ • p₂ := fun q hq => by
          obtain ⟨a₁, a₂, rfl⟩ := hu₁_span q hq
          exact ⟨a₁, a₂ + a₁ * (c / 2), by
            simp only [w₁, smul_add, neg_smul, smul_neg, add_smul, smul_smul]; abel⟩
        have hdet_w1p2 : det2 (φ (mkS w₁ p₂)) (φ (mkS p₂ p₂)) ≠ 0 := by
          have hmk : mkS w₁ p₂ = mkS u₁ p₂ + (-(c / 2)) • mkS p₂ p₂ := Subtype.ext <| by
            change (u₁ + (-(c / 2)) • p₂) * p₂ = u₁ * p₂ + (-(c / 2)) • (p₂ * p₂)
            rw [right_distrib, smul_mul_assoc]
          have heq : det2 (φ (mkS w₁ p₂)) (φ (mkS p₂ p₂)) =
              det2 (φ (mkS u₁ p₂)) (φ (mkS p₂ p₂)) := by
            rw [hmk, map_add, map_smul]
            simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rwa [heq]
        exact h_a06 w₁ p₂ hw₁_sq hw₁_span hdet_w1p2
      · let s₁ : ℂ := -(c / 2) + r; let s₂ : ℂ := -(c / 2) - r
        let v₁ : A := u₁ + s₁ • p₂; let v₂ : A := u₁ + s₂ • p₂
        have hs_sum : c + s₁ + s₂ = 0 := by dsimp only [s₁, s₂]; ring
        have hs_prod : s₁ * s₂ - c * t = 0 := by dsimp only [s₁, s₂]; linear_combination -hr
        have hv12 : v₁ * v₂ = 0 := by
          change (u₁ + s₁ • p₂) * (u₁ + s₂ • p₂) = 0
          rw [hmul_shift, hs_sum, hs_prod, zero_smul, zero_smul, add_zero]
        have hv1_sq : mkS v₁ v₁ = (2 * r) • mkS u₁ p₂ + (s₁ * s₁ - c * t) • mkS p₂ p₂ :=
          Subtype.ext <| by
            change (u₁ + s₁ • p₂) * (u₁ + s₁ • p₂) =
              (2 * r) • (u₁ * p₂) + (s₁ * s₁ - c * t) • (p₂ * p₂)
            have hcs1 : c + s₁ + s₁ = 2 * r := by dsimp only [s₁]; ring
            rw [hmul_shift, hcs1]
        have hv2_sq : mkS v₂ v₂ = (-2 * r) • mkS u₁ p₂ + (s₂ * s₂ - c * t) • mkS p₂ p₂ :=
          Subtype.ext <| by
            change (u₁ + s₂ • p₂) * (u₁ + s₂ • p₂) =
              (-2 * r) • (u₁ * p₂) + (s₂ * s₂ - c * t) • (p₂ * p₂)
            have hcs2 : c + s₂ + s₂ = -2 * r := by dsimp only [s₂]; ring
            rw [hmul_shift, hcs2]
        have h2r_ne : (2 : ℂ) * r ≠ 0 := mul_ne_zero (by norm_num) hr_ne
        have hv_span : ∀ q ∈ Q, ∃ c₁ c₂ : ℂ, q = c₁ • v₁ + c₂ • v₂ := fun q hq => by
          obtain ⟨a₁, a₂, rfl⟩ := hu₁_span q hq; set d := (2 * r)⁻¹
          have hd_inv : d * (2 * r) = 1 := inv_mul_cancel₀ h2r_ne
          have hc12 : (a₂ - a₁ * s₂) * d + (a₁ * s₁ - a₂) * d = a₁ := by
            dsimp only [s₁, s₂]; linear_combination a₁ * hd_inv
          have hc_p2 : (a₂ - a₁ * s₂) * d * s₁ + (a₁ * s₁ - a₂) * d * s₂ = a₂ := by
            dsimp only [s₁, s₂]; linear_combination a₂ * hd_inv
          refine ⟨(a₂ - a₁ * s₂) * d, (a₁ * s₁ - a₂) * d, Eq.symm ?_⟩
          calc ((a₂ - a₁ * s₂) * d) • v₁ + ((a₁ * s₁ - a₂) * d) • v₂
              = ((a₂ - a₁ * s₂) * d + (a₁ * s₁ - a₂) * d) • u₁ +
                  ((a₂ - a₁ * s₂) * d * s₁ + (a₁ * s₁ - a₂) * d * s₂) • p₂ := by
                simp only [v₁, v₂, smul_add, add_smul, smul_smul]; abel
            _ = a₁ • u₁ + a₂ • p₂ := by rw [hc12, hc_p2]
        have hdet_a05p : det2 (φ (mkS v₁ v₁)) (φ (mkS v₂ v₂)) ≠ 0 := by
          have hsum_sq : s₁ * s₁ + s₂ * s₂ - 2 * (c * t) = 4 * r * r := by
            dsimp only [s₁, s₂]; linear_combination -2 * hr
          have heq : det2 (φ (mkS v₁ v₁)) (φ (mkS v₂ v₂)) =
              (8 * r * r * r) * det2 (φ (mkS u₁ p₂)) (φ (mkS p₂ p₂)) := by
            rw [hv1_sq, hv2_sq, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
            simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            linear_combination
              2 * r * ((φ (mkS u₁ p₂)) 0 * (φ (mkS p₂ p₂)) 1 -
                (φ (mkS u₁ p₂)) 1 * (φ (mkS p₂ p₂)) 0) * hsum_sq
          rw [heq]
          exact mul_ne_zero
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr_ne) hr_ne) hr_ne) hdet_u1p2
        refine exists_model_of_span4 .a05Prime hdim v₁ v₂ (v₁ * v₁) (v₂ * v₂)
          (hspan_A_of_QP v₁ v₂ (mkS v₁ v₁) (mkS v₂ v₂) hv_span hdet_a05p) ?_
        rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [hv12, hmul_S_zero _ _ (mem_algSq_mul _ _)]
  by_cases hd1 : det2 (φ (mkS q₁ q₂)) (φ (mkS q₂ q₂)) ≠ 0
  · exact h_from_pair q₁ q₂ hQ_span hd1
  · by_cases hd2 : det2 (φ (mkS q₂ q₁)) (φ (mkS q₁ q₁)) ≠ 0
    · refine h_from_pair q₂ q₁ (fun q hq => ?_) hd2
      obtain ⟨c₁, c₂, rfl⟩ := hQ_span q hq; exact ⟨c₂, c₁, add_comm _ _⟩
    · push Not at hd1 hd2
      have hmk21 : mkS q₂ q₁ = mkS q₁ q₂ := Subtype.ext (mul_comm q₂ q₁)
      rw [hmk21] at hd2
      have hd3 : det2 (φ (mkS q₁ q₁)) (φ (mkS q₂ q₂)) ≠ 0 := by
        intro hd3
        have hexp_all : ∀ s : algSq A, ∃ α β γ : ℂ,
            φ s = α • φ (mkS q₁ q₁) + β • φ (mkS q₁ q₂) + γ • φ (mkS q₂ q₂) := fun s => by
          have hm := hS_gen s.2
          rw [Submodule.mem_span_insert] at hm; obtain ⟨α, z₁, hz₁, heq₁⟩ := hm
          rw [Submodule.mem_span_insert] at hz₁; obtain ⟨β, z₂, hz₂, heq₂⟩ := hz₁
          rw [Submodule.mem_span_singleton] at hz₂; obtain ⟨γ, rfl⟩ := hz₂
          have hs_eq : s = α • mkS q₁ q₁ + β • mkS q₁ q₂ + γ • mkS q₂ q₂ :=
            Subtype.ext (by rw [heq₁, heq₂]; simp [mkS, add_assoc])
          exact ⟨α, β, γ, by rw [hs_eq, map_add, map_add, map_smul, map_smul, map_smul]⟩
        let s₀ := φ.symm ![1, 0]; let s₁ := φ.symm ![0, 1]
        obtain ⟨α₀, β₀, γ₀, h0⟩ := hexp_all s₀; obtain ⟨α₁, β₁, γ₁, h1⟩ := hexp_all s₁
        have hdet_e : det2 (φ s₀) (φ s₁) = 1 := by simp [s₀, s₁, φ.apply_symm_apply, det2]
        have hdet_z : det2 (α₀ • φ (mkS q₁ q₁) + β₀ • φ (mkS q₁ q₂) + γ₀ • φ (mkS q₂ q₂))
            (α₁ • φ (mkS q₁ q₁) + β₁ • φ (mkS q₁ q₂) + γ₁ • φ (mkS q₂ q₂)) = 0 := by
          simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination
            (β₀ * γ₁ - γ₀ * β₁) * hd1 + (β₀ * α₁ - α₀ * β₁) * hd2 + (α₀ * γ₁ - γ₀ * α₁) * hd3
        rw [h0, h1, hdet_z] at hdet_e; exact zero_ne_one hdet_e
      obtain ⟨c₃, c₄, hq12_eq⟩ := hspan_S_of_det (mkS q₁ q₁) (mkS q₂ q₂) hd3 (mkS q₁ q₂)
      have hmk12 : mkS q₁ q₂ = c₃ • mkS q₁ q₁ + c₄ • mkS q₂ q₂ := Subtype.ext hq12_eq
      rw [hmk12, map_add, map_smul, map_smul] at hd1 hd2
      have h0_34 : c₃ * det2 (φ (mkS q₁ q₁)) (φ (mkS q₂ q₂)) = 0 ∧
          -c₄ * det2 (φ (mkS q₁ q₁)) (φ (mkS q₂ q₂)) = 0 := by
        refine ⟨?_, ?_⟩
        · simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd1 ⊢
          linear_combination hd1
        · simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd2 ⊢
          linear_combination hd2
      have hc₃ : c₃ = 0 := (mul_eq_zero.mp h0_34.1).resolve_right hd3
      have hc₄ : c₄ = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h0_34.2).resolve_right hd3)
      have hq12_zero : q₁ * q₂ = 0 := by
        change (mkS q₁ q₂ : A) = 0; rw [hq12_eq, hc₃, hc₄, zero_smul, zero_smul, add_zero]
      refine exists_model_of_span4 .a05Prime hdim q₁ q₂ (q₁ * q₁) (q₂ * q₂)
        (hspan_A_of_QP q₁ q₂ (mkS q₁ q₁) (mkS q₂ q₂) hQ_span hd3) ?_
      rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [hq12_zero, hmul_S_zero _ _ (mem_algSq_mul _ _)]

/-- Every `4`-dimensional idempotent-free complex commutative associative algebra is isomorphic
to one of the canonical models $\mathcal{A}_{01}$ through $\mathcal{A}_{09}$. -/
theorem exists_commAssoc4Model_equiv_of_idempotent_free {A : Type*} [NonUnitalCommRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hdim : Module.finrank ℂ A = 4) (hfree : ∀ e : A, e * e = e → e = 0) :
    ∃ k : Fin 30, Nonempty (A ≃ₙₐ[ℂ] CommAssoc4Model k) := by
  have : FiniteDimensional ℂ A := Module.finite_of_finrank_pos (by omega)
  have hpow5 : ∀ x : A, powSucc x 4 = 0 := fun x => by
    have hp := powSucc_finrank_eq_zero_of_idempotent_free hfree x; rwa [hdim] at hp
  by_cases hex4 : ∃ x : A, powSucc x 3 ≠ 0
  · exact exists_model_nilpotent4_pow4 hdim hpow5 hex4
  · push Not at hex4
    by_cases hex3 : ∃ x : A, powSucc x 2 ≠ 0
    · exact exists_model_nilpotent4_pow3 hdim hex4 hex3
    · push Not at hex3
      have hcube := cube_eq_zero_of_pow3_eq_zero hex3
      obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (algSq A)
      have hadd : Module.finrank ℂ (algSq A) + Module.finrank ℂ Q = 4 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq (algSq A) Q
        rw [hQ.sup_eq_top, hQ.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, hdim] at h
        exact h.symm
      have hS_le2 : Module.finrank ℂ (algSq A) ≤ 2 := by
        by_contra hgt; have := finrank_algSq_le_of_compl_le_one hcube hQ (by omega); omega
      rcases eq_or_lt_of_le hS_le2 with hS2 | hSlt2
      · exact exists_model_nilpotent4_cube_zero_dimS2 hdim hcube hS2
      · rcases Nat.eq_zero_or_pos (Module.finrank ℂ (algSq A)) with hS0 | hSpos
        · have hSbot : algSq A = ⊥ := Submodule.finrank_eq_zero.mp hS0
          have hmul0 : ∀ x y : A, x * y = 0 := fun x y => by
            have hm := mem_algSq_mul x y; rwa [hSbot, Submodule.mem_bot] at hm
          let b := Module.finBasisOfFinrankEq ℂ A hdim
          refine exists_model_of_span4 .a01 hdim (b 0) (b 1) (b 2) (b 3) (fun a => ?_) ?_
          · refine ⟨b.repr a 0, b.repr a 1, b.repr a 2, b.repr a 3, ?_⟩
            have h := (b.sum_repr a).symm; rwa [Fin.sum_univ_four] at h
          · rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hmul0]
        · have hS1 : Module.finrank ℂ (algSq A) = 1 := by omega
          let bS := Module.finBasisOfFinrankEq ℂ (algSq A) hS1; let w : A := (bS 0 : A)
          have hw_ne : w ≠ 0 := fun h => bS.ne_zero 0 (Subtype.ext h)
          have hw_in_S : w ∈ algSq A := (bS 0).2
          have hS_span : ∀ s ∈ algSq A, ∃ c : ℂ, s = c • w := fun s hs => ⟨bS.repr ⟨s, hs⟩ 0, by
            have h := congr_arg Subtype.val (bS.sum_repr ⟨s, hs⟩).symm
            rwa [Fin.sum_univ_one, Submodule.coe_smul] at h⟩
          obtain ⟨v₁, _, v₂, _, v₃, _, hQspan, h12, h13, h23, h11, hcases⟩ :=
            orthog_line_dim3 (by omega) hw_ne (fun x _ y _ => hS_span (x * y) (mem_algSq_mul x y))
              (exists_sq_ne_zero_on_compl hcube hQ hw_in_S hw_ne)
          have hspan_v123w : ∀ a : A,
              ∃ c₁ c₂ c₃ c₄ : ℂ, a = c₁ • v₁ + c₂ • v₂ + c₃ • v₃ + c₄ • w := fun a => by
            have ha : a ∈ algSq A ⊔ Q := by rw [hQ.sup_eq_top]; trivial
            obtain ⟨s, hs, q, hq_in, rfl⟩ := Submodule.mem_sup.mp ha
            obtain ⟨c₄, rfl⟩ := hS_span s hs; obtain ⟨c₁, c₂, c₃, rfl⟩ := hQspan q hq_in
            exact ⟨c₁, c₂, c₃, c₄, by abel⟩
          have h1w : v₁ * w = 0 := by rw [mul_comm]; exact algSq_mul_zero hcube hw_in_S v₁
          have h2w : v₂ * w = 0 := by rw [mul_comm]; exact algSq_mul_zero hcube hw_in_S v₂
          have h3w : v₃ * w = 0 := by rw [mul_comm]; exact algSq_mul_zero hcube hw_in_S v₃
          have hw2 : w * v₂ = 0 := algSq_mul_zero hcube hw_in_S v₂
          have hw3 : w * v₃ = 0 := algSq_mul_zero hcube hw_in_S v₃
          have hww : w * w = 0 := algSq_mul_zero hcube hw_in_S w
          rcases hcases with ⟨h22, h33⟩ | ⟨h22, h33⟩ | ⟨h22, h33⟩
          · refine exists_model_of_span4 .a02 hdim v₁ w v₂ v₃ (fun a => ?_) ?_
            · obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := hspan_v123w a; exact ⟨c₁, c₄, c₂, c₃, by abel⟩
            · rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                simp [h11, h1w, h12, h13, hww, hw2, hw3, h22, h23, h33]
          · refine exists_model_of_span4 .a03 hdim v₁ v₂ w v₃ (fun a => ?_) ?_
            · obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := hspan_v123w a; exact ⟨c₁, c₂, c₄, c₃, by abel⟩
            · rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                simp [h11, h12, h1w, h13, h22, h2w, h23, hww, hw3, h33]
          · refine exists_model_of_span4 .a07 hdim v₁ v₂ v₃ w hspan_v123w ?_
            rw [matchesTable4_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [h11, h12, h13, h1w, h22, h23, h2w, h33, h3w, hww]

end Papers.arxiv_2410_07957

end
