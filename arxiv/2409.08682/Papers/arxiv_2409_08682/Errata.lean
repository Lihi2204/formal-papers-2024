module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Nola, Giacomo Lenzi, Brunella
   Gerla, "Tropicalization through the lens of {\L}ukasiewicz logic, with a topos theoretic
   perspective", arXiv:2409.08682 (v1), https://arxiv.org/abs/2409.08682. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08682.SemifieldEquivalences
public import Papers.arxiv_2409_08682.ThetaCharacterization
public import Papers.arxiv_2409_08682.ArithmeticToposPoints
public import Papers.arxiv_2409_08682.FlatPointsGeometric

/-!
# Errata Witnesses, Counterexamples, and Non-Vacuity for `arXiv:2409.08682v1`

This module formalizes counterexamples, edge-case witnesses, and formal refutations for all five
source discrepancies in Di Nola, Lenzi, and Gerla (`arXiv:2409.08682v1`, `main.tex`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Strong unit definition (`main.tex:192`)**: `literal_strongUnit_holds_at_one_int`,
   `strongUnit_of_one_int_counterexample_pos_exp`, and `neg_one_int_not_strongUnit_order`.
2. **Trivial Boolean skeleton in Lemma 3.2 (`main.tex:345-346`)**:
   `no_mvAlgebra_with_bool_punit_and_radical_changChain`.
3. **Counterexample to literal Lemma 3.3 (`main.tex:356-361`, `lemma:nablageom`)**:
   `OmegaThetaExt` with its `LBisemiring` structure, `bool_omegaThetaExt_eq_bot_top`,
   `inf_omegaThetaExt_equiv_radical_changChain`, `thetaSub_mvMul_self_isBoolean`, and
   `not_exists_inVC_lbisemiringEquiv_omegaThetaExt`.
4. **Topos and `Pt(\widehat{\mathbb{N}^\times})` edge cases (`main.tex:436, 539-544, 606`)**:
   `trivialActionFunctor`, `trivialAction_not_isFlatAction`, `zeroHom_not_strictMono`,
   `deltaMap_zero_not_strictOnRadical`, `mulPowRatFunctor`, `mulPowRat_fails_cone`, and
   `mulPowRat_not_isFlatAction`.
5. **Refuted elementary-substructure corollary (`main.tex:614-617`)**:
   `refuted_corollary_point_not_elementary_substructure` and `nonvacuity_pInt_pRat_flatPoints`.
-/

public section

universe u

namespace Papers.arxiv_2409_08682

open CategoryTheory FirstOrder FirstOrder.Language MVAlgebra Order Tropical

/-! ### Group 1: Strong Unit Definition (`main.tex:192`) -/

/-- In `Tropical.RumpSemifield ℤ`, the multiplicative identity `1` satisfies the literal
condition `1 ≠ 0 ∧ ∀ x ≠ 0, ∃ n : ℕ, x ^ n ≤ 1` (at `n = 0`), yet is not a strong unit. -/
theorem literal_strongUnit_holds_at_one_int :
    ((1 : Tropical.RumpSemifield ℤ) ≠ 0 ∧
      ∀ x : Tropical.RumpSemifield ℤ, x ≠ 0 → ∃ n : ℕ, x ^ n ≤ 1) ∧
    ¬ Tropical.IdempotentSemifield.IsStrongUnit (1 : Tropical.RumpSemifield ℤ) :=
  ⟨⟨one_ne_zero, fun _ _ ↦ ⟨0, by rw [pow_zero]⟩⟩, Tropical.not_isStrongUnit_one_int⟩

/-- In `Tropical.RumpSemifield ℤ`, `u = RumpSemifield.of (1 : ℤ)` is a strong unit, while
`x = RumpSemifield.of (2 : ℤ)` satisfies `¬ (x ^ n ≤ u)` for every positive exponent `n ≥ 1`. -/
theorem strongUnit_of_one_int_counterexample_pos_exp :
    Tropical.IdempotentSemifield.IsStrongUnit (Tropical.RumpSemifield.of (1 : ℤ)) ∧
    (Tropical.RumpSemifield.of (2 : ℤ) ≠ 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        ¬ (Tropical.RumpSemifield.of (2 : ℤ) ^ n ≤ Tropical.RumpSemifield.of (1 : ℤ))) := by
  refine ⟨Tropical.isStrongUnit_of_one_int, RumpSemifield.of_ne_zero 2, fun n hn hle ↦ ?_⟩
  rw [← RumpSemifield.of_nsmul, RumpSemifield.of_le_of, nsmul_eq_mul] at hle; omega

/-- In `Tropical.RumpSemifield ℤ`, `RumpSemifield.of (-1 : ℤ)` fails the order requirement
`1 ≤ u` for a strong unit. -/
theorem neg_one_int_not_strongUnit_order :
    ¬ ((1 : Tropical.RumpSemifield ℤ) ≤ Tropical.RumpSemifield.of (-1 : ℤ)) := by
  rw [← RumpSemifield.of_zero, RumpSemifield.of_le_of]; omega

/-! ### Group 2: Trivial Boolean Skeleton in Lemma 3.2 (`main.tex:345-346`) -/

/-- No MV-algebra `A` can simultaneously have a one-element Boolean skeleton (`≃o PUnit`) and
radical equinumerous to `MVAlgebra.radical MVAlgebra.ChangChain`. -/
theorem no_mvAlgebra_with_bool_punit_and_radical_changChain :
    ¬ ∃ (A : Type u) (_ : MVAlgebra A),
      Nonempty (MVAlgebra.BooleanSkeleton A ≃o PUnit) ∧
      Nonempty (MVAlgebra.radical A ≃ MVAlgebra.radical MVAlgebra.ChangChain) := by
  rintro ⟨A, instA, ⟨eB⟩, ⟨eR⟩⟩
  let _ : MVAlgebra A := instA
  have hsubB : Subsingleton (MVAlgebra.BooleanSkeleton A) := eB.toEquiv.subsingleton
  have h01 : (mvZero : A) = mvOne :=
    congrArg (fun b : MVAlgebra.BooleanSkeleton A ↦ (b : A))
      (Subsingleton.elim (⊥ : MVAlgebra.BooleanSkeleton A) ⊤)
  have hsubA : Subsingleton A := ⟨fun x y ↦
    (mvLe_antisymm (mvLe_one x) (h01 ▸ zero_mvLe x)).trans
      (mvLe_antisymm (mvLe_one y) (h01 ▸ zero_mvLe y)).symm⟩
  have hsubR : Subsingleton (MVAlgebra.radical MVAlgebra.ChangChain) := eR.symm.subsingleton
  let epsRad : MVAlgebra.radical MVAlgebra.ChangChain :=
    ⟨ChangChain.eps, ChangChain.mem_infinitesimalIdeal_iff.mpr rfl⟩
  let zeroRad : MVAlgebra.radical MVAlgebra.ChangChain :=
    ⟨mvZero, (MVAlgebra.radical ChangChain).mvZero_mem⟩
  exact ChangChain.eps_ne_mvZero (congrArg Subtype.val (Subsingleton.elim epsRad zeroRad))

/-! ### Group 3: Counterexample `OmegaThetaExt` to Literal Lemma 3.3 (`main.tex:356-361`) -/

/-- Counterexample $\ell$-bisemiring `ω`-extension of $\theta(C)$: `{rad n | n : ℕ} ∪ {ω, ⊤}`
with `rad 0 < rad 1 < ... < ω < ⊤`, `ω ⊕ (rad n) = ω`, `ω ⊕ ω = ω`, `⊤ ⊕ x = ⊤`,
`ω ⊙ ω = rad 1`, and `⊤` acting as multiplicative identity. -/
inductive OmegaThetaExt : Type
  /-- Radical atom corresponding to `(0, n)` in Chang's MV-chain. -/
  | rad (n : ℕ) : OmegaThetaExt
  /-- Extra intermediate non-Boolean, non-infinitesimal element `ω`. -/
  | omega : OmegaThetaExt
  /-- Greatest element `⊤`. -/
  | top : OmegaThetaExt
  deriving DecidableEq

namespace OmegaThetaExt

/-- Canonical linear order on `OmegaThetaExt`: `rad 0 < rad 1 < ... < omega < top`. -/
instance instLinearOrder : LinearOrder OmegaThetaExt :=
  LinearOrder.lift'
    (fun x : OmegaThetaExt ↦ match x with
      | .rad n => toLex (0, n) | .omega => toLex (1, 0) | .top => toLex (2, 0))
    (fun a b h ↦ by
      cases a <;> cases b <;> first
      | rfl
      | exact congrArg rad (congrArg (fun p : ℕ ×ₗ ℕ ↦ (ofLex p).2) h)
      | exact absurd (congrArg (fun p : ℕ ×ₗ ℕ ↦ (ofLex p).1) h) (by simp))

/-- Order characterization of radical atoms `rad m ≤ rad n ↔ m ≤ n`. -/
@[simp] theorem rad_le_rad_iff (m n : ℕ) : rad m ≤ rad n ↔ m ≤ n := by
  change toLex (0, m) ≤ toLex (0, n) ↔ m ≤ n; simp [Prod.Lex.le_iff]

@[simp] private lemma rad_le_omega (n : ℕ) : rad n ≤ omega :=
  Prod.Lex.le_iff.mpr (Or.inl Nat.zero_lt_one)
@[simp] private lemma omega_le_top : omega ≤ top :=
  Prod.Lex.le_iff.mpr (Or.inl Nat.one_lt_two)
@[simp] private lemma rad_le_top (n : ℕ) : rad n ≤ top :=
  Prod.Lex.le_iff.mpr (Or.inl Nat.zero_lt_two)
@[simp] private lemma not_omega_le_rad (n : ℕ) : ¬ (omega ≤ rad n) := by
  change ¬ toLex (1, 0) ≤ toLex (0, n); rw [Prod.Lex.le_iff]; rintro (h | ⟨h, _⟩) <;> simp at h
@[simp] private lemma not_top_le_omega : ¬ (top ≤ omega) := by
  change ¬ toLex (2, 0) ≤ toLex (1, 0); rw [Prod.Lex.le_iff]; rintro (h | ⟨h, _⟩) <;> simp at h
@[simp] private lemma not_top_le_rad (n : ℕ) : ¬ (top ≤ rad n) := by
  change ¬ toLex (2, 0) ≤ toLex (0, n); rw [Prod.Lex.le_iff]; rintro (h | ⟨h, _⟩) <;> simp at h

/-- Bounded order on `OmegaThetaExt` with `⊥ = rad 0` and `⊤ = top`. -/
instance instBoundedOrder : BoundedOrder OmegaThetaExt where
  top := .top; bot := .rad 0
  le_top x := by cases x <;> simp
  bot_le x := by cases x <;> simp

/-- Bottom element `⊥` of `OmegaThetaExt` equals `rad 0`. -/
theorem bot_eq_rad_zero : (⊥ : OmegaThetaExt) = rad 0 := rfl
/-- Top element `⊤` of `OmegaThetaExt` equals `top`. -/
theorem top_eq_top : (⊤ : OmegaThetaExt) = top := rfl

/-- `OmegaThetaExt` is nontrivial (`rad 0 ≠ top`). -/
instance instNontrivial : Nontrivial OmegaThetaExt := ⟨⟨.rad 0, .top, fun h ↦ by cases h⟩⟩

/-- Disjunction `⊕` on `OmegaThetaExt`. -/
@[expose] def oplusFun : OmegaThetaExt → OmegaThetaExt → OmegaThetaExt
  | .top, _ => .top | _, .top => .top
  | .omega, _ => .omega | _, .omega => .omega
  | .rad m, .rad n => .rad (m + n)

/-- Conjunction `⊙` on `OmegaThetaExt`. -/
@[expose] def odotFun : OmegaThetaExt → OmegaThetaExt → OmegaThetaExt
  | .top, x => x | x, .top => x | .omega, .omega => .rad 1 | _, _ => .rad 0

/-- Canonical `LBisemiring` instance on `OmegaThetaExt`. -/
instance instLBisemiring : LBisemiring OmegaThetaExt where
  oplus := oplusFun; odot := odotFun
  oplus_assoc x y z := by cases x <;> cases y <;> cases z <;> simp [oplusFun, Nat.add_assoc]
  oplus_comm x y := by cases x <;> cases y <;> simp [oplusFun, Nat.add_comm]
  bot_oplus x := by cases x <;> simp [oplusFun]
  top_oplus x := by cases x <;> rfl
  oplus_inf_distrib_left x y z := by
    rcases le_total y z with h | h
    · rw [inf_eq_left.mpr h, inf_eq_left.mpr
        (by cases x <;> cases y <;> cases z <;> simp_all [oplusFun])]
    · rw [inf_eq_right.mpr h, inf_eq_right.mpr
        (by cases x <;> cases y <;> cases z <;> simp_all [oplusFun])]
  odot_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  odot_comm x y := by cases x <;> cases y <;> rfl
  top_odot x := by cases x <;> rfl
  bot_odot x := by cases x <;> rfl
  odot_sup_distrib_left x y z := by
    rcases le_total y z with h | h
    · rw [sup_eq_right.mpr h, sup_eq_right.mpr
        (by cases x <;> cases y <;> cases z <;> simp_all [odotFun])]
    · rw [sup_eq_left.mpr h, sup_eq_left.mpr
        (by cases x <;> cases y <;> cases z <;> simp_all [odotFun])]

/-- `rad m ⊕ rad n = rad (m + n)` in `OmegaThetaExt`. -/
@[simp] theorem oplus_rad_rad (m n : ℕ) :
    LBisemiring.oplus (rad m) (rad n) = rad (m + n) := rfl
/-- `omega ⊕ rad n = omega` in `OmegaThetaExt`. -/
@[simp] theorem oplus_omega_rad (n : ℕ) : LBisemiring.oplus omega (rad n) = omega := rfl
/-- `rad n ⊕ omega = omega` in `OmegaThetaExt`. -/
@[simp] theorem oplus_rad_omega (n : ℕ) : LBisemiring.oplus (rad n) omega = omega := rfl
/-- `omega ⊕ omega = omega` in `OmegaThetaExt`. -/
@[simp] theorem oplus_omega_omega : LBisemiring.oplus omega omega = omega := rfl
/-- `omega ⊙ omega = rad 1` in `OmegaThetaExt`. -/
@[simp] theorem odot_omega_omega : LBisemiring.odot omega omega = rad 1 := rfl
/-- `rad m ⊙ rad n = rad 0` in `OmegaThetaExt`. -/
@[simp] theorem odot_rad_rad (m n : ℕ) : LBisemiring.odot (rad m) (rad n) = rad 0 := rfl
/-- `rad n ⊙ omega = rad 0` in `OmegaThetaExt`. -/
@[simp] theorem odot_rad_omega (n : ℕ) : LBisemiring.odot (rad n) omega = rad 0 := rfl
/-- `omega ⊙ rad n = rad 0` in `OmegaThetaExt`. -/
@[simp] theorem odot_omega_rad (n : ℕ) : LBisemiring.odot omega (rad n) = rad 0 := rfl

end OmegaThetaExt

private lemma mem_Bool_omegaThetaExt_iff {x : OmegaThetaExt} :
    x ∈ LBisemiring.Bool OmegaThetaExt ↔ x = ⊥ ∨ x = ⊤ := by
  rw [LBisemiring.mem_Bool_iff]
  cases x with
  | rad n =>
    simp only [OmegaThetaExt.odot_rad_rad, OmegaThetaExt.bot_eq_rad_zero,
      OmegaThetaExt.rad.injEq, OmegaThetaExt.top_eq_top, reduceCtorEq, or_false]
    exact eq_comm
  | omega => simp [OmegaThetaExt.odot_omega_omega, OmegaThetaExt.top_eq_top]
  | top => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩

private lemma oplus_mem_Bool {x y : OmegaThetaExt}
    (hx : x ∈ LBisemiring.Bool OmegaThetaExt) (hy : y ∈ LBisemiring.Bool OmegaThetaExt) :
    LBisemiring.oplus x y ∈ LBisemiring.Bool OmegaThetaExt := by
  rcases mem_Bool_omegaThetaExt_iff.mp hx with rfl | rfl <;>
    rcases mem_Bool_omegaThetaExt_iff.mp hy with rfl | rfl <;>
    first
    | (rw [LBisemiring.bot_oplus]; exact LBisemiring.bot_mem_Bool)
    | (rw [LBisemiring.top_oplus]; exact LBisemiring.top_mem_Bool)
    | (rw [LBisemiring.oplus_top]; exact LBisemiring.top_mem_Bool)

private lemma bool_sup_eq_oplus {x y : OmegaThetaExt}
    (hx : x ∈ LBisemiring.Bool OmegaThetaExt) (hy : y ∈ LBisemiring.Bool OmegaThetaExt) :
    x ⊔ y = LBisemiring.oplus x y := by
  rcases mem_Bool_omegaThetaExt_iff.mp hx with rfl | rfl <;>
    rcases mem_Bool_omegaThetaExt_iff.mp hy with rfl | rfl <;> simp

private lemma bool_inf_eq_odot {x y : OmegaThetaExt}
    (hx : x ∈ LBisemiring.Bool OmegaThetaExt) (hy : y ∈ LBisemiring.Bool OmegaThetaExt) :
    x ⊓ y = LBisemiring.odot x y := by
  rcases mem_Bool_omegaThetaExt_iff.mp hx with rfl | rfl <;>
    rcases mem_Bool_omegaThetaExt_iff.mp hy with rfl | rfl <;> simp

/-- Canonical `BooleanAlgebra` structure on `LBisemiring.Bool OmegaThetaExt` with
`⊔ = LBisemiring.oplus` and `⊓ = LBisemiring.odot`. -/
@[instance_reducible] def boolOmegaThetaExtBooleanAlgebra :
    BooleanAlgebra (LBisemiring.Bool OmegaThetaExt) where
  le x y := x.1 ≤ y.1
  lt x y := x.1 < y.1
  le_refl x := le_refl x.1
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  sup x y := ⟨LBisemiring.oplus x.1 y.1, oplus_mem_Bool x.2 y.2⟩
  le_sup_left x y := (bool_sup_eq_oplus x.2 y.2 ▸ le_sup_left : x.1 ≤ LBisemiring.oplus x.1 y.1)
  le_sup_right x y := (bool_sup_eq_oplus x.2 y.2 ▸ le_sup_right : y.1 ≤ LBisemiring.oplus x.1 y.1)
  sup_le x y z h1 h2 := (bool_sup_eq_oplus x.2 y.2 ▸ sup_le h1 h2 : LBisemiring.oplus x.1 y.1 ≤ z.1)
  inf x y := ⟨LBisemiring.odot x.1 y.1, LBisemiring.odot_mem_Bool x.2 y.2⟩
  inf_le_left x y := (bool_inf_eq_odot x.2 y.2 ▸ inf_le_left : LBisemiring.odot x.1 y.1 ≤ x.1)
  inf_le_right x y := (bool_inf_eq_odot x.2 y.2 ▸ inf_le_right : LBisemiring.odot x.1 y.1 ≤ y.1)
  le_inf x y z h1 h2 := (bool_inf_eq_odot y.2 z.2 ▸ le_inf h1 h2 : x.1 ≤ LBisemiring.odot y.1 z.1)
  le_sup_inf x y z := by
    change LBisemiring.odot (LBisemiring.oplus x.1 y.1) (LBisemiring.oplus x.1 z.1) ≤
      LBisemiring.oplus x.1 (LBisemiring.odot y.1 z.1)
    rw [← bool_inf_eq_odot (oplus_mem_Bool x.2 y.2) (oplus_mem_Bool x.2 z.2),
      ← bool_sup_eq_oplus x.2 y.2, ← bool_sup_eq_oplus x.2 z.2,
      ← bool_sup_eq_oplus x.2 (LBisemiring.odot_mem_Bool y.2 z.2), ← bool_inf_eq_odot y.2 z.2]
    exact le_sup_inf
  top := ⟨⊤, LBisemiring.top_mem_Bool⟩; le_top x := le_top (a := x.1)
  bot := ⟨⊥, LBisemiring.bot_mem_Bool⟩; bot_le x := bot_le (a := x.1)
  compl x := if x.1 = ⊥ then ⟨⊤, LBisemiring.top_mem_Bool⟩ else ⟨⊥, LBisemiring.bot_mem_Bool⟩
  inf_compl_le_bot x := by
    change LBisemiring.odot x.1 _ ≤ ⊥
    rcases mem_Bool_omegaThetaExt_iff.mp x.2 with hx | hx <;> simp [hx]
  top_le_sup_compl x := by
    change ⊤ ≤ LBisemiring.oplus x.1 _
    rcases mem_Bool_omegaThetaExt_iff.mp x.2 with hx | hx <;> simp [hx]

/-- In `boolOmegaThetaExtBooleanAlgebra`, join and meet agree with `oplus` and `odot`. -/
theorem boolOmegaThetaExtBooleanAlgebra_ops (x y : LBisemiring.Bool OmegaThetaExt) :
    (@Max.max _ boolOmegaThetaExtBooleanAlgebra.toMax x y).1 = LBisemiring.oplus x.1 y.1 ∧
    (@Min.min _ boolOmegaThetaExtBooleanAlgebra.toMin x y).1 = LBisemiring.odot x.1 y.1 := by
  unfold boolOmegaThetaExtBooleanAlgebra; exact ⟨rfl, rfl⟩

/-- Order isomorphism between `LBisemiring.Bool OmegaThetaExt` and `Bool`. -/
def boolOmegaThetaExtOrderIsoBool :
    @OrderIso (LBisemiring.Bool OmegaThetaExt) Bool
      boolOmegaThetaExtBooleanAlgebra.toLE inferInstance where
  toFun x := decide (x.1 = ⊤)
  invFun b := if b then ⟨⊤, LBisemiring.top_mem_Bool⟩ else ⟨⊥, LBisemiring.bot_mem_Bool⟩
  left_inv x := Subtype.ext <| by
    rcases mem_Bool_omegaThetaExt_iff.mp x.2 with hx | hx <;> simp [hx]
  right_inv b := by cases b <;> simp
  map_rel_iff' {x y} := by
    change decide (x.1 = ⊤) ≤ decide (y.1 = ⊤) ↔
      @LE.le _ boolOmegaThetaExtBooleanAlgebra.toLE x y
    unfold boolOmegaThetaExtBooleanAlgebra
    change decide (x.1 = ⊤) ≤ decide (y.1 = ⊤) ↔ x.1 ≤ y.1
    rcases mem_Bool_omegaThetaExt_iff.mp x.2 with hx | hx <;>
      rcases mem_Bool_omegaThetaExt_iff.mp y.2 with hy | hy <;> simp [hx, hy]

/-- `LBisemiring.Bool OmegaThetaExt` equals `{⊥, ⊤}` and is order-isomorphic (hence isomorphic
as a Boolean algebra with `⊔ = oplus` and `⊓ = odot`) to `Bool`. -/
theorem bool_omegaThetaExt_eq_bot_top :
    LBisemiring.Bool OmegaThetaExt = {(⊥ : OmegaThetaExt), ⊤} ∧
      Nonempty (LBisemiring.Bool OmegaThetaExt ≃ Bool) ∧
      Nonempty (@OrderIso (LBisemiring.Bool OmegaThetaExt) Bool
        boolOmegaThetaExtBooleanAlgebra.toLE inferInstance) :=
  ⟨Set.ext fun _ ↦ mem_Bool_omegaThetaExt_iff,
    ⟨boolOmegaThetaExtOrderIsoBool.toEquiv⟩, ⟨boolOmegaThetaExtOrderIsoBool⟩⟩

private lemma mem_Inf_omegaThetaExt_iff {x : OmegaThetaExt} :
    x ∈ LBisemiring.Inf OmegaThetaExt ↔ ∃ n : ℕ, x = .rad n := by
  rw [LBisemiring.mem_Inf_iff]
  cases x with
  | rad n => exact ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ↦ rfl⟩
  | omega =>
    exact ⟨fun h ↦ by simp [OmegaThetaExt.bot_eq_rad_zero] at h, fun ⟨_, h⟩ ↦ (by cases h)⟩
  | top => exact ⟨fun h ↦ (by cases h), fun ⟨_, h⟩ ↦ (by cases h)⟩

/-- `LBisemiring.Inf OmegaThetaExt` is closed under `oplus`. -/
theorem omegaThetaExt_inf_oplus_mem {x y : OmegaThetaExt}
    (hx : x ∈ LBisemiring.Inf OmegaThetaExt) (hy : y ∈ LBisemiring.Inf OmegaThetaExt) :
    LBisemiring.oplus x y ∈ LBisemiring.Inf OmegaThetaExt := by
  obtain ⟨m, rfl⟩ := mem_Inf_omegaThetaExt_iff.mp hx
  obtain ⟨n, rfl⟩ := mem_Inf_omegaThetaExt_iff.mp hy
  exact mem_Inf_omegaThetaExt_iff.mpr ⟨m + n, rfl⟩

/-- `LBisemiring.Inf OmegaThetaExt` is closed under `⊔`. -/
theorem omegaThetaExt_inf_sup_mem {x y : OmegaThetaExt}
    (hx : x ∈ LBisemiring.Inf OmegaThetaExt) (hy : y ∈ LBisemiring.Inf OmegaThetaExt) :
    x ⊔ y ∈ LBisemiring.Inf OmegaThetaExt :=
  LBisemiring.Inf_mem_of_le (omegaThetaExt_inf_oplus_mem hx hy)
    (sup_le (LBisemiring.le_oplus_left x y) (LBisemiring.le_oplus_right x y))

private def changRadOfNat (n : ℕ) : MVAlgebra.radical MVAlgebra.ChangChain :=
  ⟨⟨toLex (0, (n : ℤ)),
      Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, Int.natCast_nonneg n⟩),
      Prod.Lex.le_iff.mpr (Or.inl zero_lt_one)⟩,
    ChangChain.mem_infinitesimalIdeal_iff.mpr rfl⟩

private lemma inf_omegaThetaExt_eq_rad (x : LBisemiring.Inf OmegaThetaExt) :
    ∃ n : ℕ, x = ⟨OmegaThetaExt.rad n, mem_Inf_omegaThetaExt_iff.mpr ⟨n, rfl⟩⟩ :=
  let ⟨n, hn⟩ := mem_Inf_omegaThetaExt_iff.mp x.2; ⟨n, Subtype.ext hn⟩

/-- Explicit bijection between `LBisemiring.Inf OmegaThetaExt` and
`MVAlgebra.radical MVAlgebra.ChangChain`. -/
def infOmegaThetaExtEquivRadicalChangChain :
    LBisemiring.Inf OmegaThetaExt ≃ MVAlgebra.radical MVAlgebra.ChangChain where
  toFun x := changRadOfNat (match x.1 with | .rad n => n | _ => 0)
  invFun y := ⟨.rad (ofLex y.1.1).2.toNat, mem_Inf_omegaThetaExt_iff.mpr ⟨_, rfl⟩⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨n, rfl⟩ := inf_omegaThetaExt_eq_rad x; simp [changRadOfNat]
  right_inv y := Subtype.ext <| Subtype.ext <| by
    have hfst : (ofLex y.1.1).1 = 0 := ChangChain.mem_infinitesimalIdeal_iff.mp y.2
    have hnonneg : (0 : ℤ) ≤ (ofLex y.1.1).2 := by
      rcases Prod.Lex.le_iff.mp y.1.2.1 with hlt | ⟨_, hle⟩
      · simp [hfst] at hlt
      · exact hle
    exact ofLex.injective (Prod.ext hfst.symm (Int.toNat_of_nonneg hnonneg))

/-- `LBisemiring.Inf OmegaThetaExt` is isomorphic to `MVAlgebra.radical MVAlgebra.ChangChain`
preserving `⊥`/`0`, `≤`, `⊕`, `⊙`, `∧`, and `∨`. -/
theorem inf_omegaThetaExt_equiv_radical_changChain :
    ∃ e : LBisemiring.Inf OmegaThetaExt ≃ MVAlgebra.radical MVAlgebra.ChangChain,
      (e ⟨⊥, LBisemiring.bot_mem_Inf⟩).1 = mvZero ∧
      (∀ x y : LBisemiring.Inf OmegaThetaExt, x.1 ≤ y.1 ↔ mvLe (e x).1 (e y).1) ∧
      (∀ x y : LBisemiring.Inf OmegaThetaExt,
        (e ⟨LBisemiring.oplus x.1 y.1, omegaThetaExt_inf_oplus_mem x.2 y.2⟩).1 =
          mvAdd (e x).1 (e y).1) ∧
      (∀ x y : LBisemiring.Inf OmegaThetaExt,
        (e ⟨LBisemiring.odot x.1 y.1,
          LBisemiring.Inf_mem_of_le x.2 (LBisemiring.odot_le_left x.1 y.1)⟩).1 =
          mvMul (e x).1 (e y).1) ∧
      (∀ x y : LBisemiring.Inf OmegaThetaExt,
        (e ⟨x.1 ⊓ y.1, LBisemiring.inf_mem_Inf x.2 y.2⟩).1 = mvInf (e x).1 (e y).1) ∧
      (∀ x y : LBisemiring.Inf OmegaThetaExt,
        (e ⟨x.1 ⊔ y.1, omegaThetaExt_inf_sup_mem x.2 y.2⟩).1 = mvSup (e x).1 (e y).1) := by
  have hle : ∀ x y : LBisemiring.Inf OmegaThetaExt, x.1 ≤ y.1 ↔
      mvLe (infOmegaThetaExtEquivRadicalChangChain x).1
        (infOmegaThetaExtEquivRadicalChangChain y).1 := fun x y ↦ by
    unfold infOmegaThetaExtEquivRadicalChangChain
    obtain ⟨m, rfl⟩ := inf_omegaThetaExt_eq_rad x; obtain ⟨n, rfl⟩ := inf_omegaThetaExt_eq_rad y
    rw [OmegaThetaExt.rad_le_rad_iff]
    change m ≤ n ↔ mvLe (changRadOfNat m).1 (changRadOfNat n).1
    rw [mvLe_icc_iff, Subtype.mk_le_mk]
    change m ≤ n ↔ toLex (0, (m : ℤ)) ≤ toLex (0, (n : ℤ))
    simp [Prod.Lex.le_iff]
  have hinf_le : ∀ x y : LBisemiring.Inf OmegaThetaExt, x.1 ≤ y.1 →
      (infOmegaThetaExtEquivRadicalChangChain ⟨x.1 ⊓ y.1, LBisemiring.inf_mem_Inf x.2 y.2⟩).1 =
        mvInf (infOmegaThetaExtEquivRadicalChangChain x).1
          (infOmegaThetaExtEquivRadicalChangChain y).1 := fun x y h ↦ by
    have hc : ((infOmegaThetaExtEquivRadicalChangChain x).1 : ℤ ×ₗ ℤ) ≤
        ((infOmegaThetaExtEquivRadicalChangChain y).1 : ℤ ×ₗ ℤ) := mvLe_icc_iff.mp ((hle x y).mp h)
    rw [show (⟨x.1 ⊓ y.1, LBisemiring.inf_mem_Inf x.2 y.2⟩ : LBisemiring.Inf OmegaThetaExt) =
        x from Subtype.ext (inf_eq_left.mpr h)]
    apply Subtype.ext; rw [coe_mvInf_icc]; exact (inf_eq_left.mpr hc).symm
  have hsup_le : ∀ x y : LBisemiring.Inf OmegaThetaExt, x.1 ≤ y.1 →
      (infOmegaThetaExtEquivRadicalChangChain ⟨x.1 ⊔ y.1, omegaThetaExt_inf_sup_mem x.2 y.2⟩).1 =
        mvSup (infOmegaThetaExtEquivRadicalChangChain x).1
          (infOmegaThetaExtEquivRadicalChangChain y).1 := fun x y h ↦ by
    have hc : ((infOmegaThetaExtEquivRadicalChangChain x).1 : ℤ ×ₗ ℤ) ≤
        ((infOmegaThetaExtEquivRadicalChangChain y).1 : ℤ ×ₗ ℤ) := mvLe_icc_iff.mp ((hle x y).mp h)
    rw [show (⟨x.1 ⊔ y.1, omegaThetaExt_inf_sup_mem x.2 y.2⟩ : LBisemiring.Inf OmegaThetaExt) =
        y from Subtype.ext (sup_eq_right.mpr h)]
    apply Subtype.ext; rw [coe_mvSup_icc]; exact (sup_eq_right.mpr hc).symm
  refine ⟨infOmegaThetaExtEquivRadicalChangChain,
    by unfold infOmegaThetaExtEquivRadicalChangChain; exact Subtype.ext rfl, hle, ?_, ?_,
    fun x y ↦ (le_total x.1 y.1).elim (hinf_le x y) fun h ↦ by
      rw [show (⟨x.1 ⊓ y.1, LBisemiring.inf_mem_Inf x.2 y.2⟩ : LBisemiring.Inf OmegaThetaExt) =
          ⟨y.1 ⊓ x.1, LBisemiring.inf_mem_Inf y.2 x.2⟩ from Subtype.ext (inf_comm _ _), mvInf_comm]
      exact hinf_le y x h,
    fun x y ↦ (le_total x.1 y.1).elim (hsup_le x y) fun h ↦ by
      rw [show (⟨x.1 ⊔ y.1, omegaThetaExt_inf_sup_mem x.2 y.2⟩ : LBisemiring.Inf OmegaThetaExt) =
          ⟨y.1 ⊔ x.1, omegaThetaExt_inf_sup_mem y.2 x.2⟩ from Subtype.ext (sup_comm _ _),
        mvSup_comm]
      exact hsup_le y x h⟩
  · intro x y
    unfold infOmegaThetaExtEquivRadicalChangChain
    obtain ⟨m, rfl⟩ := inf_omegaThetaExt_eq_rad x; obtain ⟨n, rfl⟩ := inf_omegaThetaExt_eq_rad y
    apply Subtype.ext; rw [coe_mvAdd_icc]
    have hsum : toLex ((0 : ℤ), (m : ℤ)) + toLex ((0 : ℤ), (n : ℤ)) =
        toLex ((0 : ℤ), ((m + n : ℕ) : ℤ)) :=
      ofLex.injective (Prod.ext (add_zero 0)
        (by change (m : ℤ) + n = ((m + n : ℕ) : ℤ); push_cast; ring))
    change toLex ((0 : ℤ), ((m + n : ℕ) : ℤ)) =
      (toLex ((0 : ℤ), (m : ℤ)) + toLex ((0 : ℤ), (n : ℤ))) ⊓ MVAlgebra.changUnit
    rw [hsum, inf_eq_left.mpr (Prod.Lex.le_iff.mpr (Or.inl zero_lt_one))]
  · intro x y
    unfold infOmegaThetaExtEquivRadicalChangChain
    obtain ⟨m, rfl⟩ := inf_omegaThetaExt_eq_rad x; obtain ⟨n, rfl⟩ := inf_omegaThetaExt_eq_rad y
    change (changRadOfNat 0).1 = mvMul (changRadOfNat m).1 (changRadOfNat n).1
    rw [mvMul_eq_zero_of_mem_radical isInVC_changChain (changRadOfNat m).2 (changRadOfNat n).2]
    exact Subtype.ext rfl

/-- In any MV-algebra `A ∈ V(C)` and any `x : ThetaSub A`, the square `x ⊙ x` is Boolean. -/
theorem thetaSub_mvMul_self_isBoolean {A : Type*} [MVAlgebra A] (hA : IsInVC A)
    (x : ThetaSub A) :
    @LBisemiring.odot (ThetaSub A) (thetaLBisemiring hA) x x ∈
      @LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA) := by
  rw [mem_Bool_thetaSub_iff hA, thetaLBisemiring_odot_val]
  obtain ⟨b, hb, ε, hε, hx⟩ := (mem_theta_iff_exists_isBoolean_add_mem_radical hA).mp x.mem
  have hmul : mvMul x.val x.val = b := by
    rw [hx, hb.mvAdd_eq_mvSup ε, mvMul_mvSup, mvSup_mvMul, mvSup_mvMul,
      hb.mvMul_self, hb.mvMul_eq_mvInf ε, mvMul_comm ε b, hb.mvMul_eq_mvInf ε,
      mvMul_eq_zero_of_mem_radical hA hε hε,
      mvSup_comm (mvInf b ε) mvZero, mvSup_eq_right_of_mvLe (zero_mvLe _),
      mvSup_comm b (mvInf b ε), mvSup_eq_right_of_mvLe (mvInf_le_left b ε),
      mvSup_comm b (mvInf b ε), mvSup_eq_right_of_mvLe (mvInf_le_left b ε)]
  exact hmul ▸ hb

/-- Although `OmegaThetaExt` has Boolean skeleton `Bool = {⊥, ⊤} ≃ Bool` and infinitesimal part
`Inf ≃ radical ChangChain`, there is no MV-algebra `A` in `V(C)` with an `ℓ`-bisemiring
isomorphism `OmegaThetaExt ≃_ℓBS ThetaSub A`. -/
theorem not_exists_inVC_lbisemiringEquiv_omegaThetaExt :
    ¬ ∃ (A : Type u) (instA : MVAlgebra A) (hA : IsInVC A),
      Nonempty (@LBisemiringEquiv OmegaThetaExt (ThetaSub A) _ (@thetaLBisemiring A instA hA)) := by
  rintro ⟨A, instA, hA, ⟨e⟩⟩
  let _ : MVAlgebra A := instA; let _ := thetaLBisemiring hA
  have hbool : @LBisemiring.odot (ThetaSub A) (thetaLBisemiring hA)
      (e .omega) (e .omega) ∈ @LBisemiring.Bool (ThetaSub A) (thetaLBisemiring hA) :=
    thetaSub_mvMul_self_isBoolean hA (e .omega)
  rw [@LBisemiring.mem_Bool_iff (ThetaSub A) (thetaLBisemiring hA)] at hbool
  have heq : e (LBisemiring.odot (LBisemiring.odot .omega .omega)
      (LBisemiring.odot .omega .omega)) = e (LBisemiring.odot .omega .omega) := by
    rw [e.map_odot, e.map_odot]; exact hbool
  have hrad : OmegaThetaExt.rad 0 = OmegaThetaExt.rad 1 := by
    have hinj := e.toEquiv.injective heq
    simp [OmegaThetaExt.odot_omega_omega, OmegaThetaExt.odot_rad_rad] at hinj
  cases hrad

/-! ### Group 4: Topos and `Pt(\widehat{\mathbb{N}^\times})` Edge Cases
(`main.tex:436, 539-544, 606`) -/

/-- Trivial `PNat`-action on `PUnit`, illustrating why flatness condition (3) excludes `0`-like
actions. -/
@[expose] def trivialActionFunctor : SingleObj PNat ⥤ Type where
  obj _ := PUnit
  map _ := TypeCat.ofHom fun _ ↦ PUnit.unit
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- Action of `trivialActionFunctor` on `PUnit`. -/
@[simp] theorem trivialActionFunctor_map (m : PNat) (x : PUnit) :
    trivialActionFunctor.map (X := SingleObj.star PNat) (Y := SingleObj.star PNat) m x =
      PUnit.unit := rfl

/-- `trivialActionFunctor` is not a flat action: `1 • () = 2 • ()` violates flatness condition
(3) because `1 * p = 2 * p` has no solution `p : PNat`. -/
theorem trivialAction_not_isFlatAction : ¬ IsFlatAction trivialActionFunctor := by
  intro ⟨_, _, h3⟩
  obtain ⟨p, _, hp, _⟩ := h3 1 2 PUnit.unit PUnit.unit rfl rfl
  have hnat : (p : ℕ) = 2 * (p : ℕ) := by simpa using congrArg PNat.val hp
  have hp_pos : 0 < (p : ℕ) := p.pos
  omega

private lemma exists_pos_intNonzeroSubgroupQ :
    ∃ x : intNonzeroSubgroupQ.subgroup, (0 : ℚ) < (x : ℚ) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne intNonzeroSubgroupQ.subgroup
  rcases lt_trichotomy (a : ℚ) b with h | h | h
  · exact ⟨b - a, sub_pos.mpr h⟩
  · exact absurd (Subtype.ext h) hab
  · exact ⟨a - b, sub_pos.mpr h⟩

/-- The zero group homomorphism `0 : intNonzeroSubgroupQ →+ intNonzeroSubgroupQ` is monotone
(weakly increasing) yet not strictly increasing (`StrictMono`). -/
theorem zeroHom_not_strictMono :
    Monotone (0 : intNonzeroSubgroupQ →+ intNonzeroSubgroupQ) ∧
      ¬ StrictMono (0 : intNonzeroSubgroupQ →+ intNonzeroSubgroupQ) := by
  refine ⟨fun _ _ _ ↦ le_rfl, fun hstrict ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_pos_intNonzeroSubgroupQ
  have hzero := hstrict (Subtype.coe_lt_coe.mp hx : (0 : intNonzeroSubgroupQ) < x)
  simp at hzero

/-- `MVAlgebra.Delta.map 0` on `RatSubgroupDelta intNonzeroSubgroupQ.subgroup` is a valid
`MVHom` that collapses a nonzero radical element to `mvZero`, hence fails
`NonzeroPerfQHom.strictOnRadical`. -/
theorem deltaMap_zero_not_strictOnRadical :
    let _ := isOrderedAddMonoidRatSubgroup intNonzeroSubgroupQ.subgroup
    let g : LatticeAddMonoidHom intNonzeroSubgroupQ.subgroup
        intNonzeroSubgroupQ.subgroup := ⟨0, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    let φ : MVHom (RatSubgroupDelta intNonzeroSubgroupQ.subgroup)
        (RatSubgroupDelta intNonzeroSubgroupQ.subgroup) := MVAlgebra.Delta.map g
    ∃ x ∈ MVAlgebra.radical (RatSubgroupDelta intNonzeroSubgroupQ.subgroup),
      x ≠ MVAlgebra.mvZero ∧ φ x = MVAlgebra.mvZero := by
  let _ := isOrderedAddMonoidRatSubgroup intNonzeroSubgroupQ.subgroup
  obtain ⟨x₀, hx₀⟩ := exists_pos_intNonzeroSubgroupQ
  refine ⟨MVAlgebra.Delta.ofZero (Subtype.coe_le_coe.mp hx₀.le),
    MVAlgebra.Delta.mem_radical_iff.mpr rfl,
    fun h ↦ hx₀.ne' (congrArg (fun z ↦ (z.snd : ℚ)) h),
    MVAlgebra.Delta.ext_coords (MVAlgebra.Delta.map_fst _ _) rfl⟩

/-- The multiplicative exponentiation functor `n ↦ (q ↦ q ^ (n : ℕ))` on `pRat` (`ℚ_{>0}`)
mentioned in `main.tex:606`. -/
@[expose] def mulPowRatFunctor : SingleObj PNat ⥤ Type where
  obj _ := pRat
  map m := TypeCat.ofHom fun q : pRat ↦ ⟨q.val ^ (m : ℕ), pow_pos q.pos (m : ℕ)⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun q : pRat ↦ pRat.ext (pow_one q.val)
  map_comp m n := ConcreteCategory.hom_ext _ _ fun q : pRat ↦ pRat.ext <| by
    simp only [types_comp_apply]
    change q.val ^ ((m ≫ n : PNat) : ℕ) = (q.val ^ (m : ℕ)) ^ (n : ℕ)
    rw [SingleObj.comp_as_mul PNat m n, PNat.mul_coe, mul_comm, pow_mul]

/-- Action of `mulPowRatFunctor` on `pRat` (`q ↦ q ^ m`). -/
@[simp] theorem mulPowRatFunctor_map (m : PNat) (q : pRat) :
    (mulPowRatFunctor.map (X := SingleObj.star PNat) (Y := SingleObj.star PNat) m q).val =
      q.val ^ (m : ℕ) := rfl

/-- `mulPowRatFunctor` fails `IsFlatAction` condition (2) at `2, 3 : pRat`, since `2 ^ n = 3 ^ m`
has no solution for `m, n : PNat`. -/
theorem mulPowRat_fails_cone :
    ¬ (∀ y z : mulPowRatFunctor.obj (SingleObj.star PNat),
      ∃ (m n : PNat) (w : mulPowRatFunctor.obj (SingleObj.star PNat)),
        mulPowRatFunctor.map m w = y ∧ mulPowRatFunctor.map n w = z) := by
  intro h
  obtain ⟨m, n, w, hm, hn⟩ := h ⟨2, by norm_num⟩ ⟨3, by norm_num⟩
  have h2 : w.val ^ (m : ℕ) = 2 := congrArg pRat.val hm
  have h3 : w.val ^ (n : ℕ) = 3 := congrArg pRat.val hn
  have heq : (2 : ℚ) ^ (n : ℕ) = (3 : ℚ) ^ (m : ℕ) := by
    rw [← h2, ← pow_mul, mul_comm (m : ℕ), pow_mul, h3]
  have hnat : 2 ^ (n : ℕ) = 3 ^ (m : ℕ) := by exact_mod_cast heq
  have h2dvd : 2 ∣ 3 :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two (hnat ▸ dvd_pow_self 2 n.pos.ne')
  omega

/-- The exponentiation functor `mulPowRatFunctor` (`n • q = q ^ n`) on `ℚ_{>0}` is not a flat
action. -/
theorem mulPowRat_not_isFlatAction : ¬ IsFlatAction mulPowRatFunctor :=
  fun h ↦ mulPowRat_fails_cone h.2.1

/-! ### Group 5: Refutation of Corollary 4.3 and Non-Vacuity (`main.tex:614-617`) -/

/-- Refutation summary of Corollary 4.3 (`main.tex:614-617`): `pInt` neither embeds
elementarily into `pRat` nor is elementarily equivalent to `pRat`, `pIntSubstructure` is not an
elementary substructure of `pRat`, and the universal claim over `ArithmeticPoint.{0}` is false. -/
theorem refuted_corollary_point_not_elementary_substructure :
    ¬ Nonempty (pInt ↪ₑ[ptLanguage] pRat) ∧
      ¬ (pInt ≅[ptLanguage] pRat) ∧
      ¬ pIntSubstructure.IsElementary ∧
      ¬ (∀ Φ : ArithmeticPoint.{0},
        let _ := ptStructureOfFunctor Φ.fiber
        Nonempty (Φ.fiber.obj (SingleObj.star PNat) ↪ₑ[ptLanguage] pRat)) :=
  ⟨not_exists_elementaryEmbedding_pInt_pRat, not_elementarilyEquivalent_pInt_pRat,
    not_isElementary_pIntSubstructure, not_forall_arithmeticPoint_elementaryEmbedding_pRat⟩

/-- Non-vacuity witness for the refutation of Corollary 4.3: both `pIntFunctor` and `pRatFunctor`
are genuine flat actions, and `pInt` and `pRat` are flat `ptLanguage`-structures. -/
theorem nonvacuity_pInt_pRat_flatPoints :
    IsFlatAction pIntFunctor ∧ IsFlatAction pRatFunctor ∧
      isIsomorphicToFlatPoint pInt ∧ isIsomorphicToFlatPoint pRat :=
  ⟨pInt_isFlatAction, pRat_isFlatAction, isIsomorphicToFlatPoint_pInt,
    isIsomorphicToFlatPoint_pRat⟩

end Papers.arxiv_2409_08682
