module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Ozgur Cildiroglu, Oguz Yayla, "Qubit
   Optimized Quantum Implementation of SLIM", arXiv:2412.10835,
   https://arxiv.org/abs/2412.10835, DOI: https://doi.org/10.1088/1402-4896/ae1336. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10835.ClassicalSLIM
public import Papers.arxiv_2412_10835.QuantumGates
import Mathlib.Tactic.FinCases
public import Papers.arxiv_2412_10835.SboxCert

/-!
# Algebraic Nonlinearity & First-Toffoli Analysis for 4-Qubit `PRESENT` `S⁻¹` Circuits

Truth-table (`TT16`), algebraic normal form nonlinearity (`nl`), circuit simulation
(`circuitNL`), and impossibility of `cnotCount C₀ = 2` before the first Toffoli gate.
-/

public section

namespace Papers.arxiv_2412_10835

open Cslib
open Cslib.BitString

/-- All-false 4-bit string. -/
@[expose] def zeroBS4 : BitString 4 := fun _ ↦ false
/-- Standard basis 4-bit string. -/
@[expose] def unitBS4 (i : Fin 4) : BitString 4 := fun j ↦ decide (i = j)
/-- 4-bit string corresponding to `n : ℕ`. -/
@[expose] def bs4 (n : ℕ) : BitString 4 :=
  ![decide (n % 2 = 1), decide ((n / 2) % 2 = 1),
    decide ((n / 4) % 2 = 1), decide ((n / 8) % 2 = 1)]

/-- Natural number in `[0, 16)` encoded by a 4-bit string. -/
@[expose] def bs4ToNat (x : BitString 4) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) +
  (if x 2 then 4 else 0) + (if x 3 then 8 else 0)

private theorem forall_bitString4_sb {P : BitString 4 → Prop}
    (h : ∀ b0 b1 b2 b3 : Bool, P ![b0, b1, b2, b3]) (x : BitString 4) : P x := by
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i; fin_cases i <;> rfl
  rw [hx]; exact h _ _ _ _

/-- Auxiliary lemma `bs4ToNat_lt` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem bs4ToNat_lt (x : BitString 4) : bs4ToNat x < 16 := by
  refine forall_bitString4_sb (P := fun y ↦ bs4ToNat y < 16) ?_ x
  intro b0 b1 b2 b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Auxiliary lemma `bs4_bs4ToNat` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem bs4_bs4ToNat (x : BitString 4) : bs4 (bs4ToNat x) = x := by
  refine forall_bitString4_sb (P := fun y ↦ bs4 (bs4ToNat y) = y) ?_ x
  intro b0 b1 b2 b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    funext i <;> fin_cases i <;> decide

private theorem bs4ToNat_eq_zero_iff (x : BitString 4) :
    bs4ToNat x = 0 ↔ x = zeroBS4 := by
  refine forall_bitString4_sb (P := fun y ↦ bs4ToNat y = 0 ↔ y = zeroBS4) ?_ x
  intro b0 b1 b2 b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [bs4ToNat, zeroBS4, funext_iff, Fin.forall_fin_succ]

/-- Auxiliary lemma `bs4ToNat_unit` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem bs4ToNat_unit (i : Fin 4) : bs4ToNat (unitBS4 i) = 2 ^ i.val := by
  fin_cases i <;> decide

/-- Auxiliary lemma `bs4ToNat_xor` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem bs4ToNat_xor (x y : BitString 4) :
    bs4ToNat (fun i ↦ x i ^^ y i) = xor4N (bs4ToNat x) (bs4ToNat y) := by
  have h : ∀ b0 b1 b2 b3 c0 c1 c2 c3 : Bool,
      bs4ToNat (fun i ↦ ![b0, b1, b2, b3] i ^^ ![c0, c1, c2, c3] i) =
      xor4N (bs4ToNat ![b0, b1, b2, b3]) (bs4ToNat ![c0, c1, c2, c3]) := by
    decide
  refine forall_bitString4_sb (P := fun u ↦
    bs4ToNat (fun i ↦ u i ^^ y i) = xor4N (bs4ToNat u) (bs4ToNat y)) ?_ x
  intro b0 b1 b2 b3
  refine forall_bitString4_sb (P := fun v ↦
    bs4ToNat (fun i ↦ ![b0, b1, b2, b3] i ^^ v i) =
      xor4N (bs4ToNat ![b0, b1, b2, b3]) (bs4ToNat v)) ?_ y
  intro c0 c1 c2 c3
  exact h b0 b1 b2 b3 c0 c1 c2 c3

/-- Auxiliary lemma `bs4ToNat_and` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem bs4ToNat_and (x y : BitString 4) :
    bs4ToNat (fun i ↦ x i && y i) = and4N (bs4ToNat x) (bs4ToNat y) := by
  have h : ∀ b0 b1 b2 b3 c0 c1 c2 c3 : Bool,
      bs4ToNat (fun i ↦ ![b0, b1, b2, b3] i && ![c0, c1, c2, c3] i) =
      and4N (bs4ToNat ![b0, b1, b2, b3]) (bs4ToNat ![c0, c1, c2, c3]) := by
    decide
  refine forall_bitString4_sb (P := fun u ↦
    bs4ToNat (fun i ↦ u i && y i) = and4N (bs4ToNat u) (bs4ToNat y)) ?_ x
  intro b0 b1 b2 b3
  refine forall_bitString4_sb (P := fun v ↦
    bs4ToNat (fun i ↦ ![b0, b1, b2, b3] i && v i) =
      and4N (bs4ToNat ![b0, b1, b2, b3]) (bs4ToNat v)) ?_ y
  intro c0 c1 c2 c3
  exact h b0 b1 b2 b3 c0 c1 c2 c3

/-- 16-entry truth table of a 4-variable Boolean function. -/
@[expose] def toTT16 (f : BitString 4 → Bool) : TT16 :=
  ⟨f (bs4 0), f (bs4 1), f (bs4 2), f (bs4 3),
   f (bs4 4), f (bs4 5), f (bs4 6), f (bs4 7),
   f (bs4 8), f (bs4 9), f (bs4 10), f (bs4 11),
   f (bs4 12), f (bs4 13), f (bs4 14), f (bs4 15)⟩

private theorem toTT16_injective : Function.Injective toTT16 := by
  intro f g h
  funext x
  rw [← bs4_bs4ToNat x]
  have hlt := bs4ToNat_lt x
  interval_cases (bs4ToNat x)
  · exact congrArg TT16.b0 h
  · exact congrArg TT16.b1 h
  · exact congrArg TT16.b2 h
  · exact congrArg TT16.b3 h
  · exact congrArg TT16.b4 h
  · exact congrArg TT16.b5 h
  · exact congrArg TT16.b6 h
  · exact congrArg TT16.b7 h
  · exact congrArg TT16.b8 h
  · exact congrArg TT16.b9 h
  · exact congrArg TT16.b10 h
  · exact congrArg TT16.b11 h
  · exact congrArg TT16.b12 h
  · exact congrArg TT16.b13 h
  · exact congrArg TT16.b14 h
  · exact congrArg TT16.b15 h

/-- Auxiliary lemma `toTT16_xor` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem toTT16_xor (f g : BitString 4 → Bool) :
    toTT16 (fun x ↦ f x ^^ g x) = xorTT (toTT16 f) (toTT16 g) := rfl

/-- Auxiliary lemma `toTT16_and` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem toTT16_and (f g : BitString 4 → Bool) :
    toTT16 (fun x ↦ f x && g x) = andTT (toTT16 f) (toTT16 g) := rfl

/-- Linear-part coefficient vector of a 4-variable Boolean function. -/
@[expose] def linVec (f : BitString 4 → Bool) : BitString 4 :=
  fun v ↦ f (unitBS4 v) ^^ f zeroBS4

/-- Inner-product linear evaluation `⟨ℓ, x⟩`. -/
@[expose] def linEval (ℓ x : BitString 4) : Bool :=
  (ℓ 0 && x 0) ^^ (ℓ 1 && x 1) ^^ (ℓ 2 && x 2) ^^ (ℓ 3 && x 3)

/-- Nonlinear part of a 4-variable Boolean function. -/
@[expose] def nl (f : BitString 4 → Bool) (x : BitString 4) : Bool :=
  f x ^^ f zeroBS4 ^^ linEval (linVec f) x

private theorem linEval_xor (ℓ₁ ℓ₂ x : BitString 4) :
    linEval (fun v ↦ ℓ₁ v ^^ ℓ₂ v) x = (linEval ℓ₁ x ^^ linEval ℓ₂ x) := by
  simp only [linEval]
  cases ℓ₁ 0 <;> cases ℓ₂ 0 <;> cases x 0 <;> cases ℓ₁ 1 <;> cases ℓ₂ 1 <;> cases x 1 <;>
    cases ℓ₁ 2 <;> cases ℓ₂ 2 <;> cases x 2 <;> cases ℓ₁ 3 <;> cases ℓ₂ 3 <;> cases x 3 <;> rfl

private theorem linVec_not (f : BitString 4 → Bool) :
    linVec (fun x ↦ !(f x)) = linVec f := by
  funext v; simp only [linVec]; cases f (unitBS4 v) <;> cases f zeroBS4 <;> rfl

private theorem linVec_xor (f g : BitString 4 → Bool) :
    linVec (fun x ↦ f x ^^ g x) = fun v ↦ linVec f v ^^ linVec g v := by
  funext v; simp only [linVec]
  cases f (unitBS4 v) <;> cases f zeroBS4 <;> cases g (unitBS4 v) <;> cases g zeroBS4 <;> rfl

private theorem linVec_proj (i : Fin 4) : linVec (fun x ↦ x i) = unitBS4 i := by
  funext v; fin_cases i <;> fin_cases v <;> decide

private theorem linVec_and (f g : BitString 4 → Bool) (v : Fin 4) :
    linVec (fun x ↦ f x && g x) v =
      ((f zeroBS4 && linVec g v) ^^ (g zeroBS4 && linVec f v) ^^
        (linVec f v && linVec g v)) := by
  dsimp only [linVec]
  cases f zeroBS4 <;> cases g zeroBS4 <;> cases f (unitBS4 v) <;> cases g (unitBS4 v) <;> rfl

private theorem nl_not (f : BitString 4 → Bool) : nl (fun x ↦ !(f x)) = nl f := by
  funext x; simp only [nl, linVec_not]
  cases f x <;> cases f zeroBS4 <;> cases linEval (linVec f) x <;> rfl

/-- Auxiliary lemma `nl_xor` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem nl_xor (f g : BitString 4 → Bool) :
    nl (fun x ↦ f x ^^ g x) = fun x ↦ nl f x ^^ nl g x := by
  funext x; simp only [nl, linVec_xor, linEval_xor]
  cases f x <;> cases f zeroBS4 <;> cases linEval (linVec f) x <;>
    cases g x <;> cases g zeroBS4 <;> cases linEval (linVec g) x <;> rfl

private theorem nl_proj (i : Fin 4) : nl (fun x ↦ x i) = fun _ ↦ false := by
  funext x; simp only [nl, linVec_proj, zeroBS4, linEval]
  fin_cases i <;> simp [unitBS4]

/-- Auxiliary lemma `nl_const` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem nl_const (c : Bool) : nl (fun _ ↦ c) = fun _ ↦ false := by
  funext x; simp [nl, linVec, linEval]

/-- Auxiliary lemma `nl_and_const` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem nl_and_const (c : Bool) (f : BitString 4 → Bool) :
    nl (fun x ↦ c && f x) = fun x ↦ c && nl f x := by
  cases c <;> simp [nl_const]

/-- Auxiliary lemma `eval_eq_lin_nl` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem eval_eq_lin_nl (f : BitString 4 → Bool) (x : BitString 4) :
    f x = (f zeroBS4 ^^ linEval (linVec f) x ^^ nl f x) := by
  simp only [nl]
  cases f x <;> cases f zeroBS4 <;> cases linEval (linVec f) x <;> rfl

private theorem nl_not_and_right (f g : BitString 4 → Bool) (x : BitString 4) :
    nl (fun y ↦ f y && !(g y)) x = (nl f x ^^ nl (fun y ↦ f y && g y) x) := by
  have h : (fun y ↦ f y && !(g y)) = fun y ↦ f y ^^ (f y && g y) := by
    funext y; cases f y <;> cases g y <;> rfl
  rw [h, nl_xor]

private theorem nl_not_and_left (f g : BitString 4 → Bool) (x : BitString 4) :
    nl (fun y ↦ !(f y) && g y) x = (nl g x ^^ nl (fun y ↦ f y && g y) x) := by
  have h : (fun y ↦ !(f y) && g y) = fun y ↦ g y ^^ (f y && g y) := by
    funext y; cases f y <;> cases g y <;> rfl
  rw [h, nl_xor]

private theorem nl_not_and_not (f g : BitString 4 → Bool) (x : BitString 4) :
    nl (fun y ↦ !(f y) && !(g y)) x = (nl f x ^^ nl g x ^^ nl (fun y ↦ f y && g y) x) := by
  have h : (fun y ↦ !(f y) && !(g y)) = fun y ↦ (true ^^ f y) ^^ (g y ^^ (f y && g y)) := by
    funext y; cases f y <;> cases g y <;> rfl
  rw [h, nl_xor, nl_xor, nl_xor, nl_const]
  dsimp only
  rw [Bool.false_xor, Bool.xor_assoc]

/-- Auxiliary lemma `toTT16_linEval` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem toTT16_linEval (ℓ : BitString 4) :
    toTT16 (linEval ℓ) = linTT (bs4ToNat ℓ) := by
  refine forall_bitString4_sb (P := fun v ↦ toTT16 (linEval v) = linTT (bs4ToNat v)) ?_ ℓ
  intro b0 b1 b2 b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem bs4_zero_unit :
    zeroBS4 = bs4 0 ∧ unitBS4 0 = bs4 1 ∧ unitBS4 1 = bs4 2 ∧
      unitBS4 2 = bs4 4 ∧ unitBS4 3 = bs4 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> decide

private theorem nlTT_eq (v : TT16) :
    nlTT v =
      let v0 := if v.b0 then xorTT v ttAll1 else v
      let v1 := if v0.b1 then xorTT v0 ttVar0 else v0
      let v2 := if v1.b2 then xorTT v1 ttVar1 else v1
      let v3 := if v2.b4 then xorTT v2 ttVar2 else v2
      if v3.b8 then xorTT v3 ttVar3 else v3 := rfl

private theorem xorTT_eq (x y : TT16) :
    xorTT x y =
      ⟨x.b0 ^^ y.b0, x.b1 ^^ y.b1, x.b2 ^^ y.b2, x.b3 ^^ y.b3,
       x.b4 ^^ y.b4, x.b5 ^^ y.b5, x.b6 ^^ y.b6, x.b7 ^^ y.b7,
       x.b8 ^^ y.b8, x.b9 ^^ y.b9, x.b10 ^^ y.b10, x.b11 ^^ y.b11,
       x.b12 ^^ y.b12, x.b13 ^^ y.b13, x.b14 ^^ y.b14, x.b15 ^^ y.b15⟩ := rfl

private theorem andTT_eq (x y : TT16) :
    andTT x y =
      ⟨x.b0 && y.b0, x.b1 && y.b1, x.b2 && y.b2, x.b3 && y.b3,
       x.b4 && y.b4, x.b5 && y.b5, x.b6 && y.b6, x.b7 && y.b7,
       x.b8 && y.b8, x.b9 && y.b9, x.b10 && y.b10, x.b11 && y.b11,
       x.b12 && y.b12, x.b13 && y.b13, x.b14 && y.b14, x.b15 && y.b15⟩ := rfl

private theorem ttZero_eq :
    ttZero =
      ⟨false,false,false,false,false,false,false,false,
       false,false,false,false,false,false,false,false⟩ := rfl

private theorem ttAll1_eq :
    ttAll1 =
      ⟨true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true⟩ := rfl

private theorem ttVar0_eq :
    ttVar0 =
      ⟨false,true,false,true,false,true,false,true,
       false,true,false,true,false,true,false,true⟩ := rfl

private theorem ttVar1_eq :
    ttVar1 =
      ⟨false,false,true,true,false,false,true,true,
       false,false,true,true,false,false,true,true⟩ := rfl

private theorem ttVar2_eq :
    ttVar2 =
      ⟨false,false,false,false,true,true,true,true,
       false,false,false,false,true,true,true,true⟩ := rfl

private theorem ttVar3_eq :
    ttVar3 =
      ⟨false,false,false,false,false,false,false,false,
       true,true,true,true,true,true,true,true⟩ := rfl

private theorem nlTT_mk_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Bool) :
    nlTT ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ =
    ⟨false, false, false,
     b3 ^^ b0 ^^ (b1 ^^ b0) ^^ (b2 ^^ b0),
     false,
     b5 ^^ b0 ^^ (b1 ^^ b0) ^^ (b4 ^^ b0),
     b6 ^^ b0 ^^ (b2 ^^ b0) ^^ (b4 ^^ b0),
     b7 ^^ b0 ^^ (b1 ^^ b0) ^^ (b2 ^^ b0) ^^ (b4 ^^ b0),
     false,
     b9 ^^ b0 ^^ (b1 ^^ b0) ^^ (b8 ^^ b0),
     b10 ^^ b0 ^^ (b2 ^^ b0) ^^ (b8 ^^ b0),
     b11 ^^ b0 ^^ (b1 ^^ b0) ^^ (b2 ^^ b0) ^^ (b8 ^^ b0),
     b12 ^^ b0 ^^ (b4 ^^ b0) ^^ (b8 ^^ b0),
     b13 ^^ b0 ^^ (b1 ^^ b0) ^^ (b4 ^^ b0) ^^ (b8 ^^ b0),
     b14 ^^ b0 ^^ (b2 ^^ b0) ^^ (b4 ^^ b0) ^^ (b8 ^^ b0),
     b15 ^^ b0 ^^ (b1 ^^ b0) ^^ (b2 ^^ b0) ^^ (b4 ^^ b0) ^^ (b8 ^^ b0)⟩ := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b4 <;> cases b8 <;>
    simp [nlTT_eq, xorTT_eq, ttAll1_eq, ttVar0_eq, ttVar1_eq, ttVar2_eq, ttVar3_eq]

private theorem nl_at_bs4 (f : BitString 4 → Bool) (x : BitString 4) :
    nl f x = (f x ^^ f (bs4 0) ^^
      ((f (bs4 1) ^^ f (bs4 0)) && x 0) ^^
      ((f (bs4 2) ^^ f (bs4 0)) && x 1) ^^
      ((f (bs4 4) ^^ f (bs4 0)) && x 2) ^^
      ((f (bs4 8) ^^ f (bs4 0)) && x 3)) := by
  obtain ⟨hz, hu0, hu1, hu2, hu3⟩ := bs4_zero_unit
  simp only [nl, linEval, linVec, hz, hu0, hu1, hu2, hu3, Bool.xor_assoc]

private theorem bs4_bits :
    bs4 0 0 = false ∧ bs4 0 1 = false ∧ bs4 0 2 = false ∧ bs4 0 3 = false ∧
    bs4 1 0 = true  ∧ bs4 1 1 = false ∧ bs4 1 2 = false ∧ bs4 1 3 = false ∧
    bs4 2 0 = false ∧ bs4 2 1 = true  ∧ bs4 2 2 = false ∧ bs4 2 3 = false ∧
    bs4 3 0 = true  ∧ bs4 3 1 = true  ∧ bs4 3 2 = false ∧ bs4 3 3 = false ∧
    bs4 4 0 = false ∧ bs4 4 1 = false ∧ bs4 4 2 = true  ∧ bs4 4 3 = false ∧
    bs4 5 0 = true  ∧ bs4 5 1 = false ∧ bs4 5 2 = true  ∧ bs4 5 3 = false ∧
    bs4 6 0 = false ∧ bs4 6 1 = true  ∧ bs4 6 2 = true  ∧ bs4 6 3 = false ∧
    bs4 7 0 = true  ∧ bs4 7 1 = true  ∧ bs4 7 2 = true  ∧ bs4 7 3 = false ∧
    bs4 8 0 = false ∧ bs4 8 1 = false ∧ bs4 8 2 = false ∧ bs4 8 3 = true  ∧
    bs4 9 0 = true  ∧ bs4 9 1 = false ∧ bs4 9 2 = false ∧ bs4 9 3 = true  ∧
    bs4 10 0 = false ∧ bs4 10 1 = true ∧ bs4 10 2 = false ∧ bs4 10 3 = true ∧
    bs4 11 0 = true  ∧ bs4 11 1 = true ∧ bs4 11 2 = false ∧ bs4 11 3 = true ∧
    bs4 12 0 = false ∧ bs4 12 1 = false ∧ bs4 12 2 = true ∧ bs4 12 3 = true ∧
    bs4 13 0 = true  ∧ bs4 13 1 = false ∧ bs4 13 2 = true ∧ bs4 13 3 = true ∧
    bs4 14 0 = false ∧ bs4 14 1 = true ∧ bs4 14 2 = true ∧ bs4 14 3 = true ∧
    bs4 15 0 = true  ∧ bs4 15 1 = true ∧ bs4 15 2 = true ∧ bs4 15 3 = true := by decide

/-- Auxiliary lemma `toTT16_nl` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem toTT16_nl (f : BitString 4 → Bool) :
    toTT16 (nl f) = nlTT (toTT16 f) := by
  rw [toTT16, toTT16, nlTT_mk_eq]
  simp only [nl_at_bs4, bs4_bits, Bool.and_false, Bool.and_true, Bool.xor_false]
  cases f (bs4 0) <;> cases f (bs4 1) <;> cases f (bs4 2) <;> cases f (bs4 4) <;>
    cases f (bs4 8) <;> simp

/-- Auxiliary lemma `matchYNL_yNLTT` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem matchYNL_yNLTT (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m < 16) :
    matchYNL (yNLTT m) = some m := by
  interval_cases m <;> decide

/-- XOR reduction of a 4-bit vector. -/
@[expose] def xor4 (f : Fin 4 → Bool) : Bool :=
  f 0 ^^ f 1 ^^ f 2 ^^ f 3

private theorem xor4_xor (f g : Fin 4 → Bool) :
    xor4 (fun i ↦ f i ^^ g i) = (xor4 f ^^ xor4 g) := by
  simp only [xor4]
  cases f 0 <;> cases g 0 <;> cases f 1 <;> cases g 1 <;>
    cases f 2 <;> cases g 2 <;> cases f 3 <;> cases g 3 <;> rfl

/-- Auxiliary lemma `nl_xor` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem nl_xor4 (m : BitString 4) (f : Fin 4 → BitString 4 → Bool) (x : BitString 4) :
    nl (fun v ↦ xor4 fun i ↦ m i && f i v) x =
      xor4 fun i ↦ m i && nl (f i) x := by
  simp only [xor4, nl_xor, nl_and_const]

private def sboxInvTableLocal (x : Fin 16) : Fin 16 :=
  match x.val with
  | 0  => 5
  | 1  => 14
  | 2  => 15
  | 3  => 8
  | 4  => 12
  | 5  => 1
  | 6  => 2
  | 7  => 13
  | 8  => 11
  | 9  => 4
  | 10 => 6
  | 11 => 3
  | 12 => 0
  | 13 => 7
  | 14 => 9
  | _  => 10

private def sboxInvLocal (x : BitString 4) : BitString 4 :=
  (equivFin 4).symm (sboxInvTableLocal (equivFin 4 x))

private theorem sboxInvLocal_eq_presentSboxInv (x : BitString 4) :
    sboxInvLocal x = presentSboxInv x := by
  have h : presentSbox (sboxInvLocal x) = x := by
    refine forall_bitString4_sb (P := fun y ↦ presentSbox (sboxInvLocal y) = y) ?_ x
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> funext i <;> fin_cases i <;> decide
  calc
    sboxInvLocal x = presentSboxInv (presentSbox (sboxInvLocal x)) :=
      (presentSboxInv_presentSbox _).symm
    _ = presentSboxInv x := by rw [h]

private theorem presentSboxInv_yNL (m : BitString 4) :
    toTT16 (nl (fun x ↦ xor4 fun i ↦ m i && presentSboxInv x i)) = yNLTT (bs4ToNat m) := by
  have heq : (fun x ↦ xor4 fun i ↦ m i && presentSboxInv x i) =
      (fun x ↦ xor4 fun i ↦ m i && sboxInvLocal x i) := by
    funext x
    congr 1
    funext i
    rw [sboxInvLocal_eq_presentSboxInv]
  rw [heq]
  refine forall_bitString4_sb
    (P := fun v ↦ toTT16 (nl (fun x ↦ xor4 fun i ↦ v i && sboxInvLocal x i)) =
      yNLTT (bs4ToNat v)) ?_ m
  intro b0 b1 b2 b3
  rw [toTT16_nl]
  revert b0 b1 b2 b3
  decide

private theorem presentSboxInv_nl_nonzero (m : BitString 4) (hm : m ≠ zeroBS4) :
    nl (fun x ↦ xor4 fun i ↦ m i && presentSboxInv x i) ≠ fun _ ↦ false := by
  intro h
  have h1 : toTT16 (nl (fun x ↦ xor4 fun i ↦ m i && presentSboxInv x i)) = ttZero := by
    rw [h]; rfl
  rw [presentSboxInv_yNL] at h1
  have hm0 : bs4ToNat m ≠ 0 := fun hz ↦ hm ((bs4ToNat_eq_zero_iff m).mp hz)
  have hmlt := bs4ToNat_lt m
  have hne : ∀ k : ℕ, 1 ≤ k → k < 16 → yNLTT k ≠ ttZero := by
    intro k hk1 hk2
    interval_cases k <;> decide
  exact hne (bs4ToNat m) (by omega) hmlt h1

/-- Linear combination of basis Boolean functions selected by a bit list. -/
@[expose] def listXorFn : List Bool → List (BitString 4 → Bool) → BitString 4 → Bool
  | [], _, _ => false
  | _, [], _ => false
  | true :: cs, f :: fs, x => f x ^^ listXorFn cs fs x
  | false :: cs, _ :: fs, x => listXorFn cs fs x

/-- Pointwise XOR of two equal-length Boolean lists. -/
@[expose] def zipXor : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x ^^ y) :: zipXor xs ys

private theorem zipXor_length (xs ys : List Bool) :
    (zipXor xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [zipXor]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipXor]
    | cons y ys => simp [zipXor, ih, Nat.succ_min_succ]

private theorem listXorFn_zipXor (xs ys : List Bool) (B : List (BitString 4 → Bool))
    (hx : xs.length = B.length) (hy : ys.length = B.length) (x : BitString 4) :
    listXorFn (zipXor xs ys) B x = (listXorFn xs B x ^^ listXorFn ys B x) := by
  induction B generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp_all [zipXor, listXorFn]
  | cons d ds ih =>
    cases xs with
    | nil => simp at hx
    | cons x₀ xs =>
      cases ys with
      | nil => simp at hy
      | cons y₀ ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        have ih' := ih xs ys hx hy
        cases x₀ <;> cases y₀ <;>
          simp only [zipXor, Bool.false_xor, Bool.true_xor, Bool.xor_false, listXorFn]
        · exact ih'
        · rw [ih', Bool.xor_left_comm]
        · rw [ih', Bool.xor_assoc]
        · simp only [Bool.not_true, listXorFn]
          rw [ih']
          cases d x <;> cases listXorFn xs ds x <;> cases listXorFn ys ds x <;> rfl

private theorem listXorFn_append_false (xs : List Bool) (B : List (BitString 4 → Bool))
    (d : BitString 4 → Bool) (hx : xs.length = B.length) (x : BitString 4) :
    listXorFn (xs ++ [false]) (B ++ [d]) x = listXorFn xs B x := by
  induction B generalizing xs with
  | nil => cases xs with | nil => rfl | cons _ _ => simp at hx
  | cons _ ds ih =>
    cases xs with
    | nil => simp at hx
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      cases b <;> simp [listXorFn, ih bs hx]

private theorem listXorFn_append_true (xs : List Bool) (B : List (BitString 4 → Bool))
    (d : BitString 4 → Bool) (hx : xs.length = B.length) (x : BitString 4) :
    listXorFn (xs ++ [true]) (B ++ [d]) x = (listXorFn xs B x ^^ d x) := by
  induction B generalizing xs with
  | nil => cases xs with | nil => simp [listXorFn] | cons _ _ => simp at hx
  | cons _ ds ih =>
    cases xs with
    | nil => simp at hx
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      cases b <;> simp [listXorFn, ih bs hx]

/-- Algebraic simulation state `(eval, B, M, L)` of a 4-qubit circuit. -/
abbrev NLState :=
  (BitString 4 → BitString 4) × List (BitString 4 → Bool) ×
    (Fin 4 → List Bool) × (Fin 4 → BitString 4)

/-- Single-gate update for algebraic circuit simulation. -/
@[expose] def stepNLData (st : NLState) (g : NctSwapGate 4) : NLState :=
  let (ev, B, M, L) := st
  let ev' := fun x ↦ g.evalBit (ev x)
  match g with
  | .x _ => (ev', B, M, L)
  | .swap a b _ => (ev', B, fun i ↦ M (Equiv.swap a b i), fun i ↦ L (Equiv.swap a b i))
  | .cx c t _ =>
    (ev', B,
     fun i ↦ if i = t then zipXor (M t) (M c) else M i,
     fun i ↦ if i = t then (fun v ↦ L t v ^^ L c v) else L i)
  | .ccx c₁ c₂ t _ _ _ =>
    let d := nl (fun x ↦ ev x c₁ && ev x c₂)
    (ev', B ++ [d],
     fun i ↦ M i ++ [decide (i = t)],
     fun i ↦ if i = t then
       (fun v ↦ L t v ^^ (ev zeroBS4 c₂ && L c₁ v) ^^
         (ev zeroBS4 c₁ && L c₂ v) ^^ (L c₁ v && L c₂ v))
       else L i)

/-- Algebraic simulation state after executing circuit `C`. -/
@[expose] def circuitNL (C : RevCircuit 4) : NLState :=
  C.foldl stepNLData (id, [], fun _ ↦ [], unitBS4)

/-- Auxiliary lemma `circuitNL_append_singleton` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem circuitNL_append_singleton (D : RevCircuit 4) (g : NctSwapGate 4) :
    circuitNL (D ++ [g]) = stepNLData (circuitNL D) g := by
  simp [circuitNL, List.foldl_append]

private theorem evalBit_x_eq {n : ℕ} (t : Fin n) (v : Fin n → Bool) :
    (NctSwapGate.x t).evalBit v = Function.update v t (!v t) := rfl

private theorem evalBit_cx_eq {n : ℕ} (c t : Fin n) (h : c ≠ t) (v : Fin n → Bool) :
    (NctSwapGate.cx c t h).evalBit v = Function.update v t (v t ^^ v c) := rfl

private theorem evalBit_ccx_eq {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂)
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (v : Fin n → Bool) :
    (NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂).evalBit v =
      Function.update v t (v t ^^ (v c₁ && v c₂)) := rfl

private theorem evalBit_swap_eq {n : ℕ} (a b : Fin n) (h : a ≠ b) (v : Fin n → Bool) :
    (NctSwapGate.swap a b h).evalBit v = v ∘ Equiv.swap a b := rfl

/-- Auxiliary lemma `circuitNL_spec` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem circuitNL_spec (C : RevCircuit 4) :
    (circuitNL C).1 = RevCircuit.evalBit C ∧
    (circuitNL C).2.1.length = RevCircuit.ccnotCount C ∧
    (∀ i, ((circuitNL C).2.2.1 i).length = RevCircuit.ccnotCount C) ∧
    (∀ i, linVec (fun x ↦ RevCircuit.evalBit C x i) = (circuitNL C).2.2.2 i) ∧
    (∀ i x, nl (fun v ↦ RevCircuit.evalBit C v i) x =
      listXorFn ((circuitNL C).2.2.1 i) (circuitNL C).2.1 x) := by
  induction C using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, RevCircuit.ccnotCount_nil.symm,
      fun _ ↦ RevCircuit.ccnotCount_nil.symm, fun i ↦ ?_, fun i x ↦ ?_⟩
    · simpa [circuitNL, RevCircuit.evalBit_nil] using linVec_proj i
    · simpa [circuitNL, listXorFn] using congrFun (nl_proj i) x
  | append_singleton D g ih =>
    rcases ih with ⟨hev, hB, hM, hL, hnl⟩
    rw [circuitNL_append_singleton]
    have hev_step : (stepNLData (circuitNL D) g).1 = RevCircuit.evalBit (D ++ [g]) := by
      funext x
      simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil]
      cases g <;> simp [stepNLData, hev]
    cases g with
    | x t =>
      refine ⟨hev_step, ?_, ?_, ?_, ?_⟩
      · simpa [stepNLData] using hB
      · intro i; simpa [stepNLData] using hM i
      · intro i
        simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil,
          evalBit_x_eq, stepNLData]
        by_cases hi : i = t
        · subst hi; simp only [Function.update_self]; rw [linVec_not, hL i]
        · simp only [Function.update_of_ne hi]; exact hL i
      · intro i x
        simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil,
          evalBit_x_eq, stepNLData]
        by_cases hi : i = t
        · subst hi; simp only [Function.update_self]; rw [congrFun (nl_not _) x, hnl i x]
        · simp only [Function.update_of_ne hi]; exact hnl i x
    | swap a b hab =>
      refine ⟨hev_step, ?_, ?_, ?_, ?_⟩
      · simpa [stepNLData] using hB
      · intro i; simpa [stepNLData] using hM (Equiv.swap a b i)
      · intro i
        simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil,
          evalBit_swap_eq, Function.comp_apply, stepNLData]
        exact hL (Equiv.swap a b i)
      · intro i x
        simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil,
          evalBit_swap_eq, Function.comp_apply, stepNLData]
        exact hnl (Equiv.swap a b i) x
    | cx c t hct =>
      refine ⟨hev_step, ?_, ?_, ?_, ?_⟩
      · simpa [stepNLData] using hB
      · intro i
        simp only [stepNLData, RevCircuit.ccnotCount_append, RevCircuit.ccnotCount_cons_cx,
          RevCircuit.ccnotCount_nil, Nat.add_zero]
        split_ifs
        · rw [zipXor_length, hM t, hM c, min_self]
        · exact hM i
      · intro i
        simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil,
          evalBit_cx_eq, stepNLData]
        by_cases hi : i = t
        · subst hi; simp only [Function.update_self, ↓reduceIte]
          rw [linVec_xor, hL i, hL c]
        · simp only [Function.update_of_ne hi, hi, ↓reduceIte]; exact hL i
      · intro i x
        simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil,
          evalBit_cx_eq, stepNLData]
        by_cases hi : i = t
        · subst hi; simp only [Function.update_self, ↓reduceIte]
          rw [congrFun (nl_xor _ _) x, hnl i x, hnl c x,
            listXorFn_zipXor _ _ _ (by rw [hM i, hB]) (by rw [hM c, hB]) x]
        · simp only [Function.update_of_ne hi, hi, ↓reduceIte]; exact hnl i x
    | ccx c₁ c₂ t h₁₂ h₁ h₂ =>
      refine ⟨hev_step, ?_, ?_, ?_, ?_⟩
      · simp [stepNLData, hB]
      · intro i; simp [stepNLData, hM i]
      · intro i
        simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil,
          evalBit_ccx_eq, stepNLData]
        by_cases hi : i = t
        · subst hi; simp only [Function.update_self, ↓reduceIte]
          funext v
          rw [linVec_xor]
          dsimp only
          have hand := linVec_and (fun x ↦ RevCircuit.evalBit D x c₁)
            (fun x ↦ RevCircuit.evalBit D x c₂) v
          rw [hand, hev, hL i, hL c₁, hL c₂]
          cases (circuitNL D).2.2.2 i v <;> cases RevCircuit.evalBit D zeroBS4 c₁ <;>
            cases RevCircuit.evalBit D zeroBS4 c₂ <;> cases (circuitNL D).2.2.2 c₁ v <;>
            cases (circuitNL D).2.2.2 c₂ v <;> rfl
        · simp only [Function.update_of_ne hi, hi, ↓reduceIte]; exact hL i
      · intro i x
        simp only [RevCircuit.evalBit_append, RevCircuit.evalBit_cons, RevCircuit.evalBit_nil,
          evalBit_ccx_eq, stepNLData]
        by_cases hi : i = t
        · subst hi; simp only [Function.update_self, decide_true]
          rw [congrFun (nl_xor _ _) x, hnl i x, hev,
            listXorFn_append_true _ _ _ (by rw [hM i, hB]) x]
        · simp only [Function.update_of_ne hi, hi, decide_false]
          rw [listXorFn_append_false _ _ _ (by rw [hM i, hB]) x]
          exact hnl i x

/-- Auxiliary lemma `circuitNL_B_prefix` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem circuitNL_B_prefix (D E : RevCircuit 4) :
    ∃ tail, (circuitNL (D ++ E)).2.1 = (circuitNL D).2.1 ++ tail := by
  induction E using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton E g ih =>
    obtain ⟨tail, htail⟩ := ih
    rw [← List.append_assoc, circuitNL_append_singleton]
    cases g <;> simp only [stepNLData, htail]
    · exact ⟨tail, rfl⟩
    · exact ⟨tail, rfl⟩
    · exact ⟨tail ++ [_], List.append_assoc _ _ _⟩
    · exact ⟨tail, rfl⟩

/-- Auxiliary lemma `circuitNL_B_append_ccx` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem circuitNL_B_append_ccx (D E : RevCircuit 4) (c₁ c₂ t : Fin 4)
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    (circuitNL (D ++ [NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂] ++ E)).2.1.getD
        (RevCircuit.ccnotCount D) (fun _ ↦ false) =
      nl (fun x ↦ RevCircuit.evalBit D x c₁ && RevCircuit.evalBit D x c₂) := by
  obtain ⟨tail, htail⟩ := circuitNL_B_prefix (D ++ [NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂]) E
  rw [htail, circuitNL_append_singleton]
  have hspec := circuitNL_spec D
  simp only [stepNLData, hspec.1]
  have hlen : (circuitNL D).2.1.length = RevCircuit.ccnotCount D := hspec.2.1
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [hlen])]
  simp [hlen]

private def countTrue : List Bool → ℕ
  | [] => 0
  | true :: xs => countTrue xs + 1
  | false :: xs => countTrue xs

private theorem countTrue_append (xs ys : List Bool) :
    countTrue (xs ++ ys) = countTrue xs + countTrue ys := by
  induction xs with
  | nil => simp [countTrue]
  | cons x xs ih => cases x <;> simp [countTrue, ih, Nat.add_right_comm]

private theorem countTrue_eq_zero_iff (xs : List Bool) :
    countTrue xs = 0 ↔ ∀ j : ℕ, xs.getD j false = false := by
  induction xs with
  | nil => simp [countTrue]
  | cons x xs ih =>
    cases x
    · simp only [countTrue, ih]
      constructor
      · intro h j; cases j with | zero => rfl | succ k => exact h k
      · intro h k; exact h (k + 1)
    · simp only [countTrue, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff, not_forall]
      exact ⟨0, by simp⟩

private theorem xor4_listXorFn_eq_false (B : List (BitString 4 → Bool))
    (M : Fin 4 → List Bool) (hM : ∀ i, (M i).length = B.length) (m : BitString 4)
    (hm : ∀ j : Fin B.length, xor4 (fun i ↦ m i && (M i).getD j.val false) = false)
    (x : BitString 4) :
    xor4 (fun i ↦ if m i then listXorFn (M i) B x else false) = false := by
  induction B generalizing M with
  | nil =>
    have h0 := List.eq_nil_of_length_eq_zero (hM 0)
    have h1 := List.eq_nil_of_length_eq_zero (hM 1)
    have h2 := List.eq_nil_of_length_eq_zero (hM 2)
    have h3 := List.eq_nil_of_length_eq_zero (hM 3)
    simp [xor4, listXorFn, h0, h1, h2, h3]
  | cons d ds ih =>
    have hcons : ∀ i : Fin 4, ∃ b₀ rest, M i = b₀ :: rest ∧ rest.length = ds.length := by
      intro i
      have hi := hM i
      cases hmi : M i with
      | nil => simp [hmi] at hi
      | cons b₀ rest =>
        simp only [hmi, List.length_cons, Nat.succ.injEq] at hi
        exact ⟨b₀, rest, rfl, hi⟩
    obtain ⟨b0, r0, h0, hr0⟩ := hcons 0
    obtain ⟨b1, r1, h1, hr1⟩ := hcons 1
    obtain ⟨b2, r2, h2, hr2⟩ := hcons 2
    obtain ⟨b3, r3, h3, hr3⟩ := hcons 3
    let M' : Fin 4 → List Bool := ![r0, r1, r2, r3]
    have hM' : ∀ i, (M' i).length = ds.length := by
      intro i; fin_cases i <;> assumption
    have hm0 := hm ⟨0, by simp⟩
    have hm' : ∀ j : Fin ds.length, xor4 (fun i ↦ m i && (M' i).getD j.val false) = false := by
      intro j
      simpa [M', h0, h1, h2, h3, xor4] using hm ⟨j.val + 1, by simp [j.isLt]⟩
    have ihval := ih M' hM' hm'
    have hhead : xor4 (fun i ↦ m i && ![b0, b1, b2, b3] i) = false := by
      have hg : (fun i ↦ m i && ![b0, b1, b2, b3] i) =
          (fun i ↦ m i && (M i).getD 0 false) := by
        funext i; fin_cases i <;> simp [h0, h1, h2, h3]
      rw [hg]; exact hm0
    have hstep : ∀ (mi bi : Bool) (ri : List Bool),
        (if mi then listXorFn (bi :: ri) (d :: ds) x else false) =
          (((mi && bi) && d x) ^^ (if mi then listXorFn ri ds x else false)) := by
      intro mi bi ri; cases mi <;> cases bi <;> simp [listXorFn]
    have hfn : (fun i ↦ if m i then listXorFn (M i) (d :: ds) x else false) =
        (fun i ↦ ((m i && ![b0, b1, b2, b3] i) && d x) ^^
          (if m i then listXorFn (M' i) ds x else false)) := by
      funext i
      fin_cases i
      · simpa [h0, M'] using hstep (m 0) b0 r0
      · simpa [h1, M'] using hstep (m 1) b1 r1
      · simpa [h2, M'] using hstep (m 2) b2 r2
      · simpa [h3, M'] using hstep (m 3) b3 r3
    rw [hfn, xor4_xor]
    have hand : xor4 (fun i ↦ (m i && ![b0, b1, b2, b3] i) && d x) =
        (xor4 (fun i ↦ m i && ![b0, b1, b2, b3] i) && d x) := by
      cases d x <;> simp [xor4]
    rw [hand, hhead, Bool.false_and, ihval]; rfl

private theorem xor4_sum_bool (m₁ m₂ : BitString 4) (f : Fin 4 → Bool) :
    xor4 (fun i ↦ (m₁ i ^^ m₂ i) && f i) =
      (xor4 (fun i ↦ m₁ i && f i) ^^ xor4 (fun i ↦ m₂ i && f i)) := by
  have h : (fun i ↦ (m₁ i ^^ m₂ i) && f i) =
      (fun i ↦ (m₁ i && f i) ^^ (m₂ i && f i)) := by
    funext i; cases m₁ i <;> cases m₂ i <;> cases f i <;> rfl
  rw [h, xor4_xor]

private theorem xor4_listXorFn_eq_single (B : List (BitString 4 → Bool))
    (M : Fin 4 → List Bool) (hB : B.length = 4) (hM : ∀ i, (M i).length = 4)
    (m : BitString 4) (k : Fin 4)
    (hk : ∀ j : Fin 4, xor4 (fun i ↦ m i && (M i).getD j.val false) = decide (j = k))
    (x : BitString 4) :
    xor4 (fun i ↦ if m i then listXorFn (M i) B x else false) =
      B.getD k.val (fun _ ↦ false) x := by
  rcases B with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hB
  have hunpack : ∀ i : Fin 4,
      ∃ r0 r1 r2 r3 : Bool, M i = [r0, r1, r2, r3] := by
    intro i; have hi := hM i
    rcases hm : M i with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩ <;> simp_all
  obtain ⟨r00, r01, r02, r03, hm0⟩ := hunpack 0
  obtain ⟨r10, r11, r12, r13, hm1⟩ := hunpack 1
  obtain ⟨r20, r21, r22, r23, hm2⟩ := hunpack 2
  obtain ⟨r30, r31, r32, r33, hm3⟩ := hunpack 3
  have hcol : ∀ (mi r0 r1 r2 r3 : Bool),
      (if mi then listXorFn [r0, r1, r2, r3] [b0, b1, b2, b3] x else false) =
      ((mi && r0 && b0 x) ^^ (mi && r1 && b1 x) ^^
        (mi && r2 && b2 x) ^^ (mi && r3 && b3 x)) := by
    intro mi r0 r1 r2 r3
    cases mi <;> cases r0 <;> cases r1 <;> cases r2 <;> cases r3 <;>
      simp [listXorFn]
  have hfn : (fun i ↦ if m i then listXorFn (M i) [b0, b1, b2, b3] x else false) =
      fun i ↦ ((m i && (M i).getD 0 false && b0 x) ^^
        (m i && (M i).getD 1 false && b1 x)) ^^
        ((m i && (M i).getD 2 false && b2 x) ^^
        (m i && (M i).getD 3 false && b3 x)) := by
    funext i
    fin_cases i
    · simpa [hm0, Bool.xor_assoc] using hcol (m 0) r00 r01 r02 r03
    · simpa [hm1, Bool.xor_assoc] using hcol (m 1) r10 r11 r12 r13
    · simpa [hm2, Bool.xor_assoc] using hcol (m 2) r20 r21 r22 r23
    · simpa [hm3, Bool.xor_assoc] using hcol (m 3) r30 r31 r32 r33
  rw [hfn, xor4_xor, xor4_xor, xor4_xor]
  have hsc : ∀ (g : Fin 4 → Bool) (bx : Bool), xor4 (fun i ↦ g i && bx) = (xor4 g && bx) := by
    intro g bx; cases bx <;> simp [xor4]
  have hk0 := hk 0; have hk1 := hk 1; have hk2 := hk 2; have hk3 := hk 3
  dsimp at hk0 hk1 hk2 hk3
  rw [hsc _ (b0 x), hsc _ (b1 x), hsc _ (b2 x), hsc _ (b3 x), hk0, hk1, hk2, hk3]
  fin_cases k <;> simp

/-- Auxiliary lemma `mVec_of_presentSboxInv` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem mVec_of_presentSboxInv (C : RevCircuit 4)
    (hccx : RevCircuit.ccnotCount C = 4)
    (hC : ∀ x : BitString 4, RevCircuit.evalBit C x = presentSboxInv x) :
    ∃ mVec : Fin 4 → BitString 4,
      (∀ k : Fin 4, toTT16 ((circuitNL C).2.1.getD k.val (fun _ ↦ false)) =
        yNLTT (bs4ToNat (mVec k))) ∧
      (∀ k : Fin 4, 1 ≤ bs4ToNat (mVec k) ∧ bs4ToNat (mVec k) < 16) ∧
      (∀ k j : Fin 4, xor4 (fun i ↦ mVec k i && ((circuitNL C).2.2.1 i).getD j.val false) =
        decide (j = k)) ∧
      (∀ k : Fin 4, ∀ a b c : Bool,
        mVec k = (fun i ↦ (a && mVec 0 i) ^^ (b && mVec 1 i) ^^ (c && mVec 2 i)) →
        (k.val = 0 → a = false) → (k.val ≤ 1 → b = false) → (k.val ≤ 2 → c = false) →
        False) := by
  have hspec := circuitNL_spec C
  let B := (circuitNL C).2.1
  let M := (circuitNL C).2.2.1
  have hB4 : B.length = 4 := hspec.2.1.trans hccx
  have hM4 : ∀ i, (M i).length = 4 := fun i ↦ (hspec.2.2.1 i).trans hccx
  let phi : BitString 4 → BitString 4 :=
    fun m j ↦ xor4 fun i ↦ m i && (M i).getD j.val false
  have hinj : Function.Injective phi := by
    intro m₁ m₂ hphi
    let m : BitString 4 := fun i ↦ m₁ i ^^ m₂ i
    have hm_zero : m = zeroBS4 := by
      by_contra hne
      have hphi0 : ∀ j : Fin B.length, xor4 (fun i ↦ m i && (M i).getD j.val false) = false := by
        intro j
        have hj := congrFun hphi ⟨j.val, by omega⟩
        dsimp only [phi] at hj
        rw [xor4_sum_bool, hj, Bool.xor_self]
      have hfalse : (fun x ↦ xor4 (fun i ↦ if m i then listXorFn (M i) B x else false)) =
          fun _ ↦ false := by
        funext x; exact xor4_listXorFn_eq_false B M (fun i ↦ by rw [hM4 i, hB4]) m hphi0 x
      have hnl : nl (fun x ↦ xor4 fun i ↦ m i && presentSboxInv x i) =
          fun x ↦ xor4 (fun i ↦ if m i then listXorFn (M i) B x else false) := by
        funext x
        have hcongr : (fun y ↦ xor4 fun i ↦ m i && presentSboxInv y i) =
            (fun y ↦ xor4 fun i ↦ m i && RevCircuit.evalBit C y i) := by
          funext y; congr 1; funext i; rw [hC y]
        rw [hcongr, nl_xor4]
        congr 1; funext i
        cases hmi : m i
        · rfl
        · dsimp only [M, B]; simp [hspec.2.2.2.2 i x]
      exact presentSboxInv_nl_nonzero m hne (hnl.trans hfalse)
    funext i
    have hi := congrFun hm_zero i
    dsimp only [m, zeroBS4] at hi
    cases hm1 : m₁ i <;> cases hm2 : m₂ i <;> simp_all
  have hbij : Function.Bijective phi :=
    (Fintype.bijective_iff_injective_and_card phi).mpr ⟨hinj, rfl⟩
  choose mVec hmVec using fun k : Fin 4 ↦ hbij.2 (unitBS4 k)
  refine ⟨mVec, ?_, ?_, ?_, ?_⟩
  · intro k
    have hnl : B.getD k.val (fun _ ↦ false) =
        nl (fun x ↦ xor4 fun i ↦ mVec k i && presentSboxInv x i) := by
      funext x
      have hcongr : (fun y ↦ xor4 fun i ↦ mVec k i && presentSboxInv y i) =
          (fun y ↦ xor4 fun i ↦ mVec k i && RevCircuit.evalBit C y i) := by
        funext y; congr 1; funext i; rw [hC y]
      rw [hcongr, nl_xor4]
      have hrep : xor4 (fun i ↦ mVec k i && nl (fun v ↦ RevCircuit.evalBit C v i) x) =
          xor4 (fun i ↦ if mVec k i then listXorFn (M i) B x else false) := by
        congr 1; funext i
        cases hmki : mVec k i
        · rfl
        · dsimp only [M, B]; simp [hspec.2.2.2.2 i x]
      have hk_ort : ∀ j : Fin 4, xor4 (fun i ↦ mVec k i && (M i).getD j.val false) =
          decide (j = k) := fun j ↦ by
        have hj := congrFun (hmVec k) j
        simp only [phi, unitBS4] at hj
        rcases eq_or_ne j k with rfl | hne
        · exact hj
        · simpa [hne, hne.symm] using hj
      rw [hrep, xor4_listXorFn_eq_single B M hB4 hM4 (mVec k) k hk_ort x]
    rw [hnl, presentSboxInv_yNL]
  · intro k
    have hlt := bs4ToNat_lt (mVec k)
    have hne0 : mVec k ≠ zeroBS4 := by
      intro hz
      have h0 : phi zeroBS4 = fun _ ↦ false := by
        funext j; simp [phi, zeroBS4, xor4]
      have hmk := hmVec k
      rw [hz, h0] at hmk
      have hk := congrFun hmk k
      simp [unitBS4] at hk
    have hnz : bs4ToNat (mVec k) ≠ 0 := fun hz ↦ hne0 ((bs4ToNat_eq_zero_iff (mVec k)).mp hz)
    omega
  · intro k j
    have hj := congrFun (hmVec k) j
    simp only [phi, unitBS4, M] at hj ⊢
    rcases eq_or_ne j k with rfl | hne
    · exact hj
    · simpa [hne, hne.symm] using hj
  · intro k a b c hlin ha hb hc
    have hphi_lin : phi (mVec k) k =
        ((a && phi (mVec 0) k) ^^ (b && phi (mVec 1) k) ^^ (c && phi (mVec 2) k)) := by
      have hm := congrFun (congrArg phi hlin) k
      dsimp only [phi] at hm ⊢
      have hexp : ∀ i : Fin 4,
          (((a && mVec 0 i) ^^ (b && mVec 1 i) ^^ (c && mVec 2 i)) && (M i).getD k.val false) =
          ((a && (mVec 0 i && (M i).getD k.val false)) ^^
           (b && (mVec 1 i && (M i).getD k.val false)) ^^
           (c && (mVec 2 i && (M i).getD k.val false))) := by
        intro i; cases a <;> cases b <;> cases c <;>
          cases mVec 0 i <;> cases mVec 1 i <;> cases mVec 2 i <;>
          cases (M i).getD k.val false <;> rfl
      have hfn : (fun i ↦
          ((a && mVec 0 i) ^^ (b && mVec 1 i) ^^ (c && mVec 2 i)) && (M i).getD k.val false) =
          (fun i ↦ (a && (mVec 0 i && (M i).getD k.val false)) ^^
            (b && (mVec 1 i && (M i).getD k.val false)) ^^
            (c && (mVec 2 i && (M i).getD k.val false))) := funext hexp
      rw [hfn, xor4_xor, xor4_xor] at hm
      have hsc : ∀ (u : Bool) (g : Fin 4 → Bool),
          xor4 (fun i ↦ u && g i) = (u && xor4 g) := by
        intro u g; cases u <;> simp [xor4]
      rw [hsc, hsc, hsc] at hm
      exact hm
    rw [hmVec k, hmVec 0, hmVec 1, hmVec 2] at hphi_lin
    fin_cases k
    · specialize ha rfl; specialize hb (by decide); specialize hc (by decide)
      simp [unitBS4, ha, hb, hc] at hphi_lin
    · specialize hb (by decide); specialize hc (by decide)
      simp [unitBS4, hb, hc] at hphi_lin
    · specialize hc (by decide)
      simp [unitBS4, hc] at hphi_lin
    · simp [unitBS4] at hphi_lin

/-- Auxiliary lemma `split_first_ccx` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem split_first_ccx (C : RevCircuit 4) (h : 1 ≤ RevCircuit.ccnotCount C) :
    ∃ (C₀ : RevCircuit 4) (c₁ c₂ t : Fin 4) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
      (C_rest : RevCircuit 4),
      C = C₀ ++ [NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂] ++ C_rest ∧
      RevCircuit.ccnotCount C₀ = 0 := by
  induction C with
  | nil => simp at h
  | cons g C ih =>
    cases g with
    | ccx c₁ c₂ t h₁₂ h₁ h₂ =>
      exact ⟨[], c₁, c₂, t, h₁₂, h₁, h₂, C, rfl, RevCircuit.ccnotCount_nil⟩
    | x t =>
      rw [RevCircuit.ccnotCount_cons_x] at h
      obtain ⟨C₀, c₁, c₂, u, h₁₂, h₁, h₂, C_rest, hEq, h0⟩ := ih h
      exact ⟨NctSwapGate.x t :: C₀, c₁, c₂, u, h₁₂, h₁, h₂, C_rest,
        by simp [hEq], by simp [h0]⟩
    | cx c t hct =>
      rw [RevCircuit.ccnotCount_cons_cx] at h
      obtain ⟨C₀, c₁, c₂, u, h₁₂, h₁, h₂, C_rest, hEq, h0⟩ := ih h
      exact ⟨NctSwapGate.cx c t hct :: C₀, c₁, c₂, u, h₁₂, h₁, h₂, C_rest,
        by simp [hEq], by simp [h0]⟩
    | swap a b hab =>
      rw [RevCircuit.ccnotCount_cons_swap] at h
      obtain ⟨C₀, c₁, c₂, u, h₁₂, h₁, h₂, C_rest, hEq, h0⟩ := ih h
      exact ⟨NctSwapGate.swap a b hab :: C₀, c₁, c₂, u, h₁₂, h₁, h₂, C_rest,
        by simp [hEq], by simp [h0]⟩

/-- Auxiliary lemma `nl_linEval` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem nl_linEval (ℓ : BitString 4) : nl (linEval ℓ) = fun _ ↦ false := by
  have h : ∀ l0 l1 l2 l3 x0 x1 x2 x3 : Bool,
      nl (linEval ![l0, l1, l2, l3]) ![x0, x1, x2, x3] = false := by decide
  funext x
  refine forall_bitString4_sb (P := fun v ↦ nl (linEval v) x = false) ?_ ℓ
  intro b0 b1 b2 b3
  refine forall_bitString4_sb (P := fun y ↦ nl (linEval ![b0, b1, b2, b3]) y = false) ?_ x
  intro c0 c1 c2 c3
  exact h b0 b1 b2 b3 c0 c1 c2 c3

private theorem nl_affine_and (b1 b2 : Bool) (ℓ1 ℓ2 : BitString 4) :
    nl (fun x ↦ (b1 ^^ linEval ℓ1 x) && (b2 ^^ linEval ℓ2 x)) =
      nl (fun x ↦ linEval ℓ1 x && linEval ℓ2 x) := by
  have hfn : (fun x ↦ (b1 ^^ linEval ℓ1 x) && (b2 ^^ linEval ℓ2 x)) =
      fun x ↦ ((b1 && b2) ^^ (b1 && linEval ℓ2 x)) ^^
        ((b2 && linEval ℓ1 x) ^^ (linEval ℓ1 x && linEval ℓ2 x)) := by
    funext x; cases b1 <;> cases b2 <;> cases linEval ℓ1 x <;> cases linEval ℓ2 x <;> rfl
  funext x
  rw [hfn, nl_xor, nl_xor, nl_xor, nl_const, nl_and_const, nl_and_const, nl_linEval, nl_linEval]
  simp

/-- Auxiliary lemma `andTT_comm` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem andTT_comm (x y : TT16) : andTT x y = andTT y x := by
  rcases x with ⟨_⟩; rcases y with ⟨_⟩
  simp only [andTT_eq, Bool.and_comm]

/-- Auxiliary lemma `xorTT_comm` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem xorTT_comm (x y : TT16) : xorTT x y = xorTT y x := by
  rcases x with ⟨_⟩; rcases y with ⟨_⟩
  simp only [xorTT_eq, Bool.xor_comm]

/-- Auxiliary lemma `xorTT_assoc` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem xorTT_assoc (x y z : TT16) : xorTT (xorTT x y) z = xorTT x (xorTT y z) := by
  rcases x with ⟨_⟩; rcases y with ⟨_⟩; rcases z with ⟨_⟩
  simp only [xorTT_eq, Bool.xor_assoc]

/-- Auxiliary lemma `xorTT_zero_left` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem xorTT_zero_left (x : TT16) : xorTT ttZero x = x := by
  rcases x with ⟨_⟩; simp only [xorTT_eq, ttZero_eq, Bool.false_xor]

/-- Auxiliary lemma `xorTT_zero_right` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem xorTT_zero_right (x : TT16) : xorTT x ttZero = x := by
  rcases x with ⟨_⟩; simp only [xorTT_eq, ttZero_eq, Bool.xor_false]

/-- Auxiliary lemma `toTT16_const` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem toTT16_const (b : Bool) :
    toTT16 (fun _ ↦ b) = if b then ttAll1 else ttZero := by
  cases b <;> rfl

private def colIsUnit (M : Fin 4 → List Bool) (j : ℕ) : Prop :=
  ∃ i₀ : Fin 4, ∀ i : Fin 4, (M i).getD j false = decide (i = i₀)

private theorem colIsUnit_suffix (D E : RevCircuit 4) (hE : RevCircuit.cnotCount E = 0)
    (hD : ∀ j < (circuitNL D).2.1.length, colIsUnit (circuitNL D).2.2.1 j) :
    ∀ j < (circuitNL (D ++ E)).2.1.length, colIsUnit (circuitNL (D ++ E)).2.2.1 j := by
  induction E using List.reverseRecOn with
  | nil => simpa using hD
  | append_singleton E g ih =>
    rw [RevCircuit.cnotCount_append] at hE
    have hE0 : RevCircuit.cnotCount E = 0 := by omega
    have hDE := ih hE0
    rw [← List.append_assoc, circuitNL_append_singleton]
    have hspec := circuitNL_spec (D ++ E)
    have hBlen : (circuitNL (D ++ E)).2.1.length = RevCircuit.ccnotCount (D ++ E) := hspec.2.1
    cases g with
    | x _ => simpa [stepNLData] using hDE
    | swap a b _ =>
      intro j hj
      obtain ⟨i₀, hi₀⟩ := hDE j (by simpa [stepNLData] using hj)
      refine ⟨Equiv.swap a b i₀, fun i ↦ ?_⟩
      simpa [stepNLData, Equiv.swap_apply_eq_iff] using hi₀ (Equiv.swap a b i)
    | cx _ _ _ => simp at hE
    | ccx _ _ t _ _ _ =>
      intro j hj
      dsimp only [stepNLData] at hj ⊢
      rw [List.length_append, List.length_singleton] at hj
      have hlen : ∀ i, ((circuitNL (D ++ E)).2.2.1 i).length =
          (circuitNL (D ++ E)).2.1.length := fun i ↦ by rw [hspec.2.2.1 i, hBlen]
      by_cases hlt : j < (circuitNL (D ++ E)).2.1.length
      · obtain ⟨i₀, hi₀⟩ := hDE j hlt
        refine ⟨i₀, fun i ↦ ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen i]; exact hlt),
          ← List.getD_eq_getElem?_getD]
        exact hi₀ i
      · have heq : j = (circuitNL (D ++ E)).2.1.length :=
          Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hlt) hj
        subst heq
        refine ⟨t, fun i ↦ ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen i]),
          hlen i, Nat.sub_self]
        simp

private theorem quad_hits_mem_167 (a b m : ℕ) (ha : a < 16) (hb : b < 16)
    (hm1 : 1 ≤ m) (hm2 : m < 16)
    (heq : nlTT (andTT (linTT a) (linTT b)) = yNLTT m) :
    m = 1 ∨ m = 6 ∨ m = 7 := by
  have hall := quad_hits_only_167
  simp only [List.all_eq_true] at hall
  have hmem : ∀ n : ℕ, n < 16 →
      n ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List ℕ) := by
    intro n hn; interval_cases n <;> simp
  have hab := hall a (hmem a ha) b (hmem b hb)
  rw [heq, matchYNL_yNLTT m hm1 hm2] at hab
  simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hab

private theorem yNL1_pair_not_248_apply (b1 b2 : Bool) (a b m : ℕ)
    (ha : a < 16) (hb : b < 16) (hm1 : 1 ≤ m) (hm2 : m < 16)
    (heq : nlTT (andTT (xorTT (if b1 then ttAll1 else ttZero) (xorTT (linTT a) (yNLTT 1)))
        (xorTT (if b2 then ttAll1 else ttZero) (linTT b))) = yNLTT m) :
    m ≠ 2 ∧ m ≠ 4 ∧ m ≠ 8 := by
  have hall := yNL1_pair_not_248
  simp only [List.all_eq_true] at hall
  have hbmem : ∀ x : Bool, x ∈ [false, true] := by intro x; cases x <;> simp
  have hmem : ∀ n : ℕ, n < 16 →
      n ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List ℕ) := by
    intro n hn; interval_cases n <;> simp
  have hres := hall b1 (hbmem b1) b2 (hbmem b2) a (hmem a ha) b (hmem b hb)
  rw [heq, matchYNL_yNLTT m hm1 hm2] at hres
  simp only [Bool.and_eq_true, bne_iff_ne, and_assoc] at hres
  exact hres

private theorem xor4_single_ite (i₀ : Fin 4) (v : Bool) :
    xor4 (fun i ↦ if i = i₀ then v else false) = v := by
  fin_cases i₀ <;> cases v <;> rfl

/-- Auxiliary lemma `cnotCount_C0_two_false` for 4-Toffoli `S⁻¹` circuit analysis. -/
theorem cnotCount_C0_two_false (C C₀ C_rest : RevCircuit 4)
    (c₁ c₂ t : Fin 4) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (hEq : C = C₀ ++ [NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂] ++ C_rest)
    (hC₀_ccx : RevCircuit.ccnotCount C₀ = 0)
    (hCrest_cx : RevCircuit.cnotCount C_rest = 0)
    (hccx : RevCircuit.ccnotCount C = 4)
    (hC : ∀ x : BitString 4, RevCircuit.evalBit C x = presentSboxInv x) :
    False := by
  obtain ⟨mVec, hmTT, hmBound, hmOrt, hmInd⟩ := mVec_of_presentSboxInv C hccx hC
  let D : RevCircuit 4 := C₀ ++ [NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂]
  have hD_unit : ∀ j < (circuitNL D).2.1.length, colIsUnit (circuitNL D).2.2.1 j := by
    have h0 := circuitNL_spec C₀
    have h0_len : (circuitNL C₀).2.1.length = 0 := h0.2.1.trans hC₀_ccx
    have hM0 : ∀ i, (circuitNL C₀).2.2.1 i = [] := fun i ↦
      List.eq_nil_of_length_eq_zero ((h0.2.2.1 i).trans hC₀_ccx)
    intro j hj
    dsimp only [D] at hj ⊢
    rw [circuitNL_append_singleton] at hj ⊢
    simp only [stepNLData, List.length_append, List.length_cons, List.length_nil, h0_len] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨t, fun i ↦ ?_⟩
    simp [stepNLData, hM0 i]
  have hC_unit : ∀ j < (circuitNL C).2.1.length, colIsUnit (circuitNL C).2.2.1 j := by
    rw [hEq]
    exact colIsUnit_suffix D C_rest hCrest_cx hD_unit
  have hC_spec := circuitNL_spec C
  have hB_len : (circuitNL C).2.1.length = 4 := hC_spec.2.1.trans hccx
  have col_unit_fin : ∀ j : Fin 4, ∃ i₀ : Fin 4,
      ∀ i : Fin 4, ((circuitNL C).2.2.1 i).getD j.val false = decide (i = i₀) :=
    fun j ↦ hC_unit j.val (by omega)
  choose colW hcolW using col_unit_fin
  have hdiag : ∀ k j : Fin 4, mVec k (colW j) = decide (j = k) := by
    intro k j
    have ho := hmOrt k j
    have hcol : (fun i ↦ mVec k i && ((circuitNL C).2.2.1 i).getD j.val false) =
        fun i ↦ if i = colW j then mVec k (colW j) else false := by
      funext i; rw [hcolW j i]; by_cases hi : i = colW j <;> simp [hi]
    rw [hcol, xor4_single_ite] at ho
    exact ho
  have hinjW : Function.Injective colW := by
    intro j₁ j₂ hw
    have h1 : decide (j₁ = j₁) = mVec j₁ (colW j₁) := (hdiag j₁ j₁).symm
    have h2 : mVec j₁ (colW j₂) = decide (j₂ = j₁) := hdiag j₁ j₂
    rw [← hw, ← h1] at h2
    simp only [decide_true, eq_comm] at h2
    exact of_decide_eq_true h2.symm
  have hbijW : Function.Bijective colW :=
    (Fintype.bijective_iff_injective_and_card colW).mpr ⟨hinjW, rfl⟩
  have hm_unit : ∀ k : Fin 4, mVec k = unitBS4 (colW k) := by
    intro k
    funext i
    obtain ⟨j, hj⟩ := hbijW.2 i
    subst hj
    rw [hdiag k j]
    simp [unitBS4, hinjW.eq_iff, eq_comm]
  have hm_wt1 : ∀ k : Fin 4,
      bs4ToNat (mVec k) = 1 ∨ bs4ToNat (mVec k) = 2 ∨
      bs4ToNat (mVec k) = 4 ∨ bs4ToNat (mVec k) = 8 := by
    intro k; rw [hm_unit k, bs4ToNat_unit]
    generalize colW k = w
    fin_cases w <;> simp
  have hm0_ne_m1 : bs4ToNat (mVec 0) ≠ bs4ToNat (mVec 1) := by
    intro heq
    have h1 := congrArg bs4 heq
    rw [bs4_bs4ToNat, bs4_bs4ToNat, hm_unit 0, hm_unit 1] at h1
    have h01 : colW 0 = colW 1 := by
      have hthis := congrFun h1 (colW 0)
      simp only [unitBS4, decide_true] at hthis
      exact (of_decide_eq_true hthis.symm).symm
    have hfalse := hmOrt 0 1
    dsimp at hfalse
    have hc1 : xor4 (fun i ↦ mVec 0 i && ((circuitNL C).2.2.1 i).getD 1 false) =
        mVec 0 (colW 1) := by
      have hcol : (fun i ↦ mVec 0 i && ((circuitNL C).2.2.1 i).getD 1 false) =
          fun i ↦ if i = colW 1 then mVec 0 (colW 1) else false := by
        funext i
        have hc := hcolW 1 i
        dsimp at hc
        rw [hc]
        by_cases hi : i = colW 1 <;> simp [hi]
      rw [hcol, xor4_single_ite]
    rw [hc1, ← h01, hm_unit 0] at hfalse
    simp [unitBS4] at hfalse
  have hB0_eq : (circuitNL C).2.1.getD 0 (fun _ ↦ false) =
      nl (fun x ↦ RevCircuit.evalBit C₀ x c₁ && RevCircuit.evalBit C₀ x c₂) := by
    rw [hEq, ← hC₀_ccx]
    exact circuitNL_B_append_ccx C₀ C_rest c₁ c₂ t h₁₂ h₁ h₂
  have hm0_val : bs4ToNat (mVec 0) = 1 := by
    have hspec0 := circuitNL_spec C₀
    have hnl0 : ∀ i, nl (fun x ↦ RevCircuit.evalBit C₀ x i) = fun _ ↦ false := by
      intro i; funext x
      have hM0 : (circuitNL C₀).2.2.1 i = [] :=
        List.eq_nil_of_length_eq_zero ((hspec0.2.2.1 i).trans hC₀_ccx)
      simp [hspec0.2.2.2.2 i x, hM0, listXorFn]
    have hev : ∀ i x, RevCircuit.evalBit C₀ x i =
        (RevCircuit.evalBit C₀ zeroBS4 i ^^
          linEval (linVec (fun y ↦ RevCircuit.evalBit C₀ y i)) x) := by
      intro i x
      conv_lhs => rw [eval_eq_lin_nl (fun y ↦ RevCircuit.evalBit C₀ y i) x, hnl0 i]
      simp
    have hfn : (fun x ↦ RevCircuit.evalBit C₀ x c₁ && RevCircuit.evalBit C₀ x c₂) =
        fun x ↦ (RevCircuit.evalBit C₀ zeroBS4 c₁ ^^
          linEval (linVec (fun y ↦ RevCircuit.evalBit C₀ y c₁)) x) &&
          (RevCircuit.evalBit C₀ zeroBS4 c₂ ^^
          linEval (linVec (fun y ↦ RevCircuit.evalBit C₀ y c₂)) x) := by
      funext x; rw [hev c₁ x, hev c₂ x]
    rw [hfn, nl_affine_and] at hB0_eq
    have hTT := hmTT 0
    change toTT16 ((circuitNL C).2.1.getD 0 (fun _ ↦ false)) = yNLTT (bs4ToNat (mVec 0)) at hTT
    rw [hB0_eq, toTT16_nl, toTT16_and, toTT16_linEval, toTT16_linEval] at hTT
    have h167 := quad_hits_mem_167 _ _ _ (bs4ToNat_lt _) (bs4ToNat_lt _)
      (hmBound 0).1 (hmBound 0).2 hTT
    rcases hm_wt1 0 with h | h | h | h <;> rcases h167 with h' | h' | h' <;> omega
  have hCrest_ccx : 1 ≤ RevCircuit.ccnotCount C_rest := by
    have := hccx
    rw [hEq] at this
    simp [RevCircuit.ccnotCount_append, hC₀_ccx] at this
    omega
  obtain ⟨D₁, c₁', c₂', t', h₁₂', h₁', h₂', E₂, hCrest_eq, hD₁_ccx⟩ :=
    split_first_ccx C_rest hCrest_ccx
  have hD₁_cx : RevCircuit.cnotCount D₁ = 0 := by
    rw [hCrest_eq] at hCrest_cx
    simp [RevCircuit.cnotCount_append] at hCrest_cx
    omega
  let P : RevCircuit 4 := C₀ ++ [NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂] ++ D₁
  have hP_ccx : RevCircuit.ccnotCount P = 1 := by
    simp [P, RevCircuit.ccnotCount_append, hC₀_ccx, hD₁_ccx]
  have hC_P : C = P ++ [NctSwapGate.ccx c₁' c₂' t' h₁₂' h₁' h₂'] ++ E₂ := by
    rw [hEq, hCrest_eq]
    simp [P, List.append_assoc]
  have hB1_eq : (circuitNL C).2.1.getD 1 (fun _ ↦ false) =
      nl (fun x ↦ RevCircuit.evalBit P x c₁' && RevCircuit.evalBit P x c₂') := by
    rw [hC_P, ← hP_ccx]
    exact circuitNL_B_append_ccx P E₂ c₁' c₂' t' h₁₂' h₁' h₂'
  have hP_len : (circuitNL P).2.1.length = 1 := (circuitNL_spec P).2.1.trans hP_ccx
  have hP_unit : colIsUnit (circuitNL P).2.2.1 0 := by
    have hP_eq : P = D ++ D₁ := by simp [P, D]
    rw [hP_eq]
    exact colIsUnit_suffix D D₁ hD₁_cx hD_unit 0 (by rw [← hP_eq, hP_len]; omega)
  obtain ⟨iStar, hiStar⟩ := hP_unit
  have hP_B0 : (circuitNL P).2.1.getD 0 (fun _ ↦ false) =
      (circuitNL C).2.1.getD 0 (fun _ ↦ false) := by
    have hC_P' : C = P ++ ([NctSwapGate.ccx c₁' c₂' t' h₁₂' h₁' h₂'] ++ E₂) := by
      rw [hC_P, List.append_assoc]
    obtain ⟨tl, htl⟩ := circuitNL_B_prefix P ([NctSwapGate.ccx c₁' c₂' t' h₁₂' h₁' h₂'] ++ E₂)
    rw [← hC_P'] at htl
    rw [htl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  have hP_eval : ∀ i : Fin 4,
      (i ≠ iStar → nl (fun x ↦ RevCircuit.evalBit P x i) = fun _ ↦ false) ∧
      (i = iStar → toTT16 (nl (fun x ↦ RevCircuit.evalBit P x i)) = yNLTT 1) := by
    intro i
    have hspecP := circuitNL_spec P
    have hMi_len : ((circuitNL P).2.2.1 i).length = 1 := (hspecP.2.2.1 i).trans hP_ccx
    rcases hBP : (circuitNL P).2.1 with _ | ⟨d0, _ | _⟩
    · rw [hBP] at hP_len; simp at hP_len
    · rcases hm_list : (circuitNL P).2.2.1 i with _ | ⟨b, _ | _⟩
      · rw [hm_list] at hMi_len; simp at hMi_len
      · constructor
        · intro hne; funext x
          have hb := hiStar i
          rw [hm_list] at hb
          have hbF : b = false := by simpa [hne] using hb
          rw [hspecP.2.2.2.2 i x, hm_list, hBP, hbF]
          rfl
        · intro heq
          rw [heq] at hm_list ⊢
          have hb := hiStar iStar
          rw [hm_list] at hb
          have hbT : b = true := by simpa using hb
          have hnl_eq : nl (fun x ↦ RevCircuit.evalBit P x iStar) = d0 := by
            funext x; rw [hspecP.2.2.2.2 iStar x, hm_list, hBP, hbT]
            simp [listXorFn]
          rw [hnl_eq]
          have hd0 : d0 = (circuitNL C).2.1.getD 0 (fun _ ↦ false) := by
            simpa [hBP] using hP_B0
          rw [hd0]
          have hTT0 := hmTT 0
          change toTT16 ((circuitNL C).2.1.getD 0 (fun _ ↦ false)) =
            yNLTT (bs4ToNat (mVec 0)) at hTT0
          rw [hm0_val] at hTT0
          exact hTT0
      · rw [hm_list] at hMi_len; simp at hMi_len
    · rw [hBP] at hP_len; simp at hP_len
  have hm1_248 : bs4ToNat (mVec 1) = 2 ∨ bs4ToNat (mVec 1) = 4 ∨ bs4ToNat (mVec 1) = 8 := by
    rcases hm_wt1 1 with h | h | h | h
    · exact False.elim (hm0_ne_m1 (hm0_val.trans h.symm))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  by_cases hc1 : c₁' = iStar
  · have hc2 : c₂' ≠ iStar := by rw [← hc1]; exact h₁₂'.symm
    have hTT := hmTT 1
    change toTT16 ((circuitNL C).2.1.getD 1 (fun _ ↦ false)) = yNLTT (bs4ToNat (mVec 1)) at hTT
    rw [hB1_eq, toTT16_nl, toTT16_and] at hTT
    have hev1 : toTT16 (fun x ↦ RevCircuit.evalBit P x c₁') =
        xorTT (if RevCircuit.evalBit P zeroBS4 c₁' then ttAll1 else ttZero)
          (xorTT (linTT (bs4ToNat (linVec (fun y ↦ RevCircuit.evalBit P y c₁')))) (yNLTT 1)) := by
      have hfn1 : (fun x ↦ RevCircuit.evalBit P x c₁') =
          fun x ↦ RevCircuit.evalBit P zeroBS4 c₁' ^^
            (linEval (linVec (fun y ↦ RevCircuit.evalBit P y c₁')) x ^^
             nl (fun y ↦ RevCircuit.evalBit P y c₁') x) := by
        funext x; rw [eval_eq_lin_nl (fun y ↦ RevCircuit.evalBit P y c₁') x, Bool.xor_assoc]
      conv_lhs => rw [hfn1]
      rw [toTT16_xor, toTT16_xor, toTT16_const, toTT16_linEval, (hP_eval c₁').2 hc1]
    have hev2 : toTT16 (fun x ↦ RevCircuit.evalBit P x c₂') =
        xorTT (if RevCircuit.evalBit P zeroBS4 c₂' then ttAll1 else ttZero)
          (linTT (bs4ToNat (linVec (fun y ↦ RevCircuit.evalBit P y c₂')))) := by
      have hfn2 : (fun x ↦ RevCircuit.evalBit P x c₂') =
          fun x ↦ RevCircuit.evalBit P zeroBS4 c₂' ^^
            linEval (linVec (fun y ↦ RevCircuit.evalBit P y c₂')) x := by
        funext x
        conv_lhs => rw [eval_eq_lin_nl (fun y ↦ RevCircuit.evalBit P y c₂') x,
          (hP_eval c₂').1 hc2]
        simp
      conv_lhs => rw [hfn2]
      rw [toTT16_xor, toTT16_const, toTT16_linEval]
    rw [hev1, hev2] at hTT
    have hnot := yNL1_pair_not_248_apply _ _ _ _ _ (bs4ToNat_lt _) (bs4ToNat_lt _)
      (hmBound 1).1 (hmBound 1).2 hTT
    rcases hm1_248 with h | h | h <;> simp [h] at hnot
  · by_cases hc2 : c₂' = iStar
    · have hTT := hmTT 1
      change toTT16 ((circuitNL C).2.1.getD 1 (fun _ ↦ false)) = yNLTT (bs4ToNat (mVec 1)) at hTT
      rw [hB1_eq, toTT16_nl, toTT16_and, andTT_comm] at hTT
      have hev2 : toTT16 (fun x ↦ RevCircuit.evalBit P x c₂') =
          xorTT (if RevCircuit.evalBit P zeroBS4 c₂' then ttAll1 else ttZero)
            (xorTT (linTT (bs4ToNat (linVec (fun y ↦ RevCircuit.evalBit P y c₂'))))
              (yNLTT 1)) := by
        have hfn2 : (fun x ↦ RevCircuit.evalBit P x c₂') =
            fun x ↦ RevCircuit.evalBit P zeroBS4 c₂' ^^
              (linEval (linVec (fun y ↦ RevCircuit.evalBit P y c₂')) x ^^
               nl (fun y ↦ RevCircuit.evalBit P y c₂') x) := by
          funext x; rw [eval_eq_lin_nl (fun y ↦ RevCircuit.evalBit P y c₂') x, Bool.xor_assoc]
        conv_lhs => rw [hfn2]
        rw [toTT16_xor, toTT16_xor, toTT16_const, toTT16_linEval, (hP_eval c₂').2 hc2]
      have hev1 : toTT16 (fun x ↦ RevCircuit.evalBit P x c₁') =
          xorTT (if RevCircuit.evalBit P zeroBS4 c₁' then ttAll1 else ttZero)
            (linTT (bs4ToNat (linVec (fun y ↦ RevCircuit.evalBit P y c₁')))) := by
        have hfn1 : (fun x ↦ RevCircuit.evalBit P x c₁') =
            fun x ↦ RevCircuit.evalBit P zeroBS4 c₁' ^^
              linEval (linVec (fun y ↦ RevCircuit.evalBit P y c₁')) x := by
          funext x
          conv_lhs => rw [eval_eq_lin_nl (fun y ↦ RevCircuit.evalBit P y c₁') x,
            (hP_eval c₁').1 hc1]
          simp
        conv_lhs => rw [hfn1]
        rw [toTT16_xor, toTT16_const, toTT16_linEval]
      rw [hev2, hev1] at hTT
      have hnot := yNL1_pair_not_248_apply _ _ _ _ _ (bs4ToNat_lt _) (bs4ToNat_lt _)
        (hmBound 1).1 (hmBound 1).2 hTT
      rcases hm1_248 with h | h | h <;> simp [h] at hnot
    · have hfn : (fun x ↦ RevCircuit.evalBit P x c₁' && RevCircuit.evalBit P x c₂') =
          fun x ↦ (RevCircuit.evalBit P zeroBS4 c₁' ^^
            linEval (linVec (fun y ↦ RevCircuit.evalBit P y c₁')) x) &&
            (RevCircuit.evalBit P zeroBS4 c₂' ^^
            linEval (linVec (fun y ↦ RevCircuit.evalBit P y c₂')) x) := by
        funext x
        conv_lhs =>
          rw [eval_eq_lin_nl (fun y ↦ RevCircuit.evalBit P y c₁') x, (hP_eval c₁').1 hc1,
            eval_eq_lin_nl (fun y ↦ RevCircuit.evalBit P y c₂') x, (hP_eval c₂').1 hc2]
        simp
      rw [hfn, nl_affine_and] at hB1_eq
      have hTT := hmTT 1
      change toTT16 ((circuitNL C).2.1.getD 1 (fun _ ↦ false)) = yNLTT (bs4ToNat (mVec 1)) at hTT
      rw [hB1_eq, toTT16_nl, toTT16_and, toTT16_linEval, toTT16_linEval] at hTT
      have h167 := quad_hits_mem_167 _ _ _ (bs4ToNat_lt _) (bs4ToNat_lt _)
        (hmBound 1).1 (hmBound 1).2 hTT
      rcases hm1_248 with h | h | h <;> rcases h167 with h' | h' | h' <;> omega

end Papers.arxiv_2412_10835
