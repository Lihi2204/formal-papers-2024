module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystyna Mruczek-Nasieniewska, Mateusz
   Klonowski, "Decomposition of P{\l}onka sums into direct systems", arXiv:2402.14681,
   https://arxiv.org/abs/2402.14681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2402_14681.DecompositionTheorem

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Appendix Examples (Magma Signature)

This module formalizes the magma-signature examples from the Appendix of Mruczek-Nasieniewska and
Klonowski, *Decomposition of Płonka sums into direct systems* (`arXiv:2402.14681`), using standard
Lean axioms only.

## Main declarations

- `MagmaOp`, `magmaLang`, `magmaLang_hasArityGE2`: magma signature `⟨*⟩`.
- `pnatEquivPlonkaSum`, `pnat_isNontrivialPlonkaSum`, `pnat_isoSub_eq`, `pnat_isoSub_card`:
  odd/even magma on `ℕ+`.
- `A4`, `a4_isoSub_eq`, `a4_no_hom_comp2_comp3`, `a4EquivPlonkaSum`, `a4_isNontrivialPlonkaSum`.
- `A5`, `a5_isoSub_eq`, `a5Phi`, `a5Phi_not_isPHom`, `a5EquivPlonkaSum`, `a5_isNontrivialPlonkaSum`.
- `A6`, `a6_isoSub_eq`, `a6Frame`, `a6Phi12_isPHom`–`a6Psi23_isPHom`, `a6System`,
  `a6System_injective`, `a6_isNontrivialPlonkaSum`.

## Source correspondence

- Example 33 (`Przyklad-Nieskonczona-SP`): `pnatMul`, `pnat_isoSub_eq`, `pnat_isoSub_finite`,
  `pnat_isoSub_card`, `pnatEquivPlonkaSum`, `pnat_isNontrivialPlonkaSum`.
- Example 34 (`Przyklad4`, Table `Def.oper.A4`): `A4`, `a4_isoSub_eq`, `a4_no_hom_comp2_comp3`,
  `a4_no_hom_iso2_comp3`, `a4EquivPlonkaSum`, `a4_isNontrivialPlonkaSum`.
- Example 35 (`Przyklad5`, Table `Def.oper.A5`) & Example 36 (`Przyklad-P-hom`, magma clause):
  `A5`, `a5_isoSub_eq`, `a5Phi`, `a5Phi_not_isPHom`, `a5EquivPlonkaSum`, `a5_isNontrivialPlonkaSum`.
- Example 37 (`Przyk.:P-homomorfizmy`, Table `Def.oper.A6`): `A6`, `a6_isoSub_eq`, `a6Frame`,
  `a6Phi12_isPHom`, `a6Psi12_isPHom`, `a6Phi23_isPHom`, `a6Psi23_isPHom`, `a6System`,
  `a6System_injective`, `a6_isNontrivialPlonkaSum`.
-/

public section

namespace Papers.arxiv_2402_14681

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section MagmaLanguage

/-- Operation symbol for the magma signature `⟨*⟩`. -/
inductive MagmaOp : ℕ → Type
  | mul : MagmaOp 2
  deriving DecidableEq

/-- First-order algebraic language `⟨*⟩` with one binary operation symbol. -/
@[expose] def magmaLang : Language.{0, 0} where
  Functions := MagmaOp
  Relations _ := Empty

instance : magmaLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance : IsEmpty magmaLang.Constants where
  false f := nomatch f

/-- `magmaLang` has a binary operation `*`, hence satisfies `HasArityGE2`. -/
theorem magmaLang_hasArityGE2 : HasArityGE2 magmaLang :=
  ⟨2, le_rfl, ⟨.mul⟩⟩

private lemma finset_sup'_fin2 {ι : Type*} [SemilatticeSup ι] (f : Fin 2 → ι) :
    Finset.sup' Finset.univ Finset.univ_nonempty f = f 0 ⊔ f 1 := by
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [h]

private lemma fin_isoSub_finite {L : Language.{0, 0}} {M : Type} [L.Structure M] [Finite M] :
    Finite (IsoSub L M) :=
  Finite.of_injective (fun B : IsoSub L M ↦ (B : Set M)) SetLike.coe_injective

private def subHomOfEq {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {B C : L.Substructure M} (h : B = C) : B →[L] C :=
  h ▸ Hom.id L B

private lemma subHomOfEq_coe {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {B C : L.Substructure M} (h : B = C) (x : B) :
    (subHomOfEq h x : M) = x.1 := by
  subst h; rfl

private lemma isoSystem_hom_eq_of_eq {L : Language.{0, 0}} [IsEmpty L.Constants]
    {hAr : HasArityGE2 L} {M : Type} [L.Structure M] [Nonempty M] [Finite (IsoSub L M)]
    {F : IsolatedFrame L M}
    {h₁ h₂ : ∀ ⦃i j : F.Elem⦄, i ≤ j → F.compSub hAr i →[L] F.compSub hAr j}
    {s₁ : IsSoundPHomSet hAr F h₁} {s₂ : IsSoundPHomSet hAr F h₂}
    (heq : (⟨F, h₁, s₁⟩ : IsolatedSystem hAr M) = ⟨F, h₂, s₂⟩) : h₁ = h₂ := by
  cases heq; rfl

private lemma plonkaSum_sub_ext {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {ι : Type*} [SemilatticeSup ι] {S : ι → L.Substructure M}
    {f : ∀ i j, i ≤ j → S i →[L] S j}
    {p q : PlonkaSum (L := L) (fun i ↦ S i) f}
    (hfst : p.fst = q.fst) (hsnd : (p.snd : M) = (q.snd : M)) : p = q := by
  rcases p with ⟨⟨i, ⟨x, hx⟩⟩⟩; rcases q with ⟨⟨j, ⟨y, hy⟩⟩⟩
  change i = j at hfst; subst hfst
  change x = y at hsnd; subst hsnd; rfl

end MagmaLanguage

/-! ## Odd/even magma on `ℕ+` -/

section ExamplePNat

/-- Positive natural number `2 : ℕ+`. -/
@[expose] def pnatTwo : ℕ+ := ⟨2, by decide⟩

/-- Magma operation on `ℕ+`: `n * m = 1` if `n, m` are both odd, and `2` otherwise. -/
@[expose] def pnatMul (n m : ℕ+) : ℕ+ :=
  if ¬Even (n : ℕ) ∧ ¬Even (m : ℕ) then 1 else pnatTwo

instance instMagmaPNat : magmaLang.Structure ℕ+ where
  funMap
    | .mul, a => pnatMul (a 0) (a 1)
  RelMap r _ := nomatch r

private lemma not_even_one_pnat : ¬Even ((1 : ℕ+) : ℕ) := by decide

private lemma even_two_pnat : Even (pnatTwo : ℕ) := by decide

private lemma pnatMul_of_odd {n m : ℕ+} (hn : ¬Even (n : ℕ)) (hm : ¬Even (m : ℕ)) :
    pnatMul n m = 1 := by
  dsimp only [pnatMul]; exact ite_eq_left_iff.mpr (fun h ↦ (h ⟨hn, hm⟩).elim)

private lemma pnatMul_of_even_left {n m : ℕ+} (hn : Even (n : ℕ)) :
    pnatMul n m = pnatTwo := by
  dsimp only [pnatMul]; exact ite_eq_right_iff.mpr (fun h ↦ (h.1 hn).elim)

private lemma pnatMul_of_even_right {n m : ℕ+} (hm : Even (m : ℕ)) :
    pnatMul n m = pnatTwo := by
  dsimp only [pnatMul]; exact ite_eq_right_iff.mpr (fun h ↦ (h.2 hm).elim)

/-- Subalgebra `A₁ = 𝕆` of odd positive integers. -/
def pnatOddSub : magmaLang.Substructure ℕ+ where
  carrier := {n : ℕ+ | ¬Even (n : ℕ)}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul =>
      change ¬Even (pnatMul (a 0) (a 1) : ℕ)
      rw [pnatMul_of_odd (ha 0) (ha 1)]
      exact not_even_one_pnat

@[simp] theorem mem_pnatOddSub (n : ℕ+) : n ∈ pnatOddSub ↔ ¬Even (n : ℕ) := Iff.rfl

/-- Subalgebra `A₂ = 𝔼` of even positive integers. -/
def pnatEvenSub : magmaLang.Substructure ℕ+ where
  carrier := {n : ℕ+ | Even (n : ℕ)}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul =>
      change Even (pnatMul (a 0) (a 1) : ℕ)
      rw [pnatMul_of_even_left (ha 0)]
      exact even_two_pnat

@[simp] theorem mem_pnatEvenSub (n : ℕ+) : n ∈ pnatEvenSub ↔ Even (n : ℕ) := Iff.rfl

/-- Isolated subalgebra `𝕆` of `ℕ+`. -/
def pnatOddIso : IsoSub magmaLang ℕ+ where
  toSubstructure := pnatOddSub
  isIsolated := isIsolated_of_mem_of_funMap_mem ⟨1, not_even_one_pnat⟩ fun {n} fn a hfa i ↦ by
    cases fn with
    | mul =>
      change ¬Even (pnatMul (a 0) (a 1) : ℕ) at hfa
      by_cases h0 : Even (a 0 : ℕ)
      · rw [pnatMul_of_even_left h0] at hfa; exact (hfa even_two_pnat).elim
      · by_cases h1 : Even (a 1 : ℕ)
        · rw [pnatMul_of_even_right h1] at hfa; exact (hfa even_two_pnat).elim
        · fin_cases i
          · exact h0
          · exact h1

@[simp] theorem pnatOddIso_toSubstructure : pnatOddIso.toSubstructure = pnatOddSub :=
  Substructure.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_pnatOddIso (n : ℕ+) : n ∈ pnatOddIso ↔ ¬Even (n : ℕ) := Iff.rfl

/-- `𝔼` is not isolated with respect to `ℕ+`. -/
theorem pnatEvenSub_not_isIsolated : ¬IsIsolated magmaLang pnatEvenSub := by
  intro h
  have hmem : funMap (L := magmaLang) .mul ![1, pnatTwo] ∈ pnatEvenSub := by
    change Even (pnatMul 1 pnatTwo : ℕ)
    rw [pnatMul_of_even_right even_two_pnat]
    exact even_two_pnat
  have h1 : (1 : ℕ+) ∈ pnatEvenSub := h.mem_of_funMap_mem (fn := .mul) ![1, pnatTwo] hmem 0
  exact not_even_one_pnat h1

/-- The only isolated subalgebras of `ℕ+` are `𝕆` and `⊤`. -/
theorem pnat_isoSub_eq (B : IsoSub magmaLang ℕ+) :
    B = pnatOddIso ∨ B = ⊤ := by
  have hmul : ∀ x y : ℕ+, x ∈ B → y ∈ B → pnatMul x y ∈ B := fun x y hx hy ↦
    B.toSubstructure.fun_mem (f := .mul) (x := ![x, y]) (fun i ↦ by fin_cases i; exacts [hx, hy])
  by_cases hev : ∃ m : ℕ+, m ∈ B ∧ Even (m : ℕ)
  · obtain ⟨m, hmB, hmEv⟩ := hev
    have h2 : pnatTwo ∈ B := by
      have hm := hmul m m hmB hmB
      rwa [pnatMul_of_even_left hmEv] at hm
    right
    ext x
    simp only [top_toSubstructure, Substructure.mem_top, iff_true]
    have hx2 : funMap (L := magmaLang) .mul ![x, pnatTwo] ∈ B := by
      change pnatMul x pnatTwo ∈ B
      rw [pnatMul_of_even_right even_two_pnat]
      exact h2
    exact B.isIsolated.mem_of_funMap_mem (fn := .mul) ![x, pnatTwo] hx2 0
  · have hno : ∀ m : ℕ+, m ∈ B → ¬Even (m : ℕ) := fun m hmB hmEv ↦ hev ⟨m, hmB, hmEv⟩
    obtain ⟨m, hmB⟩ := B.isIsolated.nonempty
    have hmOdd : ¬Even (m : ℕ) := hno m hmB
    have h1 : (1 : ℕ+) ∈ B := by
      have hm := hmul m m hmB hmB
      rwa [pnatMul_of_odd hmOdd hmOdd] at hm
    left
    ext x
    constructor
    · exact fun hx ↦ hno x hx
    · intro hxOdd
      have hx1 : funMap (L := magmaLang) .mul ![x, (1 : ℕ+)] ∈ B := by
        change pnatMul x 1 ∈ B
        rw [pnatMul_of_odd hxOdd not_even_one_pnat]
        exact h1
      exact B.isIsolated.mem_of_funMap_mem (fn := .mul) ![x, (1 : ℕ+)] hx1 0

/-- `IsoSub magmaLang ℕ+` is finite. -/
theorem pnat_isoSub_finite : Finite (IsoSub magmaLang ℕ+) := by
  have hsurj :
      Function.Surjective (fun b : Bool ↦ if b then (⊤ : IsoSub magmaLang ℕ+) else pnatOddIso) := by
    intro B
    rcases pnat_isoSub_eq B with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  exact Finite.of_surjective _ hsurj

/-- There are exactly `2` isolated subalgebras of `ℕ+`. -/
theorem pnat_isoSub_card : Nat.card (IsoSub magmaLang ℕ+) = 2 := by
  have hne : pnatOddIso ≠ ⊤ := by
    intro h
    have h2 : pnatTwo ∈ pnatOddIso := h ▸ trivial
    exact h2 even_two_pnat
  let e : Bool ≃ IsoSub magmaLang ℕ+ :=
    { toFun := fun b ↦ if b then ⊤ else pnatOddIso
      invFun := fun B ↦ let _ := Classical.propDecidable; if B = ⊤ then true else false
      left_inv := fun b ↦ by cases b <;> simp [hne]
      right_inv := fun B ↦ by rcases pnat_isoSub_eq B with rfl | rfl <;> simp [hne] }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  decide

/-- Components `G 0 = 𝕆`, `G 1 = 𝔼` of the direct system for `ℕ+`. -/
@[expose] def pnatComp : Fin 2 → magmaLang.Substructure ℕ+
  | 0 => pnatOddSub
  | 1 => pnatEvenSub

/-- Transition homomorphism `φ₁₂ : 𝕆 → 𝔼` given by `n ↦ n + 1`. -/
def pnatPhi12 : pnatOddSub →[magmaLang] pnatEvenSub where
  toFun n := ⟨⟨n.1.1 + 1, Nat.succ_pos _⟩, by
    change Even (n.1.1 + 1)
    rw [Nat.even_add_one]
    exact n.2⟩
  map_fun' {n} fn a := by
    cases fn with
    | mul =>
      apply Subtype.ext
      have h0 : ¬Even ((a 0).1 : ℕ) := (a 0).2
      have h1 : ¬Even ((a 1).1 : ℕ) := (a 1).2
      let x0 : ℕ+ := ⟨(a 0).1.1 + 1, Nat.succ_pos _⟩
      let x1 : ℕ+ := ⟨(a 1).1.1 + 1, Nat.succ_pos _⟩
      have hev0 : Even (x0 : ℕ) := Nat.even_add_one.mpr h0
      change (⟨(pnatMul (a 0).1 (a 1).1 : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+) = pnatMul x0 x1
      rw [pnatMul_of_odd h0 h1, pnatMul_of_even_left hev0]
      rfl
  map_rel' r _ := nomatch r

/-- Direct system homomorphisms on `Fin 2` for `ℕ+`. -/
def pnatDSHom : ∀ i j : Fin 2, i ≤ j → pnatComp i →[magmaLang] pnatComp j
  | 0, 0, _ => Hom.id magmaLang (pnatComp 0)
  | 0, 1, _ => pnatPhi12
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => Hom.id magmaLang (pnatComp 1)

private lemma pnatDSHom_coe {i j : Fin 2} (h : i ≤ j) (x : pnatComp i) :
    (pnatDSHom i j h x : ℕ+) = if i = j then x.1 else ⟨(x.1 : ℕ) + 1, Nat.succ_pos _⟩ := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact absurd h (by decide)
  · rfl

instance : DirectedSystem (fun i : Fin 2 ↦ pnatComp i) (fun _ _ h ↦ pnatDSHom _ _ h) where
  map_self i x := by fin_cases i <;> rfl
  map_map k j i hij hjk x := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | rfl | exact absurd hij (by decide) | exact absurd hjk (by decide)

instance : ∀ i : Fin 2, Nonempty (pnatComp i)
  | 0 => ⟨⟨1, not_even_one_pnat⟩⟩
  | 1 => ⟨⟨pnatTwo, even_two_pnat⟩⟩

private def pnatToPS (n : ℕ+) :
    PlonkaSum (L := magmaLang) (fun i : Fin 2 ↦ pnatComp i) pnatDSHom :=
  if h : Even (n : ℕ) then PlonkaSum.mk' 1 ⟨n, h⟩ else PlonkaSum.mk' 0 ⟨n, h⟩

private lemma pnatToPS_fst (n : ℕ+) :
    (pnatToPS n).fst = if Even (n : ℕ) then 1 else 0 := by
  by_cases h : Even (n : ℕ) <;> simp [pnatToPS, h]

private lemma pnatToPS_snd_val (n : ℕ+) : (pnatToPS n).snd.1 = n := by
  by_cases h : Even (n : ℕ)
  · have hp : pnatToPS n = PlonkaSum.mk' 1 ⟨n, h⟩ := by simp [pnatToPS, h]
    rw [hp]; rfl
  · have hp : pnatToPS n = PlonkaSum.mk' 0 ⟨n, h⟩ := by simp [pnatToPS, h]
    rw [hp]; rfl

/-- `ℕ+` is isomorphic to the Płonka sum of `(𝕆, 𝔼, n ↦ n + 1)`. -/
def pnatEquivPlonkaSum :
    ℕ+ ≃[magmaLang] PlonkaSum (L := magmaLang) (fun i : Fin 2 ↦ pnatComp i) pnatDSHom where
  toFun := pnatToPS
  invFun p := p.snd.1
  left_inv := pnatToPS_snd_val
  right_inv p := by
    rcases p with ⟨⟨i, ⟨x, hx⟩⟩⟩
    fin_cases i
    · have h : ¬Even (x : ℕ) := hx
      change pnatToPS x = PlonkaSum.mk' 0 ⟨x, hx⟩
      simp [pnatToPS, h]
    · have h : Even (x : ℕ) := hx
      change pnatToPS x = PlonkaSum.mk' 1 ⟨x, hx⟩
      simp [pnatToPS, h]
  map_fun' {n} fn a := by
    cases n with
    | zero => exact isEmptyElim fn
    | succ k =>
      refine plonkaSum_sub_ext ?_ ?_
      · rw [PlonkaSum.funMap_fst]
        cases fn with
        | mul =>
          rw [finset_sup'_fin2]
          simp only [Function.comp_apply, pnatToPS_fst]
          change (if Even (pnatMul (a 0) (a 1) : ℕ) then (1 : Fin 2) else 0) = _
          by_cases h0 : Even (a 0 : ℕ) <;> by_cases h1 : Even (a 1 : ℕ)
          · simp [pnatMul_of_even_left h0, even_two_pnat, h0, h1]
          · simp [pnatMul_of_even_left h0, even_two_pnat, h0, h1]
          · simp [pnatMul_of_even_right h1, even_two_pnat, h0, h1]
          · simp [pnatMul_of_odd h0 h1, not_even_one_pnat, h0, h1]
      · rw [PlonkaSum.funMap_eq]
        cases fn with
        | mul =>
          rw [pnatToPS_snd_val]
          change pnatMul (a 0) (a 1) = pnatMul _ _
          dsimp only
          rw [pnatDSHom_coe, pnatDSHom_coe, finset_sup'_fin2]
          simp only [Function.comp_apply, pnatToPS_fst, pnatToPS_snd_val]
          by_cases h0 : Even (a 0 : ℕ) <;> by_cases h1 : Even (a 1 : ℕ)
          · simp [h0, h1]
          · simp only [h0, h1, ↓reduceIte, show (1 : Fin 2) ⊔ 0 = 1 by decide,
              show (0 : Fin 2) ≠ 1 by decide]
            rw [pnatMul_of_even_left h0]
            exact (pnatMul_of_even_left h0).symm
          · simp only [h0, h1, ↓reduceIte, show (0 : Fin 2) ⊔ 1 = 1 by decide,
              show (0 : Fin 2) ≠ 1 by decide]
            rw [pnatMul_of_even_right h1]
            exact (pnatMul_of_even_right h1).symm
          · simp [h0, h1]
  map_rel' r _ := nomatch r

/-- `ℕ+` with `pnatMul` is a non-trivial Płonka sum. -/
theorem pnat_isNontrivialPlonkaSum : IsNontrivialPlonkaSum magmaLang ℕ+ :=
  isNontrivialPlonkaSum_of_equiv_plonkaSum pnatEquivPlonkaSum.symm

end ExamplePNat

/-! ## Magma `A₄` -/

section Example4

/-- Carrier of algebra `A₄`, indexed by `Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`). -/
@[ext]
structure A4 where
  /-- Index in `Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`). -/
  val : Fin 4
  deriving DecidableEq

instance : Nonempty A4 := ⟨⟨0⟩⟩

instance : Finite A4 := Finite.of_injective A4.val (fun _ _ h ↦ A4.ext h)

/-- Binary operation `*` of `A₄`. -/
@[expose] def a4Mul (x y : Fin 4) : Fin 4 :=
  (match x with
    | 0 => (![0, 1, 2, 3] : Fin 4 → Fin 4)
    | 1 => ![1, 1, 2, 3]
    | 2 => ![2, 2, 3, 2]
    | 3 => ![3, 3, 3, 2]) y

instance instMagmaA4 : magmaLang.Structure A4 where
  funMap
    | .mul, a => ⟨a4Mul (a 0).val (a 1).val⟩
  RelMap r _ := nomatch r

/-- Subalgebra `{a}` of `A₄`. -/
def a4Sub1 : magmaLang.Substructure A4 where
  carrier := {x : A4 | x.val = 0}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul =>
      have h0 : (a 0).val = 0 := ha 0
      have h1 : (a 1).val = 0 := ha 1
      simp [funMap, a4Mul, h0, h1]

@[simp] theorem mem_a4Sub1 (x : A4) : x ∈ a4Sub1 ↔ x.val = 0 := Iff.rfl

/-- Subalgebra `{a, b}` of `A₄`. -/
def a4Sub2 : magmaLang.Substructure A4 where
  carrier := {x : A4 | x.val = 0 ∨ x.val = 1}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul => rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a4Mul, h0, h1]

@[simp] theorem mem_a4Sub2 (x : A4) : x ∈ a4Sub2 ↔ x.val = 0 ∨ x.val = 1 := Iff.rfl

/-- Complement subalgebra `B₂⁻ = {b}` of `A₄`. -/
def a4Comp2 : magmaLang.Substructure A4 where
  carrier := {x : A4 | x.val = 1}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul =>
      have h0 : (a 0).val = 1 := ha 0
      have h1 : (a 1).val = 1 := ha 1
      simp [funMap, a4Mul, h0, h1]

@[simp] theorem mem_a4Comp2 (x : A4) : x ∈ a4Comp2 ↔ x.val = 1 := Iff.rfl

/-- Complement subalgebra `B₃⁻ = {c, d}` of `A₄`. -/
def a4Comp3 : magmaLang.Substructure A4 where
  carrier := {x : A4 | x.val = 2 ∨ x.val = 3}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul => rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a4Mul, h0, h1]

@[simp] theorem mem_a4Comp3 (x : A4) : x ∈ a4Comp3 ↔ x.val = 2 ∨ x.val = 3 := Iff.rfl

/-- Subalgebra `C₂ = {b, c, d}` of `A₄`. -/
def a4SubC2 : magmaLang.Substructure A4 where
  carrier := {x : A4 | x.val ≠ 0}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul =>
      have h0 := ha 0; have h1 := ha 1
      rcases hx : a 0 with ⟨x⟩; rcases hy : a 1 with ⟨y⟩; rw [hx] at h0; rw [hy] at h1
      fin_cases x <;> fin_cases y <;> simp [funMap, a4Mul, hx, hy] at h0 h1 ⊢

@[simp] theorem mem_a4SubC2 (x : A4) : x ∈ a4SubC2 ↔ x.val ≠ 0 := Iff.rfl

/-- Isolated subalgebra `{a}` of `A₄`. -/
def a4Iso1 : IsoSub magmaLang A4 where
  toSubstructure := a4Sub1
  isIsolated := isIsolated_of_mem_of_funMap_mem ⟨⟨0⟩, rfl⟩ fun {n} fn a hfa i ↦ by
    cases fn with
    | mul =>
      change (⟨a4Mul (a 0).val (a 1).val⟩ : A4) ∈ a4Sub1 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a4Sub1; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a4Mul] at hfa ⊢
      · change a 1 ∈ a4Sub1; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a4Mul] at hfa ⊢

@[simp] theorem a4Iso1_toSubstructure : a4Iso1.toSubstructure = a4Sub1 :=
  Substructure.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_a4Iso1 (x : A4) : x ∈ a4Iso1 ↔ x.val = 0 := Iff.rfl

/-- Isolated subalgebra `{a, b}` of `A₄`. -/
def a4Iso2 : IsoSub magmaLang A4 where
  toSubstructure := a4Sub2
  isIsolated := isIsolated_of_mem_of_funMap_mem ⟨⟨0⟩, Or.inl rfl⟩ fun {n} fn a hfa i ↦ by
    cases fn with
    | mul =>
      change (⟨a4Mul (a 0).val (a 1).val⟩ : A4) ∈ a4Sub2 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a4Sub2; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a4Mul] at hfa ⊢
      · change a 1 ∈ a4Sub2; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a4Mul] at hfa ⊢

@[simp] theorem a4Iso2_toSubstructure : a4Iso2.toSubstructure = a4Sub2 :=
  Substructure.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_a4Iso2 (x : A4) : x ∈ a4Iso2 ↔ x.val = 0 ∨ x.val = 1 := Iff.rfl

/-- The isolated subalgebras of `A₄` are precisely `{a}`, `{a, b}`, and `⊤`. -/
theorem a4_isoSub_eq (B : IsoSub magmaLang A4) :
    B = a4Iso1 ∨ B = a4Iso2 ∨ B = ⊤ := by
  have hmul : ∀ x y : A4, x ∈ B → y ∈ B → (⟨a4Mul x.val y.val⟩ : A4) ∈ B := fun x y hx hy ↦
    B.toSubstructure.fun_mem (f := .mul) (x := ![x, y]) (fun i ↦ by fin_cases i; exacts [hx, hy])
  have hc_top : (⟨2⟩ : A4) ∈ B → B = ⊤ := fun hc ↦ by
    have ha : (⟨0⟩ : A4) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨0⟩, ⟨2⟩] hc 0
    have hb : (⟨1⟩ : A4) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨1⟩, ⟨2⟩] hc 0
    have hd : (⟨3⟩ : A4) ∈ B := hmul ⟨2⟩ ⟨2⟩ hc hc
    ext ⟨v⟩; fin_cases v <;> simp only [top_toSubstructure, Substructure.mem_top, iff_true]
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  by_cases hc : (⟨2⟩ : A4) ∈ B
  · exact Or.inr (Or.inr (hc_top hc))
  · by_cases hd : (⟨3⟩ : A4) ∈ B
    · exact Or.inr (Or.inr (hc_top (hmul ⟨3⟩ ⟨3⟩ hd hd)))
    · by_cases hb : (⟨1⟩ : A4) ∈ B
      · have ha : (⟨0⟩ : A4) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨0⟩, ⟨1⟩] hb 0
        right; left; ext ⟨v⟩; fin_cases v
        · exact iff_of_true ha (Or.inl rfl)
        · exact iff_of_true hb (Or.inr rfl)
        · exact iff_of_false hc (by simp)
        · exact iff_of_false hd (by simp)
      · by_cases ha : (⟨0⟩ : A4) ∈ B
        · left; ext ⟨v⟩; fin_cases v
          · exact iff_of_true ha rfl
          · exact iff_of_false hb (by simp)
          · exact iff_of_false hc (by simp)
          · exact iff_of_false hd (by simp)
        · obtain ⟨⟨v⟩, hv⟩ := B.isIsolated.nonempty
          fin_cases v
          · exact (ha hv).elim
          · exact (hb hv).elim
          · exact (hc hv).elim
          · exact (hd hv).elim

/-- There is no homomorphism from `B₂⁻ = {b}` to `B₃⁻ = {c, d}` in `A₄`. -/
theorem a4_no_hom_comp2_comp3 : IsEmpty (a4Comp2 →[magmaLang] a4Comp3) := by
  refine ⟨fun f ↦ ?_⟩
  have hidem := f.map_fun (f := .mul) ![⟨⟨1⟩, rfl⟩, ⟨⟨1⟩, rfl⟩]
  have hval := congrArg (fun z : a4Comp3 ↦ z.1.val) hidem
  change (f ⟨⟨1⟩, rfl⟩).1.val = a4Mul (f ⟨⟨1⟩, rfl⟩).1.val (f ⟨⟨1⟩, rfl⟩).1.val at hval
  rcases (f ⟨⟨1⟩, rfl⟩).2 with h | h <;> simp [a4Mul, h] at hval

/-- There is no homomorphism from `B₂ = {a, b}` to `B₃ \ B₂ = {c, d}` in `A₄`. -/
theorem a4_no_hom_iso2_comp3 : IsEmpty (a4Sub2 →[magmaLang] a4Comp3) := by
  refine ⟨fun f ↦ ?_⟩
  have hidem := f.map_fun (f := .mul) ![⟨⟨1⟩, Or.inr rfl⟩, ⟨⟨1⟩, Or.inr rfl⟩]
  have hval := congrArg (fun z : a4Comp3 ↦ z.1.val) hidem
  change (f ⟨⟨1⟩, Or.inr rfl⟩).1.val =
    a4Mul (f ⟨⟨1⟩, Or.inr rfl⟩).1.val (f ⟨⟨1⟩, Or.inr rfl⟩).1.val at hval
  rcases (f ⟨⟨1⟩, Or.inr rfl⟩).2 with h | h <;> simp [a4Mul, h] at hval

/-- Two-component direct system `C₁ = {a}`, `C₂ = {b, c, d}` for `A₄`. -/
@[expose] def a4C : Fin 2 → magmaLang.Substructure A4
  | 0 => a4Sub1
  | 1 => a4SubC2

/-- Transition homomorphism `φ₁₂ : C₁ → C₂` (`a ↦ b`) in `A₄`. -/
def a4Phi12 : a4Sub1 →[magmaLang] a4SubC2 where
  toFun _ := ⟨⟨1⟩, show (1 : Fin 4) ≠ 0 by decide⟩
  map_fun' {n} fn _ := by
    cases fn with
    | mul => rfl
  map_rel' r _ := nomatch r

/-- Direct system homomorphisms on `Fin 2` for `A₄`. -/
def a4DSHom : ∀ i j : Fin 2, i ≤ j → a4C i →[magmaLang] a4C j
  | 0, 0, _ => Hom.id magmaLang (a4C 0)
  | 0, 1, _ => a4Phi12
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => Hom.id magmaLang (a4C 1)

private lemma a4DSHom_coe {i j : Fin 2} (h : i ≤ j) (x : a4C i) :
    (a4DSHom i j h x : A4) = if i = j then x.1 else ⟨1⟩ := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact absurd h (by decide)
  · rfl

instance : DirectedSystem (fun i : Fin 2 ↦ a4C i) (fun _ _ h ↦ a4DSHom _ _ h) where
  map_self i x := by fin_cases i <;> rfl
  map_map k j i hij hjk x := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | rfl | exact absurd hij (by decide) | exact absurd hjk (by decide)

instance : ∀ i : Fin 2, Nonempty (a4C i)
  | 0 => ⟨⟨⟨0⟩, rfl⟩⟩
  | 1 => ⟨⟨⟨1⟩, show (1 : Fin 4) ≠ 0 by decide⟩⟩

private def a4ToPS (x : A4) :
    PlonkaSum (L := magmaLang) (fun i : Fin 2 ↦ a4C i) a4DSHom :=
  if h : x.val = 0 then PlonkaSum.mk' 0 ⟨x, h⟩ else PlonkaSum.mk' 1 ⟨x, h⟩

private lemma a4ToPS_fst (x : A4) :
    (a4ToPS x).fst = if x.val = 0 then 0 else 1 := by
  by_cases h : x.val = 0 <;> simp [a4ToPS, h]

private lemma a4ToPS_snd_val (x : A4) : (a4ToPS x).snd.1 = x := by
  by_cases h : x.val = 0
  · have hp : a4ToPS x = PlonkaSum.mk' 0 ⟨x, h⟩ := by simp [a4ToPS, h]
    rw [hp]; rfl
  · have hp : a4ToPS x = PlonkaSum.mk' 1 ⟨x, h⟩ := by simp [a4ToPS, h]
    rw [hp]; rfl

/-- `A₄` is isomorphic to the two-component Płonka sum `(C₁, C₂, a ↦ b)`. -/
def a4EquivPlonkaSum :
    A4 ≃[magmaLang] PlonkaSum (L := magmaLang) (fun i : Fin 2 ↦ a4C i) a4DSHom where
  toFun := a4ToPS
  invFun p := p.snd.1
  left_inv := a4ToPS_snd_val
  right_inv p := by
    rcases p with ⟨⟨i, ⟨⟨v⟩, hv⟩⟩⟩
    match i, v with
    | 0, 0 => rfl
    | 0, 1 => exact absurd (show (1 : Fin 4) = 0 from hv) (by decide)
    | 0, 2 => exact absurd (show (2 : Fin 4) = 0 from hv) (by decide)
    | 0, 3 => exact absurd (show (3 : Fin 4) = 0 from hv) (by decide)
    | 1, 0 => exact absurd rfl (show (0 : Fin 4) ≠ 0 from hv)
    | 1, 1 => rfl
    | 1, 2 => rfl
    | 1, 3 => rfl
  map_fun' {n} fn a := by
    cases n with
    | zero => exact isEmptyElim fn
    | succ k =>
      refine plonkaSum_sub_ext ?_ ?_
      · rw [PlonkaSum.funMap_fst]
        cases fn with
        | mul =>
          rw [finset_sup'_fin2]
          simp only [Function.comp_apply, a4ToPS_fst]
          change (if a4Mul (a 0).val (a 1).val = 0 then (0 : Fin 2) else 1) = _
          rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩
          fin_cases x <;> fin_cases y <;> rfl
      · rw [PlonkaSum.funMap_eq]
        cases fn with
        | mul =>
          rw [a4ToPS_snd_val]
          change (⟨a4Mul (a 0).val (a 1).val⟩ : A4) = ⟨a4Mul _ _⟩
          dsimp only
          rw [a4DSHom_coe, a4DSHom_coe, finset_sup'_fin2]
          simp only [Function.comp_apply, a4ToPS_fst, a4ToPS_snd_val]
          rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩
          fin_cases x <;> fin_cases y <;> rfl
  map_rel' r _ := nomatch r

/-- `A₄` is a non-trivial Płonka sum. -/
theorem a4_isNontrivialPlonkaSum : IsNontrivialPlonkaSum magmaLang A4 :=
  isNontrivialPlonkaSum_of_equiv_plonkaSum a4EquivPlonkaSum.symm

end Example4

/-! ## Magma `A₅` -/

section Example5

/-- Carrier of algebra `A₅`, indexed by `Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`). -/
@[ext]
structure A5 where
  /-- Index in `Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`). -/
  val : Fin 4
  deriving DecidableEq

instance : Nonempty A5 := ⟨⟨0⟩⟩

instance : Finite A5 := Finite.of_injective A5.val (fun _ _ h ↦ A5.ext h)

/-- Binary operation `*` of `A₅`. -/
@[expose] def a5Mul (x y : Fin 4) : Fin 4 :=
  (match x with
    | 0 => (![0, 2, 1, 0] : Fin 4 → Fin 4)
    | 1 => ![2, 1, 2, 2]
    | 2 => ![1, 1, 2, 1]
    | 3 => ![0, 2, 1, 3]) y

instance instMagmaA5 : magmaLang.Structure A5 where
  funMap
    | .mul, a => ⟨a5Mul (a 0).val (a 1).val⟩
  RelMap r _ := nomatch r

/-- Subalgebra `{d}` of `A₅`. -/
def a5Sub1 : magmaLang.Substructure A5 where
  carrier := {x : A5 | x.val = 3}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul =>
      have h0 : (a 0).val = 3 := ha 0
      have h1 : (a 1).val = 3 := ha 1
      simp [funMap, a5Mul, h0, h1]

@[simp] theorem mem_a5Sub1 (x : A5) : x ∈ a5Sub1 ↔ x.val = 3 := Iff.rfl

/-- Subalgebra `{a, d}` of `A₅`. -/
def a5Sub2 : magmaLang.Substructure A5 where
  carrier := {x : A5 | x.val = 0 ∨ x.val = 3}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul => rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a5Mul, h0, h1]

@[simp] theorem mem_a5Sub2 (x : A5) : x ∈ a5Sub2 ↔ x.val = 0 ∨ x.val = 3 := Iff.rfl

/-- Complement subalgebra `B₂⁻ = {a}` of `A₅`. -/
def a5Comp2 : magmaLang.Substructure A5 where
  carrier := {x : A5 | x.val = 0}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul =>
      have h0 : (a 0).val = 0 := ha 0
      have h1 : (a 1).val = 0 := ha 1
      simp [funMap, a5Mul, h0, h1]

@[simp] theorem mem_a5Comp2 (x : A5) : x ∈ a5Comp2 ↔ x.val = 0 := Iff.rfl

/-- Complement subalgebra `B₃⁻ = {b, c}` of `A₅`. -/
def a5Comp3 : magmaLang.Substructure A5 where
  carrier := {x : A5 | x.val = 1 ∨ x.val = 2}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul => rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a5Mul, h0, h1]

@[simp] theorem mem_a5Comp3 (x : A5) : x ∈ a5Comp3 ↔ x.val = 1 ∨ x.val = 2 := Iff.rfl

/-- Subalgebra `C₂ = {a, b, c}` of `A₅`. -/
def a5SubC2 : magmaLang.Substructure A5 where
  carrier := {x : A5 | x.val ≠ 3}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul =>
      have h0 := ha 0; have h1 := ha 1
      rcases hx : a 0 with ⟨x⟩; rcases hy : a 1 with ⟨y⟩; rw [hx] at h0; rw [hy] at h1
      fin_cases x <;> fin_cases y <;> simp [funMap, a5Mul, hx, hy] at h0 h1 ⊢

@[simp] theorem mem_a5SubC2 (x : A5) : x ∈ a5SubC2 ↔ x.val ≠ 3 := Iff.rfl

/-- Isolated subalgebra `{d}` of `A₅`. -/
def a5Iso1 : IsoSub magmaLang A5 where
  toSubstructure := a5Sub1
  isIsolated := isIsolated_of_mem_of_funMap_mem ⟨⟨3⟩, rfl⟩ fun {n} fn a hfa i ↦ by
    cases fn with
    | mul =>
      change (⟨a5Mul (a 0).val (a 1).val⟩ : A5) ∈ a5Sub1 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a5Sub1; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a5Mul] at hfa ⊢
      · change a 1 ∈ a5Sub1; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a5Mul] at hfa ⊢

@[simp] theorem a5Iso1_toSubstructure : a5Iso1.toSubstructure = a5Sub1 :=
  Substructure.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_a5Iso1 (x : A5) : x ∈ a5Iso1 ↔ x.val = 3 := Iff.rfl

/-- Isolated subalgebra `{a, d}` of `A₅`. -/
def a5Iso2 : IsoSub magmaLang A5 where
  toSubstructure := a5Sub2
  isIsolated := isIsolated_of_mem_of_funMap_mem ⟨⟨3⟩, Or.inr rfl⟩ fun {n} fn a hfa i ↦ by
    cases fn with
    | mul =>
      change (⟨a5Mul (a 0).val (a 1).val⟩ : A5) ∈ a5Sub2 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a5Sub2; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a5Mul] at hfa ⊢
      · change a 1 ∈ a5Sub2; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a5Mul] at hfa ⊢

@[simp] theorem a5Iso2_toSubstructure : a5Iso2.toSubstructure = a5Sub2 :=
  Substructure.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_a5Iso2 (x : A5) : x ∈ a5Iso2 ↔ x.val = 0 ∨ x.val = 3 := Iff.rfl

/-- The isolated subalgebras of `A₅` are precisely `{d}`, `{a, d}`, and `⊤`. -/
theorem a5_isoSub_eq (B : IsoSub magmaLang A5) :
    B = a5Iso1 ∨ B = a5Iso2 ∨ B = ⊤ := by
  have hb_top : (⟨1⟩ : A5) ∈ B → B = ⊤ := fun hb ↦ by
    have ha : (⟨0⟩ : A5) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨0⟩, ⟨2⟩] hb 0
    have hc : (⟨2⟩ : A5) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨0⟩, ⟨2⟩] hb 1
    have hd : (⟨3⟩ : A5) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨3⟩, ⟨2⟩] hb 0
    ext ⟨v⟩; fin_cases v <;> simp only [top_toSubstructure, Substructure.mem_top, iff_true]
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hc_top : (⟨2⟩ : A5) ∈ B → B = ⊤ := fun hc ↦ by
    have ha : (⟨0⟩ : A5) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨0⟩, ⟨1⟩] hc 0
    have hb : (⟨1⟩ : A5) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨0⟩, ⟨1⟩] hc 1
    have hd : (⟨3⟩ : A5) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨3⟩, ⟨1⟩] hc 0
    ext ⟨v⟩; fin_cases v <;> simp only [top_toSubstructure, Substructure.mem_top, iff_true]
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  by_cases hb : (⟨1⟩ : A5) ∈ B
  · exact Or.inr (Or.inr (hb_top hb))
  · by_cases hc : (⟨2⟩ : A5) ∈ B
    · exact Or.inr (Or.inr (hc_top hc))
    · by_cases ha : (⟨0⟩ : A5) ∈ B
      · have hd : (⟨3⟩ : A5) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨0⟩, ⟨3⟩] ha 1
        right; left; ext ⟨v⟩; fin_cases v
        · exact iff_of_true ha (Or.inl rfl)
        · exact iff_of_false hb (by simp)
        · exact iff_of_false hc (by simp)
        · exact iff_of_true hd (Or.inr rfl)
      · by_cases hd : (⟨3⟩ : A5) ∈ B
        · left; ext ⟨v⟩; fin_cases v
          · exact iff_of_false ha (by simp)
          · exact iff_of_false hb (by simp)
          · exact iff_of_false hc (by simp)
          · exact iff_of_true hd rfl
        · obtain ⟨⟨v⟩, hv⟩ := B.isIsolated.nonempty
          fin_cases v
          · exact (ha hv).elim
          · exact (hb hv).elim
          · exact (hc hv).elim
          · exact (hd hv).elim

/-- Three-component family `0 ↦ {d}, 1 ↦ {a}, 2 ↦ {b, c}` for `A₅`. -/
@[expose] def a5Comp : Fin 3 → magmaLang.Substructure A5
  | 0 => a5Sub1
  | 1 => a5Comp2
  | 2 => a5Comp3

/-- Homomorphism `φ : B₂⁻ → B₃⁻` sending `a ↦ b` in `A₅`. -/
def a5Phi : a5Comp 1 →[magmaLang] a5Comp 2 where
  toFun _ := ⟨⟨1⟩, Or.inl rfl⟩
  map_fun' {n} fn _ := by
    cases fn with
    | mul => rfl
  map_rel' r _ := nomatch r

/-- `φ(a) = b` is not a P-homomorphism with respect to `A₅` (`a * c = b ≠ c = φ(a) * c`). -/
theorem a5Phi_not_isPHom : ¬IsPHom a5Comp a5Phi := by
  intro h
  have hmul := h.2.2 (by decide : (1 : Fin 3) < 2) (fn := .mul) ![⟨0⟩, ⟨2⟩]
    ⟨2, le_rfl, Or.inl rfl⟩
  have hp0 : piecewiseFun a5Phi ⟨0⟩ = ⟨1⟩ := by
    rw [piecewiseFun_of_mem _ (show (⟨0⟩ : A5) ∈ a5Comp 1 from rfl)]; rfl
  have hp1 : piecewiseFun a5Phi ⟨2⟩ = ⟨2⟩ := by
    rw [piecewiseFun_of_not_mem _ (by simp [a5Comp])]
  have hval := congrArg A5.val hmul
  change a5Mul 0 2 = a5Mul (piecewiseFun a5Phi ⟨0⟩).val (piecewiseFun a5Phi ⟨2⟩).val at hval
  rw [hp0, hp1] at hval
  exact (by decide : (1 : Fin 4) ≠ 2) hval

/-- Two-component direct system `C₁ = {d}`, `C₂ = {a, b, c}` for `A₅`. -/
@[expose] def a5C : Fin 2 → magmaLang.Substructure A5
  | 0 => a5Sub1
  | 1 => a5SubC2

/-- Transition homomorphism `φ₁₂ : C₁ → C₂` (`d ↦ a`) in `A₅`. -/
def a5Phi12 : a5Sub1 →[magmaLang] a5SubC2 where
  toFun _ := ⟨⟨0⟩, show (0 : Fin 4) ≠ 3 by decide⟩
  map_fun' {n} fn _ := by
    cases fn with
    | mul => rfl
  map_rel' r _ := nomatch r

/-- Direct system homomorphisms on `Fin 2` for `A₅`. -/
def a5DSHom : ∀ i j : Fin 2, i ≤ j → a5C i →[magmaLang] a5C j
  | 0, 0, _ => Hom.id magmaLang (a5C 0)
  | 0, 1, _ => a5Phi12
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => Hom.id magmaLang (a5C 1)

private lemma a5DSHom_coe {i j : Fin 2} (h : i ≤ j) (x : a5C i) :
    (a5DSHom i j h x : A5) = if i = j then x.1 else ⟨0⟩ := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact absurd h (by decide)
  · rfl

instance : DirectedSystem (fun i : Fin 2 ↦ a5C i) (fun _ _ h ↦ a5DSHom _ _ h) where
  map_self i x := by fin_cases i <;> rfl
  map_map k j i hij hjk x := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | rfl | exact absurd hij (by decide) | exact absurd hjk (by decide)

instance : ∀ i : Fin 2, Nonempty (a5C i)
  | 0 => ⟨⟨⟨3⟩, rfl⟩⟩
  | 1 => ⟨⟨⟨0⟩, show (0 : Fin 4) ≠ 3 by decide⟩⟩

private def a5ToPS (x : A5) :
    PlonkaSum (L := magmaLang) (fun i : Fin 2 ↦ a5C i) a5DSHom :=
  if h : x.val = 3 then PlonkaSum.mk' 0 ⟨x, h⟩ else PlonkaSum.mk' 1 ⟨x, h⟩

private lemma a5ToPS_fst (x : A5) :
    (a5ToPS x).fst = if x.val = 3 then 0 else 1 := by
  by_cases h : x.val = 3 <;> simp [a5ToPS, h]

private lemma a5ToPS_snd_val (x : A5) : (a5ToPS x).snd.1 = x := by
  by_cases h : x.val = 3
  · have hp : a5ToPS x = PlonkaSum.mk' 0 ⟨x, h⟩ := by simp [a5ToPS, h]
    rw [hp]; rfl
  · have hp : a5ToPS x = PlonkaSum.mk' 1 ⟨x, h⟩ := by simp [a5ToPS, h]
    rw [hp]; rfl

/-- `A₅` is isomorphic to the two-component Płonka sum `(C₁, C₂, d ↦ a)`. -/
def a5EquivPlonkaSum :
    A5 ≃[magmaLang] PlonkaSum (L := magmaLang) (fun i : Fin 2 ↦ a5C i) a5DSHom where
  toFun := a5ToPS
  invFun p := p.snd.1
  left_inv := a5ToPS_snd_val
  right_inv p := by
    rcases p with ⟨⟨i, ⟨⟨v⟩, hv⟩⟩⟩
    match i, v with
    | 0, 0 => exact absurd (show (0 : Fin 4) = 3 from hv) (by decide)
    | 0, 1 => exact absurd (show (1 : Fin 4) = 3 from hv) (by decide)
    | 0, 2 => exact absurd (show (2 : Fin 4) = 3 from hv) (by decide)
    | 0, 3 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
    | 1, 2 => rfl
    | 1, 3 => exact absurd rfl (show (3 : Fin 4) ≠ 3 from hv)
  map_fun' {n} fn a := by
    cases n with
    | zero => exact isEmptyElim fn
    | succ k =>
      refine plonkaSum_sub_ext ?_ ?_
      · rw [PlonkaSum.funMap_fst]
        cases fn with
        | mul =>
          rw [finset_sup'_fin2]
          simp only [Function.comp_apply, a5ToPS_fst]
          change (if a5Mul (a 0).val (a 1).val = 3 then (0 : Fin 2) else 1) = _
          rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩
          fin_cases x <;> fin_cases y <;> rfl
      · rw [PlonkaSum.funMap_eq]
        cases fn with
        | mul =>
          rw [a5ToPS_snd_val]
          change (⟨a5Mul (a 0).val (a 1).val⟩ : A5) = ⟨a5Mul _ _⟩
          dsimp only
          rw [a5DSHom_coe, a5DSHom_coe, finset_sup'_fin2]
          simp only [Function.comp_apply, a5ToPS_fst, a5ToPS_snd_val]
          rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩
          fin_cases x <;> fin_cases y <;> rfl
  map_rel' r _ := nomatch r

/-- `A₅` is a non-trivial Płonka sum. -/
theorem a5_isNontrivialPlonkaSum : IsNontrivialPlonkaSum magmaLang A5 :=
  isNontrivialPlonkaSum_of_equiv_plonkaSum a5EquivPlonkaSum.symm

end Example5

/-! ## Magma `A₆` -/

section Example6

/-- Carrier of algebra `A₆`, indexed by `Fin 6` (`0 = a, 1 = b, 2 = c, 3 = d, 4 = e, 5 = f`). -/
@[ext]
structure A6 where
  /-- Index in `Fin 6` (`0 = a, 1 = b, 2 = c, 3 = d, 4 = e, 5 = f`). -/
  val : Fin 6
  deriving DecidableEq

instance : Nonempty A6 := ⟨⟨0⟩⟩

instance : Finite A6 := Finite.of_injective A6.val (fun _ _ h ↦ A6.ext h)

/-- Binary operation `*` of `A₆`. -/
@[expose] def a6Mul (x y : Fin 6) : Fin 6 :=
  (match x with
    | 0 => (![0, 0, 2, 2, 4, 4] : Fin 6 → Fin 6)
    | 1 => ![0, 0, 2, 2, 4, 4]
    | 2 => ![2, 2, 2, 2, 4, 4]
    | 3 => ![2, 2, 2, 2, 4, 4]
    | 4 => ![4, 4, 4, 4, 4, 4]
    | 5 => ![4, 4, 4, 4, 4, 4]) y

instance instMagmaA6 : magmaLang.Structure A6 where
  funMap
    | .mul, a => ⟨a6Mul (a 0).val (a 1).val⟩
  RelMap r _ := nomatch r

instance : Finite (IsoSub magmaLang A6) := fin_isoSub_finite

/-- Subalgebra `{a, b}` of `A₆`. -/
def a6Sub1 : magmaLang.Substructure A6 where
  carrier := {x : A6 | x.val = 0 ∨ x.val = 1}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul => rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a6Mul, h0, h1]

@[simp] theorem mem_a6Sub1 (x : A6) : x ∈ a6Sub1 ↔ x.val = 0 ∨ x.val = 1 := Iff.rfl

/-- Subalgebra `{a, b, c, d}` of `A₆`. -/
def a6Sub2 : magmaLang.Substructure A6 where
  carrier := {x : A6 | x.val.1 < 4}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul =>
      have h0 := ha 0; have h1 := ha 1
      rcases hx : a 0 with ⟨x⟩; rcases hy : a 1 with ⟨y⟩; rw [hx] at h0; rw [hy] at h1
      fin_cases x <;> fin_cases y <;> simp [funMap, a6Mul, hx, hy] at h0 h1 ⊢

@[simp] theorem mem_a6Sub2 (x : A6) : x ∈ a6Sub2 ↔ x.val.1 < 4 := Iff.rfl

/-- Complement subalgebra `B₂⁻ = {c, d}` of `A₆`. -/
def a6Comp2 : magmaLang.Substructure A6 where
  carrier := {x : A6 | x.val = 2 ∨ x.val = 3}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul => rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a6Mul, h0, h1]

@[simp] theorem mem_a6Comp2 (x : A6) : x ∈ a6Comp2 ↔ x.val = 2 ∨ x.val = 3 := Iff.rfl

/-- Complement subalgebra `B₃⁻ = {e, f}` of `A₆`. -/
def a6Comp3 : magmaLang.Substructure A6 where
  carrier := {x : A6 | x.val = 4 ∨ x.val = 5}
  fun_mem {n} fn a ha := by
    cases fn with
    | mul => rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a6Mul, h0, h1]

@[simp] theorem mem_a6Comp3 (x : A6) : x ∈ a6Comp3 ↔ x.val = 4 ∨ x.val = 5 := Iff.rfl

/-- Isolated subalgebra `{a, b}` of `A₆`. -/
def a6Iso1 : IsoSub magmaLang A6 where
  toSubstructure := a6Sub1
  isIsolated := isIsolated_of_mem_of_funMap_mem ⟨⟨0⟩, Or.inl rfl⟩ fun {n} fn a hfa i ↦ by
    cases fn with
    | mul =>
      change (⟨a6Mul (a 0).val (a 1).val⟩ : A6) ∈ a6Sub1 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a6Sub1; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a6Mul] at hfa ⊢
      · change a 1 ∈ a6Sub1; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a6Mul] at hfa ⊢

@[simp] theorem a6Iso1_toSubstructure : a6Iso1.toSubstructure = a6Sub1 :=
  Substructure.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_a6Iso1 (x : A6) : x ∈ a6Iso1 ↔ x.val = 0 ∨ x.val = 1 := Iff.rfl

/-- Isolated subalgebra `{a, b, c, d}` of `A₆`. -/
def a6Iso2 : IsoSub magmaLang A6 where
  toSubstructure := a6Sub2
  isIsolated :=
    isIsolated_of_mem_of_funMap_mem ⟨⟨0⟩, show (0 : Fin 6).1 < 4 by decide⟩ fun {n} fn a hfa i ↦ by
      cases fn with
      | mul =>
        change (⟨a6Mul (a 0).val (a 1).val⟩ : A6) ∈ a6Sub2 at hfa
        rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
        fin_cases i
        · change a 0 ∈ a6Sub2; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a6Mul] at hfa ⊢
        · change a 1 ∈ a6Sub2; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a6Mul] at hfa ⊢

@[simp] theorem a6Iso2_toSubstructure : a6Iso2.toSubstructure = a6Sub2 :=
  Substructure.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_a6Iso2 (x : A6) : x ∈ a6Iso2 ↔ x.val.1 < 4 := Iff.rfl

/-- The isolated subalgebras of `A₆` are precisely `{a, b}`, `{a, b, c, d}`, and `⊤`. -/
theorem a6_isoSub_eq (B : IsoSub magmaLang A6) :
    B = a6Iso1 ∨ B = a6Iso2 ∨ B = ⊤ := by
  have hmul : ∀ x y : A6, x ∈ B → y ∈ B → (⟨a6Mul x.val y.val⟩ : A6) ∈ B := fun x y hx hy ↦
    B.toSubstructure.fun_mem (f := .mul) (x := ![x, y]) (fun i ↦ by fin_cases i; exacts [hx, hy])
  have he_top : (⟨4⟩ : A6) ∈ B → B = ⊤ := fun he ↦ by
    have ha : (⟨0⟩ : A6) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨0⟩, ⟨4⟩] he 0
    have hb : (⟨1⟩ : A6) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨1⟩, ⟨4⟩] he 0
    have hc : (⟨2⟩ : A6) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨2⟩, ⟨4⟩] he 0
    have hd : (⟨3⟩ : A6) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨3⟩, ⟨4⟩] he 0
    have hf : (⟨5⟩ : A6) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨5⟩, ⟨4⟩] he 0
    ext ⟨v⟩; fin_cases v <;> simp only [top_toSubstructure, Substructure.mem_top, iff_true]
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact hf
  by_cases he : (⟨4⟩ : A6) ∈ B
  · exact Or.inr (Or.inr (he_top he))
  · by_cases hf : (⟨5⟩ : A6) ∈ B
    · exact Or.inr (Or.inr (he_top (hmul ⟨5⟩ ⟨5⟩ hf hf)))
    · by_cases hc : (⟨2⟩ : A6) ∈ B
      · have ha : (⟨0⟩ : A6) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨0⟩, ⟨2⟩] hc 0
        have hb : (⟨1⟩ : A6) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨1⟩, ⟨2⟩] hc 0
        have hd : (⟨3⟩ : A6) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨3⟩, ⟨2⟩] hc 0
        right; left; ext ⟨v⟩; fin_cases v
        · exact iff_of_true ha (by simp)
        · exact iff_of_true hb (by simp)
        · exact iff_of_true hc (by simp)
        · exact iff_of_true hd (by simp)
        · exact iff_of_false he (by simp)
        · exact iff_of_false hf (by simp)
      · by_cases hd : (⟨3⟩ : A6) ∈ B
        · exact (hc (hmul ⟨3⟩ ⟨3⟩ hd hd)).elim
        · by_cases ha : (⟨0⟩ : A6) ∈ B
          · have hb : (⟨1⟩ : A6) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .mul) ![⟨1⟩, ⟨0⟩] ha 0
            left; ext ⟨v⟩; fin_cases v
            · exact iff_of_true ha (Or.inl rfl)
            · exact iff_of_true hb (Or.inr rfl)
            · exact iff_of_false hc (by simp)
            · exact iff_of_false hd (by simp)
            · exact iff_of_false he (by simp)
            · exact iff_of_false hf (by simp)
          · by_cases hb : (⟨1⟩ : A6) ∈ B
            · exact (ha (hmul ⟨1⟩ ⟨1⟩ hb hb)).elim
            · obtain ⟨⟨v⟩, hv⟩ := B.isIsolated.nonempty
              fin_cases v
              · exact (ha hv).elim
              · exact (hb hv).elim
              · exact (hc hv).elim
              · exact (hd hv).elim
              · exact (he hv).elim
              · exact (hf hv).elim

/-- Three-component family `0 ↦ {a, b}, 1 ↦ {c, d}, 2 ↦ {e, f}` for `A₆`. -/
@[expose] def a6Comp : Fin 3 → magmaLang.Substructure A6
  | 0 => a6Sub1
  | 1 => a6Comp2
  | 2 => a6Comp3

/-- `φ₁₂ : B₁⁻ → B₂⁻` (`a ↦ c, b ↦ d`) in `A₆`. -/
def a6Phi12 : a6Comp 0 →[magmaLang] a6Comp 1 where
  toFun x := ⟨⟨if x.1.val = 0 then 2 else 3⟩, by change _ = 2 ∨ _ = 3; split_ifs <;> decide⟩
  map_fun' {n} fn a := by
    cases fn with
    | mul =>
      apply Subtype.ext
      rcases (a 0).2 with h0 | h0 <;> rcases (a 1).2 with h1 | h1 <;> simp [funMap, a6Mul, h0, h1]
  map_rel' r _ := nomatch r

/-- `ψ₁₂ : B₁⁻ → B₂⁻` (`a ↦ c, b ↦ c`) in `A₆`. -/
def a6Psi12 : a6Comp 0 →[magmaLang] a6Comp 1 where
  toFun _ := ⟨⟨2⟩, Or.inl rfl⟩
  map_fun' {n} fn _ := by
    cases fn with
    | mul => rfl
  map_rel' r _ := nomatch r

/-- `φ₂₃ : B₂⁻ → B₃⁻` (`c ↦ e, d ↦ f`) in `A₆`. -/
def a6Phi23 : a6Comp 1 →[magmaLang] a6Comp 2 where
  toFun x := ⟨⟨if x.1.val = 2 then 4 else 5⟩, by change _ = 4 ∨ _ = 5; split_ifs <;> decide⟩
  map_fun' {n} fn a := by
    cases fn with
    | mul =>
      apply Subtype.ext
      rcases (a 0).2 with h0 | h0 <;> rcases (a 1).2 with h1 | h1 <;> simp [funMap, a6Mul, h0, h1]
  map_rel' r _ := nomatch r

/-- `ψ₂₃ : B₂⁻ → B₃⁻` (`c ↦ e, d ↦ e`) in `A₆`. -/
def a6Psi23 : a6Comp 1 →[magmaLang] a6Comp 2 where
  toFun _ := ⟨⟨4⟩, Or.inl rfl⟩
  map_fun' {n} fn _ := by
    cases fn with
    | mul => rfl
  map_rel' r _ := nomatch r

private lemma a6_any_hom_isPHom {i j : Fin 3} (hlt : i < j)
    (f : a6Comp i →[magmaLang] a6Comp j) : IsPHom a6Comp f := by
  classical
  refine ⟨hlt.le, fun h ↦ absurd h (ne_of_lt hlt), fun _ {n} fn a ⟨k, hk, hmem⟩ ↦ ?_⟩
  cases fn with
  | mul =>
    have hblock : ∀ x : A6, (piecewiseFun f x).val.1 / 2 =
        if x ∈ a6Comp i then j.1 else x.val.1 / 2 := fun x ↦ by
      by_cases hx : x ∈ a6Comp i
      · rw [piecewiseFun_of_mem _ hx, ite_eq_left_iff.mpr (fun hn ↦ (hn hx).elim)]
        have hfmem := (f ⟨x, hx⟩).2
        fin_cases j
        · rcases hfmem with h | h <;> simp [h]
        · rcases hfmem with h | h <;> simp [h]
        · rcases hfmem with h | h <;> simp [h]
      · rw [piecewiseFun_of_not_mem _ hx, ite_eq_right_iff.mpr (fun hy ↦ (hx hy).elim)]
    have hmul_eq : ∀ u v : A6, a6Mul u.val v.val =
        (match max (u.val.1 / 2) (v.val.1 / 2) with | 0 => 0 | 1 => 2 | _ => 4) := fun u v ↦ by
      rcases u with ⟨x⟩; rcases v with ⟨y⟩; fin_cases x <;> fin_cases y <;> rfl
    have hmax_ge : j.1 ≤ max ((a 0).val.1 / 2) ((a 1).val.1 / 2) := by
      have hk_ge : j.1 ≤ k.1 := hk
      have hres : (a6Mul (a 0).val (a 1).val).1 / 2 = k.1 := by
        change (⟨a6Mul (a 0).val (a 1).val⟩ : A6) ∈ a6Comp k at hmem
        fin_cases k
        · rcases hmem with h | h <;> (change a6Mul (a 0).val (a 1).val = _ at h; rw [h]; decide)
        · rcases hmem with h | h <;> (change a6Mul (a 0).val (a 1).val = _ at h; rw [h]; decide)
        · rcases hmem with h | h <;> (change a6Mul (a 0).val (a 1).val = _ at h; rw [h]; decide)
      have hres2 : (a6Mul (a 0).val (a 1).val).1 / 2 =
          max ((a 0).val.1 / 2) ((a 1).val.1 / 2) := by
        rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩
        fin_cases x <;> fin_cases y <;> rfl
      omega
    have hblock_in : ∀ x : A6, x ∈ a6Comp i → x.val.1 / 2 = i.1 := fun x hx ↦ by
      fin_cases i
      · rcases hx with h | h <;> simp [h]
      · rcases hx with h | h <;> simp [h]
      · rcases hx with h | h <;> simp [h]
    have hmax_eq : max ((piecewiseFun f (a 0)).val.1 / 2) ((piecewiseFun f (a 1)).val.1 / 2) =
        max ((a 0).val.1 / 2) ((a 1).val.1 / 2) := by
      rw [hblock, hblock]
      have hij_lt : i.1 < j.1 := hlt
      by_cases h0 : a 0 ∈ a6Comp i <;> by_cases h1 : a 1 ∈ a6Comp i
      · have := hblock_in _ h0; have := hblock_in _ h1; omega
      · have := hblock_in _ h0; simp only [h0, h1, ↓reduceIte]; omega
      · have := hblock_in _ h1; simp only [h0, h1, ↓reduceIte]; omega
      · simp only [h0, h1, ↓reduceIte]
    apply A6.ext
    change a6Mul (a 0).val (a 1).val =
      a6Mul (piecewiseFun f (a 0)).val (piecewiseFun f (a 1)).val
    rw [hmul_eq, hmul_eq, hmax_eq]

/-- `φ₁₂` is a P-homomorphism with respect to `A₆`. -/
theorem a6Phi12_isPHom : IsPHom a6Comp a6Phi12 := a6_any_hom_isPHom (by decide) a6Phi12

/-- `ψ₁₂` is a P-homomorphism with respect to `A₆`. -/
theorem a6Psi12_isPHom : IsPHom a6Comp a6Psi12 := a6_any_hom_isPHom (by decide) a6Psi12

/-- `φ₂₃` is a P-homomorphism with respect to `A₆`. -/
theorem a6Phi23_isPHom : IsPHom a6Comp a6Phi23 := a6_any_hom_isPHom (by decide) a6Phi23

/-- `ψ₂₃` is a P-homomorphism with respect to `A₆`. -/
theorem a6Psi23_isPHom : IsPHom a6Comp a6Psi23 := a6_any_hom_isPHom (by decide) a6Psi23

/-- The unique three-element frame `{ {a, b}, {a, b, c, d}, ⊤ }` of isolated subalgebras of `A₆`. -/
def a6Frame : IsolatedFrame magmaLang A6 where
  carrier := Set.univ
  nontrivial := ⟨a6Iso1, trivial, ⊤, trivial, fun h ↦ by
    have h2 : (⟨2⟩ : A6) ∈ a6Iso1 := h ▸ trivial
    rcases h2 with h2 | h2 <;> simp at h2⟩
  exists_sup a _ b _ := by
    have hle12 : a6Iso1 ≤ a6Iso2 := fun _ hx ↦ by rcases hx with h | h <;> simp [h]
    rcases a6_isoSub_eq a with rfl | rfl | rfl <;> rcases a6_isoSub_eq b with rfl | rfl | rfl
    · exact ⟨a6Iso1, trivial, le_rfl, le_rfl, fun _ _ h _ ↦ h⟩
    · exact ⟨a6Iso2, trivial, hle12, le_rfl, fun _ _ _ h ↦ h⟩
    · exact ⟨⊤, trivial, le_top, le_rfl, fun _ _ _ h ↦ h⟩
    · exact ⟨a6Iso2, trivial, le_rfl, hle12, fun _ _ h _ ↦ h⟩
    · exact ⟨a6Iso2, trivial, le_rfl, le_rfl, fun _ _ h _ ↦ h⟩
    · exact ⟨⊤, trivial, le_top, le_rfl, fun _ _ _ h ↦ h⟩
    · exact ⟨⊤, trivial, le_rfl, le_top, fun _ _ h _ ↦ h⟩
    · exact ⟨⊤, trivial, le_rfl, le_top, fun _ _ h _ ↦ h⟩
    · exact ⟨⊤, trivial, le_rfl, le_rfl, fun _ _ h _ ↦ h⟩
  top_mem := trivial
  iInf_mem _ _ _ := trivial

private noncomputable def a6IdxOf (e : a6Frame.Elem) : Fin 3 :=
  let _ := Classical.propDecidable
  if e.1 = a6Iso1 then 0 else if e.1 = a6Iso2 then 1 else 2

private lemma a6Iso_ne12 : a6Iso1 ≠ a6Iso2 := fun h ↦ by
  have h2 : (⟨2⟩ : A6) ∈ a6Iso1 := h ▸ (by decide : (2 : Fin 6).1 < 4)
  rcases h2 with h2 | h2 <;> simp at h2

private lemma a6Iso_ne13 : a6Iso1 ≠ ⊤ := fun h ↦ by
  have h4 : (⟨4⟩ : A6) ∈ a6Iso1 := h ▸ trivial
  rcases h4 with h4 | h4 <;> simp at h4

private lemma a6Iso_ne23 : a6Iso2 ≠ ⊤ := fun h ↦ by
  have h4 : (⟨4⟩ : A6) ∈ a6Iso2 := h ▸ trivial
  exact (by decide : ¬(4 : Fin 6).1 < 4) h4

private lemma a6Iso_le12 : a6Iso1 ≤ a6Iso2 := fun _ hx ↦ by
  rcases hx with h | h <;> simp [h]

private lemma a6IdxOf_mono {e₁ e₂ : a6Frame.Elem} (h : e₁ ≤ e₂) :
    a6IdxOf e₁ ≤ a6IdxOf e₂ := by
  rcases a6_isoSub_eq e₁.1 with h1 | h1 | h1 <;> rcases a6_isoSub_eq e₂.1 with h2 | h2 | h2 <;>
    simp only [a6IdxOf, h1, h2, ↓reduceIte, a6Iso_ne12.symm, a6Iso_ne13.symm, a6Iso_ne23.symm]
  · decide
  · decide
  · decide
  · exfalso
    have h2' : (⟨2⟩ : A6) ∈ a6Iso1 := h2 ▸ h (h1.symm ▸ (by decide : (2 : Fin 6).1 < 4))
    rcases h2' with h2' | h2' <;> simp at h2'
  · decide
  · decide
  · exfalso
    have h4' : (⟨4⟩ : A6) ∈ a6Iso1 := h2 ▸ h (h1.symm ▸ trivial)
    rcases h4' with h4' | h4' <;> simp at h4'
  · exfalso
    have h4' : (⟨4⟩ : A6) ∈ a6Iso2 := h2 ▸ h (h1.symm ▸ trivial)
    exact (by decide : ¬(4 : Fin 6).1 < 4) h4'
  · decide

private lemma a6Frame_compSub_eq (e : a6Frame.Elem) :
    a6Frame.compSub magmaLang_hasArityGE2 e = a6Comp (a6IdxOf e) := by
  rcases a6_isoSub_eq e.1 with h | h | h
  · have hidx : a6IdxOf e = 0 := by simp [a6IdxOf, h]
    rw [hidx]
    ext x
    rw [a6Frame.mem_compSub_iff]
    constructor
    · intro hx
      have hx1 : x ∈ a6Iso1 := h ▸ hx.1
      exact hx1
    · refine fun hx ↦ ⟨h.symm ▸ (show x ∈ a6Iso1 from hx), fun j hj _ ↦ ?_⟩
      have hlt : a6IdxOf j < a6IdxOf e := by
        rcases eq_or_lt_of_le (a6IdxOf_mono hj.le) with heq | hlt'
        · exfalso
          rcases a6_isoSub_eq j.1 with hj1 | hj1 | hj1 <;>
            simp [a6IdxOf, h, hj1, a6Iso_ne12.symm, a6Iso_ne13.symm, a6Iso_ne23.symm] at heq
          exact ne_of_lt hj (Subtype.ext (hj1.trans h.symm))
        · exact hlt'
      rw [hidx] at hlt
      exact (Nat.not_lt_zero _ hlt).elim
  · have hidx : a6IdxOf e = 1 := by simp [a6IdxOf, h, a6Iso_ne12.symm]
    rw [hidx]
    ext ⟨v⟩
    rw [a6Frame.mem_compSub_iff]
    constructor
    · rintro ⟨hx, hnot⟩
      have hx2 : (⟨v⟩ : A6) ∈ a6Iso2 := h ▸ hx
      have hlt1 : (⟨a6Iso1, trivial⟩ : a6Frame.Elem) < e :=
        lt_of_le_of_ne (show a6Iso1 ≤ e.1 from h.symm ▸ a6Iso_le12)
          (fun heq ↦ a6Iso_ne12 (congrArg Subtype.val heq |>.trans h))
      have hnot1 : (⟨v⟩ : A6) ∉ a6Iso1 := hnot ⟨a6Iso1, trivial⟩ hlt1
      fin_cases v <;> simp [a6Comp] at hx2 hnot1 ⊢
    · intro hx
      have hv4 : (⟨v⟩ : A6) ∈ a6Iso2 := by
        rcases hx with hv | hv
        · change v = 2 at hv; subst hv; exact show (2 : Fin 6).1 < 4 by decide
        · change v = 3 at hv; subst hv; exact show (3 : Fin 6).1 < 4 by decide
      refine ⟨h.symm ▸ hv4, fun j hj hxj ↦ ?_⟩
      rcases a6_isoSub_eq j.1 with hj1 | hj1 | hj1
      · have hx1 : (⟨v⟩ : A6) ∈ a6Iso1 := hj1 ▸ hxj
        fin_cases v <;> simp [a6Comp] at hx hx1
      · exact ne_of_lt hj (Subtype.ext (hj1.trans h.symm))
      · have hj_top : j = ⊤ := Subtype.ext hj1
        exact not_lt_of_ge (hj_top ▸ le_top) hj
  · have hidx : a6IdxOf e = 2 := by simp [a6IdxOf, h, a6Iso_ne13.symm, a6Iso_ne23.symm]
    rw [hidx]
    ext ⟨v⟩
    rw [a6Frame.mem_compSub_iff]
    constructor
    · rintro ⟨_, hnot⟩
      have he_top : e = ⊤ := Subtype.ext h
      have hlt2 : (⟨a6Iso2, trivial⟩ : a6Frame.Elem) < e :=
        lt_of_le_of_ne (he_top ▸ le_top)
          (fun heq ↦ a6Iso_ne23 (congrArg Subtype.val heq |>.trans h))
      have hnot2 : (⟨v⟩ : A6) ∉ a6Iso2 := hnot ⟨a6Iso2, trivial⟩ hlt2
      fin_cases v <;> simp [a6Comp] at hnot2 ⊢
    · intro hx
      refine ⟨h.symm ▸ trivial, fun j hj hxj ↦ ?_⟩
      rcases a6_isoSub_eq j.1 with hj1 | hj1 | hj1
      · have hx1 : (⟨v⟩ : A6) ∈ a6Iso1 := hj1 ▸ hxj
        fin_cases v <;> simp [a6Comp] at hx hx1
      · have hx2 : (⟨v⟩ : A6) ∈ a6Iso2 := hj1 ▸ hxj
        fin_cases v <;> simp [a6Comp] at hx hx2
      · exact ne_of_lt hj (Subtype.ext (hj1.trans h.symm))

private def a6ChoiceHom (c₁₂ c₂₃ : Bool) :
    ∀ i j : Fin 3, i ≤ j → a6Comp i →[magmaLang] a6Comp j
  | 0, 0, _ => Hom.id magmaLang (a6Comp 0)
  | 1, 1, _ => Hom.id magmaLang (a6Comp 1)
  | 2, 2, _ => Hom.id magmaLang (a6Comp 2)
  | 0, 1, _ => if c₁₂ then a6Phi12 else a6Psi12
  | 1, 2, _ => if c₂₃ then a6Phi23 else a6Psi23
  | 0, 2, _ => (if c₂₃ then a6Phi23 else a6Psi23).comp (if c₁₂ then a6Phi12 else a6Psi12)
  | 1, 0, h => absurd h (by decide)
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)

private lemma a6ChoiceHom_self (c₁₂ c₂₃ : Bool) (i : Fin 3) (h : i ≤ i) (x : a6Comp i) :
    (a6ChoiceHom c₁₂ c₂₃ i i h x : A6) = x.1 := by
  fin_cases i <;> rfl

private lemma a6ChoiceHom_comp (c₁₂ c₂₃ : Bool) {i j k : Fin 3} (hij : i ≤ j) (hjk : j ≤ k)
    (x : a6Comp i) :
    (a6ChoiceHom c₁₂ c₂₃ j k hjk (a6ChoiceHom c₁₂ c₂₃ i j hij x) : A6) =
      (a6ChoiceHom c₁₂ c₂₃ i k (le_trans hij hjk) x : A6) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | rfl | exact absurd hij (by decide) | exact absurd hjk (by decide)

private lemma a6ChoiceHom_val_01 (c₁₂ c₂₃ : Bool) {i j : Fin 3} (hi : i = 0) (hj : j = 1)
    (h : i ≤ j) (x : a6Comp i) :
    (a6ChoiceHom c₁₂ c₂₃ i j h x : A6).val =
      if c₁₂ then (if x.1.val = 0 then 2 else 3) else 2 := by
  subst hi; subst hj; cases c₁₂ <;> rfl

private lemma a6ChoiceHom_val_12 (c₁₂ c₂₃ : Bool) {i j : Fin 3} (hi : i = 1) (hj : j = 2)
    (h : i ≤ j) (x : a6Comp i) :
    (a6ChoiceHom c₁₂ c₂₃ i j h x : A6).val =
      if c₂₃ then (if x.1.val = 2 then 4 else 5) else 4 := by
  subst hi; subst hj; cases c₂₃ <;> rfl

private noncomputable def a6FrameHom (c₁₂ c₂₃ : Bool) {e₁ e₂ : a6Frame.Elem} (h : e₁ ≤ e₂) :
    a6Frame.compSub magmaLang_hasArityGE2 e₁ →[magmaLang]
      a6Frame.compSub magmaLang_hasArityGE2 e₂ :=
  (subHomOfEq (a6Frame_compSub_eq e₂).symm).comp
    ((a6ChoiceHom c₁₂ c₂₃ (a6IdxOf e₁) (a6IdxOf e₂) (a6IdxOf_mono h)).comp
      (subHomOfEq (a6Frame_compSub_eq e₁)))

private lemma a6FrameHom_coe (c₁₂ c₂₃ : Bool) {e₁ e₂ : a6Frame.Elem} (h : e₁ ≤ e₂)
    (x : a6Frame.compSub magmaLang_hasArityGE2 e₁) :
    (a6FrameHom c₁₂ c₂₃ h x : A6) =
      (a6ChoiceHom c₁₂ c₂₃ (a6IdxOf e₁) (a6IdxOf e₂) (a6IdxOf_mono h)
        (subHomOfEq (a6Frame_compSub_eq e₁) x) : A6) := by
  simp only [a6FrameHom, Hom.comp_apply, subHomOfEq_coe]

/-- Four distinct `IsolatedSystem`s over `a6Frame`, indexed by `(c₁₂, c₂₃) : Bool × Bool`
(`true` = `φ`, `false` = `ψ`). -/
noncomputable def a6System (c₁₂ c₂₃ : Bool) : IsolatedSystem magmaLang_hasArityGE2 A6 where
  frame := a6Frame
  hom {_ _} h := a6FrameHom c₁₂ c₂₃ h
  sound := by
    refine isSoundPHomSet_of_directedSystem_isPHom magmaLang_hasArityGE2 a6Frame _ ?_ ?_
    · refine ⟨fun e x ↦ ?_, fun e₃ e₂ e₁ h₁₂ h₂₃ x ↦ ?_⟩
      · apply Subtype.ext
        rw [a6FrameHom_coe, a6ChoiceHom_self, subHomOfEq_coe]
      · apply Subtype.ext
        rw [a6FrameHom_coe, a6FrameHom_coe]
        have hstep : subHomOfEq (a6Frame_compSub_eq e₂) (a6FrameHom c₁₂ c₂₃ h₁₂ x) =
            a6ChoiceHom c₁₂ c₂₃ (a6IdxOf e₁) (a6IdxOf e₂) (a6IdxOf_mono h₁₂)
              (subHomOfEq (a6Frame_compSub_eq e₁) x) := by
          apply Subtype.ext
          rw [subHomOfEq_coe, a6FrameHom_coe]
        rw [hstep, a6ChoiceHom_comp]
    · intro e₁ e₂ h
      rcases eq_or_lt_of_le h with rfl | hlt
      · refine ⟨le_rfl, fun _ x ↦ ?_, fun hlt' ↦ absurd hlt' (lt_irrefl _)⟩
        rw [a6FrameHom_coe, a6ChoiceHom_self, subHomOfEq_coe]
      · have hlt_idx : a6IdxOf e₁ < a6IdxOf e₂ := by
          rcases eq_or_lt_of_le (a6IdxOf_mono h) with heq | hlt'
          · exfalso
            rcases a6_isoSub_eq e₁.1 with h1 | h1 | h1 <;>
              rcases a6_isoSub_eq e₂.1 with h2 | h2 | h2 <;>
              simp [a6IdxOf, h1, h2, a6Iso_ne12.symm, a6Iso_ne13.symm, a6Iso_ne23.symm] at heq
            all_goals exact ne_of_lt hlt (Subtype.ext (h1.trans h2.symm))
          · exact hlt'
        have hph := a6_any_hom_isPHom hlt_idx
          (a6ChoiceHom c₁₂ c₂₃ (a6IdxOf e₁) (a6IdxOf e₂) (a6IdxOf_mono h))
        refine ⟨h, fun heq ↦ absurd heq (ne_of_lt hlt), fun _ {n} fn a ⟨k, hk, hmem⟩ ↦ ?_⟩
        have hpiece : ∀ r : Fin n, piecewiseFun (a6FrameHom c₁₂ c₂₃ h) (a r) =
            piecewiseFun (a6ChoiceHom c₁₂ c₂₃ (a6IdxOf e₁) (a6IdxOf e₂) (a6IdxOf_mono h)) (a r) :=
          fun r ↦ by
            by_cases hr : a r ∈ a6Frame.compSub magmaLang_hasArityGE2 e₁
            · have hr' : a r ∈ a6Comp (a6IdxOf e₁) := a6Frame_compSub_eq e₁ ▸ hr
              rw [piecewiseFun_of_mem _ hr, piecewiseFun_of_mem _ hr', a6FrameHom_coe]
              have hsub : subHomOfEq (a6Frame_compSub_eq e₁) ⟨a r, hr⟩ = ⟨a r, hr'⟩ :=
                Subtype.ext (subHomOfEq_coe _ _)
              rw [hsub]
            · have hr' : a r ∉ a6Comp (a6IdxOf e₁) := a6Frame_compSub_eq e₁ ▸ hr
              rw [piecewiseFun_of_not_mem _ hr, piecewiseFun_of_not_mem _ hr']
        simp only [hpiece]
        exact hph.2.2 hlt_idx fn a ⟨a6IdxOf k, a6IdxOf_mono hk, a6Frame_compSub_eq k ▸ hmem⟩

/-- The four systems `a6System c₁₂ c₂₃` over `a6Frame` are pairwise distinct. -/
theorem a6System_injective (c₁₂ c₂₃ c₁₂' c₂₃' : Bool)
    (h : a6System c₁₂ c₂₃ = a6System c₁₂' c₂₃') :
    c₁₂ = c₁₂' ∧ c₂₃ = c₂₃' := by
  have hhom : (fun ⦃e₁ e₂ : a6Frame.Elem⦄ (hle : e₁ ≤ e₂) ↦ a6FrameHom c₁₂ c₂₃ hle) =
      (fun ⦃e₁ e₂ : a6Frame.Elem⦄ (hle : e₁ ≤ e₂) ↦ a6FrameHom c₁₂' c₂₃' hle) :=
    isoSystem_hom_eq_of_eq h
  have h12 : c₁₂ = c₁₂' := by
    let e1 : a6Frame.Elem := ⟨a6Iso1, trivial⟩
    let e2 : a6Frame.Elem := ⟨a6Iso2, trivial⟩
    have hle : e1 ≤ e2 := a6Iso_le12
    have hb : (⟨1⟩ : A6) ∈ a6Frame.compSub magmaLang_hasArityGE2 e1 :=
      (a6Frame_compSub_eq e1).symm ▸ (by simp [a6IdxOf, e1, a6Comp])
    have hval : (a6FrameHom c₁₂ c₂₃ hle ⟨⟨1⟩, hb⟩ : A6).val =
        (a6FrameHom c₁₂' c₂₃' hle ⟨⟨1⟩, hb⟩ : A6).val :=
      congrArg (fun fn ↦ (fn hle ⟨⟨1⟩, hb⟩ : A6).val) hhom
    have hi1 : a6IdxOf e1 = 0 := by simp [a6IdxOf, e1]
    have hi2 : a6IdxOf e2 = 1 := by simp [a6IdxOf, e2, a6Iso_ne12.symm]
    rw [a6FrameHom_coe, a6FrameHom_coe, a6ChoiceHom_val_01 _ _ hi1 hi2,
      a6ChoiceHom_val_01 _ _ hi1 hi2, subHomOfEq_coe] at hval
    cases c₁₂ <;> cases c₁₂' <;> simp at hval ⊢
  have h23 : c₂₃ = c₂₃' := by
    let e2 : a6Frame.Elem := ⟨a6Iso2, trivial⟩
    let e3 : a6Frame.Elem := ⟨⊤, trivial⟩
    have hle : e2 ≤ e3 := le_top
    have hd : (⟨3⟩ : A6) ∈ a6Frame.compSub magmaLang_hasArityGE2 e2 :=
      (a6Frame_compSub_eq e2).symm ▸ (by simp [a6IdxOf, e2, a6Iso_ne12.symm, a6Comp])
    have hval : (a6FrameHom c₁₂ c₂₃ hle ⟨⟨3⟩, hd⟩ : A6).val =
        (a6FrameHom c₁₂' c₂₃' hle ⟨⟨3⟩, hd⟩ : A6).val :=
      congrArg (fun fn ↦ (fn hle ⟨⟨3⟩, hd⟩ : A6).val) hhom
    have hi2 : a6IdxOf e2 = 1 := by simp [a6IdxOf, e2, a6Iso_ne12.symm]
    have hi3 : a6IdxOf e3 = 2 := by simp [a6IdxOf, e3, a6Iso_ne13.symm, a6Iso_ne23.symm]
    rw [a6FrameHom_coe, a6FrameHom_coe, a6ChoiceHom_val_12 _ _ hi2 hi3,
      a6ChoiceHom_val_12 _ _ hi2 hi3, subHomOfEq_coe] at hval
    cases c₂₃ <;> cases c₂₃' <;> simp at hval ⊢
  exact ⟨h12, h23⟩

/-- `A₆` is a non-trivial Płonka sum. -/
theorem a6_isNontrivialPlonkaSum : IsNontrivialPlonkaSum magmaLang A6 :=
  (decomposition_thm (a6System true true)).2.2

end Example6

end Papers.arxiv_2402_14681
