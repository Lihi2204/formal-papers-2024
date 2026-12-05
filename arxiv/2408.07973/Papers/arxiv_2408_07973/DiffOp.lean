module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Ünal Göktaş, "Using
   Symmetries to Investigate the Complete Integrability, Solitary Wave Solutions and Solitons of
   the Gardner Equation", arXiv:2408.07973 (v1), https://arxiv.org/abs/2408.07973v1, DOI:
   https://doi.org/10.3390/mca29050091. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.DifferentialOperator.JetDifferentialOperator
public import Papers.arxiv_2408_07973.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Formal Differential and Integro-Differential Operators over Jet Space

This module defines the noncommutative algebra of formal linear differential operators
`DiffOp R` ($\sum_k a_k D_x^k$ with coefficients $a_k \in R[X_n : n \in \mathbb{N}]$ and Leibniz
multiplication $D_x \circ a = a D_x + D_x(a)$) and the space of formal integro-differential
operators `IntDiffOp R` ($\sum_k a_k D_x^k + \sum_j L_j D_x^{-1} (R_j \mathrm{I})$, with nonlocal
part canonically modeled by the tensor product `MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R`),
together with their evolutionary derivative $D_t$, operator composition, and analytic realization on
smooth functions.

## Main declarations

- `Papers.arxiv_2408_07973.DiffOp`: formal differential operators with `zero`, `add`, `neg`,
  `sub`, `ofPoly`, `dxPow`, `comp`, `commutator`, `evoDeriv`, and `applyPoly`.
- `Papers.arxiv_2408_07973.DiffOp.applySmooth` and `DiffOp.applySmooth_comp`: analytic action
  of formal differential operators on smooth functions $\psi(t, x)$ and proof that formal
  composition matches genuine operator composition.
- `Papers.arxiv_2408_07973.IntDiffOp`: formal integro-differential operators with
  `compLeftDiff` (moving $D_x$ right), `compRightDiff` (integration by parts moving $D_x$ left
  under $D_x^{-1}$), `evoDeriv`, and `lieDeriv` ($D_t \mathcal{R} + [\mathcal{R}, F']$).
- Verification of the paper's operator rewrite rules (`\ref{Dx2onuI}`, `\ref{gardnerDxTwousqDx}`,
  `\ref{intbyparts}`, `\ref{gardnerDxcubeduxIntDxuI}`).

## Source correspondence

- `arXiv:2408.07973v1`, Section 7 (`\ref{definingeqR}`, `\ref{frechetF}`, `\ref{formR}`,
  `\ref{frechetR}`, `\ref{recoperR0R1}`, `\ref{Dx2onuI}`, `\ref{gardnerDxTwousqDx}`,
  `\ref{intbyparts}`, `\ref{gardnerDxcubeduxIntDxuI}`), Section 8 (`\ref{LaxLandM}`,
  `\ref{compatibilityLMpsi2}`, `\ref{laxeq}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_07973

open MvPolynomial PaperLib.MvPolynomial
open scoped TensorProduct

/-! ### 1. Formal linear differential operators $\sum_k a_k D_x^k$ -/

/-- Formal linear differential operator $\sum_k a_k D_x^k$ with differential-polynomial
coefficients $a_k \in R[X_n : n \in \mathbb{N}]$, bridged transparently to
`MvPolynomial.JetDiffOp`. -/
abbrev DiffOp (R : Type*) [CommRing R] := MvPolynomial.JetDiffOp R

namespace DiffOp

variable {R : Type*} [CommRing R]

/-- Extensionality for formal differential operators. -/
theorem ext {P Q : DiffOp R} (h : P.coeff = Q.coeff) : P = Q :=
  MvPolynomial.JetDiffOp.ext h

/-- Extensionality equivalence for formal differential operators. -/
theorem ext_iff {P Q : DiffOp R} : P = Q ↔ P.coeff = Q.coeff :=
  MvPolynomial.JetDiffOp.ext_iff

/-- Zero differential operator. -/
noncomputable abbrev zero : DiffOp R := MvPolynomial.JetDiffOp.zero

/-- Addition of differential operators. -/
noncomputable abbrev add (P Q : DiffOp R) : DiffOp R := MvPolynomial.JetDiffOp.add P Q

/-- Negation of a differential operator. -/
noncomputable abbrev neg (P : DiffOp R) : DiffOp R := MvPolynomial.JetDiffOp.neg P

/-- Subtraction of differential operators. -/
noncomputable abbrev sub (P Q : DiffOp R) : DiffOp R := MvPolynomial.JetDiffOp.sub P Q

/-- Multiplication operator $a \, \mathrm{I}$ (order $0$). -/
noncomputable abbrev ofPoly (a : MvPolynomial ℕ R) : DiffOp R :=
  MvPolynomial.JetDiffOp.ofPoly a

/-- Single term $a \, D_x^k$. -/
noncomputable abbrev term (k : ℕ) (a : MvPolynomial ℕ R) : DiffOp R :=
  MvPolynomial.JetDiffOp.term k a

/-- Pure derivative operator $D_x^k$. -/
noncomputable abbrev dxPow (k : ℕ) : DiffOp R :=
  MvPolynomial.JetDiffOp.dxPow k

lemma coeff_zero (k : ℕ) : (0 : DiffOp R).coeff k = 0 :=
  MvPolynomial.JetDiffOp.coeff_zero k
lemma coeff_add (P Q : DiffOp R) (k : ℕ) :
    (P + Q).coeff k = P.coeff k + Q.coeff k :=
  MvPolynomial.JetDiffOp.coeff_add P Q k
lemma coeff_neg (P : DiffOp R) (k : ℕ) : (-P).coeff k = -P.coeff k :=
  MvPolynomial.JetDiffOp.coeff_neg P k
lemma coeff_sub (P Q : DiffOp R) (k : ℕ) :
    (P - Q).coeff k = P.coeff k - Q.coeff k :=
  MvPolynomial.JetDiffOp.coeff_sub P Q k
lemma coeff_ofPoly (a : MvPolynomial ℕ R) (k : ℕ) :
    (ofPoly a).coeff k = Finsupp.single 0 a k :=
  MvPolynomial.JetDiffOp.coeff_ofPoly a k
lemma coeff_term (m : ℕ) (a : MvPolynomial ℕ R) (k : ℕ) :
    (term m a).coeff k = Finsupp.single m a k :=
  MvPolynomial.JetDiffOp.coeff_term m a k
lemma coeff_dxPow (m k : ℕ) :
    (dxPow (R := R) m).coeff k = Finsupp.single m (1 : MvPolynomial ℕ R) k :=
  MvPolynomial.JetDiffOp.coeff_dxPow m k

/-- Left multiplication by a differential polynomial $a$ (acting on coefficients). -/
noncomputable def mulLeft (a : MvPolynomial ℕ R) (P : DiffOp R) : DiffOp R :=
  ⟨P.coeff.mapRange (fun c ↦ a * c) (mul_zero a)⟩

@[simp]
lemma coeff_mulLeft (a : MvPolynomial ℕ R) (P : DiffOp R) (k : ℕ) :
    (mulLeft a P).coeff k = a * P.coeff k := by
  simp [mulLeft]

/-- Left composition with $D_x$: $D_x \circ (\sum_k a_k D_x^k) = \sum_k D_x(a_k) D_x^k +
\sum_k a_k D_x^{k+1}$. -/
noncomputable def dxLeft (P : DiffOp R) : DiffOp R :=
  ⟨P.coeff.mapRange (natShiftDerivation R) (map_zero _) +
    P.coeff.mapDomain (· + 1)⟩

/-- Coefficient formula for `dxLeft`. -/
lemma coeff_dxLeft_zero (P : DiffOp R) :
    (dxLeft P).coeff 0 = natShiftDerivation R (P.coeff 0) := by
  simp only [dxLeft, Finsupp.add_apply, Finsupp.mapRange_apply]
  have h0 : P.coeff.mapDomain (· + 1) 0 = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    exact Nat.succ_ne_zero m hm
  rw [h0, add_zero]

/-- Coefficient formula for `dxLeft` at `k + 1`. -/
lemma coeff_dxLeft_succ (P : DiffOp R) (k : ℕ) :
    (dxLeft P).coeff (k + 1) = natShiftDerivation R (P.coeff (k + 1)) + P.coeff k := by
  classical
  simp only [dxLeft, Finsupp.add_apply, Finsupp.mapRange_apply]
  have hmap : P.coeff.mapDomain (· + 1) (k + 1) = P.coeff k := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    by_cases hk : k ∈ P.coeff.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro a _ ha
        exact Finsupp.single_eq_of_ne (fun h ↦ ha (Nat.succ.inj h.symm))
      · intro h; exact absurd hk h
    · rw [Finsupp.notMem_support_iff.mp hk]
      refine Finset.sum_eq_zero fun a ha ↦ Finsupp.single_eq_of_ne ?_
      intro h
      exact hk (Nat.succ.inj h.symm ▸ ha)
  rw [hmap]

/-- Left composition with $D_x^n$ by iterating `dxLeft`. -/
noncomputable def dxPowLeft : ℕ → DiffOp R → DiffOp R
  | 0, P => P
  | n + 1, P => dxLeft (dxPowLeft n P)

@[simp] lemma dxPowLeft_zero (P : DiffOp R) : dxPowLeft 0 P = P := by rfl
@[simp] lemma dxPowLeft_succ (n : ℕ) (P : DiffOp R) :
    dxPowLeft (n + 1) P = dxLeft (dxPowLeft n P) := by rfl

lemma dxLeft_add (P Q : DiffOp R) : dxLeft (P + Q) = dxLeft P + dxLeft Q := by
  refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
  cases k with
  | zero => simp [coeff_dxLeft_zero]
  | succ k => simp [coeff_dxLeft_succ]; ring

lemma dxLeft_zero : dxLeft (0 : DiffOp R) = 0 := by
  refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
  cases k with
  | zero => simp [coeff_dxLeft_zero]
  | succ k => simp [coeff_dxLeft_succ]

lemma dxPowLeft_add (n : ℕ) (P Q : DiffOp R) :
    dxPowLeft n (P + Q) = dxPowLeft n P + dxPowLeft n Q := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dxPowLeft_succ, ih, dxLeft_add]

lemma dxPowLeft_zero_op (n : ℕ) : dxPowLeft n (0 : DiffOp R) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dxPowLeft_succ, ih, dxLeft_zero]

/-- Noncommutative composition $P \circ Q$ of formal differential operators. -/
noncomputable def comp (P Q : DiffOp R) : DiffOp R :=
  P.coeff.sum fun k a ↦ mulLeft a (dxPowLeft k Q)

/-- Commutator $[P, Q] = P \circ Q - Q \circ P$. -/
noncomputable def commutator (P Q : DiffOp R) : DiffOp R :=
  comp P Q - comp Q P

/-- Definitional characterization of `DiffOp.commutator`. -/
lemma commutator_def (P Q : DiffOp R) :
    commutator P Q = comp P Q - comp Q P := by
  rfl

/-- Evolutionary time derivative $D_F(\sum_k a_k D_x^k) = \sum_k D_F(a_k) D_x^k$. -/
noncomputable def evoDeriv (F : MvPolynomial ℕ R) (P : DiffOp R) : DiffOp R :=
  ⟨P.coeff.mapRange (evolutionDeriv F) (map_zero _)⟩

@[simp]
lemma coeff_evoDeriv (F : MvPolynomial ℕ R) (P : DiffOp R) (k : ℕ) :
    (evoDeriv F P).coeff k = evolutionDeriv F (P.coeff k) := by
  simp [evoDeriv]

/-- Action of a formal differential operator on a differential polynomial $G$:
$(\sum_k a_k D_x^k)(G) = \sum_k a_k D_x^k(G)$. -/
noncomputable abbrev applyPoly (P : DiffOp R) (G : MvPolynomial ℕ R) : MvPolynomial ℕ R :=
  MvPolynomial.JetDiffOp.applyPoly P G

/-- Definitional characterization of `DiffOp.applyPoly`. -/
lemma applyPoly_def (P : DiffOp R) (G : MvPolynomial ℕ R) :
    P.applyPoly G = P.coeff.sum fun k a ↦ a * (⇑(natShiftDerivation R))^[k] G :=
  MvPolynomial.JetDiffOp.applyPoly_def P G

/-- `R`-linear map induced by `DiffOp.applyPoly` on `MvPolynomial ℕ R`. -/
noncomputable abbrev toLinearMap (P : DiffOp R) : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  MvPolynomial.JetDiffOp.toLinearMap P

/-- Definitional characterization of `DiffOp.toLinearMap`. -/
lemma toLinearMap_apply (P : DiffOp R) (G : MvPolynomial ℕ R) :
    P.toLinearMap G = P.applyPoly G :=
  MvPolynomial.JetDiffOp.toLinearMap_apply P G

/-- If every nonzero term of `P` has order `≤ m`, then `P.toLinearMap` belongs to the
Grothendieck differential operator submodule `TauCeti.differentialOperators` of order `m`. -/
theorem toLinearMap_mem_differentialOperators (P : DiffOp R) (m : ℕ)
    (hm : ∀ k ∈ P.coeff.support, k ≤ m) :
    P.toLinearMap ∈
      TauCeti.differentialOperators R (MvPolynomial ℕ R) (MvPolynomial ℕ R) (MvPolynomial ℕ R) m :=
  MvPolynomial.JetDiffOp.toLinearMap_mem_differentialOperators P m hm

private lemma coeff_eq_zero : (0 : DiffOp R).coeff = 0 :=
  Finsupp.ext coeff_zero

private lemma coeff_eq_add (P Q : DiffOp R) : (P + Q).coeff = P.coeff + Q.coeff :=
  Finsupp.ext (coeff_add P Q)

private lemma coeff_eq_term (m : ℕ) (a : MvPolynomial ℕ R) :
    (term m a).coeff = Finsupp.single m a :=
  Finsupp.ext (coeff_term m a)

private lemma coeff_eq_dxPow (m : ℕ) :
    (dxPow (R := R) m).coeff = Finsupp.single m (1 : MvPolynomial ℕ R) :=
  Finsupp.ext (coeff_dxPow m)

private lemma dxPow_eq_term (m : ℕ) : dxPow (R := R) m = term m 1 :=
  ext (Finsupp.ext fun k ↦ by rw [coeff_dxPow, coeff_term])

private lemma ofPoly_eq_term (a : MvPolynomial ℕ R) : ofPoly a = term 0 a :=
  ext (Finsupp.ext fun k ↦ by rw [coeff_ofPoly, coeff_term])

/-- Multiplication by a differential polynomial `a` defines a Grothendieck differential operator
of order `0`. -/
theorem toLinearMap_ofPoly_mem_differentialOperators (a : MvPolynomial ℕ R) :
    (ofPoly a).toLinearMap ∈
      TauCeti.differentialOperators R (MvPolynomial ℕ R) (MvPolynomial ℕ R)
        (MvPolynomial ℕ R) 0 :=
  MvPolynomial.JetDiffOp.toLinearMap_ofPoly_mem_differentialOperators a

/-- The pure derivative operator $D_x^m$ defines a Grothendieck differential operator of order
`m`. -/
theorem toLinearMap_dxPow_mem_differentialOperators (m : ℕ) :
    (dxPow (R := R) m).toLinearMap ∈
      TauCeti.differentialOperators R (MvPolynomial ℕ R) (MvPolynomial ℕ R)
        (MvPolynomial ℕ R) m :=
  MvPolynomial.JetDiffOp.toLinearMap_dxPow_mem_differentialOperators m

/-- Additivity of `DiffOp.applyPoly` in the differential operator. -/
lemma applyPoly_add (P Q : DiffOp R) (G : MvPolynomial ℕ R) :
    (P + Q).applyPoly G = P.applyPoly G + Q.applyPoly G :=
  MvPolynomial.JetDiffOp.applyPoly_add P Q G

/-- Action of a single-term operator `term k a` on a differential polynomial. -/
lemma applyPoly_term (k : ℕ) (a G : MvPolynomial ℕ R) :
    (term k a).applyPoly G = a * (⇑(natShiftDerivation R))^[k] G :=
  MvPolynomial.JetDiffOp.applyPoly_term k a G

/-- Action of a multiplication operator `ofPoly a` on a differential polynomial. -/
lemma applyPoly_ofPoly (a G : MvPolynomial ℕ R) :
    (ofPoly a).applyPoly G = a * G :=
  MvPolynomial.JetDiffOp.applyPoly_ofPoly a G

/-- Action of a pure derivative operator `dxPow k` on a differential polynomial. -/
lemma applyPoly_dxPow (k : ℕ) (G : MvPolynomial ℕ R) :
    (dxPow (R := R) k).applyPoly G = (⇑(natShiftDerivation R))^[k] G :=
  MvPolynomial.JetDiffOp.applyPoly_dxPow k G

/-- Formal Fréchet derivative operator $F' = \sum_k (\partial F / \partial X_k) D_x^k$. -/
noncomputable def frechetOp (F : MvPolynomial ℕ R) : DiffOp R :=
  ⟨∑ k ∈ F.vars, Finsupp.single k (pderiv k F)⟩

/-- Coefficient formula for `DiffOp.frechetOp`. -/
@[simp]
lemma coeff_frechetOp (F : MvPolynomial ℕ R) (k : ℕ) :
    (frechetOp F).coeff k = pderiv k F := by
  classical
  change (∑ j ∈ F.vars, Finsupp.single j (pderiv j F)) k = pderiv k F
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → ℕ →₀ MvPolynomial ℕ R),
      (∑ j ∈ s, g j) k = ∑ j ∈ s, g j k := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  rw [hsum]
  by_cases hk : k ∈ F.vars
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      exact Finsupp.single_eq_of_ne hjk.symm
    · intro h; exact absurd hk h
  · rw [pderiv_eq_zero_of_notMem_vars hk]
    refine Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne ?_
    rintro rfl
    exact hk hj

/-- Applying the formal Fréchet operator `frechetOp F` to $G$ agrees with `frechetDeriv F G`. -/
theorem applyPoly_frechetOp (F G : MvPolynomial ℕ R) :
    (frechetOp F).applyPoly G = frechetDeriv F G := by
  classical
  rw [frechetDeriv_eq_sum_vars, applyPoly_def, frechetOp]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial ℕ R),
      (∑ k ∈ s, Finsupp.single k (f k)).sum (fun k a ↦ a * (⇑(natShiftDerivation R))^[k] G) =
        ∑ k ∈ s, f k * (⇑(natShiftDerivation R))^[k] G := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.sum_add_index']
      · rw [Finsupp.sum_single_index (zero_mul _), ih]
      · intro k; exact zero_mul _
      · intro k b₁ b₂; exact add_mul _ _ _
  exact hsum F.vars (fun k ↦ pderiv k F)

/-- The Gardner Fréchet derivative operator $(F_{\mathrm{Gardner}})'$ defines a Grothendieck
differential operator of order `3`. -/
theorem toLinearMap_frechetOp_gardnerF_mem_differentialOperators (α β : R) :
    (frechetOp (gardnerF α β)).toLinearMap ∈
      TauCeti.differentialOperators R (MvPolynomial ℕ R) (MvPolynomial ℕ R)
        (MvPolynomial ℕ R) 3 := by
  refine toLinearMap_mem_differentialOperators (frechetOp (gardnerF α β)) 3 fun k hk ↦ ?_
  rw [Finsupp.mem_support_iff, coeff_frechetOp] at hk
  by_contra hgt
  push Not at hgt
  apply hk
  rw [gardnerF_def, map_neg, map_add, map_add]
  have h0 : pderiv k (X 0 : MvPolynomial ℕ R) = 0 :=
    pderiv_X_of_ne (by omega : (0 : ℕ) ≠ k)
  have h1 : pderiv k (X 1 : MvPolynomial ℕ R) = 0 :=
    pderiv_X_of_ne (by omega : (1 : ℕ) ≠ k)
  have h3 : pderiv k (X 3 : MvPolynomial ℕ R) = 0 :=
    pderiv_X_of_ne (by omega : (3 : ℕ) ≠ k)
  simp [Derivation.leibniz, Derivation.leibniz_pow, h0, h1, h3]

/-- Coefficient formula for `DiffOp.comp`. -/
lemma coeff_comp (P Q : DiffOp R) (k : ℕ) :
    (comp P Q).coeff k = P.coeff.sum fun m a ↦ a * (dxPowLeft m Q).coeff k := by
  classical
  rw [comp]
  have haux : ∀ (s : Finset ℕ) (h : ℕ → DiffOp R),
      (∑ i ∈ s, h i).coeff k = ∑ i ∈ s, (h i).coeff k := by
    intro s h
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]
  rw [Finsupp.sum, Finsupp.sum, haux]
  refine Finset.sum_congr rfl ?_
  intro m _
  exact coeff_mulLeft _ _ _

/-- Coefficient formula for `DiffOp.commutator`. -/
lemma coeff_commutator (P Q : DiffOp R) (k : ℕ) :
    (commutator P Q).coeff k = (comp P Q).coeff k - (comp Q P).coeff k := by
  rw [commutator_def, coeff_sub]

/-- Formal Leibniz expansion:
$D_x^2 \circ (u \mathrm{I}) = u_{xx} \mathrm{I} + 2 u_x D_x + u D_x^2$. -/
theorem dxPow_two_comp_ofPoly_u :
    comp (dxPow (R := R) 2) (ofPoly (X 0)) =
      term 0 (X 2) + term 1 (2 * X 1) + term 2 (X 0) := by
  refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_comp, coeff_eq_dxPow, Finsupp.sum_single_index (zero_mul _), one_mul]
  rcases k with _ | _ | _ | k
  · simp [dxPowLeft, coeff_dxLeft_zero]
  · simp [dxPowLeft, coeff_dxLeft_succ, coeff_dxLeft_zero]
    ring
  · simp [dxPowLeft, coeff_dxLeft_succ]
  · simp [dxPowLeft, coeff_dxLeft_succ]

/-- Formal Leibniz expansion:
$D_x^2 \circ (u^2 D_x) = (2 u_x^2 + 2 u u_{xx}) D_x + 4 u u_x D_x^2 + u^2 D_x^3$. -/
theorem dxPow_two_comp_uSq_dx :
    comp (dxPow (R := R) 2) (term 1 (X 0 ^ 2)) =
      term 1 (2 * X 1 ^ 2 + 2 * X 0 * X 2) + term 2 (4 * X 0 * X 1) + term 3 (X 0 ^ 2) := by
  refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_comp, coeff_eq_dxPow, Finsupp.sum_single_index (zero_mul _), one_mul]
  have hd2 : natShiftDerivation R (2 : MvPolynomial ℕ R) = 0 := by
    rw [show (2 : MvPolynomial ℕ R) = algebraMap R _ 2 from (map_ofNat _ 2).symm,
      Derivation.map_algebraMap]
  rcases k with _ | _ | _ | _ | k
  · simp [dxPowLeft, coeff_dxLeft_zero]
  · simp [dxPowLeft, coeff_dxLeft_succ, coeff_dxLeft_zero, Derivation.leibniz_pow,
      Derivation.leibniz, smul_eq_mul, hd2]
    ring
  · simp [dxPowLeft, coeff_dxLeft_succ, Derivation.leibniz_pow, smul_eq_mul]
    ring
  · simp [dxPowLeft, coeff_dxLeft_succ]
  · simp [dxPowLeft, coeff_dxLeft_succ]

/-! ### 2. Analytic action of `DiffOp` on smooth functions -/

section SmoothAction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

private lemma contDiff_iteratedDeriv_top {f : ℝ → 𝕜} (hf : ContDiff ℝ ⊤ f) (k : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : deriv (iteratedDeriv k f) = fun x ↦ fderiv ℝ (iteratedDeriv k f) x 1 := by
      funext x
      exact ((ih.differentiable (by norm_num) x).hasFDerivAt.hasDerivAt).deriv
    rw [hfun]
    exact (ih.fderiv_right (m := ⊤) (by norm_num)).clm_apply contDiff_const

/-- Analytic evaluation of a formal differential operator $P = \sum_k a_k D_x^k$ at background
field $u$ acting on a test function $\psi$ at `(t, x)`:
$(P \psi)(t, x) = \sum_k \mathrm{jetEval}(u, t, x)(a_k) \, \partial_x^k \psi(t, x)$. -/
noncomputable def applySmooth (P : DiffOp 𝕜) (u ψ : ℝ → ℝ → 𝕜) (t x : ℝ) : 𝕜 :=
  P.coeff.sum fun k a ↦ jetEval u t x a * iteratedDeriv k (ψ t) x

/-- Definitional characterization of `DiffOp.applySmooth`. -/
lemma applySmooth_def (P : DiffOp 𝕜) (u ψ : ℝ → ℝ → 𝕜) (t x : ℝ) :
    P.applySmooth u ψ t x =
      P.coeff.sum fun k a ↦ jetEval u t x a * iteratedDeriv k (ψ t) x := by
  rfl

@[simp]
lemma applySmooth_zero (u ψ : ℝ → ℝ → 𝕜) (t x : ℝ) :
    (0 : DiffOp 𝕜).applySmooth u ψ t x = 0 := by
  rw [applySmooth_def, coeff_eq_zero, Finsupp.sum_zero_index]

@[simp]
lemma applySmooth_add (P Q : DiffOp 𝕜) (u ψ : ℝ → ℝ → 𝕜) (t x : ℝ) :
    (P + Q).applySmooth u ψ t x = P.applySmooth u ψ t x + Q.applySmooth u ψ t x := by
  rw [applySmooth_def, applySmooth_def, applySmooth_def, coeff_eq_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_mul])

@[simp]
lemma applySmooth_neg (P : DiffOp 𝕜) (u ψ : ℝ → ℝ → 𝕜) (t x : ℝ) :
    (-P).applySmooth u ψ t x = -P.applySmooth u ψ t x := by
  have h := applySmooth_add P (-P) u ψ t x
  rw [add_neg_cancel, applySmooth_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

@[simp]
lemma applySmooth_sub (P Q : DiffOp 𝕜) (u ψ : ℝ → ℝ → 𝕜) (t x : ℝ) :
    (P - Q).applySmooth u ψ t x = P.applySmooth u ψ t x - Q.applySmooth u ψ t x := by
  rw [sub_eq_add_neg, applySmooth_add, applySmooth_neg, ← sub_eq_add_neg]

@[simp]
lemma applySmooth_term (m : ℕ) (a : MvPolynomial ℕ 𝕜) (u ψ : ℝ → ℝ → 𝕜) (t x : ℝ) :
    (term m a).applySmooth u ψ t x = jetEval u t x a * iteratedDeriv m (ψ t) x := by
  rw [applySmooth_def, coeff_eq_term, Finsupp.sum_single_index (by simp)]

@[simp]
lemma applySmooth_mulLeft (a : MvPolynomial ℕ 𝕜) (P : DiffOp 𝕜) (u ψ : ℝ → ℝ → 𝕜) (t x : ℝ) :
    (mulLeft a P).applySmooth u ψ t x = jetEval u t x a * P.applySmooth u ψ t x := by
  rw [applySmooth_def, applySmooth_def, Finsupp.mul_sum]
  classical
  have hsub : (mulLeft a P).coeff.support ⊆ P.coeff.support := by
    intro k hk
    rw [Finsupp.mem_support_iff, coeff_mulLeft] at hk
    rw [Finsupp.mem_support_iff]
    intro h0; exact hk (by rw [h0, mul_zero])
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl ?_
    intro k _
    rw [coeff_mulLeft, map_mul, mul_assoc]
  · intro k _ hk
    rw [Finsupp.notMem_support_iff.mp hk, map_zero, zero_mul]

/-- Spatial smoothness of `y ↦ P.applySmooth u ψ t y`. -/
theorem contDiff_applySmooth_x {u ψ : ℝ → ℝ → 𝕜} {t : ℝ}
    (hu : ContDiff ℝ ⊤ (u t)) (hψ : ContDiff ℝ ⊤ (ψ t)) (P : DiffOp 𝕜) :
    ContDiff ℝ ⊤ (fun y ↦ P.applySmooth u ψ t y) := by
  rw [show (fun y ↦ P.applySmooth u ψ t y) =
      fun y ↦ ∑ k ∈ P.coeff.support, jetEval u t y (P.coeff k) * iteratedDeriv k (ψ t) y from
    funext fun _ ↦ rfl]
  exact ContDiff.sum fun k _ ↦
    (contDiff_jetEval_x hu (P.coeff k)).mul (contDiff_iteratedDeriv_top hψ k)

/-- Spatial derivative of `applySmooth` equals `applySmooth` of `dxLeft`. -/
theorem hasDerivAt_applySmooth_x {u ψ : ℝ → ℝ → 𝕜} {t : ℝ}
    (hu : ContDiff ℝ ⊤ (u t)) (hψ : ContDiff ℝ ⊤ (ψ t)) (P : DiffOp 𝕜) (x : ℝ) :
    HasDerivAt (fun y ↦ P.applySmooth u ψ t y) ((dxLeft P).applySmooth u ψ t x) x := by
  have hsum : HasDerivAt
      (fun y ↦ ∑ k ∈ P.coeff.support, jetEval u t y (P.coeff k) * iteratedDeriv k (ψ t) y)
      (∑ k ∈ P.coeff.support,
        (jetEval u t x (natShiftDerivation 𝕜 (P.coeff k)) * iteratedDeriv k (ψ t) x +
          jetEval u t x (P.coeff k) * iteratedDeriv (k + 1) (ψ t) x)) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have h1 := hasDerivAt_jetEval_x hu (P.coeff k) x
    have h2 : HasDerivAt (fun y ↦ iteratedDeriv k (ψ t) y) (iteratedDeriv (k + 1) (ψ t) x) x := by
      have hd := ((contDiff_iteratedDeriv_top hψ k).differentiable (by norm_num) x).hasDerivAt
      rwa [← iteratedDeriv_succ] at hd
    exact h1.mul h2
  have heq_val :
      (∑ k ∈ P.coeff.support,
        (jetEval u t x (natShiftDerivation 𝕜 (P.coeff k)) * iteratedDeriv k (ψ t) x +
          jetEval u t x (P.coeff k) * iteratedDeriv (k + 1) (ψ t) x)) =
        (dxLeft P).applySmooth u ψ t x := by
    rw [Finset.sum_add_distrib, applySmooth_def, dxLeft,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_mul])]
    congr 1
    · rw [Finsupp.sum_mapRange_index (by simp)]
      rfl
    · rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_mul])]
      rfl
  rw [heq_val] at hsum
  exact hsum

/-- Iterated spatial derivative of `applySmooth` equals `applySmooth` of `dxPowLeft`. -/
theorem iteratedDeriv_applySmooth_x {u ψ : ℝ → ℝ → 𝕜} {t : ℝ}
    (hu : ContDiff ℝ ⊤ (u t)) (hψ : ContDiff ℝ ⊤ (ψ t)) (m : ℕ) (P : DiffOp 𝕜) (x : ℝ) :
    iteratedDeriv m (fun y ↦ P.applySmooth u ψ t y) x =
      (dxPowLeft m P).applySmooth u ψ t x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, dxPowLeft_succ]
    have hfun : iteratedDeriv m (fun y ↦ P.applySmooth u ψ t y) =
        fun y ↦ (dxPowLeft m P).applySmooth u ψ t y := funext ih
    rw [hfun]
    exact (hasDerivAt_applySmooth_x hu hψ (dxPowLeft m P) x).deriv

/-- **Fundamental composition theorem**: formal composition `P.comp Q` agrees pointwise with
analytic composition of differential operators on smooth functions. -/
theorem applySmooth_comp {u ψ : ℝ → ℝ → 𝕜} {t : ℝ}
    (hu : ContDiff ℝ ⊤ (u t)) (hψ : ContDiff ℝ ⊤ (ψ t)) (P Q : DiffOp 𝕜) (x : ℝ) :
    (comp P Q).applySmooth u ψ t x =
      P.applySmooth u (fun s y ↦ Q.applySmooth u ψ s y) t x := by
  rw [comp]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → DiffOp 𝕜),
      (∑ k ∈ s, f k).applySmooth u ψ t x = ∑ k ∈ s, (f k).applySmooth u ψ t x := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, applySmooth_add, ih]
  rw [Finsupp.sum, hsum, applySmooth_def, Finsupp.sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [applySmooth_mulLeft, iteratedDeriv_applySmooth_x hu hψ k Q x]

@[simp]
lemma applySmooth_ofPoly (a : MvPolynomial ℕ 𝕜) (u ψ : ℝ → ℝ → 𝕜) (t x : ℝ) :
    (ofPoly a).applySmooth u ψ t x = jetEval u t x a * ψ t x := by
  rw [ofPoly_eq_term, applySmooth_term, iteratedDeriv_zero]

@[simp]
lemma applySmooth_dxPow (m : ℕ) (u ψ : ℝ → ℝ → 𝕜) (t x : ℝ) :
    (dxPow (R := 𝕜) m).applySmooth u ψ t x = iteratedDeriv m (ψ t) x := by
  rw [dxPow_eq_term, applySmooth_term, map_one, one_mul]

/-- Action of the formal commutator `[P, Q]` on smooth functions agrees with the analytic
commutator `P(Q ψ) - Q(P ψ)`. -/
theorem applySmooth_commutator {u ψ : ℝ → ℝ → 𝕜} {t : ℝ}
    (hu : ContDiff ℝ ⊤ (u t)) (hψ : ContDiff ℝ ⊤ (ψ t)) (P Q : DiffOp 𝕜) (x : ℝ) :
    (commutator P Q).applySmooth u ψ t x =
      P.applySmooth u (fun s y ↦ Q.applySmooth u ψ s y) t x -
        Q.applySmooth u (fun s y ↦ P.applySmooth u ψ s y) t x := by
  rw [commutator_def, applySmooth_sub, applySmooth_comp hu hψ P Q x,
    applySmooth_comp hu hψ Q P x]

/-- Analytic time differentiation of `s ↦ P.applySmooth u ψ s x` along an evolution PDE
$u_t = F(u, u_x, \dots)$ and jointly smooth $\psi$: $D_t(P \psi) = (P_t \psi) + P(D_t \psi)$. -/
theorem hasDerivAt_applySmooth_t
    {u ψ : ℝ → ℝ → 𝕜} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    (hψ : ContDiff ℝ ⊤ (Function.uncurry ψ))
    {F : MvPolynomial ℕ 𝕜}
    (hevo : ∀ s y, deriv (fun τ ↦ u τ y) s = jetEval u s y F)
    (P : DiffOp 𝕜) (t x : ℝ) :
    HasDerivAt (fun s ↦ P.applySmooth u ψ s x)
      ((evoDeriv F P).applySmooth u ψ t x +
        P.applySmooth u (fun s y ↦ deriv (fun τ ↦ ψ τ y) s) t x) t := by
  have hdt_ψ : ∀ (m : ℕ) (s y : ℝ),
      HasDerivAt (fun τ ↦ iteratedDeriv m (ψ τ) y)
        (iteratedDeriv m (fun z ↦ deriv (fun τ ↦ ψ τ z) s) y) s := by
    intro m
    induction m with
    | zero =>
      intro s y
      simp only [iteratedDeriv_zero]
      have hcd_t : ContDiff ℝ ⊤ (fun τ ↦ ψ τ y) :=
        hψ.comp (contDiff_id.prodMk contDiff_const)
      exact (hcd_t.differentiable (by norm_num) s).hasDerivAt
    | succ m ih =>
      intro s y
      have hcd_m : ContDiff ℝ ⊤ (Function.uncurry fun τ z ↦ iteratedDeriv m (ψ τ) z) := by
        have hstep : ∀ n : ℕ,
            ContDiff ℝ ⊤ (Function.uncurry fun τ z ↦ iteratedDeriv n (ψ τ) z) := by
          intro n
          induction n with
          | zero => simpa [iteratedDeriv_zero] using hψ
          | succ n ihn =>
            have hderiv_eq : (Function.uncurry fun τ z ↦ iteratedDeriv (n + 1) (ψ τ) z) =
                fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv n (ψ τ) z) p
                  (0, 1) := by
              funext ⟨τ, z⟩
              rw [Function.uncurry_apply_pair, iteratedDeriv_succ]
              have hd : HasDerivAt (fun w ↦ iteratedDeriv n (ψ τ) w)
                  (fderiv ℝ (Function.uncurry fun τ' z' ↦ iteratedDeriv n (ψ τ') z') (τ, z)
                    (0, 1)) z := by
                have hf := (ihn.differentiable (by norm_num) (τ, z)).hasFDerivAt
                have hg : HasDerivAt (fun w : ℝ ↦ (τ, w)) (0, 1) z :=
                  (hasDerivAt_const z τ).prodMk (hasDerivAt_id z)
                exact hf.comp_hasDerivAt z hg
              exact hd.deriv
            rw [hderiv_eq]
            exact (ihn.fderiv_right (m := ⊤) (by norm_num)).clm_apply contDiff_const
        exact hstep m
      have hcd_fd : ContDiff ℝ ⊤
          (fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv m (ψ τ) z)) :=
        hcd_m.fderiv_right (m := ⊤) (by norm_num)
      have hschwarz :
          fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
            (Function.uncurry fun τ z ↦ iteratedDeriv m (ψ τ) z) p (0, 1)) (s, y) (1, 0) =
          fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
            (Function.uncurry fun τ z ↦ iteratedDeriv m (ψ τ) z) p (1, 0)) (s, y) (0, 1) := by
        have hsym := hcd_m.contDiffAt.isSymmSndFDerivAt (by norm_num) (x := (s, y))
        have hfd := (hcd_fd.differentiable (by norm_num) (s, y)).hasFDerivAt
        have hl := ((ContinuousLinearMap.apply ℝ 𝕜 ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
          (s, y) hfd).fderiv
        have hr := ((ContinuousLinearMap.apply ℝ 𝕜 ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
          (s, y) hfd).fderiv
        change fderiv ℝ ((ContinuousLinearMap.apply ℝ 𝕜 ((0 : ℝ), (1 : ℝ))) ∘
            fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv m (ψ τ) z)) (s, y) (1, 0) =
          fderiv ℝ ((ContinuousLinearMap.apply ℝ 𝕜 ((1 : ℝ), (0 : ℝ))) ∘
            fderiv ℝ (Function.uncurry fun τ z ↦ iteratedDeriv m (ψ τ) z)) (s, y) (0, 1)
        rw [hl, hr]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
        exact (hsym (0, 1) (1, 0)).symm
      have hl_eq :
          HasDerivAt (fun τ ↦ iteratedDeriv (m + 1) (ψ τ) y)
            (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
              (Function.uncurry fun τ z ↦ iteratedDeriv m (ψ τ) z) p (0, 1)) (s, y) (1, 0)) s := by
        have hfun : (fun τ ↦ iteratedDeriv (m + 1) (ψ τ) y) =
            fun τ ↦ fderiv ℝ (Function.uncurry fun τ' z' ↦ iteratedDeriv m (ψ τ') z') (τ, y)
              (0, 1) := by
          funext τ
          rw [iteratedDeriv_succ]
          have hf := (hcd_m.differentiable (by norm_num) (τ, y)).hasFDerivAt
          have hg : HasDerivAt (fun w : ℝ ↦ (τ, w)) (0, 1) y :=
            (hasDerivAt_const y τ).prodMk (hasDerivAt_id y)
          exact (hf.comp_hasDerivAt y hg).deriv
        rw [hfun]
        have hcd1 : ContDiff ℝ ⊤
            (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry fun τ' z' ↦ iteratedDeriv m (ψ τ') z') p
              (0, 1)) :=
          hcd_fd.clm_apply contDiff_const
        have hf := (hcd1.differentiable (by norm_num) (s, y)).hasFDerivAt
        have hg : HasDerivAt (fun τ : ℝ ↦ (τ, y)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
        exact hf.comp_hasDerivAt s hg
      have hr_eq :
          fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ
            (Function.uncurry fun τ z ↦ iteratedDeriv m (ψ τ) z) p (1, 0)) (s, y) (0, 1) =
          iteratedDeriv (m + 1) (fun z ↦ deriv (fun τ ↦ ψ τ z) s) y := by
        have hfun : (fun z ↦ fderiv ℝ (Function.uncurry fun τ' z' ↦ iteratedDeriv m (ψ τ') z')
              (s, z) (1, 0)) =
            fun z ↦ iteratedDeriv m (fun w ↦ deriv (fun τ ↦ ψ τ w) s) z := by
          funext z
          have hf := (hcd_m.differentiable (by norm_num) (s, z)).hasFDerivAt
          have hg : HasDerivAt (fun τ : ℝ ↦ (τ, z)) (1, 0) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
          have hd0 : HasDerivAt (fun τ ↦ iteratedDeriv m (ψ τ) z)
              (fderiv ℝ (Function.uncurry fun τ' z' ↦ iteratedDeriv m (ψ τ') z') (s, z) (1, 0))
              s := by
            simpa [Function.comp_def] using hf.comp_hasDerivAt s hg
          exact hd0.unique (ih s z)
        have hcd2 : ContDiff ℝ ⊤
            (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry fun τ' z' ↦ iteratedDeriv m (ψ τ') z') p
              (1, 0)) :=
          hcd_fd.clm_apply contDiff_const
        have hf := (hcd2.differentiable (by norm_num) (s, y)).hasFDerivAt
        have hg : HasDerivAt (fun w : ℝ ↦ (s, w)) (0, 1) y :=
          (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
        have hd := hf.comp_hasDerivAt y hg
        change HasDerivAt (fun w ↦ fderiv ℝ
          (Function.uncurry fun τ' z' ↦ iteratedDeriv m (ψ τ') z') (s, w) (1, 0)) _ y at hd
        rw [hfun] at hd
        rw [iteratedDeriv_succ, hd.deriv]
      rw [hschwarz, hr_eq] at hl_eq
      exact hl_eq
  have hsum : HasDerivAt
      (fun s ↦ ∑ k ∈ P.coeff.support, jetEval u s x (P.coeff k) * iteratedDeriv k (ψ s) x)
      (∑ k ∈ P.coeff.support,
        (jetEval u t x (evolutionDeriv F (P.coeff k)) * iteratedDeriv k (ψ t) x +
          jetEval u t x (P.coeff k) *
            iteratedDeriv k (fun z ↦ deriv (fun τ ↦ ψ τ z) t) x)) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (hasDerivAt_jetEval_t hu hevo (P.coeff k) t x).mul (hdt_ψ k t x)
  have heq_val :
      (∑ k ∈ P.coeff.support,
        (jetEval u t x (evolutionDeriv F (P.coeff k)) * iteratedDeriv k (ψ t) x +
          jetEval u t x (P.coeff k) *
            iteratedDeriv k (fun z ↦ deriv (fun τ ↦ ψ τ z) t) x)) =
        (evoDeriv F P).applySmooth u ψ t x +
          P.applySmooth u (fun s y ↦ deriv (fun τ ↦ ψ τ y) s) t x := by
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [applySmooth_def, evoDeriv, Finsupp.sum_mapRange_index (by simp)]
      rfl
  rw [heq_val] at hsum
  exact hsum

end SmoothAction

end DiffOp

/-! ### 3. Formal integro-differential operators $\mathcal{R} = \mathcal{R}_0 + \mathcal{R}_1$ -/

/-- Formal integro-differential operator of order 1 in $D_x^{-1}$:
$\mathcal{R} = \mathcal{R}_0 + \sum_j L_j D_x^{-1} (R_j \, \mathrm{I})$,
bridged transparently to `MvPolynomial.JetIntDiffOp`. -/
abbrev IntDiffOp (R : Type*) [CommRing R] := MvPolynomial.JetIntDiffOp R

namespace IntDiffOp

variable {R : Type*} [CommRing R]

/-- Extensionality for formal integro-differential operators. -/
theorem ext {A B : IntDiffOp R} (hloc : A.loc = B.loc) (hnl : A.nl = B.nl) : A = B :=
  MvPolynomial.JetIntDiffOp.ext hloc hnl

/-- Extensionality equivalence for formal integro-differential operators. -/
theorem ext_iff {A B : IntDiffOp R} : A = B ↔ A.loc = B.loc ∧ A.nl = B.nl :=
  MvPolynomial.JetIntDiffOp.ext_iff

/-- Zero integro-differential operator. -/
noncomputable abbrev zero : IntDiffOp R := MvPolynomial.JetIntDiffOp.zero

/-- Addition of integro-differential operators. -/
noncomputable abbrev add (A B : IntDiffOp R) : IntDiffOp R := MvPolynomial.JetIntDiffOp.add A B

/-- Negation of an integro-differential operator. -/
noncomputable abbrev neg (A : IntDiffOp R) : IntDiffOp R := MvPolynomial.JetIntDiffOp.neg A

/-- Subtraction of integro-differential operators. -/
noncomputable abbrev sub (A B : IntDiffOp R) : IntDiffOp R := MvPolynomial.JetIntDiffOp.sub A B

lemma loc_zero : (0 : IntDiffOp R).loc = 0 := MvPolynomial.JetIntDiffOp.loc_zero
lemma nl_zero : (0 : IntDiffOp R).nl = 0 := MvPolynomial.JetIntDiffOp.nl_zero
lemma loc_add (A B : IntDiffOp R) : (A + B).loc = A.loc + B.loc :=
  MvPolynomial.JetIntDiffOp.loc_add A B
lemma nl_add (A B : IntDiffOp R) : (A + B).nl = A.nl + B.nl :=
  MvPolynomial.JetIntDiffOp.nl_add A B
lemma loc_neg (A : IntDiffOp R) : (-A).loc = -A.loc :=
  MvPolynomial.JetIntDiffOp.loc_neg A
lemma nl_neg (A : IntDiffOp R) : (-A).nl = -A.nl :=
  MvPolynomial.JetIntDiffOp.nl_neg A
lemma loc_sub (A B : IntDiffOp R) : (A - B).loc = A.loc - B.loc :=
  MvPolynomial.JetIntDiffOp.loc_sub A B
lemma nl_sub (A B : IntDiffOp R) : (A - B).nl = A.nl - B.nl :=
  MvPolynomial.JetIntDiffOp.nl_sub A B

/-- Embed a local differential operator into `IntDiffOp R`. -/
noncomputable def ofDiffOp (P : DiffOp R) : IntDiffOp R := ⟨P, 0⟩

@[simp] lemma loc_ofDiffOp (P : DiffOp R) : (ofDiffOp P).loc = P := by rfl
@[simp] lemma nl_ofDiffOp (P : DiffOp R) : (ofDiffOp P).nl = 0 := by rfl

/-- Elementary nonlocal operator $L \, D_x^{-1} (R' \, \mathrm{I})$. -/
noncomputable def nonlocal (L R' : MvPolynomial ℕ R) : IntDiffOp R := ⟨0, L ⊗ₜ[R] R'⟩

@[simp] lemma loc_nonlocal (L R' : MvPolynomial ℕ R) : (nonlocal L R').loc = 0 := by rfl
@[simp] lemma nl_nonlocal (L R' : MvPolynomial ℕ R) : (nonlocal L R').nl = L ⊗ₜ[R] R' := by rfl

/-- Multiplication linear map $A \otimes_R A \to A$ sending $L \otimes R' \mapsto L R'$. -/
noncomputable def mulTensor :
    MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  LinearMap.mul' R (MvPolynomial ℕ R)

@[simp]
lemma mulTensor_tmul (L R' : MvPolynomial ℕ R) :
    mulTensor (L ⊗ₜ[R] R') = L * R' := by
  simp [mulTensor]

/-- Left multiplication by $a$ on $A \otimes_R A$: $L \otimes R' \mapsto (a L) \otimes R'$. -/
noncomputable def mulLeftTensor (a : MvPolynomial ℕ R) :
    MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R :=
  LinearMap.rTensor (MvPolynomial ℕ R) (Algebra.lmul R (MvPolynomial ℕ R) a)

@[simp]
lemma mulLeftTensor_tmul (a L R' : MvPolynomial ℕ R) :
    mulLeftTensor a (L ⊗ₜ[R] R') = (a * L) ⊗ₜ[R] R' := by
  simp [mulLeftTensor]

/-- Left composition of an integro-differential operator with a differential polynomial $a$. -/
noncomputable def mulLeft (a : MvPolynomial ℕ R) (A : IntDiffOp R) : IntDiffOp R :=
  ⟨DiffOp.mulLeft a A.loc, mulLeftTensor a A.nl⟩

@[simp] lemma loc_mulLeft (a : MvPolynomial ℕ R) (A : IntDiffOp R) :
    (mulLeft a A).loc = DiffOp.mulLeft a A.loc := by rfl
@[simp] lemma nl_mulLeft (a : MvPolynomial ℕ R) (A : IntDiffOp R) :
    (mulLeft a A).nl = mulLeftTensor a A.nl := by rfl

/-- Left composition with $D_x$:
$D_x \circ (L D_x^{-1} R') = (D_x L) D_x^{-1} R' + (L R') \mathrm{I}$. -/
noncomputable def dxLeft (A : IntDiffOp R) : IntDiffOp R :=
  ⟨DiffOp.dxLeft A.loc + DiffOp.ofPoly (mulTensor A.nl),
    LinearMap.rTensor (MvPolynomial ℕ R) (natShiftDerivation R).toLinearMap A.nl⟩

@[simp] lemma loc_dxLeft (A : IntDiffOp R) :
    (dxLeft A).loc = DiffOp.dxLeft A.loc + DiffOp.ofPoly (mulTensor A.nl) := by rfl
@[simp] lemma nl_dxLeft (A : IntDiffOp R) :
    (dxLeft A).nl =
      LinearMap.rTensor (MvPolynomial ℕ R) (natShiftDerivation R).toLinearMap A.nl := by rfl

/-- Left composition with $D_x^n$ by iterating `dxLeft`. -/
noncomputable def dxPowLeft : ℕ → IntDiffOp R → IntDiffOp R
  | 0, A => A
  | n + 1, A => dxLeft (dxPowLeft n A)

@[simp] lemma dxPowLeft_zero (A : IntDiffOp R) : dxPowLeft 0 A = A := by rfl
@[simp] lemma dxPowLeft_succ (n : ℕ) (A : IntDiffOp R) :
    dxPowLeft (n + 1) A = dxLeft (dxPowLeft n A) := by rfl

/-- Left composition $P \circ A$ of a purely differential operator $P$ with an
integro-differential operator $A$. -/
noncomputable def compLeftDiff (P : DiffOp R) (A : IntDiffOp R) : IntDiffOp R :=
  P.coeff.sum fun k a ↦ mulLeft a (dxPowLeft k A)

/-- Local part of `compLeftDiff`. -/
lemma loc_compLeftDiff (P : DiffOp R) (A : IntDiffOp R) :
    (compLeftDiff P A).loc = P.coeff.sum fun k a ↦ DiffOp.mulLeft a (dxPowLeft k A).loc := by
  classical
  rw [compLeftDiff, Finsupp.sum, Finsupp.sum]
  induction P.coeff.support using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, loc_add, loc_mulLeft, ih]

/-- Nonlocal part of `compLeftDiff`. -/
lemma nl_compLeftDiff (P : DiffOp R) (A : IntDiffOp R) :
    (compLeftDiff P A).nl = P.coeff.sum fun k a ↦ mulLeftTensor a (dxPowLeft k A).nl := by
  classical
  rw [compLeftDiff, Finsupp.sum, Finsupp.sum]
  induction P.coeff.support using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, nl_add, nl_mulLeft, ih]

/-- Integration-by-parts operator $D_x^{-1} \circ (r \, D_x^m)$ (moving $D_x$ left under
$D_x^{-1}$):
$D_x^{-1}(r D_x^0) = 1 \otimes r$,
$D_x^{-1}(r D_x^{m+1}) = r D_x^m - D_x^{-1}((D_x r) D_x^m)$. -/
noncomputable def invDxMulDxPow : ℕ → MvPolynomial ℕ R → IntDiffOp R
  | 0, r => nonlocal 1 r
  | m + 1, r => ofDiffOp (DiffOp.term m r) - invDxMulDxPow m (natShiftDerivation R r)

@[simp] lemma invDxMulDxPow_zero (r : MvPolynomial ℕ R) :
    invDxMulDxPow 0 r = nonlocal 1 r := by rfl
@[simp] lemma invDxMulDxPow_succ (m : ℕ) (r : MvPolynomial ℕ R) :
    invDxMulDxPow (m + 1) r =
      ofDiffOp (DiffOp.term m r) - invDxMulDxPow m (natShiftDerivation R r) := by rfl

/-- Formal integration-by-parts expansion:
$D_x^{-1}(u D_x^3) = u D_x^2 - u_x D_x + u_{xx} \mathrm{I} - D_x^{-1}(u_{3x} \mathrm{I})$. -/
theorem invDxMulDxPow_three_u :
    invDxMulDxPow 3 (X 0 : MvPolynomial ℕ R) =
      ⟨DiffOp.term 2 (X 0) - DiffOp.term 1 (X 1) + DiffOp.term 0 (X 2),
        -((1 : MvPolynomial ℕ R) ⊗ₜ[R] X 3)⟩ := by
  simp only [invDxMulDxPow_succ, invDxMulDxPow_zero, natShiftDerivation_X]
  refine IntDiffOp.ext (DiffOp.ext (Finsupp.ext fun k ↦ ?_)) ?_
  · simp [DiffOp.term]
    ring
  · simp

/-- Formal integro-differential expansion:
$D_x^3(u_x D_x^{-1}(u \mathrm{I})) =
u_{4x} D_x^{-1}(u \mathrm{I}) + (4 u_x u_{xx} + 3 u u_{3x}) \mathrm{I} +
(3 u u_{xx} + 2 u_x^2) D_x + u u_x D_x^2$. -/
theorem dxPowLeft_three_ux_invDx_u :
    dxPowLeft 3 (nonlocal (X 1 : MvPolynomial ℕ R) (X 0)) =
      ⟨DiffOp.term 0 (4 * X 1 * X 2 + 3 * X 0 * X 3) +
          DiffOp.term 1 (3 * X 0 * X 2 + 2 * X 1 ^ 2) +
          DiffOp.term 2 (X 0 * X 1),
        X 4 ⊗ₜ[R] X 0⟩ := by
  simp only [dxPowLeft_succ, dxPowLeft_zero]
  refine IntDiffOp.ext (DiffOp.ext (Finsupp.ext fun k ↦ ?_)) ?_
  · simp only [loc_dxLeft, nl_dxLeft, loc_nonlocal, nl_nonlocal, LinearMap.rTensor_tmul,
      Derivation.coeFn_coe, natShiftDerivation_X, mulTensor_tmul, DiffOp.coeff_add]
    rcases k with _ | _ | _ | k
    · simp [DiffOp.coeff_dxLeft_zero, DiffOp.ofPoly, DiffOp.term, Derivation.leibniz, smul_eq_mul]
      ring
    · simp [DiffOp.coeff_dxLeft_succ, DiffOp.coeff_dxLeft_zero, DiffOp.ofPoly, DiffOp.term,
        Derivation.leibniz, smul_eq_mul]
      ring
    · simp [DiffOp.coeff_dxLeft_succ, DiffOp.coeff_dxLeft_zero, DiffOp.ofPoly, DiffOp.term]
      ring
    · simp [DiffOp.coeff_dxLeft_succ, DiffOp.ofPoly, DiffOp.term]
  · simp [LinearMap.rTensor_tmul, Derivation.coeFn_coe, natShiftDerivation_X]

/-- Right composition of a nonlocal tensor $L \otimes R'$ with $b D_x^m$ via integration by parts,
bundled as an $R$-linear map on $A \otimes_R A$. -/
noncomputable def nlCompRightTermLoc (m : ℕ) (b : MvPolynomial ℕ R) :
    MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R →ₗ[R] (ℕ →₀ MvPolynomial ℕ R) :=
  TensorProduct.lift
    { toFun := fun L ↦
        { toFun := fun R' ↦ (mulLeft L (invDxMulDxPow m (R' * b))).loc.coeff
          map_add' := fun R₁ R₂ ↦ by
            have hadd : ∀ (n : ℕ) (r₁ r₂ : MvPolynomial ℕ R),
                (invDxMulDxPow n (r₁ + r₂)).loc.coeff =
                  (invDxMulDxPow n r₁).loc.coeff + (invDxMulDxPow n r₂).loc.coeff := by
              intro n
              induction n with
              | zero =>
                intro r₁ r₂
                refine Finsupp.ext fun k ↦ ?_
                simp
              | succ n ih =>
                intro r₁ r₂
                simp only [invDxMulDxPow_succ, map_add]
                refine Finsupp.ext fun k ↦ ?_
                have hih := congr_arg (fun f : ℕ →₀ MvPolynomial ℕ R ↦ f k)
                  (ih (natShiftDerivation R r₁) (natShiftDerivation R r₂))
                simp only [Finsupp.add_apply] at hih
                simp only [loc_sub, loc_ofDiffOp, DiffOp.coeff_sub, DiffOp.coeff_term,
                  Finsupp.add_apply, Finsupp.single_add, hih]
                ring
            refine Finsupp.ext fun k ↦ ?_
            simp only [loc_mulLeft, DiffOp.coeff_mulLeft, Finsupp.add_apply, add_mul, hadd]
            ring
          map_smul' := fun r R' ↦ by
            have hsmul : ∀ (n : ℕ) (p : MvPolynomial ℕ R),
                (invDxMulDxPow n (r • p)).loc.coeff = r • (invDxMulDxPow n p).loc.coeff := by
              intro n
              induction n with
              | zero =>
                intro p
                refine Finsupp.ext fun k ↦ ?_
                simp
              | succ n ih =>
                intro p
                have hmap : natShiftDerivation R (r • p) = r • natShiftDerivation R p :=
                  (natShiftDerivation R).toLinearMap.map_smul r p
                simp only [invDxMulDxPow_succ, hmap]
                refine Finsupp.ext fun k ↦ ?_
                have hih := congr_arg (fun f : ℕ →₀ MvPolynomial ℕ R ↦ f k)
                  (ih (natShiftDerivation R p))
                simp only [Finsupp.smul_apply] at hih
                simp only [loc_sub, loc_ofDiffOp, DiffOp.coeff_sub, DiffOp.coeff_term,
                  Finsupp.smul_apply, hih, smul_sub]
                rw [← Finsupp.smul_single, Finsupp.smul_apply]
            refine Finsupp.ext fun k ↦ ?_
            simp only [loc_mulLeft, DiffOp.coeff_mulLeft, smul_mul_assoc, hsmul,
              Finsupp.smul_apply, RingHom.id_apply, mul_smul_comm] }
      map_add' := fun L₁ L₂ ↦ by
        refine LinearMap.ext fun R' ↦ Finsupp.ext fun k ↦ ?_
        simp [add_mul]
      map_smul' := fun r L ↦ by
        refine LinearMap.ext fun R' ↦ Finsupp.ext fun k ↦ ?_
        simp }

@[simp]
lemma nlCompRightTermLoc_tmul (m : ℕ) (b L R' : MvPolynomial ℕ R) :
    nlCompRightTermLoc m b (L ⊗ₜ[R] R') =
      (mulLeft L (invDxMulDxPow m (R' * b))).loc.coeff := by
  simp [nlCompRightTermLoc]

/-- Nonlocal component of right composition of $L \otimes R'$ with $b D_x^m$:
sends $L \otimes R' \mapsto L \otimes (-1)^m D_x^m(R' b)$. -/
noncomputable def nlCompRightTermNl (m : ℕ) (b : MvPolynomial ℕ R) :
    MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R :=
  LinearMap.lTensor (MvPolynomial ℕ R)
    { toFun := fun R' ↦ (-1 : R) ^ m • (⇑(natShiftDerivation R))^[m] (R' * b)
      map_add' := fun R₁ R₂ ↦ by
        have hiter : ∀ (n : ℕ) (x y : MvPolynomial ℕ R),
            (⇑(natShiftDerivation R))^[n] (x + y) =
              (⇑(natShiftDerivation R))^[n] x + (⇑(natShiftDerivation R))^[n] y := by
          intro n; induction n with
          | zero => intro _ _; rfl
          | succ n ih =>
            intro x y
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply', ih, map_add]
        rw [add_mul, hiter, smul_add]
      map_smul' := fun r R' ↦ by
        have hiter : ∀ (n : ℕ) (x : MvPolynomial ℕ R),
            (⇑(natShiftDerivation R))^[n] (r • x) = r • (⇑(natShiftDerivation R))^[n] x := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih =>
            intro x
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
            exact (natShiftDerivation R).toLinearMap.map_smul r _
        simp only [RingHom.id_apply]
        rw [smul_mul_assoc, hiter, smul_comm] }

@[simp]
lemma nlCompRightTermNl_tmul (m : ℕ) (b L R' : MvPolynomial ℕ R) :
    nlCompRightTermNl m b (L ⊗ₜ[R] R') =
      L ⊗ₜ[R] ((-1 : R) ^ m • (⇑(natShiftDerivation R))^[m] (R' * b)) := by
  rfl

/-- Right composition $A \circ Q$ of an integro-differential operator $A$ with a purely
differential operator $Q$. -/
noncomputable def compRightDiff (A : IntDiffOp R) (Q : DiffOp R) : IntDiffOp R :=
  ⟨DiffOp.comp A.loc Q +
      ⟨Q.coeff.sum fun m b ↦ nlCompRightTermLoc m b A.nl⟩,
    Q.coeff.sum fun m b ↦ nlCompRightTermNl m b A.nl⟩

@[simp]
lemma loc_compRightDiff (A : IntDiffOp R) (Q : DiffOp R) :
    (compRightDiff A Q).loc =
      DiffOp.comp A.loc Q + ⟨Q.coeff.sum fun m b ↦ nlCompRightTermLoc m b A.nl⟩ := by rfl

@[simp]
lemma nl_compRightDiff (A : IntDiffOp R) (Q : DiffOp R) :
    (compRightDiff A Q).nl = Q.coeff.sum fun m b ↦ nlCompRightTermNl m b A.nl := by rfl

/-- Evolutionary time derivative $D_F(\mathcal{R})$ of an integro-differential operator
$\mathcal{R} = \mathcal{R}_0 + \sum L_j D_x^{-1} (R_j \mathrm{I})$ along $u_t = F$:
$D_F(L \otimes R') = D_F(L) \otimes R' + L \otimes D_F(R')$. -/
noncomputable def evoDeriv (F : MvPolynomial ℕ R) (A : IntDiffOp R) : IntDiffOp R :=
  ⟨DiffOp.evoDeriv F A.loc,
    LinearMap.rTensor (MvPolynomial ℕ R) (evolutionDeriv F).toLinearMap A.nl +
      LinearMap.lTensor (MvPolynomial ℕ R) (evolutionDeriv F).toLinearMap A.nl⟩

@[simp]
lemma loc_evoDeriv (F : MvPolynomial ℕ R) (A : IntDiffOp R) :
    (evoDeriv F A).loc = DiffOp.evoDeriv F A.loc := by rfl

@[simp]
lemma nl_evoDeriv (F : MvPolynomial ℕ R) (A : IntDiffOp R) :
    (evoDeriv F A).nl =
      LinearMap.rTensor (MvPolynomial ℕ R) (evolutionDeriv F).toLinearMap A.nl +
        LinearMap.lTensor (MvPolynomial ℕ R) (evolutionDeriv F).toLinearMap A.nl := by rfl

/-- Lie derivative $D_t \mathcal{R} + [\mathcal{R}, F'] =
D_F(\mathcal{R}) + \mathcal{R} \circ F' - F' \circ \mathcal{R}$ characterizing a recursion
operator. -/
noncomputable def lieDeriv (F : MvPolynomial ℕ R) (A : IntDiffOp R) : IntDiffOp R :=
  evoDeriv F A + compRightDiff A (DiffOp.frechetOp F) - compLeftDiff (DiffOp.frechetOp F) A

/-- Definitional characterization of `IntDiffOp.lieDeriv`. -/
lemma lieDeriv_def (F : MvPolynomial ℕ R) (A : IntDiffOp R) :
    lieDeriv F A =
      evoDeriv F A + compRightDiff A (DiffOp.frechetOp F) - compLeftDiff (DiffOp.frechetOp F) A :=
  by rfl

end IntDiffOp

end Papers.arxiv_2408_07973
