module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler J. Evans, Alice Fialowski, Yong Yang,
   "On the cohomology of restricted Heisenberg Lie algebras", arXiv:2402.14249,
   https://arxiv.org/abs/2402.14249, DOI: https://doi.org/10.1016/j.laa.2024.06.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Lie.RestrictedCohomology
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Lie.OfAssociative
public import Papers.arxiv_2402_14249.Classification
public import Papers.arxiv_2402_14249.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Compiled-Source Counterexamples (`arXiv:2402.14249`)

Concrete, real-carrier counterexamples under standard Lean axioms establishing the compiled-source
discrepancies documented under `## Formalization Notes` in `Papers/arxiv_2402_14249/README.md`:

1. **Erratum 1** (`main.tex:268-283, 308-315`): over `ZMod 3`, the non-cocycle basis `2`-cochain
   `e^{2,5}` on `h_2^0(3)` admits no `φ`-compatible map `ω`, and consequently
   `dim C^2_*(h_2^0(3)) < dim C^2(h_2^0(3)) + dim Hom_Fr(h_2^0(3), ZMod 3)`.
2. **Erratum 2** (`main.tex:286-296, 328`): the truncated `ζ`-compatibility formula omits higher
   telescoping terms `1 ≤ m ≤ p - 2`; on `Matrix (Fin 3) (Fin 3) (ZMod 3)`, the induced map
   `ind^2(φ)` for `φ = E_{0,1}^* ∧ E_{2,2}^*` fails the truncated `d^2(φ)`-compatibility condition
   at `(Y, X, Z)`.
3. **Erratum 3** (`main.tex:419-463, 623, 659-683, 733`): at `m = 0`, `h_0^0(p) ≇ h_0^{e_1^*}(p)`,
   yet `(A, k, μ) = (1, 0, 0)` satisfies every stated matrix/scalar condition of Theorems
   `pgreater2` and `pis2` when `μ ≠ 0` is omitted.
4. **Erratum 4** (`main.tex:628-632, 738-742`): over non-algebraically-closed fields, there are at
   least `4` non-isomorphic `3`-dimensional restricted Heisenberg structures over `ZMod 3` (adding
   `λ = 2 e_3^*`) and at least `3` over `ZMod 2` (adding the anisotropic form `λ = e_1^* + e_2^*`).
5. **Erratum 5 (part 1)** (`main.tex:826-845`): at `m = 1`, the `2`-cochain `e^{1,3}` is a
   `2`-cocycle on `h_1^λ(p)`, and the connecting homomorphism `Δ` is nonzero on `h_1^{e_1^*}(3)`
   over `ZMod 3` and on `h_1^λ(2)` (in particular `h_1^0(2)`) over `ZMod 2`.

## Main declarations

* `Papers.arxiv_2402_14249.dualWedge`,
  `Papers.arxiv_2402_14249.heisenbergBasisTwoCochain`: explicit wedge `2`-cochain constructors.
* `Papers.arxiv_2402_14249.erratum1_not_cocycle`,
  `Papers.arxiv_2402_14249.erratum1_no_phiCompatible`,
  `Papers.arxiv_2402_14249.erratum1_finrank_twoCochain_lt`: Erratum 1 counterexamples.
* `Papers.arxiv_2402_14249.paperZetaCompatSum`,
  `Papers.arxiv_2402_14249.IsPaperZetaCompatible`,
  `Papers.arxiv_2402_14249.erratum2_not_isPaperZetaCompatible_ind₂`: Erratum 2 counterexample.
* `Papers.arxiv_2402_14249.erratum3_not_restrictedIso_zero_eDual_zero`,
  `Papers.arxiv_2402_14249.erratum3_counterexample_pgreater2`,
  `Papers.arxiv_2402_14249.erratum3_counterexample_pis2`: Erratum 3 counterexamples.
* `Papers.arxiv_2402_14249.erratum4_zmod3_four_classes`,
  `Papers.arxiv_2402_14249.erratum4_zmod2_three_classes`: Erratum 4 counterexamples.
* `Papers.arxiv_2402_14249.erratum5_connectingDelta_ne_zero_zmod3`,
  `Papers.arxiv_2402_14249.erratum5_connectingDelta_ne_zero_zmod2`,
  `Papers.arxiv_2402_14249.erratum5_connectingDelta_ne_zero_char_two_all`: Erratum 5 (`Δ ≠ 0`)
  counterexamples.
-/

public section

namespace Papers.arxiv_2402_14249

open LieAlgebra.RestrictedCohomology Matrix

/-! ### Explicit Wedge `2`-Cochain Constructors -/

section WedgeCochains

/-- Alternating scalar `2`-cochain `α ∧ β` built from two linear forms `α, β : Module.Dual R L`,
evaluating on `(x, y)` to `α x * β y - β x * α y`. -/
def dualWedge {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
    (α β : Module.Dual R L) : ScalarTwoCochain R L :=
  { val :=
      { toFun x :=
          { toFun y := (TrivialLieModule.equiv R L R).symm (α x * β y - β x * α y)
            map_add' y₁ y₂ := by
              rw [← map_add]
              congr 1
              simp only [map_add]
              ring
            map_smul' a y := by
              rw [RingHom.id_apply, ← map_smul]
              congr 1
              simp only [map_smul, smul_eq_mul]
              ring }
        map_add' x₁ x₂ := by
          ext y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← map_add]
          congr 1
          simp only [map_add]
          ring
        map_smul' a x := by
          ext y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, ← map_smul]
          congr 1
          simp only [map_smul, smul_eq_mul, RingHom.id_apply]
          ring }
    property x := by
      change (TrivialLieModule.equiv R L R).symm (α x * β x - β x * α x) = 0
      rw [mul_comm (β x), sub_self, map_zero] }

@[simp]
theorem eval₂_dualWedge {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
    (α β : Module.Dual R L) (x y : L) :
    eval₂ (dualWedge α β) x y = α x * β y - β x * α y := by
  simp [eval₂_def, dualWedge, ← LieModule.Cohomology.twoCochain_val_apply]

/-- Dual coordinate linear form `e_i^*` on `RestrictedHeisenberg p F m lam`. -/
def heisenbergDual (p : ℕ) (F : Type*) [CommRing F] (m : ℕ)
    (lam : Module.Dual F (Heisenberg F m)) (i : Fin (2 * m + 1)) :
    Module.Dual F (RestrictedHeisenberg p F m lam) :=
  (eDual F m i).comp (toHeisenbergEquiv p F m lam).toLinearMap

@[simp]
theorem heisenbergDual_apply {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (i : Fin (2 * m + 1))
    (x : RestrictedHeisenberg p F m lam) :
    heisenbergDual p F m lam i x = coordEquiv F m x.toHeisenberg i := by
  change eDual F m i (toHeisenbergEquiv p F m lam x) = coordEquiv F m x.toHeisenberg i
  rw [toHeisenbergEquiv_apply, eDual_apply]

/-- Basis wedge `2`-cochain `e^{i,j} = e_i^* ∧ e_j^*` on `RestrictedHeisenberg p F m lam`. -/
def heisenbergBasisTwoCochain (p : ℕ) (F : Type*) [CommRing F] (m : ℕ)
    (lam : Module.Dual F (Heisenberg F m)) (i j : Fin (2 * m + 1)) :
    ScalarTwoCochain F (RestrictedHeisenberg p F m lam) :=
  dualWedge (heisenbergDual p F m lam i) (heisenbergDual p F m lam j)

@[simp]
theorem eval₂_heisenbergBasisTwoCochain {p : ℕ} {F : Type*} [CommRing F] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (i j : Fin (2 * m + 1))
    (x y : RestrictedHeisenberg p F m lam) :
    eval₂ (heisenbergBasisTwoCochain p F m lam i j) x y =
      coordEquiv F m x.toHeisenberg i * coordEquiv F m y.toHeisenberg j -
        coordEquiv F m x.toHeisenberg j * coordEquiv F m y.toHeisenberg i := by
  simp [heisenbergBasisTwoCochain]

end WedgeCochains

/-! ### Erratum 1: Non-Existence of `φ`-Compatible Maps for Non-Cocycles -/

section Erratum1

/-- The `5`-dimensional restricted Heisenberg Lie algebra `h_2^0(3)` over `ZMod 3`. -/
abbrev H2ZMod3 := RestrictedHeisenberg 3 (ZMod 3) 2 0

/-- The non-cocycle basis `2`-cochain `e^{2,5}` (`0`-indexed: `e^{1,4}`) on `h_2^0(3)`. -/
def erratum1Cochain : ScalarTwoCochain (ZMod 3) H2ZMod3 :=
  heisenbergBasisTwoCochain 3 (ZMod 3) 2 0 1 4

private noncomputable def h2e (i : Fin 5) : H2ZMod3 :=
  ofHeisenberg (eBasis (ZMod 3) 2 i)

private lemma h2e_bracket_02 : ⁅h2e 0, h2e 2⁆ = h2e 4 := by
  apply RestrictedHeisenberg.ext
  simpa [h2e, eCenter_def] using
    (bracket_eBasis_left_right (F := ZMod 3) (m := 2) ⟨0, by decide⟩)

private lemma h2e_bracket_01 : ⁅h2e 0, h2e 1⁆ = 0 := by
  apply RestrictedHeisenberg.ext
  simpa [h2e] using
    (bracket_eBasis_left_left (F := ZMod 3) (m := 2) ⟨0, by decide⟩ ⟨1, by decide⟩)

private lemma h2e_bracket_21 : ⁅h2e 2, h2e 1⁆ = 0 := by
  apply RestrictedHeisenberg.ext
  simpa [h2e] using
    (bracket_eBasis_right_left_of_ne (F := ZMod 3) (m := 2)
      (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (by decide))

private lemma eval₂_erratum1_h2e (a b : Fin 5) :
    eval₂ erratum1Cochain (h2e a) (h2e b) =
      (if (1 : Fin 5) = a then (1 : ZMod 3) else 0) *
          (if (4 : Fin 5) = b then (1 : ZMod 3) else 0) -
        (if (4 : Fin 5) = a then (1 : ZMod 3) else 0) *
          (if (1 : Fin 5) = b then (1 : ZMod 3) else 0) := by
  simp [erratum1Cochain, h2e, Pi.single_apply]

/-- `erratum1Cochain` (`e^{2,5}` on `h_2^0(3)`) is not a `2`-cocycle:
`d^2(e^{2,5})(e_1, e_3, e_2) = -1 ≠ 0` in `ZMod 3`. -/
theorem erratum1_not_cocycle : d₂Pos (ZMod 3) H2ZMod3 erratum1Cochain ≠ 0 := by
  intro h0
  have hev : d₂Pos (ZMod 3) H2ZMod3 erratum1Cochain ![h2e 0, h2e 2, h2e 1] = 0 := by
    rw [h0]; rfl
  rw [d₂Pos_apply, h2e_bracket_02, h2e_bracket_01, h2e_bracket_21, eval₂_zero_left,
    eval₂_zero_left, eval₂_erratum1_h2e] at hev
  exact absurd hev (by decide)

/-- **Erratum 1 counterexample**: over `ZMod 3`, the `2`-cochain `e^{2,5}` on `h_2^0(3)` admits
no `φ`-compatible map `ω : h_2^0(3) → ZMod 3` (associativity of `ω((e_1 + e_3) + e_2)` versus
`ω(e_1 + (e_3 + e_2))` forces `0 = -1` in `ZMod 3`). -/
theorem erratum1_no_phiCompatible :
    ¬ ∃ ω : H2ZMod3 → ZMod 3, IsPhiCompatible 3 (ZMod 3) erratum1Cochain ω := by
  rintro ⟨ω, hω⟩
  have hadd := ((isPhiCompatible_iff 3 (ZMod 3) erratum1Cochain ω).mp hω).2
  have h40 : eval₂ erratum1Cochain (h2e 4) (h2e 0) = 0 := by
    rw [eval₂_erratum1_h2e]; decide
  have h42 : eval₂ erratum1Cochain (h2e 4) (h2e 2) = 0 := by
    rw [eval₂_erratum1_h2e]; decide
  have h41 : eval₂ erratum1Cochain (h2e 4) (h2e 1) = -1 := by
    rw [eval₂_erratum1_h2e]; decide
  have hlhs : ω ((h2e 0 + h2e 2) + h2e 1) = ω (h2e 0) + ω (h2e 2) + ω (h2e 1) := by
    rw [hadd (h2e 0 + h2e 2) (h2e 1), hadd (h2e 0) (h2e 2),
      phiCompatSum_three_eq_sub, phiCompatSum_three_eq_sub,
      h2e_bracket_02, add_lie, h2e_bracket_01, h2e_bracket_21, add_zero,
      eval₂_zero_left, eval₂_zero_left, h40, h42]
    ring
  have hrhs : ω (h2e 0 + (h2e 2 + h2e 1)) = ω (h2e 0) + ω (h2e 2) + ω (h2e 1) + (-1 : ZMod 3) := by
    rw [hadd (h2e 0) (h2e 2 + h2e 1), hadd (h2e 2) (h2e 1),
      phiCompatSum_three_eq_sub, phiCompatSum_three_eq_sub,
      h2e_bracket_21, lie_add, h2e_bracket_02, h2e_bracket_01, add_zero,
      eval₂_zero_left, eval₂_zero_left, eval₂_add_right, h40, h42, h41]
    ring
  have heq : ω ((h2e 0 + h2e 2) + h2e 1) = ω (h2e 0 + (h2e 2 + h2e 1)) := by
    rw [add_assoc]
  rw [hlhs, hrhs] at heq
  have hsub := congrArg (fun z : ZMod 3 ↦ z - (ω (h2e 0) + ω (h2e 2) + ω (h2e 1))) heq
  simp at hsub

private def twoCochainFst (p : ℕ) (R : Type*) [CommRing R] (L : Type*)
    [LieRing L] [LieAlgebra R L] : TwoCochain p R L →ₗ[R] ScalarTwoCochain R L where
  toFun x := x.cochain
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The forgetful projection `C^2_*(h_2^0(3)) → C^2(h_2^0(3))` is not surjective, so `C^2_*` has
strictly smaller dimension than `dim C^2(h_2^0(3)) + dim Hom_Fr(h_2^0(3), ZMod 3)`. -/
theorem erratum1_finrank_twoCochain_lt :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    Module.finrank (ZMod 3) (TwoCochain 3 (ZMod 3) H2ZMod3) <
      Module.finrank (ZMod 3) (ScalarTwoCochain (ZMod 3) H2ZMod3) +
        Module.finrank (ZMod 3) (FrobeniusHom 3 (ZMod 3) H2ZMod3 (ZMod 3)) := by
  intro _
  let fst := twoCochainFst 3 (ZMod 3) H2ZMod3
  have hker_equiv : LinearMap.ker fst ≃ₗ[ZMod 3] FrobeniusHom 3 (ZMod 3) H2ZMod3 (ZMod 3) :=
    { toFun x :=
        { toFun := x.1.map
          map_add' g h := by
            have hco : x.1.cochain = 0 := LinearMap.mem_ker.mp x.2
            have hadd := ((isPhiCompatible_iff 3 (ZMod 3) _ _).mp x.1.compat).2 g h
            simpa [hco] using hadd
          map_smul' a g := by
            have hsm := ((isPhiCompatible_iff 3 (ZMod 3) _ _).mp x.1.compat).1 a g
            simpa [frobenius_def] using hsm }
      invFun f := ⟨TwoCochain.ofFrobeniusHom 3 (ZMod 3) H2ZMod3 f, by
        rw [LinearMap.mem_ker]
        exact TwoCochain.ofFrobeniusHom_cochain 3 (ZMod 3) H2ZMod3 f⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv x := by
        apply Subtype.ext
        apply TwoCochain.ext
        · change (TwoCochain.ofFrobeniusHom 3 (ZMod 3) H2ZMod3 _).cochain = x.1.cochain
          rw [TwoCochain.ofFrobeniusHom_cochain]
          exact (LinearMap.mem_ker.mp x.2).symm
        · change (TwoCochain.ofFrobeniusHom 3 (ZMod 3) H2ZMod3 _).map = x.1.map
          rw [TwoCochain.ofFrobeniusHom_map]
          rfl
      right_inv f := by
        ext g
        change (TwoCochain.ofFrobeniusHom 3 (ZMod 3) H2ZMod3 f).map g = f g
        rw [TwoCochain.ofFrobeniusHom_map] }
  have : Module.Finite (ZMod 3) (TrivialLieModule (ZMod 3) H2ZMod3 (ZMod 3)) :=
    Module.Finite.equiv (TrivialLieModule.equiv (ZMod 3) H2ZMod3 (ZMod 3)).symm
  have : Module.Finite (ZMod 3) (FrobeniusHom 3 (ZMod 3) H2ZMod3 (ZMod 3)) :=
    Module.Finite.of_basis (frobeniusDualBasis 3 (ZMod 3) (Module.finBasis (ZMod 3) H2ZMod3))
  have : Module.Finite (ZMod 3) (LinearMap.ker fst) :=
    Module.Finite.equiv hker_equiv.symm
  have : Module.Finite (ZMod 3) (ScalarTwoCochain (ZMod 3) H2ZMod3) := inferInstance
  have : Module.Finite (ZMod 3) (LinearMap.range fst) := inferInstance
  have : Module.Finite (ZMod 3) (TwoCochain 3 (ZMod 3) H2ZMod3) := by
    have hquot : Module.Finite (ZMod 3) (TwoCochain 3 (ZMod 3) H2ZMod3 ⧸ LinearMap.ker fst) :=
      Module.Finite.equiv fst.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker fst)
  have hrank := LinearMap.finrank_range_add_finrank_ker fst
  have hne : LinearMap.range fst ≠ ⊤ := by
    intro htop
    have hmem : erratum1Cochain ∈ LinearMap.range fst := by rw [htop]; trivial
    obtain ⟨x, hx⟩ := hmem
    exact erratum1_no_phiCompatible ⟨x.map, hx ▸ x.compat⟩
  have hdim_lt : Module.finrank (ZMod 3) (LinearMap.range fst) <
      Module.finrank (ZMod 3) (ScalarTwoCochain (ZMod 3) H2ZMod3) :=
    Submodule.finrank_lt hne
  have hker_dim : Module.finrank (ZMod 3) (LinearMap.ker fst) =
      Module.finrank (ZMod 3) (FrobeniusHom 3 (ZMod 3) H2ZMod3 (ZMod 3)) :=
    hker_equiv.finrank_eq
  omega

end Erratum1

/-! ### Erratum 2: Failure of the Truncated `ζ`-Compatibility Formula -/

section Erratum2

/-- Single word summand of the paper's truncated `ζ`-compatibility sum (`main.tex:290-296`). -/
def paperZetaCompatWord (p : ℕ) (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
    (ζ : ScalarThreeCochain R L) (g h₁ h₂ : L) (w : Fin (p - 2) → Bool) : R :=
  if h3 : 3 ≤ p then
    let cnt := 1 + (Finset.univ.filter fun j : Fin (p - 2) ↦ w j = true).card
    let pref := List.ofFn (fun j : Fin (p - 3) ↦ w ⟨j.1, by omega⟩)
    let last := if w ⟨p - 3, by omega⟩ then h₁ else h₂
    (((cnt : ZMod p)⁻¹.val : ℕ) : R) * ζ ![g, wordBracket h₁ h₂ pref, last]
  else
    ζ ![g, h₁, h₂]

/-- Definitional expansion of `paperZetaCompatWord`. -/
theorem paperZetaCompatWord_def (p : ℕ) (R : Type*) [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] (ζ : ScalarThreeCochain R L) (g h₁ h₂ : L) (w : Fin (p - 2) → Bool) :
    paperZetaCompatWord p R ζ g h₁ h₂ w =
      if h3 : 3 ≤ p then
        let cnt := 1 + (Finset.univ.filter fun j : Fin (p - 2) ↦ w j = true).card
        let pref := List.ofFn (fun j : Fin (p - 3) ↦ w ⟨j.1, by omega⟩)
        let last := if w ⟨p - 3, by omega⟩ then h₁ else h₂
        (((cnt : ZMod p)⁻¹.val : ℕ) : R) * ζ ![g, wordBracket h₁ h₂ pref, last]
      else
        ζ ![g, h₁, h₂] := (rfl)

/-- The paper's truncated `ζ`-compatibility defect sum (`main.tex:290-296`), keeping only the
`m = 0` term of the full polynomial identity. -/
def paperZetaCompatSum (p : ℕ) (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
    (ζ : ScalarThreeCochain R L) (g h₁ h₂ : L) : R :=
  ∑ w : Fin (p - 2) → Bool, paperZetaCompatWord p R ζ g h₁ h₂ w

/-- Definitional expansion of `paperZetaCompatSum`. -/
theorem paperZetaCompatSum_def (p : ℕ) (R : Type*) [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] (ζ : ScalarThreeCochain R L) (g h₁ h₂ : L) :
    paperZetaCompatSum p R ζ g h₁ h₂ =
      ∑ w : Fin (p - 2) → Bool, paperZetaCompatWord p R ζ g h₁ h₂ w := (rfl)

/-- The paper's truncated `ζ`-compatibility predicate (`main.tex:286-296`). -/
def IsPaperZetaCompatible (p : ℕ) (R : Type*) [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] (ζ : ScalarThreeCochain R L) (η : L → L → R) : Prop :=
  (∀ g₁ g₂ h : L, η (g₁ + g₂) h = η g₁ h + η g₂ h) ∧
    (∀ (a : R) (g h : L), η (a • g) h = a * η g h) ∧
    (∀ (a : R) (g h : L), η g (a • h) = a ^ p * η g h) ∧
    (∀ g h₁ h₂ : L, η g (h₁ + h₂) = η g h₁ + η g h₂ - paperZetaCompatSum p R ζ g h₁ h₂)

theorem isPaperZetaCompatible_iff (p : ℕ) (R : Type*) [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] (ζ : ScalarThreeCochain R L) (η : L → L → R) :
    IsPaperZetaCompatible p R ζ η ↔
      (∀ g₁ g₂ h : L, η (g₁ + g₂) h = η g₁ h + η g₂ h) ∧
        (∀ (a : R) (g h : L), η (a • g) h = a * η g h) ∧
        (∀ (a : R) (g h : L), η g (a • h) = a ^ p * η g h) ∧
        (∀ g h₁ h₂ : L, η g (h₁ + h₂) = η g h₁ + η g h₂ - paperZetaCompatSum p R ζ g h₁ h₂) :=
  Iff.rfl

/-- Evaluation of `paperZetaCompatSum` at `p = 3`:
`paperZetaCompatSum 3 R ζ g h₁ h₂ = (2⁻¹) * ζ(g, [h₁, h₂], h₁) + ζ(g, [h₁, h₂], h₂)`. -/
theorem paperZetaCompatSum_three (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
    (ζ : ScalarThreeCochain R L) (g h₁ h₂ : L) :
    paperZetaCompatSum 3 R ζ g h₁ h₂ =
      (((2 : ZMod 3)⁻¹.val : ℕ) : R) * ζ ![g, ⁅h₁, h₂⁆, h₁] + ζ ![g, ⁅h₁, h₂⁆, h₂] := by
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [paperZetaCompatSum_def, ← Equiv.sum_comp e.symm, Fintype.sum_bool]
  have ht : paperZetaCompatWord 3 R ζ g h₁ h₂ (e.symm true) =
      (((2 : ZMod 3)⁻¹.val : ℕ) : R) * ζ ![g, ⁅h₁, h₂⁆, h₁] := by
    rw [paperZetaCompatWord_def]
    simp [e]
  have hf : paperZetaCompatWord 3 R ζ g h₁ h₂ (e.symm false) = ζ ![g, ⁅h₁, h₂⁆, h₂] := by
    rw [paperZetaCompatWord_def]
    have hcard : (Finset.univ.filter fun j : Fin 1 ↦ e.symm false j = true).card = 0 := by
      simp [e]
    have hinv : ((1 : ZMod 3)⁻¹).val = 1 := by
      rw [inv_one]
      exact ZMod.val_one 3
    simp only [le_refl, ↓reduceDIte, hcard, add_zero, Nat.cast_one, hinv, one_mul]
    simp [e]
  rw [ht, hf]

/-- The ambient restricted matrix Lie algebra `gl_3(ZMod 3) = Matrix (Fin 3) (Fin 3) (ZMod 3)`. -/
abbrev Mat3ZMod3 := Matrix (Fin 3) (Fin 3) (ZMod 3)

/-- Coordinate linear form extracting entry `(i, j)` from `Mat3ZMod3`. -/
def matEntryDual (i j : Fin 3) : Module.Dual (ZMod 3) Mat3ZMod3 where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem matEntryDual_apply (i j : Fin 3) (A : Mat3ZMod3) : matEntryDual i j A = A i j := by rfl

private def matX : Mat3ZMod3 := Matrix.single 0 0 1
private def matY : Mat3ZMod3 := Matrix.single 0 1 1
private def matZ : Mat3ZMod3 := Matrix.single 2 2 1

private lemma mat_brackets :
    let _ : LieRing Mat3ZMod3 := LieRing.ofAssociativeRing
    ⁅matX, matZ⁆ = 0 ∧ ⁅matY, matX⁆ = -matY ∧ ⁅matY, matZ⁆ = 0 := by
  intro _
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matX, matZ, Ring.lie_def, Matrix.mul_apply, Matrix.single]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matY, matX, Ring.lie_def, Matrix.mul_apply, Matrix.single]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matY, matZ, Ring.lie_def, Matrix.mul_apply, Matrix.single]

private lemma mat_cubes :
    matX ^ 3 = matX ∧ matZ ^ 3 = matZ ∧ (matX + matZ) ^ 3 = matX + matZ := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matX, pow_succ, Matrix.mul_apply, Matrix.single]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matZ, pow_succ, Matrix.mul_apply, Matrix.single]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matX, matZ, pow_succ, Matrix.mul_apply, Matrix.single]

/-- **Erratum 2 counterexample**: on `Matrix (Fin 3) (Fin 3) (ZMod 3)` equipped with its canonical
associative restricted structure `A^[3] = A^3`, the induced map `ind^2(φ)` for
`φ = E_{0,1}^* ∧ E_{2,2}^*` fails the paper's truncated `d^2(φ)`-compatibility condition at
`(g, h₁, h₂) = (E_{0,1}, E_{0,0}, E_{2,2})`. -/
theorem erratum2_not_isPaperZetaCompatible_ind₂ :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : LieRing Mat3ZMod3 := LieRing.ofAssociativeRing
    let _ : LieAlgebra.Restricted 3 (ZMod 3) Mat3ZMod3 :=
      LieAlgebra.Restricted.ofAssociativeRing 3 (ZMod 3) Mat3ZMod3
    let φ : ScalarTwoCochain (ZMod 3) Mat3ZMod3 :=
      dualWedge (matEntryDual 0 1) (matEntryDual 2 2)
    ¬ IsPaperZetaCompatible 3 (ZMod 3)
        (d₂Pos (ZMod 3) Mat3ZMod3 φ)
        (ind₂ 3 (ZMod 3) φ) := by
  intro _ _ _ φ hcomp
  have hadd := hcomp.2.2.2 matY matX matZ
  obtain ⟨hXZ, hYX, hYZ⟩ := mat_brackets
  obtain ⟨hX3, hZ3, hXZ3⟩ := mat_cubes
  have hpaper : paperZetaCompatSum 3 (ZMod 3)
      (d₂Pos (ZMod 3) Mat3ZMod3 φ) matY matX matZ = 0 := by
    rw [paperZetaCompatSum_three, hXZ]
    have hz1 : d₂Pos (ZMod 3) Mat3ZMod3 φ ![matY, 0, matX] = 0 := by
      simp [d₂Pos_apply]
    have hz2 : d₂Pos (ZMod 3) Mat3ZMod3 φ ![matY, 0, matZ] = 0 := by
      simp [d₂Pos_apply]
    rw [hz1, hz2, mul_zero, add_zero]
  have hpX : LieAlgebra.pMap 3 (ZMod 3) matX = matX := by
    simpa [hX3] using LieAlgebra.pMap_ofAssociativeRing_apply (p := 3) (R := ZMod 3) matX
  have hpZ : LieAlgebra.pMap 3 (ZMod 3) matZ = matZ := by
    simpa [hZ3] using LieAlgebra.pMap_ofAssociativeRing_apply (p := 3) (R := ZMod 3) matZ
  have hpXZ : LieAlgebra.pMap 3 (ZMod 3) (matX + matZ) = matX + matZ := by
    simpa [hXZ3] using LieAlgebra.pMap_ofAssociativeRing_apply (p := 3) (R := ZMod 3) (matX + matZ)
  have hevYX : eval₂ φ matY matX = 0 := by
    simp [φ, matY, matX, Matrix.single]
  have hevYZ : eval₂ φ matY matZ = 1 := by
    simp [φ, matY, matZ, Matrix.single]
  have hindX : ind₂ 3 (ZMod 3) φ matY matX = 0 := by
    rw [ind₂_def, hpX]
    simp [iterRightBracket_succ, iterRightBracket_zero, hYX, hevYX]
  have hindZ : ind₂ 3 (ZMod 3) φ matY matZ = 1 := by
    rw [ind₂_def, hpZ]
    simp [iterRightBracket_succ, iterRightBracket_zero, hYZ, hevYZ]
  have hindXZ : ind₂ 3 (ZMod 3) φ matY (matX + matZ) = 0 := by
    rw [ind₂_def, hpXZ]
    have hbr : iterRightBracket matY (matX + matZ) 2 = matY := by
      simp [iterRightBracket_succ, iterRightBracket_zero, lie_add, hYX, hYZ]
    rw [hbr, sub_self]
  rw [hindXZ, hindX, hindZ, hpaper] at hadd
  exact absurd hadd (by decide)

/-- By contrast, under the repaired full `ζ`-compatibility predicate `IsZetaCompatible`,
`ind^2(φ)` for `φ = E_{0,1}^* ∧ E_{2,2}^*` is `d^2(φ)`-compatible. -/
theorem erratum2_isZetaCompatible_ind₂ :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : LieRing Mat3ZMod3 := LieRing.ofAssociativeRing
    let _ : LieAlgebra.Restricted 3 (ZMod 3) Mat3ZMod3 :=
      LieAlgebra.Restricted.ofAssociativeRing 3 (ZMod 3) Mat3ZMod3
    let φ : ScalarTwoCochain (ZMod 3) Mat3ZMod3 :=
      dualWedge (matEntryDual 0 1) (matEntryDual 2 2)
    IsZetaCompatible 3 (ZMod 3) (d₂Pos (ZMod 3) Mat3ZMod3 φ) (ind₂ 3 (ZMod 3) φ) := by
  intro _ _ _ φ
  exact isZetaCompatible_ind₂ 3 (ZMod 3) φ

end Erratum2

/-! ### Erratum 3: Missing `μ ≠ 0` Condition at `m = 0` -/

section Erratum3

/-- At `m = 0`, for every prime `p` and field `F` of characteristic `p`, the `1`-dimensional
restricted Heisenberg Lie algebras `h_0^0(p)` and `h_0^{e_1^*}(p)` are not isomorphic. -/
theorem erratum3_not_restrictedIso_zero_eDual_zero (p : ℕ) (F : Type*)
    [Fact p.Prime] [Field F] [CharP F p] :
    ¬ RestrictedIso p F 0 0 (eDual F 0 0) := by
  intro h
  obtain ⟨Ψ, hΨ⟩ := restrictedIso_iff.mp h
  let z : RestrictedHeisenberg p F 0 0 := ofHeisenberg (eCenter F 0)
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    have h0 := congrArg RestrictedHeisenberg.toHeisenberg hz0
    rw [toHeisenberg_ofHeisenberg, toHeisenberg_zero] at h0
    exact eCenter_ne_zero (F := F) (m := 0) h0
  have hΨz_ne : Ψ z ≠ 0 := fun h0 ↦ hz_ne (Ψ.injective (by
    change Ψ z = Ψ 0
    rw [h0, map_zero]))
  have hΨz_eq : (Ψ z).toHeisenberg = (Ψ z).toHeisenberg.centerCoord • eCenter F 0 :=
    (mem_center_iff (Ψ z).toHeisenberg).mp
      ((mem_center_iff_vec_eq_zero (Ψ z).toHeisenberg).mpr
        (funext fun j ↦ absurd j.2 (by omega)))
  have hc_ne : (Ψ z).toHeisenberg.centerCoord ≠ 0 := by
    intro hc0
    apply hΨz_ne
    apply RestrictedHeisenberg.ext
    rw [hΨz_eq, hc0, zero_smul, toHeisenberg_zero]
  have hp_lhs : LieAlgebra.pMap p F z = 0 := by
    rw [show z = ofHeisenberg (eCenter F 0) from rfl, pMap_eCenter]
    simp
  have hp_rhs : LieAlgebra.pMap p F (Ψ z) =
      ((Ψ z).toHeisenberg.centerCoord ^ p) • ofHeisenberg (eCenter F 0) := by
    have hΨz' : Ψ z = (Ψ z).toHeisenberg.centerCoord • ofHeisenberg (eCenter F 0) :=
      RestrictedHeisenberg.ext (by simpa using hΨz_eq)
    rw [hΨz', LieAlgebra.pMap_smul, pMap_eCenter, eDual_eCenter]
    simp
  have hres : Ψ (LieAlgebra.pMap p F z) = LieAlgebra.pMap p F (Ψ z) := hΨ.map_pMap p z
  rw [hp_lhs, map_zero, hp_rhs] at hres
  have hpow : (Ψ z).toHeisenberg.centerCoord ^ p = 0 :=
    (smul_eCenter_eq_zero_iff (F := F) (m := 0) _).mp
      (by simpa using (congrArg RestrictedHeisenberg.toHeisenberg hres).symm)
  exact hc_ne (eq_zero_of_pow_eq_zero hpow)

/-- **Erratum 3 counterexample (`p > 2` theorem without `μ ≠ 0`)**: at `m = 0`, `h_0^0(p)` and
`h_0^{e_1^*}(p)` are not restricted-isomorphic, yet `(A, k, μ) = (1, 0, 0)` satisfies every
stated condition `(1)`, `(2)`, `(3)`, `IsUnit A.det`, and `A.det ^ 2 = μ ^ (2 * 0)` when
`μ ≠ 0` is omitted. -/
theorem erratum3_counterexample_pgreater2 (p : ℕ) (F : Type*)
    [Fact p.Prime] [Field F] [CharP F p] :
    ¬ RestrictedIso p F 0 0 (eDual F 0 0) ∧
      ∃ (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) F) (k : Fin (2 * 0) → F) (μ : F),
        IsUnit A.det ∧
        A * sympMat F 0 * Aᵀ = μ • sympMat F 0 ∧
        μ • lamVec (0 : Module.Dual F (Heisenberg F 0)) =
          frobeniusMat p A *ᵥ lamVec (eDual F 0 0) +
            lamCenter (eDual F 0 0) • (fun i ↦ k i ^ p) ∧
        lamCenter (0 : Module.Dual F (Heisenberg F 0)) =
          μ ^ (p - 1) * lamCenter (eDual F 0 0) ∧
        A.det ^ 2 = μ ^ (2 * 0) := by
  have hp1 : 0 < p - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  refine ⟨erratum3_not_restrictedIso_zero_eDual_zero p F, 1, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · ext i; exact absurd i.2 (by omega)
  · ext i; exact absurd i.2 (by omega)
  · simp [zero_pow (by omega : p - 1 ≠ 0)]
  · simp

/-- **Erratum 3 counterexample (`p = 2` theorem without `μ ≠ 0`)**: at `m = 0`, `h_0^0(2)` and
`h_0^{e_1^*}(2)` are not restricted-isomorphic, yet `(A, k, μ) = (1, 0, 0)` satisfies every
stated condition `(1)`, `(2')`, `(3)`, `IsUnit A.det`, and `A.det ^ 2 = μ ^ (2 * 0)` when
`μ ≠ 0` is omitted. -/
theorem erratum3_counterexample_pis2 (F : Type*) [Field F] [CharP F 2] :
    ¬ RestrictedIso 2 F 0 0 (eDual F 0 0) ∧
      ∃ (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) F) (k : Fin (2 * 0) → F) (μ : F),
        IsUnit A.det ∧
        A * sympMat F 0 * Aᵀ = μ • sympMat F 0 ∧
        lamCenter (0 : Module.Dual F (Heisenberg F 0)) =
          μ * lamCenter (eDual F 0 0) ∧
        A.det ^ 2 = μ ^ (2 * 0) ∧
        ∀ a : Fin (2 * 0) → F,
          μ * dotProduct a (Matrix.diagonal (lamVec (0 : Module.Dual F (Heisenberg F 0))) *ᵥ a) +
              μ * dotProduct (partI a) (partII a) =
            dotProduct (a ᵥ* A) (Matrix.diagonal (lamVec (eDual F 0 0)) *ᵥ (a ᵥ* A)) +
              dotProduct (partI (a ᵥ* A)) (partII (a ᵥ* A)) +
              lamCenter (eDual F 0 0) * (dotProduct a k) ^ 2 := by
  refine ⟨erratum3_not_restrictedIso_zero_eDual_zero 2 F, 1, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · ext i; exact absurd i.2 (by omega)
  · simp
  · simp
  · intro a
    simp [dotProduct]

end Erratum3

/-! ### Erratum 4: Failure of the 3D Classification Over Non-Algebraically-Closed Fields -/

section Erratum4

/-- Over `ZMod 3`, the fourth linear form `2 • e_3^*` is not restricted-isomorphic to any of the
three algebraically-closed normal forms `0`, `e_1^*`, or `e_3^*`. -/
theorem erratum4_zmod3_not_iso :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ¬ RestrictedIso 3 (ZMod 3) 1 ((2 : ZMod 3) • eDual (ZMod 3) 1 2) 0 ∧
    ¬ RestrictedIso 3 (ZMod 3) 1 ((2 : ZMod 3) • eDual (ZMod 3) 1 2) (eDual (ZMod 3) 1 0) ∧
    ¬ RestrictedIso 3 (ZMod 3) 1 ((2 : ZMod 3) • eDual (ZMod 3) 1 2) (eDual (ZMod 3) 1 2) := by
  intro _
  have hlam2 : lamCenter ((2 : ZMod 3) • eDual (ZMod 3) 1 2) = 2 := by
    rw [lamCenter_def, LinearMap.smul_apply, smul_eq_mul, eDual_eCenter]
    decide
  have h0c : lamCenter (eDual (ZMod 3) 1 0) = 0 :=
    lamCenter_eDual_lt (F := ZMod 3) (m := 1) ⟨0, by decide⟩
  have h2c : lamCenter (eDual (ZMod 3) 1 2) = 1 := lamCenter_eDual_last (F := ZMod 3) (m := 1)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨_, _, μ, _, _, _, _, hcenter, _⟩ :=
      (restrictedIso_iff_of_two_lt (p := 3) (by decide : 2 < 3)).mp h
    rw [hlam2, lamCenter_zero, mul_zero] at hcenter
    exact absurd hcenter (by decide)
  · intro h
    obtain ⟨_, _, μ, _, _, _, _, hcenter, _⟩ :=
      (restrictedIso_iff_of_two_lt (p := 3) (by decide : 2 < 3)).mp h
    rw [hlam2, h0c, mul_zero] at hcenter
    exact absurd hcenter (by decide)
  · intro h
    obtain ⟨_, _, μ, _, _, _, _, hcenter, _⟩ :=
      (restrictedIso_iff_of_two_lt (p := 3) (by decide : 2 < 3)).mp h
    rw [hlam2, h2c, mul_one] at hcenter
    fin_cases μ <;> exact absurd hcenter (by decide)

/-- **Erratum 4 counterexample (`p = 3`)**: over `ZMod 3`, the four `3`-dimensional restricted
Heisenberg Lie algebras with `λ ∈ {0, e_1^*, e_3^*, 2 e_3^*}` are pairwise non-isomorphic. -/
theorem erratum4_zmod3_four_classes :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let forms : Fin 4 → Module.Dual (ZMod 3) (Heisenberg (ZMod 3) 1) :=
      ![0, eDual (ZMod 3) 1 0, eDual (ZMod 3) 1 2, (2 : ZMod 3) • eDual (ZMod 3) 1 2]
    ∀ i j : Fin 4, i ≠ j → ¬ RestrictedIso 3 (ZMod 3) 1 (forms i) (forms j) := by
  intro _ forms i j hij
  have h3 := pairwise_not_restrictedIso_dim3_of_two_lt (p := 3) (F := ZMod 3) (by decide : 2 < 3)
  have h4 := erratum4_zmod3_not_iso
  fin_cases i <;> fin_cases j <;> dsimp only [forms]
  · exact absurd rfl hij
  · exact h3.1
  · exact h3.2.1
  · exact fun h ↦ h4.1 h.symm
  · exact fun h ↦ h3.1 h.symm
  · exact absurd rfl hij
  · exact h3.2.2
  · exact fun h ↦ h4.2.1 h.symm
  · exact fun h ↦ h3.2.1 h.symm
  · exact fun h ↦ h3.2.2 h.symm
  · exact absurd rfl hij
  · exact fun h ↦ h4.2.2 h.symm
  · exact h4.1
  · exact h4.2.1
  · exact h4.2.2
  · exact absurd rfl hij

/-- Over `ZMod 2`, the anisotropic linear form `e_1^* + e_2^*` is not restricted-isomorphic to
either of the two algebraically-closed normal forms `0` or `e_3^*`. -/
theorem erratum4_zmod2_not_iso :
    ¬ RestrictedIso 2 (ZMod 2) 1 (eDual (ZMod 2) 1 0 + eDual (ZMod 2) 1 1) 0 ∧
    ¬ RestrictedIso 2 (ZMod 2) 1
        (eDual (ZMod 2) 1 0 + eDual (ZMod 2) 1 1) (eDual (ZMod 2) 1 2) := by
  have hlamc : lamCenter (eDual (ZMod 2) 1 0 + eDual (ZMod 2) 1 1) = 0 := by
    rw [lamCenter_def, LinearMap.add_apply, eDual_eCenter, eDual_eCenter]
    decide
  have hlamv0 : lamVec (eDual (ZMod 2) 1 0 + eDual (ZMod 2) 1 1) 0 = 1 := by
    rw [lamVec_apply, LinearMap.add_apply, eDual_eBasis, eDual_eBasis]
    decide
  have hlamv1 : lamVec (eDual (ZMod 2) 1 0 + eDual (ZMod 2) 1 1) 1 = 1 := by
    rw [lamVec_apply, LinearMap.add_apply, eDual_eBasis, eDual_eBasis]
    decide
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨A, _, μ, hA, hμ, _, _, _, hquad⟩ := restrictedIso_iff_char_two.mp h
    have hμ1 : μ = 1 := by
      fin_cases μ
      · exact absurd rfl hμ
      · rfl
    let a : Fin 2 → ZMod 2 := ![1, 0] ᵥ* A⁻¹
    have haA : a ᵥ* A = ![1, 0] := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A hA, Matrix.vecMul_one]
    have ha_ne : a ≠ 0 := by
      intro ha0
      have h10 : (![1, 0] : Fin 2 → ZMod 2) = 0 := by
        rw [← haA, ha0, Matrix.zero_vecMul]
      exact absurd (congrFun h10 0) (by decide)
    have hq := hquad a
    rw [hμ1, haA, lamVec_zero, lamCenter_zero] at hq
    have hpart_lhs : partI (m := 1) a ⬝ᵥ partII (m := 1) a = a 0 * a 1 := by
      simp [dotProduct, partI_apply, partII_apply]
    have hpart_rhs : partI (m := 1) (![1, 0] : Fin 2 → ZMod 2) ⬝ᵥ
        partII (m := 1) (![1, 0] : Fin 2 → ZMod 2) = 0 := by
      simp [dotProduct, partI_apply, partII_apply]
    have hdiag_lhs :
        a ⬝ᵥ (Matrix.diagonal (lamVec (eDual (ZMod 2) 1 0 + eDual (ZMod 2) 1 1)) *ᵥ a) =
        a 0 ^ 2 + a 1 ^ 2 := by
      rw [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
        hlamv0, hlamv1]
      ring
    rw [hdiag_lhs, hpart_lhs, hpart_rhs, Pi.zero_def, Matrix.diagonal_zero, Matrix.zero_mulVec,
      dotProduct_zero, zero_add, zero_mul, add_zero, one_mul, one_mul] at hq
    have h01 : a 0 = 0 ∧ a 1 = 0 := by
      generalize hx0 : a 0 = x0 at hq
      generalize hx1 : a 1 = x1 at hq
      fin_cases x0 <;> fin_cases x1 <;> first | exact ⟨rfl, rfl⟩ | exact absurd hq (by decide)
    apply ha_ne
    ext i
    fin_cases i
    · exact h01.1
    · exact h01.2
  · intro h
    obtain ⟨_, _, μ, _, hμ, _, hcenter, _, _⟩ := restrictedIso_iff_char_two.mp h
    have h2c : lamCenter (eDual (ZMod 2) 1 2) = 1 := lamCenter_eDual_last (F := ZMod 2) (m := 1)
    rw [hlamc, h2c, mul_one] at hcenter
    exact hμ hcenter.symm

/-- **Erratum 4 counterexample (`p = 2`)**: over `ZMod 2`, the three `3`-dimensional restricted
Heisenberg Lie algebras with `λ ∈ {0, e_3^*, e_1^* + e_2^*}` are pairwise non-isomorphic. -/
theorem erratum4_zmod2_three_classes :
    let forms : Fin 3 → Module.Dual (ZMod 2) (Heisenberg (ZMod 2) 1) :=
      ![0, eDual (ZMod 2) 1 2, eDual (ZMod 2) 1 0 + eDual (ZMod 2) 1 1]
    ∀ i j : Fin 3, i ≠ j → ¬ RestrictedIso 2 (ZMod 2) 1 (forms i) (forms j) := by
  intro forms i j hij
  have h02 := not_restrictedIso_zero_eDual_two_char_two (F := ZMod 2)
  have h3 := erratum4_zmod2_not_iso
  fin_cases i <;> fin_cases j <;> dsimp only [forms]
  · exact absurd rfl hij
  · exact h02
  · exact fun h ↦ h3.1 h.symm
  · exact fun h ↦ h02 h.symm
  · exact absurd rfl hij
  · exact fun h ↦ h3.2 h.symm
  · exact h3.1
  · exact h3.2
  · exact absurd rfl hij

end Erratum4

/-! ### Erratum 5 (Part 1): Non-Vanishing of `Δ` at `m = 1` -/

section Erratum5Delta

/-- On the `3`-dimensional restricted Heisenberg Lie algebra `h_1^λ(p)`, the basis `2`-cochain
`e^{1,3}` (`0`-indexed: `e^{0,2}`) is an ordinary `2`-cocycle (in fact every `2`-cochain on
`h_1` is a `2`-cocycle). -/
theorem heisenberg_dim3_e02_mem_twoCocycle (p : ℕ) (F : Type*) [CommRing F]
    (lam : Module.Dual F (Heisenberg F 1)) :
    heisenbergBasisTwoCochain p F 1 lam 0 2 ∈
      ScalarTwoCocycle F (RestrictedHeisenberg p F 1 lam) := by
  rw [mem_scalarTwoCocycle_iff_d₂Pos_eq_zero]
  ext v
  have hv : v = ![v 0, v 1, v 2] := funext fun k ↦ by fin_cases k <;> rfl
  rw [hv, d₂Pos_apply, zero_apply]
  have hbr : ∀ x y : RestrictedHeisenberg p F 1 lam,
      coordEquiv F 1 ⁅x, y⁆.toHeisenberg 0 = 0 ∧
      coordEquiv F 1 ⁅x, y⁆.toHeisenberg 2 =
        coordEquiv F 1 x.toHeisenberg 0 * coordEquiv F 1 y.toHeisenberg 1 -
          coordEquiv F 1 x.toHeisenberg 1 * coordEquiv F 1 y.toHeisenberg 0 := fun x y ↦ by
    have hb := bracket_eq_sum_eCenter x.toHeisenberg y.toHeisenberg
    rw [Fin.sum_univ_one] at hb
    constructor
    · rw [toHeisenberg_bracket, hb, map_smul, Pi.smul_apply, smul_eq_mul, eCenter_def,
        coordEquiv_eBasis]
      simp
    · rw [toHeisenberg_bracket, hb, map_smul, Pi.smul_apply, smul_eq_mul, eCenter_def,
        coordEquiv_eBasis]
      simp
  simp only [eval₂_heisenbergBasisTwoCochain, (hbr _ _).1, (hbr _ _).2]
  ring

/-- The `2`-cocycle `e^{1,3}` on `RestrictedHeisenberg p F 1 lam`. -/
def heisenbergDim3Cocycle (p : ℕ) (F : Type*) [CommRing F]
    (lam : Module.Dual F (Heisenberg F 1)) :
    ScalarTwoCocycle F (RestrictedHeisenberg p F 1 lam) :=
  ⟨heisenbergBasisTwoCochain p F 1 lam 0 2, heisenberg_dim3_e02_mem_twoCocycle p F lam⟩

private lemma eval₂_heisenbergDim3Cocycle_e0_eCenter {p : ℕ} {F : Type*} [CommRing F]
    {lam : Module.Dual F (Heisenberg F 1)} :
    eval₂ (heisenbergDim3Cocycle p F lam).1
      (ofHeisenberg (eBasis F 1 0)) (ofHeisenberg (eCenter F 1)) = 1 := by
  change eval₂ (heisenbergBasisTwoCochain p F 1 lam 0 2)
    (ofHeisenberg (eBasis F 1 0)) (ofHeisenberg (eCenter F 1)) = 1
  rw [eval₂_heisenbergBasisTwoCochain, toHeisenberg_ofHeisenberg, toHeisenberg_ofHeisenberg,
    eCenter_def, coordEquiv_eBasis, coordEquiv_eBasis]
  simp

private lemma connectingDelta_eq_zero_eval {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F]
    [CharP F p] {L : Type*} [LieRing L] [LieAlgebra F L] [LieAlgebra.Restricted p F L]
    (h0 : connectingDelta p F L = 0) (c : ScalarTwoCocycle F L) (g h : L) :
    ind₂ p F c.1 h g = 0 := by
  have hev := congrArg (fun f : ScalarSecondCohomology F L →ₗ[F]
      FrobeniusHom p F L (ScalarFirstCohomology F L) ↦
    toDual F L (f (LieModule.Cohomology.secondCohomologyMk F L (TrivialLieModule F L F) c) g).1
      h) h0
  rw [connectingDelta_mk_apply, LinearMap.zero_apply, LinearMap.zero_apply,
    ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply] at hev
  exact hev

/-- Over any nontrivial commutative ring `F` of prime characteristic `p`, the connecting
homomorphism `Δ` on `h_1^{e_1^*}(p)` is nonzero: `Δ_{[e^{1,3}]}(e_1)(e_1) = 1 ≠ 0`. -/
theorem erratum5_connectingDelta_ne_zero_of_eDual_zero (p : ℕ) (F : Type*)
    [Fact p.Prime] [CommRing F] [CharP F p] [Nontrivial F] :
    connectingDelta p F (RestrictedHeisenberg p F 1 (eDual F 1 0)) ≠ 0 := by
  intro h0
  let c := heisenbergDim3Cocycle p F (eDual F 1 0)
  let e0 : RestrictedHeisenberg p F 1 (eDual F 1 0) := ofHeisenberg (eBasis F 1 0)
  have hev := connectingDelta_eq_zero_eval h0 c e0 e0
  rw [ind₂_def] at hev
  have hiter : iterRightBracket e0 e0 (p - 1) = 0 := by
    have hp1 : 1 ≤ p - 1 := by
      have := (Fact.out : p.Prime).two_le
      omega
    obtain ⟨k, hk⟩ : ∃ k, p - 1 = k + 1 := ⟨p - 2, by omega⟩
    rw [hk]
    clear hk hp1
    induction k with
    | zero => rw [iterRightBracket_succ, iterRightBracket_zero, lie_self]
    | succ k ih => rw [iterRightBracket_succ, ih, zero_lie]
  have hp0 : LieAlgebra.pMap p F e0 = ofHeisenberg (eCenter F 1) := by
    dsimp only [e0]
    rw [pMap_eBasis]
    simp
  rw [hp0, hiter, eval₂_zero_left, sub_zero, eval₂_heisenbergDim3Cocycle_e0_eCenter] at hev
  exact one_ne_zero hev

/-- **Erratum 5 counterexample (`m = 1, p = 3`)**: over `ZMod 3`, the connecting homomorphism
`Δ` on `h_1^{e_1^*}(3)` is nonzero. -/
theorem erratum5_connectingDelta_ne_zero_zmod3 :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    connectingDelta 3 (ZMod 3) (RestrictedHeisenberg 3 (ZMod 3) 1 (eDual (ZMod 3) 1 0)) ≠ 0 := by
  intro _
  exact erratum5_connectingDelta_ne_zero_of_eDual_zero 3 (ZMod 3)

/-- **Erratum 5 counterexample (`m = 1, p = 2`, arbitrary `λ`)**: over any field `F` of
characteristic `2` and for *every* restricted structure `λ` on `h_1`, the connecting homomorphism
`Δ` on `h_1^λ(2)` is nonzero (evaluating `Δ_{[e^{1,3}]}(e_1)` on `e_1` when `λ(e_1) ≠ 0`, and on
`e_2` when `λ(e_1) = 0`). -/
theorem erratum5_connectingDelta_ne_zero_char_two_all (F : Type*) [Field F] [CharP F 2]
    (lam : Module.Dual F (Heisenberg F 1)) :
    connectingDelta 2 F (RestrictedHeisenberg 2 F 1 lam) ≠ 0 := by
  intro h0
  let c := heisenbergDim3Cocycle 2 F lam
  let e0 : RestrictedHeisenberg 2 F 1 lam := ofHeisenberg (eBasis F 1 0)
  let e1 : RestrictedHeisenberg 2 F 1 lam := ofHeisenberg (eBasis F 1 1)
  have hval02 : eval₂ c.1 e0 (ofHeisenberg (eCenter F 1)) = 1 :=
    eval₂_heisenbergDim3Cocycle_e0_eCenter
  have hval20 : eval₂ c.1 (ofHeisenberg (eCenter F 1)) e0 = -1 := by
    rw [eval₂_skew, hval02]
  by_cases hlam : lam (eBasis F 1 0) = 0
  · have hev := connectingDelta_eq_zero_eval h0 c e0 e1
    rw [ind₂_def] at hev
    have hp0 : LieAlgebra.pMap 2 F e0 = 0 := by
      dsimp only [e0]
      rw [pMap_eBasis, hlam, zero_smul]
    have hbr : iterRightBracket e1 e0 (2 - 1) = -ofHeisenberg (eCenter F 1) := by
      rw [show 2 - 1 = 1 by decide, iterRightBracket_succ, iterRightBracket_zero]
      apply RestrictedHeisenberg.ext
      simpa [e1, e0] using (bracket_eBasis_right_left (F := F) (m := 1) ⟨0, by decide⟩)
    rw [hp0, eval₂_zero_right, zero_sub, hbr, eval₂_neg_left, hval20, neg_neg] at hev
    exact one_ne_zero (neg_eq_zero.mp hev)
  · have hev := connectingDelta_eq_zero_eval h0 c e0 e0
    rw [ind₂_def] at hev
    have hp0 : LieAlgebra.pMap 2 F e0 = lam (eBasis F 1 0) • ofHeisenberg (eCenter F 1) := by
      dsimp only [e0]
      rw [pMap_eBasis]
    have hbr : iterRightBracket e0 e0 (2 - 1) = 0 := by
      rw [show 2 - 1 = 1 by decide, iterRightBracket_succ, iterRightBracket_zero, lie_self]
    rw [hp0, hbr, eval₂_zero_left, sub_zero, eval₂_smul_right, hval02, mul_one] at hev
    exact hlam hev

/-- **Erratum 5 counterexample (`m = 1, p = 2, λ = 0`)**: over `ZMod 2`, the connecting
homomorphism `Δ` on `h_1^0(2)` is nonzero. -/
theorem erratum5_connectingDelta_ne_zero_zmod2 :
    connectingDelta 2 (ZMod 2) (RestrictedHeisenberg 2 (ZMod 2) 1 0) ≠ 0 :=
  erratum5_connectingDelta_ne_zero_char_two_all (ZMod 2) 0

end Erratum5Delta

end Papers.arxiv_2402_14249
