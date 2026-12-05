module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namrata Arvind, Saikat Panja, "Character
   covering number of $\mathrm{PSL}_2 (q)$", arXiv:2402.10467v1, https://arxiv.org/abs/2402.10467v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Papers.arxiv_2402_10467.ConjugacyClasses
public import Papers.arxiv_2402_10467.CoveringNumber
public import TauCeti.RepresentationTheory.CharacterTable.GL2.Cuspidal.Irreducible
public import TauCeti.RepresentationTheory.CharacterTable.GL2.PrincipalSeries.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GL2.Steinberg
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.CharacterTable.Table
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic
import Papers.arxiv_2402_10467.ConjugacyClassesClassification
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.RepresentationTheory.CharacterTable.GL2.Boundary
import TauCeti.RepresentationTheory.CharacterTable.GL2.CharacterValues
import TauCeti.RepresentationTheory.CharacterTable.GL2.PrincipalSeries.CharacterValues
import TauCeti.RepresentationTheory.CharacterTable.GL2.PrincipalSeries.Irreducible
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Character Table of $\mathrm{PSL}_2(q)$ in Characteristic $2$

This module formalizes the irreducible complex representations and complete character table of
$\mathrm{PSL}_2(F)$ for finite fields $F$ of characteristic $2$ (`ringChar F = 2`, equivalently
even cardinality $q = |F| = 2^m \ge 2$), proved under standard Lean axioms.

Starting from center-trivial finite-dimensional complex representations of $\mathrm{GL}_2(F)$, we
descend along the central quotient $\mathrm{GL}_2(F) \to \mathrm{PGL}_2(F)$ and pull back along the
natural inclusion $\mathrm{PSL}_2(F) \to \mathrm{PGL}_2(F)$, which is an isomorphism in
characteristic $2$ (`pslEquivPGLOfCharTwo`). Using a quadratic extension $E/F$ with coherent
multiplicative generators $(\tau, \sigma, \tau_0)$ and primitive $(q - 1)$-th and $(q + 1)$-th
complex roots of unity $\varepsilon, \eta_0 \in \mathbb{C}$, we construct all four irreducible
representation families $\psi_1$, $\psi_q$, $\psi_{q+1}^{(k)}$ ($1 \le k \le q/2 - 1$), and
$\psi_{q-1}^{(j)}$ ($1 \le j \le q/2$) as genuine objects of `FDRep ℂ PSL(2, F)`, evaluate their
characters on the conjugacy class representatives $I$, $N$, $S(a)$, and $T(b)$, prove pairwise
distinctness and exhaustion of `TauCeti.irreducibleCharacters ℂ PSL(2, F)`, characterize faithful
irreducible characters across both $q = 2$ and $q \ge 4$, and establish the class-size weighted
character-pairing expansion used to compute covering multiplicities.

## Main declarations

* `pslDescendGL2`, `finrank_pslDescendGL2`, `character_pslDescendGL2_mk`,
  `simple_pslDescendGL2_of_char_two`: descent of center-trivial `FDRep ℂ (GL (Fin 2) F)` objects
  through `PGL(2, F)` to `PSL(2, F)` and transfer of simplicity in characteristic $2$.
* `pslSplitChar`, `pslEllipticChar`: multiplicative characters of $F^\times$ and $E^\times$
  calibrated via the Frobenius-inverse exponent $q / 2$ so that $(\alpha_k(\sigma))^2 =
  \varepsilon^k$, $\theta_j|_{F^\times} = 1$, and $\theta_j(\tau_0) = \eta_0^j$.
* `pslEvenPsiOne`, `pslEvenPsiQ`, `pslEvenPsiPlus`, `pslEvenPsiMinus`: the four irreducible
  `FDRep ℂ PSL(2, F)` families of degrees $1$, $q$, $q + 1$, and $q - 1$, together with their
  simplicity, `irreducibleCharacters` membership, and exact character values on `pslRepI`,
  `pslRepN`, `pslRepS`, and `pslRepT`.
* `PSL2EvenCharParam`, `pslEvenRepOfParam`, `pslEvenCharOfParam`, `pslEvenCharOfParam_injective`,
  `pslEvenIrreducibleCharactersEquiv`, `irreducibleCharacters_psl_of_char_two`,
  `mem_irreducibleCharacters_psl_of_char_two_iff`: complete bijective parameterization of the
  $q + 1$ irreducible complex characters of $\mathrm{PSL}_2(F)$ in characteristic $2$.
* `isFaithfulCharacter_pslEvenPsiQ`, `isFaithfulCharacter_pslEvenPsiPlus`,
  `isFaithfulCharacter_pslEvenPsiMinus_of_four_le`,
  `isFaithfulCharacter_iff_ne_one_of_char_two_of_four_le`: faithfulness of the irreducible
  characters of $\mathrm{PSL}_2(F)$ in characteristic $2$.
* `isConj_inv_self_psl_of_char_two`, `sum_mul_inv_psl_of_char_two_eq`,
  `characterPairing_psl_of_char_two_eq`, `classFunction_characterPairing_psl_of_char_two_eq`:
  realness of all conjugacy classes of $\mathrm{PSL}_2(F)$ in characteristic $2$ and expansion of
  normalized character pairings over `pslRepI`, `pslRepN`, `pslRepS`, and `pslRepT`.

## Source correspondence

* `prelim.tex`, Section 2.1, lines 28–53, Table 2-1 (`\label{table-psl(2)}`):
  - Irreducible representations $\psi_1$, $\psi_q$, $\psi_{q+1}^{(k)}$, $\psi_{q-1}^{(j)}$:
    `pslEvenPsiOne`, `pslEvenPsiQ`, `pslEvenPsiPlus`, `pslEvenPsiMinus`.
  - Character table entries on $I$, $N$, $S(a)$ ($1 \le a \le q/2 - 1$), and $T(b)$
    ($1 \le b \le q/2$): `character_pslEvenPsiOne_*`, `character_pslEvenPsiQ_*`,
    `character_pslEvenPsiPlus_*`, `character_pslEvenPsiMinus_*`.
  - Exhaustion of the $q + 1$ irreducible characters: `pslEvenIrreducibleCharactersEquiv`,
    `irreducibleCharacters_psl_of_char_two`, `mem_irreducibleCharacters_psl_of_char_two_iff`.
  - Class-weighted character inner-product formula used throughout Section 3.1 (`even.tex`):
    `characterPairing_psl_of_char_two_eq`.
-/

public section

open scoped MatrixGroups
open CategoryTheory

namespace Papers.arxiv_2402_10467

/-! ### Section 1: Center-Trivial Descent from $\mathrm{GL}_2(F)$ to $\mathrm{PSL}_2(F)$ -/

section CenterTrivialDescent

private theorem scalar_comp_eq_one {F : Type} [Field F] [Finite F]
    (V : FDRep ℂ (GL (Fin 2) F))
    (hscal : ∀ u : Fˣ,
      V.character (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = V.character 1) :
    V.ρ.comp (Matrix.GeneralLinearGroup.scalar (Fin 2)) = 1 := by
  ext u : 1
  rw [MonoidHom.comp_apply, MonoidHom.one_apply, ← MonoidHom.mem_ker,
    FDRep.mem_ker_iff_char_eq V (isOfFinOrder_of_finite _)]
  exact hscal u

/-- Descend a finite-dimensional complex representation `V` of `GL (Fin 2) F` whose character on
all scalar matrices equals `V.character 1` across the central quotient `PGL(2, F)` and pull back
along `Matrix.ProjectiveSpecialLinearGroup.toPGL` to `PSL(2, F)`. -/
noncomputable def pslDescendGL2 {F : Type} [Field F] [Finite F]
    (V : FDRep ℂ (GL (Fin 2) F))
    (hscal : ∀ u : Fˣ,
      V.character (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = V.character 1) :
    FDRep ℂ PSL(2, F) :=
  FDRep.of ((Matrix.ProjGenLinGroup.lift V.ρ (scalar_comp_eq_one V hscal)).comp
    Matrix.ProjectiveSpecialLinearGroup.toPGL)

/-- Descending a center-trivial representation of `GL (Fin 2) F` to `PSL(2, F)` preserves its
complex vector-space dimension. -/
@[simp]
theorem finrank_pslDescendGL2 {F : Type} [Field F] [Finite F]
    (V : FDRep ℂ (GL (Fin 2) F))
    (hscal : ∀ u : Fˣ,
      V.character (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = V.character 1) :
    Module.finrank ℂ (pslDescendGL2 V hscal) = Module.finrank ℂ V := by
  rw [pslDescendGL2]

/-- If `toPGL g = Matrix.ProjGenLinGroup.mk X`, the character of `pslDescendGL2 V hscal` at `g`
equals `V.character X`. -/
theorem character_pslDescendGL2_of_toPGL_eq_mk {F : Type} [Field F] [Finite F]
    (V : FDRep ℂ (GL (Fin 2) F))
    (hscal : ∀ u : Fˣ,
      V.character (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = V.character 1)
    {g : PSL(2, F)} {X : GL (Fin 2) F}
    (hX : Matrix.ProjectiveSpecialLinearGroup.toPGL g = Matrix.ProjGenLinGroup.mk X) :
    (pslDescendGL2 V hscal).character g = V.character X := by
  rw [pslDescendGL2, FDRep.character_of, ← FDRep.character_ρ V,
    Representation.character, Representation.character,
    MonoidHom.comp_apply, hX, Matrix.ProjGenLinGroup.lift_mk]

/-- On the class `(A : PSL(2, F))` of `A : SL(2, F)`, the character of `pslDescendGL2 V hscal`
agrees with `V.character (Matrix.SpecialLinearGroup.toGL A)`. -/
@[simp, grind =]
theorem character_pslDescendGL2_mk {F : Type} [Field F] [Finite F]
    (V : FDRep ℂ (GL (Fin 2) F))
    (hscal : ∀ u : Fˣ,
      V.character (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = V.character 1)
    (A : SL(2, F)) :
    (pslDescendGL2 V hscal).character (A : PSL(2, F)) =
      V.character (Matrix.SpecialLinearGroup.toGL A) :=
  character_pslDescendGL2_of_toPGL_eq_mk V hscal (Matrix.ProjectiveSpecialLinearGroup.toPGL_mk A)

/-- In characteristic `2`, `toPGL : PSL(2, F) →* PGL(2, F)` is surjective, so descending a simple
center-trivial representation `V` of `GL (Fin 2) F` produces a simple representation of
`PSL(2, F)`. -/
theorem simple_pslDescendGL2_of_char_two {F : Type} [Field F] [Finite F]
    (hchar : ringChar F = 2) (V : FDRep ℂ (GL (Fin 2) F)) [Simple V]
    (hscal : ∀ u : Fˣ,
      V.character (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = V.character 1) :
    Simple (pslDescendGL2 V hscal) := by
  rw [FDRep.simple_iff_isIrreducible, pslDescendGL2, FDRep.of_ρ',
    MonoidHom.isIrreducible_comp_surjective_iff _ (toPGL_surjective_of_char_two hchar),
    ← Matrix.ProjGenLinGroup.mk.isIrreducible_comp_surjective_iff
      Matrix.ProjGenLinGroup.mk_surjective,
    Matrix.ProjGenLinGroup.lift_comp_mk]
  exact FDRep.isIrreducible_of_simple V

/-- In characteristic `2`, the character of a descended simple center-trivial representation of
`GL (Fin 2) F` belongs to `TauCeti.irreducibleCharacters ℂ PSL(2, F)`. -/
theorem character_pslDescendGL2_mem_irreducibleCharacters_of_char_two {F : Type} [Field F]
    [Finite F] (hchar : ringChar F = 2) (V : FDRep ℂ (GL (Fin 2) F)) [Simple V]
    (hscal : ∀ u : Fˣ,
      V.character (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = V.character 1) :
    (pslDescendGL2 V hscal).character ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) := by
  have := simple_pslDescendGL2_of_char_two hchar V hscal
  exact FDRep.character_mem_irreducibleCharacters (pslDescendGL2 V hscal)

private theorem character_eq_of_isConj {G : Type*} [Group G] (V : FDRep ℂ G) {x y : G}
    (hxy : IsConj x y) : V.character x = V.character y := by
  simpa using TauCeti.ClassFunction.eq_of_isConj (TauCeti.ClassFunction.ofFDRep V) hxy

private theorem eq_of_isConj_of_mem_irreducibleCharacters {G : Type*} [Group G] {ψ : G → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ G) {x y : G} (hxy : IsConj x y) : ψ x = ψ y := by
  obtain ⟨_, ρ, _, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hψ
  simpa using TauCeti.ClassFunction.eq_of_isConj (TauCeti.ClassFunction.ofCharacter ρ) hxy

end CenterTrivialDescent

/-! ### Section 2: Split and Elliptic Multiplicative Characters -/

section TorusCharacters

private noncomputable def cyclicGenChar {G : Type*} [Group G] [Finite G]
    (g : G) (hg : Subgroup.zpowers g = ⊤) (u : ℂˣ) (hu : u ^ orderOf g = 1) : G →* ℂˣ where
  toFun x := u ^ TauCeti.cyclicLog g (fun y => hg ▸ Subgroup.mem_top y) x
  map_one' := by
    have h0 : TauCeti.cyclicLog g (fun y => hg ▸ Subgroup.mem_top y) 1 = 0 := by
      simpa using TauCeti.cyclicLog_pow g (fun y => hg ▸ Subgroup.mem_top y) 0
    rw [h0, pow_zero]
  map_mul' x y := by
    have hmod (m : ℕ) : u ^ (m % orderOf g) = u ^ m := by
      conv_rhs => rw [← Nat.div_add_mod m (orderOf g)]
      rw [pow_add, pow_mul, hu, one_pow, one_mul]
    rw [TauCeti.cyclicLog_mul, hmod, pow_add]

private theorem cyclicGenChar_apply_gen {G : Type*} [Group G] [Finite G]
    (g : G) (hg : Subgroup.zpowers g = ⊤) (u : ℂˣ) (hu : u ^ orderOf g = 1) :
    cyclicGenChar g hg u hu g = u := by
  have hmod (m : ℕ) : u ^ (m % orderOf g) = u ^ m := by
    conv_rhs => rw [← Nat.div_add_mod m (orderOf g)]
    rw [pow_add, pow_mul, hu, one_pow, one_mul]
  have h1 : TauCeti.cyclicLog g (fun y => hg ▸ Subgroup.mem_top y) g = 1 % orderOf g := by
    simpa only [pow_one] using TauCeti.cyclicLog_pow g (fun y => hg ▸ Subgroup.mem_top y) 1
  change u ^ TauCeti.cyclicLog g _ g = u
  rw [h1, hmod, pow_one]

section WithQuadExt

variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

/-- Multiplicative character of `Fˣ` sending the split generator `σ = pslSplitGen F E` to `ε ^ m`,
for a primitive `(q - 1)`-th root of unity `ε : ℂ`. -/
noncomputable def pslSplitChar {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (m : ℕ) : Fˣ →* ℂˣ :=
  have hne : ε ^ m ≠ 0 :=
    pow_ne_zero m (hε.ne_zero (Nat.sub_ne_zero_of_lt Fintype.one_lt_card))
  cyclicGenChar (pslSplitGen F E) (zpowers_pslSplitGen F E) (Units.mk0 (ε ^ m) hne) <| by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, orderOf_pslSplitGen F E,
      ← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]

/-- `pslSplitChar F E hε m` evaluates on `pslSplitGen F E` to `ε ^ m`. -/
@[simp, grind =]
theorem coe_pslSplitChar_pslSplitGen {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (m : ℕ) : (pslSplitChar F E hε m (pslSplitGen F E) : ℂ) = ε ^ m := by
  rw [pslSplitChar, cyclicGenChar_apply_gen, Units.val_mk0]

/-- `pslSplitChar F E hε m` evaluates on `(pslSplitGen F E) ^ a` (`a : ℤ`) to `(ε ^ m) ^ a`. -/
theorem coe_pslSplitChar_pslSplitGen_zpow {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (m : ℕ) (a : ℤ) :
    (pslSplitChar F E hε m ((pslSplitGen F E) ^ a) : ℂ) = (ε ^ m) ^ a := by
  rw [map_zpow, Units.val_zpow_eq_zpow_val, coe_pslSplitChar_pslSplitGen]

/-- In characteristic `2`, the square of `pslSplitChar F E hε ((q / 2) * k)` on `pslSplitGen F E`
equals `ε ^ k`, since `2 * (q / 2) = q = (q - 1) + 1`. -/
theorem coe_pslSplitChar_half_sq_of_char_two (hchar : ringChar F = 2) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (k : ℕ) :
    (pslSplitChar F E hε ((Fintype.card F / 2) * k) (pslSplitGen F E) : ℂ) ^ 2 = ε ^ k := by
  obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp hchar
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hexp : ((Fintype.card F / 2) * k) * 2 = (Fintype.card F - 1) * k + k := by
    have hdiv : Fintype.card F / 2 = m := by omega
    have hq1 : 2 * m = (Fintype.card F - 1) + 1 := by omega
    rw [hdiv]; linear_combination k * hq1
  rw [coe_pslSplitChar_pslSplitGen, ← pow_mul, hexp, pow_add, pow_mul, hε.pow_eq_one,
    one_pow, one_mul]

/-- In characteristic `2`, for `1 ≤ k ≤ q / 2 - 1`, the character
`α_k = pslSplitChar F E hε ((q / 2) * k)` satisfies `α_k ≠ α_k⁻¹`. -/
theorem pslSplitChar_half_ne_inv_of_char_two (hchar : ringChar F = 2) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card F / 2 - 1) :
    pslSplitChar F E hε ((Fintype.card F / 2) * k) ≠
      (pslSplitChar F E hε ((Fintype.card F / 2) * k))⁻¹ := by
  intro heq
  set α := pslSplitChar F E hε ((Fintype.card F / 2) * k)
  have hval : (α (pslSplitGen F E) : ℂ) = ((α (pslSplitGen F E))⁻¹ : ℂˣ) :=
    congrArg Units.val (DFunLike.congr_fun heq (pslSplitGen F E))
  have hsq1 : (α (pslSplitGen F E) : ℂ) ^ 2 = 1 := by
    rw [sq]; nth_rw 1 [hval]
    rw [Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero (α (pslSplitGen F E)))]
  rw [coe_pslSplitChar_half_sq_of_char_two F E hchar hε k] at hsq1
  obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp hchar
  exact hε.pow_ne_one_of_pos_of_lt (by omega) (by omega) hsq1

/-- Multiplicative character `θ_j : Eˣ →* ℂˣ` sending the quadratic generator `τ = pslQuadGen F E`
to `(η₀ ^ (q / 2)) ^ j`, where `η₀ : ℂ` is a primitive `(q + 1)`-th root of unity. -/
noncomputable def pslEllipticChar {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (j : ℕ) : Eˣ →* ℂˣ :=
  let _ : Finite E := Module.finite_of_finite F
  have hne : (η₀ ^ (Fintype.card F / 2)) ^ j ≠ 0 :=
    pow_ne_zero j (pow_ne_zero _ (hη₀.ne_zero (Nat.succ_ne_zero _)))
  cyclicGenChar (pslQuadGen F E) (zpowers_pslQuadGen F E)
    (Units.mk0 ((η₀ ^ (Fintype.card F / 2)) ^ j) hne) <| by
      apply Units.ext
      have hfac : Fintype.card F ^ 2 - 1 = (Fintype.card F + 1) * (Fintype.card F - 1) := by
        have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
        have hq2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ hq1
        zify [hq1, hq2]; ring
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, orderOf_pslQuadGen F E, hfac]
      calc
        ((η₀ ^ (Fintype.card F / 2)) ^ j) ^ ((Fintype.card F + 1) * (Fintype.card F - 1)) =
            (η₀ ^ (Fintype.card F + 1)) ^
              ((Fintype.card F / 2) * j * (Fintype.card F - 1)) := by ring
        _ = 1 := by rw [hη₀.pow_eq_one, one_pow]

/-- `pslEllipticChar F E hη₀ j` evaluates on `pslQuadGen F E` to `(η₀ ^ (q / 2)) ^ j`. -/
@[simp, grind =]
theorem coe_pslEllipticChar_pslQuadGen {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (j : ℕ) :
    (pslEllipticChar F E hη₀ j (pslQuadGen F E) : ℂ) = (η₀ ^ (Fintype.card F / 2)) ^ j := by
  let _ : Finite E := Module.finite_of_finite F
  rw [pslEllipticChar, cyclicGenChar_apply_gen, Units.val_mk0]

/-- `pslEllipticChar F E hη₀ j` is trivial on the base-field unit subgroup `Fˣ ↪ Eˣ`. -/
@[simp, grind =]
theorem pslEllipticChar_unitsMap_algebraMap {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (u : Fˣ) :
    pslEllipticChar F E hη₀ j (Units.map (algebraMap F E : F →* E) u) = 1 := by
  have hgen : pslEllipticChar F E hη₀ j
      (Units.map (algebraMap F E : F →* E) (pslSplitGen F E)) = 1 := by
    apply Units.ext
    rw [unitsMap_pslSplitGen, map_pow, Units.val_pow_eq_pow_val, coe_pslEllipticChar_pslQuadGen,
      Units.val_one]
    calc
      ((η₀ ^ (Fintype.card F / 2)) ^ j) ^ (Fintype.card F + 1) =
          (η₀ ^ (Fintype.card F + 1)) ^ ((Fintype.card F / 2) * j) := by ring
      _ = 1 := by rw [hη₀.pow_eq_one, one_pow]
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp
    (zpowers_pslSplitGen F E ▸ Subgroup.mem_top u)
  rw [map_zpow, map_zpow, hgen, one_zpow]

/-- In characteristic `2`, `pslEllipticChar F E hη₀ j` evaluates on `τ₀ = pslEllipticGen F E` to
`η₀ ^ j`, via `(q / 2) * (q - 1) = (q / 2 - 1) * (q + 1) + 1`. -/
theorem coe_pslEllipticChar_pslEllipticGen_of_char_two (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) :
    (pslEllipticChar F E hη₀ j (pslEllipticGen F E) : ℂ) = η₀ ^ j := by
  obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp hchar
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hdiv : Fintype.card F / 2 = r + 1 := by omega
  have hsub : Fintype.card F - 1 = 2 * r + 1 := by omega
  have hadd : Fintype.card F + 1 = 2 * r + 3 := by omega
  have hexp : (r + 1) * (j * (2 * r + 1)) = (2 * r + 3) * (r * j) + j := by ring
  rw [pslEllipticGen_def, map_pow, Units.val_pow_eq_pow_val, coe_pslEllipticChar_pslQuadGen,
    hdiv, hsub, ← pow_mul, ← pow_mul, hexp, pow_add, pow_mul, ← hadd, hη₀.pow_eq_one, one_pow,
    one_mul]

/-- In characteristic `2`, `pslEllipticChar F E hη₀ j` evaluates on `(pslEllipticGen F E) ^ b`
(`b : ℤ`) to `(η₀ ^ j) ^ b`. -/
theorem coe_pslEllipticChar_pslEllipticGen_zpow_of_char_two (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (b : ℤ) :
    (pslEllipticChar F E hη₀ j ((pslEllipticGen F E) ^ b) : ℂ) = (η₀ ^ j) ^ b := by
  rw [map_zpow, Units.val_zpow_eq_zpow_val,
    coe_pslEllipticChar_pslEllipticGen_of_char_two F E hchar hη₀ j]

/-- In characteristic `2`, for `1 ≤ j ≤ q / 2`, `pslEllipticChar F E hη₀ j` lies in general
position under the Frobenius `q`-power map on `Eˣ`. -/
theorem pslEllipticChar_comp_powMonoidHom_ne_of_char_two (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ Fintype.card F / 2) :
    (pslEllipticChar F E hη₀ j).comp (powMonoidHom (Fintype.card F)) ≠
      pslEllipticChar F E hη₀ j := by
  intro heq
  set θ := pslEllipticChar F E hη₀ j
  have hval : (θ ((pslEllipticGen F E) ^ Fintype.card F) : ℂ) = (θ (pslEllipticGen F E) : ℂ) :=
    congrArg Units.val (DFunLike.congr_fun heq (pslEllipticGen F E))
  rw [pslEllipticGen_pow_card, map_inv, Units.val_inv_eq_inv_val,
    coe_pslEllipticChar_pslEllipticGen_of_char_two F E hchar hη₀ j] at hval
  have hpow : η₀ ^ (2 * j) = 1 := by
    have hη0 : η₀ ^ j ≠ 0 := pow_ne_zero j (hη₀.ne_zero (Nat.succ_ne_zero _))
    calc
      η₀ ^ (2 * j) = (η₀ ^ j) * (η₀ ^ j) := by rw [two_mul, pow_add]
      _ = (η₀ ^ j)⁻¹ * (η₀ ^ j) := by nth_rw 1 [← hval]
      _ = 1 := inv_mul_cancel₀ hη0
  exact hη₀.pow_ne_one_of_pos_of_lt (by omega) (by omega) hpow

end WithQuadExt

end TorusCharacters

/-! ### Section 3: The Four Irreducible Representation Families of $\mathrm{PSL}_2(F)$ -/

section RepresentationFamilies

/-- Scalar matrices act with character equal to the degree on `TauCeti.GL2Steinberg F`. -/
theorem scalar_character_GL2Steinberg (F : Type) [Field F] [Fintype F] (u : Fˣ) :
    (TauCeti.GL2Steinberg F).character (Matrix.GeneralLinearGroup.scalar (Fin 2) u) =
      (TauCeti.GL2Steinberg F).character 1 := by
  rw [TauCeti.character_GL2Steinberg_scalar, FDRep.char_one, TauCeti.finrank_GL2Steinberg]

/-- Scalar matrices act with character equal to the degree on
`TauCeti.GL2PrincipalSeries F α α⁻¹`. -/
theorem scalar_character_GL2PrincipalSeries_inv (F : Type) [Field F] [Fintype F]
    (α : Fˣ →* ℂˣ) (u : Fˣ) :
    (TauCeti.GL2PrincipalSeries F α α⁻¹).character
        (Matrix.GeneralLinearGroup.scalar (Fin 2) u) =
      (TauCeti.GL2PrincipalSeries F α α⁻¹).character 1 := by
  rw [TauCeti.character_GL2PrincipalSeries_scalar, MonoidHom.inv_apply,
    Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero (α u)), mul_one,
    FDRep.char_one, TauCeti.finrank_GL2PrincipalSeries, Nat.cast_add, Nat.cast_one]

/-- The trivial `1`-dimensional representation `ψ_1` of `PSL(2, F)` over `ℂ`. -/
noncomputable def pslEvenPsiOne (F : Type) [CommRing F] : FDRep ℂ PSL(2, F) :=
  FDRep.of (Representation.trivial ℂ PSL(2, F) ℂ)

/-- Unfolding lemma for `pslEvenPsiOne`. -/
theorem pslEvenPsiOne_def (F : Type) [CommRing F] :
    pslEvenPsiOne F = FDRep.of (Representation.trivial ℂ PSL(2, F) ℂ) := (rfl)

/-- `pslEvenPsiOne F` has complex dimension `1`. -/
@[simp]
theorem finrank_pslEvenPsiOne (F : Type) [CommRing F] :
    Module.finrank ℂ (pslEvenPsiOne F) = 1 := Module.finrank_self ℂ

/-- The character of `pslEvenPsiOne F` is the constant function `1`. -/
@[simp, grind =]
theorem character_pslEvenPsiOne (F : Type) [CommRing F] : (pslEvenPsiOne F).character = 1 :=
  funext fun g => by rw [pslEvenPsiOne_def, FDRep.character_of_trivial, Pi.one_apply]

/-- `pslEvenPsiOne F` is a simple object of `FDRep ℂ PSL(2, F)`. -/
theorem simple_pslEvenPsiOne (F : Type) [CommRing F] : Simple (pslEvenPsiOne F) := by
  have : Representation.IsIrreducible (pslEvenPsiOne F).ρ :=
    Representation.isIrreducible_of_finrank_eq_one _ (finrank_pslEvenPsiOne F)
  exact FDRep.simple_of_isIrreducible (pslEvenPsiOne F)

/-- The character of `pslEvenPsiOne F` belongs to `TauCeti.irreducibleCharacters ℂ PSL(2, F)`. -/
theorem character_pslEvenPsiOne_mem_irreducibleCharacters (F : Type) [CommRing F] :
    (pslEvenPsiOne F).character ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) := by
  have := simple_pslEvenPsiOne F; exact FDRep.character_mem_irreducibleCharacters (pslEvenPsiOne F)

/-- The `q`-dimensional Steinberg representation `ψ_q` of `PSL(2, F)` over `ℂ`, descended from
`TauCeti.GL2Steinberg F`. -/
noncomputable def pslEvenPsiQ (F : Type) [Field F] [Fintype F] : FDRep ℂ PSL(2, F) :=
  pslDescendGL2 (TauCeti.GL2Steinberg F) (scalar_character_GL2Steinberg F)

/-- Unfolding lemma for `pslEvenPsiQ` in terms of `pslDescendGL2` and `TauCeti.GL2Steinberg`. -/
theorem pslEvenPsiQ_def (F : Type) [Field F] [Fintype F] :
    pslEvenPsiQ F = pslDescendGL2 (TauCeti.GL2Steinberg F) (scalar_character_GL2Steinberg F) :=
  (rfl)

/-- `pslEvenPsiQ F` has complex dimension `q = Fintype.card F`. -/
@[simp]
theorem finrank_pslEvenPsiQ (F : Type) [Field F] [Fintype F] :
    Module.finrank ℂ (pslEvenPsiQ F) = Fintype.card F := by
  rw [pslEvenPsiQ_def, finrank_pslDescendGL2, TauCeti.finrank_GL2Steinberg]

/-- In characteristic `2`, `pslEvenPsiQ F` is a simple object of `FDRep ℂ PSL(2, F)`. -/
theorem simple_pslEvenPsiQ (F : Type) [Field F] [Fintype F] (hchar : ringChar F = 2) :
    Simple (pslEvenPsiQ F) := by
  have := TauCeti.simple_GL2Steinberg F
  rw [pslEvenPsiQ_def]; exact simple_pslDescendGL2_of_char_two hchar _ _

/-- In characteristic `2`, the character of `pslEvenPsiQ F` belongs to
`TauCeti.irreducibleCharacters ℂ PSL(2, F)`. -/
theorem character_pslEvenPsiQ_mem_irreducibleCharacters (F : Type) [Field F] [Fintype F]
    (hchar : ringChar F = 2) :
    (pslEvenPsiQ F).character ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) := by
  have := simple_pslEvenPsiQ F hchar
  exact FDRep.character_mem_irreducibleCharacters (pslEvenPsiQ F)

section WithQuadExt

variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

/-- Scalar matrices act with character equal to the degree on
`TauCeti.GL2Cuspidal (pslEllipticChar F E hη₀ j) hθ`. -/
theorem scalar_character_GL2Cuspidal_pslEllipticChar {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ)
    (hθ : (pslEllipticChar F E hη₀ j).comp (powMonoidHom (Fintype.card F)) ≠
      pslEllipticChar F E hη₀ j) (u : Fˣ) :
    (TauCeti.GL2Cuspidal (pslEllipticChar F E hη₀ j) hθ).character
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u) =
      (TauCeti.GL2Cuspidal (pslEllipticChar F E hη₀ j) hθ).character 1 := by
  rw [TauCeti.character_GL2Cuspidal, TauCeti.GL2CuspidalVirtualCharacter_apply_scalar,
    pslEllipticChar_unitsMap_algebraMap, Units.val_one, mul_one,
    TauCeti.GL2CuspidalVirtualCharacter_apply_one]

/-- The `(q + 1)`-dimensional principal-series representation `ψ_{q+1}^{(k)}` of `PSL(2, F)`,
descended from `TauCeti.GL2PrincipalSeries F α_k α_k⁻¹` (`α_k(σ) = ε ^ ((q / 2) * k)`). -/
noncomputable def pslEvenPsiPlus {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (k : ℕ) : FDRep ℂ PSL(2, F) :=
  pslDescendGL2 (TauCeti.GL2PrincipalSeries F (pslSplitChar F E hε ((Fintype.card F / 2) * k))
      (pslSplitChar F E hε ((Fintype.card F / 2) * k))⁻¹)
    (scalar_character_GL2PrincipalSeries_inv F (pslSplitChar F E hε ((Fintype.card F / 2) * k)))

/-- Unfolding lemma for `pslEvenPsiPlus`. -/
theorem pslEvenPsiPlus_def {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (k : ℕ) :
    pslEvenPsiPlus F E hε k =
      pslDescendGL2 (TauCeti.GL2PrincipalSeries F (pslSplitChar F E hε ((Fintype.card F / 2) * k))
          (pslSplitChar F E hε ((Fintype.card F / 2) * k))⁻¹)
        (scalar_character_GL2PrincipalSeries_inv F
          (pslSplitChar F E hε ((Fintype.card F / 2) * k))) := (rfl)

/-- `pslEvenPsiPlus F E hε k` has complex dimension `q + 1 = Fintype.card F + 1`. -/
@[simp]
theorem finrank_pslEvenPsiPlus {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (k : ℕ) :
    Module.finrank ℂ (pslEvenPsiPlus F E hε k) = Fintype.card F + 1 := by
  rw [pslEvenPsiPlus_def, finrank_pslDescendGL2, TauCeti.finrank_GL2PrincipalSeries]

/-- In characteristic `2`, for `1 ≤ k ≤ q / 2 - 1`, `pslEvenPsiPlus F E hε k` is a simple object
of `FDRep ℂ PSL(2, F)`. -/
theorem simple_pslEvenPsiPlus (hchar : ringChar F = 2) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ Fintype.card F / 2 - 1) : Simple (pslEvenPsiPlus F E hε k) := by
  have hne := pslSplitChar_half_ne_inv_of_char_two F E hchar hε hk1 hk2
  have := (TauCeti.simple_GL2PrincipalSeries_iff F
    (pslSplitChar F E hε ((Fintype.card F / 2) * k))
    (pslSplitChar F E hε ((Fintype.card F / 2) * k))⁻¹).mpr hne
  rw [pslEvenPsiPlus_def]; exact simple_pslDescendGL2_of_char_two hchar _ _

/-- In characteristic `2`, for `1 ≤ k ≤ q / 2 - 1`, the character of `pslEvenPsiPlus F E hε k`
belongs to `TauCeti.irreducibleCharacters ℂ PSL(2, F)`. -/
theorem character_pslEvenPsiPlus_mem_irreducibleCharacters (hchar : ringChar F = 2) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ Fintype.card F / 2 - 1) :
    (pslEvenPsiPlus F E hε k).character ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) := by
  have := simple_pslEvenPsiPlus F E hchar hε hk1 hk2
  exact FDRep.character_mem_irreducibleCharacters (pslEvenPsiPlus F E hε k)

/-- The `(q - 1)`-dimensional cuspidal representation `ψ_{q-1}^{(j)}` of `PSL(2, F)` in
characteristic `2` (`1 ≤ j ≤ q / 2`), descended from `TauCeti.GL2Cuspidal θ_j hθ_j` where
`θ_j = pslEllipticChar F E hη₀ j`. -/
noncomputable def pslEvenPsiMinus (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) : FDRep ℂ PSL(2, F) :=
  pslDescendGL2
    (TauCeti.GL2Cuspidal (pslEllipticChar F E hη₀ j)
      (pslEllipticChar_comp_powMonoidHom_ne_of_char_two F E hchar hη₀ hj1 hj2))
    (scalar_character_GL2Cuspidal_pslEllipticChar F E hη₀ j
      (pslEllipticChar_comp_powMonoidHom_ne_of_char_two F E hchar hη₀ hj1 hj2))

/-- Unfolding lemma for `pslEvenPsiMinus`. -/
theorem pslEvenPsiMinus_def (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) :
    pslEvenPsiMinus F E hchar hη₀ j hj1 hj2 =
      pslDescendGL2 (TauCeti.GL2Cuspidal (pslEllipticChar F E hη₀ j)
          (pslEllipticChar_comp_powMonoidHom_ne_of_char_two F E hchar hη₀ hj1 hj2))
        (scalar_character_GL2Cuspidal_pslEllipticChar F E hη₀ j
          (pslEllipticChar_comp_powMonoidHom_ne_of_char_two F E hchar hη₀ hj1 hj2)) := (rfl)

/-- `pslEvenPsiMinus F E hchar hη₀ j hj1 hj2` has complex dimension `q - 1 = Fintype.card F - 1`. -/
@[simp]
theorem finrank_pslEvenPsiMinus (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) :
    Module.finrank ℂ (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2) = Fintype.card F - 1 := by
  rw [pslEvenPsiMinus_def, finrank_pslDescendGL2, TauCeti.finrank_GL2Cuspidal]

/-- In characteristic `2`, for `1 ≤ j ≤ q / 2`, `pslEvenPsiMinus F E hchar hη₀ j hj1 hj2` is a
simple object of `FDRep ℂ PSL(2, F)`. -/
theorem simple_pslEvenPsiMinus (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) : Simple (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2) := by
  have := TauCeti.simple_GL2Cuspidal (pslEllipticChar F E hη₀ j)
    (pslEllipticChar_comp_powMonoidHom_ne_of_char_two F E hchar hη₀ hj1 hj2)
  rw [pslEvenPsiMinus_def]; exact simple_pslDescendGL2_of_char_two hchar _ _

/-- In characteristic `2`, for `1 ≤ j ≤ q / 2`, the character of
`pslEvenPsiMinus F E hchar hη₀ j hj1 hj2` belongs to `TauCeti.irreducibleCharacters ℂ PSL(2, F)`. -/
theorem character_pslEvenPsiMinus_mem_irreducibleCharacters (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) :
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character ∈
      TauCeti.irreducibleCharacters ℂ PSL(2, F) := by
  have := simple_pslEvenPsiMinus F E hchar hη₀ j hj1 hj2
  exact FDRep.character_mem_irreducibleCharacters (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2)

end WithQuadExt

end RepresentationFamilies

/-! ### Section 4: Character Values on `pslRepI`, `pslRepN`, `pslRepS`, and `pslRepT` -/

section CharacterValues

private theorem Icc_sub_two_div_two_eq_div_two_sub_one (q : ℕ) :
    Finset.Icc 1 ((q - 2) / 2) = Finset.Icc 1 (q / 2 - 1) := by
  congr 1; omega

/-- Value of `ψ_1` at `pslRepI`: `1`. -/
theorem character_pslEvenPsiOne_pslRepI (F : Type) [CommRing F] :
    (pslEvenPsiOne F).character pslRepI = 1 := by simp

/-- Value of `ψ_1` at `pslRepN`: `1`. -/
theorem character_pslEvenPsiOne_pslRepN (F : Type) [CommRing F] :
    (pslEvenPsiOne F).character pslRepN = 1 := by simp

/-- Value of `ψ_1` at `pslRepS F E a`: `1`. -/
theorem character_pslEvenPsiOne_pslRepS (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (a : ℤ) :
    (pslEvenPsiOne F).character (pslRepS F E a) = 1 := by simp

/-- Value of `ψ_1` at `pslRepT F E b`: `1`. -/
theorem character_pslEvenPsiOne_pslRepT (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (b : ℤ) :
    (pslEvenPsiOne F).character (pslRepT F E b) = 1 := by simp

/-- Value of `ψ_q` at `pslRepI`: `q`. -/
theorem character_pslEvenPsiQ_pslRepI (F : Type) [Field F] [Fintype F] :
    (pslEvenPsiQ F).character pslRepI = (Fintype.card F : ℂ) := by
  rw [pslRepI_def, FDRep.char_one, finrank_pslEvenPsiQ]

/-- Value of `ψ_q` at `pslRepN`: `0`. -/
theorem character_pslEvenPsiQ_pslRepN (F : Type) [Field F] [Fintype F] :
    (pslEvenPsiQ F).character pslRepN = 0 := by
  rw [pslEvenPsiQ_def, character_pslDescendGL2_of_toPGL_eq_mk _ _ toPGL_pslRepN,
    TauCeti.character_GL2Steinberg_jordanGL 1 one_ne_zero]

section WithQuadExt

variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

private theorem splitGen_zpow_ne_neg_of_le {a : ℕ} (ha1 : 1 ≤ a)
    (ha2 : a ≤ Fintype.card F / 2 - 1) :
    (pslSplitGen F E) ^ (a : ℤ) ≠ (pslSplitGen F E) ^ (-(a : ℤ)) := by
  intro h
  have h1 : (pslSplitGen F E) ^ (2 * a) = 1 := by
    have hz : (pslSplitGen F E) ^ ((2 * a : ℕ) : ℤ) = 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, zpow_add]
      conv_lhs => rhs; rw [h, zpow_neg]
      exact mul_inv_cancel ((pslSplitGen F E) ^ (a : ℤ))
    exact_mod_cast hz
  have hle := Nat.le_of_dvd (by omega) ((orderOf_pslSplitGen F E) ▸ orderOf_dvd_of_pow_eq_one h1)
  omega

private theorem ellipticGen_zpow_notMem_range_of_le (hchar : ringChar F = 2) {b : ℕ}
    (hb1 : 1 ≤ b) (hb2 : b ≤ Fintype.card F / 2) :
    (((pslEllipticGen F E) ^ (b : ℤ) : Eˣ) : E) ∉ Set.range (algebraMap F E) :=
  pslEllipticGen_zpow_notMem_range_of_even F E (ringChar_eq_two_iff_even_card.mp hchar) fun hdvd =>
    by have := Int.le_of_dvd (by omega) hdvd; omega

/-- Value of `ψ_q` at `pslRepS F E a` whenever `σ ^ a ≠ σ ^ (-a)`: `1`. -/
theorem character_pslEvenPsiQ_pslRepS_of_ne {a : ℤ}
    (ha : (pslSplitGen F E) ^ a ≠ (pslSplitGen F E) ^ (-a)) :
    (pslEvenPsiQ F).character (pslRepS F E a) = 1 := by
  rw [pslEvenPsiQ_def, character_pslDescendGL2_of_toPGL_eq_mk _ _ (toPGL_pslRepS F E a),
    TauCeti.character_GL2Steinberg_diagGL ha]

/-- Value of `ψ_q` at `pslRepS F E a` for `1 ≤ a ≤ q / 2 - 1`: `1`. -/
theorem character_pslEvenPsiQ_pslRepS {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ Fintype.card F / 2 - 1) :
    (pslEvenPsiQ F).character (pslRepS F E a) = 1 :=
  character_pslEvenPsiQ_pslRepS_of_ne F E (splitGen_zpow_ne_neg_of_le F E ha1 ha2)

/-- Value of `ψ_q` at `pslRepT F E b` whenever `τ₀ ^ b ∉ F`: `-1`. -/
theorem character_pslEvenPsiQ_pslRepT_of_notMem {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    (pslEvenPsiQ F).character (pslRepT F E b) = -1 := by
  rw [pslEvenPsiQ_def, pslRepT_def, character_pslDescendGL2_mk,
    character_eq_of_isConj _ (isConj_toGL_slRepT_gl2NonSplitTorusHom F E hb),
    TauCeti.character_GL2Steinberg_gl2NonSplitTorusHom hb]

/-- Value of `ψ_q` at `pslRepT F E b` in characteristic `2` for `1 ≤ b ≤ q / 2`: `-1`. -/
theorem character_pslEvenPsiQ_pslRepT (hchar : ringChar F = 2) {b : ℕ} (hb1 : 1 ≤ b)
    (hb2 : b ≤ Fintype.card F / 2) : (pslEvenPsiQ F).character (pslRepT F E b) = -1 :=
  character_pslEvenPsiQ_pslRepT_of_notMem F E
    (ellipticGen_zpow_notMem_range_of_le F E hchar hb1 hb2)

/-- Value of `ψ_{q+1}^{(k)}` at `pslRepI`: `q + 1`. -/
theorem character_pslEvenPsiPlus_pslRepI {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (k : ℕ) : (pslEvenPsiPlus F E hε k).character pslRepI = (Fintype.card F : ℂ) + 1 := by
  rw [pslRepI_def, FDRep.char_one, finrank_pslEvenPsiPlus, Nat.cast_add, Nat.cast_one]

/-- Value of `ψ_{q+1}^{(k)}` at `pslRepN`: `1`. -/
theorem character_pslEvenPsiPlus_pslRepN {ε : ℂ} (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (k : ℕ) : (pslEvenPsiPlus F E hε k).character pslRepN = 1 := by
  rw [pslEvenPsiPlus_def, character_pslDescendGL2_of_toPGL_eq_mk _ _ toPGL_pslRepN,
    TauCeti.character_GL2PrincipalSeries_jordanGL _ _ 1 one_ne_zero, map_one, map_one,
    Units.val_one, one_mul]

/-- Value of `ψ_{q+1}^{(k)}` at `pslRepS F E a` (`a : ℤ`, `σ ^ a ≠ σ ^ (-a)`) in characteristic
`2`: `(ε ^ k) ^ a + (ε ^ k) ^ (-a)`. -/
theorem character_pslEvenPsiPlus_pslRepS_zpow (hchar : ringChar F = 2) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (k : ℕ) {a : ℤ}
    (ha : (pslSplitGen F E) ^ a ≠ (pslSplitGen F E) ^ (-a)) :
    (pslEvenPsiPlus F E hε k).character (pslRepS F E a) = (ε ^ k) ^ a + (ε ^ k) ^ (-a) := by
  set α := pslSplitChar F E hε ((Fintype.card F / 2) * k)
  rw [pslEvenPsiPlus_def, character_pslDescendGL2_of_toPGL_eq_mk _ _ (toPGL_pslRepS F E a),
    TauCeti.character_GL2PrincipalSeries_diagGL α α⁻¹ ha]
  have hsq := coe_pslSplitChar_half_sq_of_char_two F E hchar hε k
  have hterm (z : ℤ) :
      (α ((pslSplitGen F E) ^ z) : ℂ) * (α⁻¹ ((pslSplitGen F E) ^ (-z)) : ℂ) = (ε ^ k) ^ z := by
    rw [MonoidHom.inv_apply, zpow_neg, map_inv, inv_inv, map_zpow, Units.val_zpow_eq_zpow_val,
      ← mul_zpow, ← sq, hsq]
  have hterm2 := hterm (-a); rw [neg_neg] at hterm2
  rw [hterm a, hterm2]

/-- Value of `ψ_{q+1}^{(k)}` at `pslRepS F E a` in characteristic `2` for `1 ≤ a ≤ q / 2 - 1`:
`(ε ^ k) ^ a + ((ε ^ k) ^ a)⁻¹`. -/
theorem character_pslEvenPsiPlus_pslRepS (hchar : ringChar F = 2) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (k : ℕ) {a : ℕ} (ha1 : 1 ≤ a)
    (ha2 : a ≤ Fintype.card F / 2 - 1) :
    (pslEvenPsiPlus F E hε k).character (pslRepS F E a) = (ε ^ k) ^ a + ((ε ^ k) ^ a)⁻¹ := by
  rw [character_pslEvenPsiPlus_pslRepS_zpow F E hchar hε k
    (splitGen_zpow_ne_neg_of_le F E ha1 ha2), zpow_neg, zpow_natCast]

/-- Product-exponent form of `character_pslEvenPsiPlus_pslRepS`: `ε ^ (a * k) + (ε ^ (a * k))⁻¹`. -/
theorem character_pslEvenPsiPlus_pslRepS_mul (hchar : ringChar F = 2) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (k : ℕ) {a : ℕ} (ha1 : 1 ≤ a)
    (ha2 : a ≤ Fintype.card F / 2 - 1) :
    (pslEvenPsiPlus F E hε k).character (pslRepS F E a) = ε ^ (a * k) + (ε ^ (a * k))⁻¹ := by
  rw [character_pslEvenPsiPlus_pslRepS F E hchar hε k ha1 ha2, ← pow_mul, mul_comm k a]

/-- Value of `ψ_{q+1}^{(k)}` at `pslRepT F E b` whenever `τ₀ ^ b ∉ F`: `0`. -/
theorem character_pslEvenPsiPlus_pslRepT_of_notMem {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (k : ℕ) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    (pslEvenPsiPlus F E hε k).character (pslRepT F E b) = 0 := by
  rw [pslEvenPsiPlus_def, pslRepT_def, character_pslDescendGL2_mk,
    character_eq_of_isConj _ (isConj_toGL_slRepT_gl2NonSplitTorusHom F E hb),
    TauCeti.character_GL2PrincipalSeries_gl2NonSplitTorusHom _ _ hb]

/-- Value of `ψ_{q+1}^{(k)}` at `pslRepT F E b` in characteristic `2` for `1 ≤ b ≤ q / 2`: `0`. -/
theorem character_pslEvenPsiPlus_pslRepT (hchar : ringChar F = 2) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (k : ℕ) {b : ℕ} (hb1 : 1 ≤ b)
    (hb2 : b ≤ Fintype.card F / 2) : (pslEvenPsiPlus F E hε k).character (pslRepT F E b) = 0 :=
  character_pslEvenPsiPlus_pslRepT_of_notMem F E hε k
    (ellipticGen_zpow_notMem_range_of_le F E hchar hb1 hb2)

/-- Value of `ψ_{q-1}^{(j)}` at `pslRepI`: `q - 1`. -/
theorem character_pslEvenPsiMinus_pslRepI (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) :
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character pslRepI = (Fintype.card F : ℂ) - 1 := by
  rw [pslRepI_def, FDRep.char_one, finrank_pslEvenPsiMinus, Nat.cast_sub Fintype.card_pos,
    Nat.cast_one]

/-- Value of `ψ_{q-1}^{(j)}` at `pslRepN`: `-1`. -/
theorem character_pslEvenPsiMinus_pslRepN (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) :
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character pslRepN = -1 := by
  have hψ := (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F).ne_one
  rw [pslEvenPsiMinus_def, character_pslDescendGL2_of_toPGL_eq_mk _ _ toPGL_pslRepN,
    TauCeti.character_GL2Cuspidal,
    TauCeti.GL2CuspidalVirtualCharacter_apply_jordanGL _ hψ 1 one_ne_zero,
    pslEllipticChar_unitsMap_algebraMap, Units.val_one]

/-- Value of `ψ_{q-1}^{(j)}` at `pslRepS F E a` whenever `σ ^ a ≠ σ ^ (-a)`: `0`. -/
theorem character_pslEvenPsiMinus_pslRepS_of_ne (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) {a : ℤ} (ha : (pslSplitGen F E) ^ a ≠ (pslSplitGen F E) ^ (-a)) :
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepS F E a) = 0 := by
  rw [pslEvenPsiMinus_def, character_pslDescendGL2_of_toPGL_eq_mk _ _ (toPGL_pslRepS F E a),
    TauCeti.character_GL2Cuspidal,
    TauCeti.GL2CuspidalVirtualCharacter_apply_diagGL _ _ (by simpa using ha)]

/-- Value of `ψ_{q-1}^{(j)}` at `pslRepS F E a` for `1 ≤ a ≤ q / 2 - 1`: `0`. -/
theorem character_pslEvenPsiMinus_pslRepS (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ Fintype.card F / 2 - 1) :
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepS F E a) = 0 :=
  character_pslEvenPsiMinus_pslRepS_of_ne F E hchar hη₀ j hj1 hj2
    (splitGen_zpow_ne_neg_of_le F E ha1 ha2)

/-- Value of `ψ_{q-1}^{(j)}` at `pslRepT F E b` (`b : ℤ`, `τ₀ ^ b ∉ F`) in characteristic `2`:
`-((η₀ ^ j) ^ b + (η₀ ^ j) ^ (-b))`. -/
theorem character_pslEvenPsiMinus_pslRepT_zpow (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) {b : ℤ}
    (hb : (((pslEllipticGen F E) ^ b : Eˣ) : E) ∉ Set.range (algebraMap F E)) :
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) =
      -((η₀ ^ j) ^ b + (η₀ ^ j) ^ (-b)) := by
  have hpow : ((pslEllipticGen F E) ^ b) ^ Fintype.card F = (pslEllipticGen F E) ^ (-b) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm b, zpow_mul, zpow_natCast,
      pslEllipticGen_pow_card, inv_zpow, zpow_neg]
  rw [pslEvenPsiMinus_def, pslRepT_def, character_pslDescendGL2_mk,
    character_eq_of_isConj _ (isConj_toGL_slRepT_gl2NonSplitTorusHom F E hb),
    TauCeti.character_GL2Cuspidal,
    TauCeti.GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom _ _ hb, hpow,
    coe_pslEllipticChar_pslEllipticGen_zpow_of_char_two F E hchar hη₀ j b,
    coe_pslEllipticChar_pslEllipticGen_zpow_of_char_two F E hchar hη₀ j (-b)]

/-- Value of `ψ_{q-1}^{(j)}` at `pslRepT F E b` in characteristic `2` for `1 ≤ b ≤ q / 2`:
`-((η₀ ^ j) ^ b + ((η₀ ^ j) ^ b)⁻¹)`. -/
theorem character_pslEvenPsiMinus_pslRepT (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) {b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ Fintype.card F / 2) :
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) =
      -((η₀ ^ j) ^ b + ((η₀ ^ j) ^ b)⁻¹) := by
  rw [character_pslEvenPsiMinus_pslRepT_zpow F E hchar hη₀ j hj1 hj2
    (ellipticGen_zpow_notMem_range_of_le F E hchar hb1 hb2), zpow_neg, zpow_natCast]

/-- Product-exponent form of `character_pslEvenPsiMinus_pslRepT`:
`-(η₀ ^ (b * j) + (η₀ ^ (b * j))⁻¹)`. -/
theorem character_pslEvenPsiMinus_pslRepT_mul (hchar : ringChar F = 2) {η₀ : ℂ}
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ Fintype.card F / 2) {b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ Fintype.card F / 2) :
    (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character (pslRepT F E b) =
      -(η₀ ^ (b * j) + (η₀ ^ (b * j))⁻¹) := by
  rw [character_pslEvenPsiMinus_pslRepT F E hchar hη₀ j hj1 hj2 hb1 hb2, ← pow_mul, mul_comm j b]

end WithQuadExt

end CharacterValues

/-! ### Section 5: Classification and Faithfulness of $\mathrm{Irr}(\mathrm{PSL}_2(q))$ -/

section Classification

/-- Parameter space indexing the `q + 1` irreducible complex characters of `PSL(2, F)` in
characteristic `2`: `ψ_1`, `ψ_q`, `ψ_{q+1}^{(k)}` (`1 ≤ k ≤ q / 2 - 1`), and `ψ_{q-1}^{(j)}`
(`1 ≤ j ≤ q / 2`). -/
abbrev PSL2EvenCharParam (q : ℕ) :=
  Unit ⊕ Unit ⊕ ↥(Finset.Icc 1 (q / 2 - 1)) ⊕ ↥(Finset.Icc 1 (q / 2))

/-- For even `q ≥ 2`, the parameter space `PSL2EvenCharParam q` has cardinality `q + 1`. -/
theorem fintypeCard_psl2EvenCharParam {q : ℕ} (hq_even : Even q) (hq : 2 ≤ q) :
    Fintype.card (PSL2EvenCharParam q) = q + 1 := by
  obtain ⟨m, rfl⟩ := hq_even
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unique,
    Fintype.card_coe, Fintype.card_coe, Nat.card_Icc, Nat.card_Icc]
  omega

private theorem eq_or_eq_inv_of_add_inv_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : z + z⁻¹ = w + w⁻¹) : z = w ∨ z = w⁻¹ := by
  have hmul : (z - w) * (z * w - 1) = 0 := by
    have h1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have h2 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
    linear_combination z * w * h - w * h1 + z * h2
  rcases mul_eq_zero.mp hmul with hzw | hzw1
  · exact Or.inl (sub_eq_zero.mp hzw)
  · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp hzw1))

private theorem eq_of_pow_add_inv_eq_of_isPrimitiveRoot {ζ : ℂ} {N m₁ m₂ : ℕ}
    (hζ : IsPrimitiveRoot ζ N) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hsum : m₁ + m₂ < N)
    (heq : ζ ^ m₁ + (ζ ^ m₁)⁻¹ = ζ ^ m₂ + (ζ ^ m₂)⁻¹) : m₁ = m₂ := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hsub_eq {a b : ℕ} (hlt : a < b) (hbN : b < N) (hab : ζ ^ a = ζ ^ b) : False := by
    have hpow : ζ ^ (b - a) = 1 := by
      calc
        ζ ^ (b - a) = ζ ^ (b - a) * (ζ ^ a * (ζ ^ a)⁻¹) := by
          rw [mul_inv_cancel₀ (pow_ne_zero a hζ0), mul_one]
        _ = ζ ^ b * (ζ ^ a)⁻¹ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
        _ = 1 := by rw [← hab, mul_inv_cancel₀ (pow_ne_zero a hζ0)]
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega) hpow
  rcases eq_or_eq_inv_of_add_inv_eq (pow_ne_zero m₁ hζ0) (pow_ne_zero m₂ hζ0) heq with h | h
  · rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact (hsub_eq hlt (by omega) h).elim
    · rfl
    · exact (hsub_eq hgt (by omega) h.symm).elim
  · exfalso
    have hpow : ζ ^ (m₁ + m₂) = 1 := by
      rw [pow_add, h, inv_mul_cancel₀ (pow_ne_zero m₂ hζ0)]
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) hsum hpow

private theorem norm_pow_add_inv_le_two {ζ : ℂ} {N : ℕ} (hN : 0 < N) (hζ : ζ ^ N = 1) (m : ℕ) :
    ‖ζ ^ m + (ζ ^ m)⁻¹‖ ≤ 2 := by
  have h1 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ hN.ne'
  calc
    ‖ζ ^ m + (ζ ^ m)⁻¹‖ ≤ ‖ζ ^ m‖ + ‖(ζ ^ m)⁻¹‖ := norm_add_le _ _
    _ = 1 + 1 := by rw [norm_pow, norm_inv, norm_pow, h1, one_pow, inv_one]
    _ = 2 := by norm_num

section WithQuadExt

variable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

/-- Bundled `FDRep ℂ PSL(2, F)` representation attached to each parameter in
`PSL2EvenCharParam (Fintype.card F)`. -/
noncomputable def pslEvenRepOfParam (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    PSL2EvenCharParam (Fintype.card F) → FDRep ℂ PSL(2, F)
  | .inl _ => pslEvenPsiOne F
  | .inr (.inl _) => pslEvenPsiQ F
  | .inr (.inr (.inl k)) => pslEvenPsiPlus F E hε k.1
  | .inr (.inr (.inr j)) =>
      pslEvenPsiMinus F E hchar hη₀ j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2

/-- Complex character attached to each parameter in `PSL2EvenCharParam (Fintype.card F)`. -/
noncomputable def pslEvenCharOfParam (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (p : PSL2EvenCharParam (Fintype.card F)) : PSL(2, F) → ℂ :=
  (pslEvenRepOfParam F E hchar hε hη₀ p).character

/-- `pslEvenCharOfParam` maps `.inl _` to the constant-`1` character. -/
@[simp, grind =]
theorem pslEvenCharOfParam_inl (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (u : Unit) :
    pslEvenCharOfParam F E hchar hε hη₀ (.inl u) = 1 :=
  character_pslEvenPsiOne F

/-- `pslEvenCharOfParam` maps `.inr (.inl _)` to `(pslEvenPsiQ F).character`. -/
@[simp, grind =]
theorem pslEvenCharOfParam_inr_inl (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) (u : Unit) :
    pslEvenCharOfParam F E hchar hε hη₀ (.inr (.inl u)) = (pslEvenPsiQ F).character :=
  (rfl)

/-- `pslEvenCharOfParam` maps `.inr (.inr (.inl k))` to `(pslEvenPsiPlus F E hε k.1).character`. -/
@[simp, grind =]
theorem pslEvenCharOfParam_inr_inr_inl (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (k : Finset.Icc 1 (Fintype.card F / 2 - 1)) :
    pslEvenCharOfParam F E hchar hε hη₀ (.inr (.inr (.inl k))) =
      (pslEvenPsiPlus F E hε k.1).character :=
  (rfl)

/-- `pslEvenCharOfParam` maps `.inr (.inr (.inr j))` to the corresponding cuspidal character. -/
@[simp, grind =]
theorem pslEvenCharOfParam_inr_inr_inr (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (j : Finset.Icc 1 (Fintype.card F / 2)) :
    pslEvenCharOfParam F E hchar hε hη₀ (.inr (.inr (.inr j))) =
      (pslEvenPsiMinus F E hchar hη₀ j.1 (Finset.mem_Icc.mp j.2).1
        (Finset.mem_Icc.mp j.2).2).character :=
  (rfl)

/-- Every representation in `pslEvenRepOfParam` is simple. -/
theorem simple_pslEvenRepOfParam (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (p : PSL2EvenCharParam (Fintype.card F)) :
    Simple (pslEvenRepOfParam F E hchar hε hη₀ p) := by
  rcases p with _ | _ | k | j
  · exact simple_pslEvenPsiOne F
  · exact simple_pslEvenPsiQ F hchar
  · exact simple_pslEvenPsiPlus F E hchar hε (Finset.mem_Icc.mp k.2).1 (Finset.mem_Icc.mp k.2).2
  · exact simple_pslEvenPsiMinus F E hchar hη₀ j.1 (Finset.mem_Icc.mp j.2).1
      (Finset.mem_Icc.mp j.2).2

/-- Every character in `pslEvenCharOfParam` is an irreducible character of `PSL(2, F)`. -/
theorem pslEvenCharOfParam_mem_irreducibleCharacters (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (p : PSL2EvenCharParam (Fintype.card F)) :
    pslEvenCharOfParam F E hchar hε hη₀ p ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) := by
  have := simple_pslEvenRepOfParam F E hchar hε hη₀ p
  exact FDRep.character_mem_irreducibleCharacters (pslEvenRepOfParam F E hchar hε hη₀ p)

/-- Distinct parameters in `PSL2EvenCharParam (Fintype.card F)` give distinct complex characters
for every finite field `F` of characteristic `2` (including `#F = 2` as well as `#F ≥ 4`). -/
theorem pslEvenCharOfParam_injective (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    Function.Injective (pslEvenCharOfParam F E hchar hε hη₀) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp hchar
  have h1q : (1 : PSL(2, F) → ℂ) ≠ (pslEvenPsiQ F).character := fun h => by
    have hI := congrFun h pslRepI; rw [Pi.one_apply, character_pslEvenPsiQ_pslRepI] at hI
    have : Fintype.card F = 1 := by exact_mod_cast hI.symm
    omega
  have h1p (k : ℕ) : (1 : PSL(2, F) → ℂ) ≠ (pslEvenPsiPlus F E hε k).character := fun h => by
    have hI := congrFun h pslRepI; rw [Pi.one_apply, character_pslEvenPsiPlus_pslRepI] at hI
    exact (Nat.cast_ne_zero.mpr (by omega)) (by linear_combination -hI : (Fintype.card F : ℂ) = 0)
  have h1m (j : Finset.Icc 1 (Fintype.card F / 2)) :
      (1 : PSL(2, F) → ℂ) ≠ (pslEvenPsiMinus F E hchar hη₀ j.1
        (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2).character := fun h => by
    have hN := congrFun h pslRepN
    rw [Pi.one_apply, character_pslEvenPsiMinus_pslRepN] at hN; norm_num at hN
  have hqp (k : ℕ) : (pslEvenPsiQ F).character ≠ (pslEvenPsiPlus F E hε k).character := fun h => by
    have hI := congrFun h pslRepI
    rw [character_pslEvenPsiQ_pslRepI, character_pslEvenPsiPlus_pslRepI] at hI; norm_num at hI
  have hqm (j : Finset.Icc 1 (Fintype.card F / 2)) :
      (pslEvenPsiQ F).character ≠ (pslEvenPsiMinus F E hchar hη₀ j.1
        (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2).character := fun h => by
    have hI := congrFun h pslRepI
    rw [character_pslEvenPsiQ_pslRepI, character_pslEvenPsiMinus_pslRepI] at hI
    have h1 : (1 : ℂ) = 0 := by linear_combination hI
    norm_num at h1
  have hpm (k : ℕ) (j : Finset.Icc 1 (Fintype.card F / 2)) :
      (pslEvenPsiPlus F E hε k).character ≠ (pslEvenPsiMinus F E hchar hη₀ j.1
        (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2).character := fun h => by
    have hN := congrFun h pslRepN
    rw [character_pslEvenPsiPlus_pslRepN, character_pslEvenPsiMinus_pslRepN] at hN; norm_num at hN
  rintro (u₁ | u₁ | k₁ | j₁) (u₂ | u₂ | k₂ | j₂) h
  · rfl
  · exact (h1q (by simpa using h)).elim
  · exact (h1p k₂.1 (by simpa using h)).elim
  · exact (h1m j₂ (by simpa using h)).elim
  · exact (h1q (by simpa using h.symm)).elim
  · rfl
  · exact (hqp k₂.1 h).elim
  · exact (hqm j₂ h).elim
  · exact (h1p k₁.1 (by simpa using h.symm)).elim
  · exact (hqp k₁.1 h.symm).elim
  · congr 3; apply Subtype.ext
    have hk₁ := Finset.mem_Icc.mp k₁.2; have hk₂ := Finset.mem_Icc.mp k₂.2
    have hS := congrFun h (pslRepS F E (1 : ℕ))
    simp only [pslEvenCharOfParam_inr_inr_inl,
      character_pslEvenPsiPlus_pslRepS_mul F E hchar hε _ le_rfl (by omega), one_mul] at hS
    exact eq_of_pow_add_inv_eq_of_isPrimitiveRoot hε hk₁.1 hk₂.1 (by omega) hS
  · exact (hpm k₁.1 j₂ h).elim
  · exact (h1m j₁ (by simpa using h.symm)).elim
  · exact (hqm j₁ h.symm).elim
  · exact (hpm k₂.1 j₁ h.symm).elim
  · congr 3; apply Subtype.ext
    have hj₁ := Finset.mem_Icc.mp j₁.2; have hj₂ := Finset.mem_Icc.mp j₂.2
    have hT := congrFun h (pslRepT F E (1 : ℕ))
    simp only [pslEvenCharOfParam_inr_inr_inr,
      character_pslEvenPsiMinus_pslRepT_mul F E hchar hη₀ _ _ _ le_rfl (by omega), one_mul] at hT
    exact eq_of_pow_add_inv_eq_of_isPrimitiveRoot hη₀ hj₁.1 hj₂.1 (by omega) (neg_inj.mp hT)

/-- Bijection between `PSL2EvenCharParam (Fintype.card F)` and the subtype of irreducible complex
characters `↥(TauCeti.irreducibleCharacters ℂ PSL(2, F))` in characteristic `2`. -/
noncomputable def pslEvenIrreducibleCharactersEquiv (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    PSL2EvenCharParam (Fintype.card F) ≃ ↥(TauCeti.irreducibleCharacters ℂ PSL(2, F)) := by
  let _ : Invertible (Nat.card PSL(2, F) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let f : PSL2EvenCharParam (Fintype.card F) → ↥(TauCeti.irreducibleCharacters ℂ PSL(2, F)) :=
    fun p => ⟨pslEvenCharOfParam F E hchar hε hη₀ p,
      pslEvenCharOfParam_mem_irreducibleCharacters F E hchar hε hη₀ p⟩
  have hinj : Function.Injective f := fun _ _ hp =>
    pslEvenCharOfParam_injective F E hchar hε hη₀ (congrArg Subtype.val hp)
  have hcard : Nat.card ↥(TauCeti.irreducibleCharacters ℂ PSL(2, F)) ≤
      Nat.card (PSL2EvenCharParam (Fintype.card F)) := by
    rw [TauCeti.card_irreducibleCharacters, ← Nat.card_congr (pslConjClassEquivEven F E hchar),
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp hchar
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rw [fintypeCard_psl2EvenCharParam ⟨m, hm⟩ hq, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_unique, Fintype.card_coe, Fintype.card_coe,
      Nat.card_Icc, Nat.card_Icc]; omega
  exact Equiv.ofBijective f (hinj.bijective_of_nat_card_le hcard)

/-- Applying `pslEvenIrreducibleCharactersEquiv` returns `pslEvenCharOfParam`. -/
@[simp, grind =]
theorem coe_pslEvenIrreducibleCharactersEquiv_apply (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (p : PSL2EvenCharParam (Fintype.card F)) :
    (pslEvenIrreducibleCharactersEquiv F E hchar hε hη₀ p : PSL(2, F) → ℂ) =
      pslEvenCharOfParam F E hchar hε hη₀ p := by
  rw [pslEvenIrreducibleCharactersEquiv]; rfl

/-- Exhaustion of `TauCeti.irreducibleCharacters ℂ PSL(2, F)` as the range of
`pslEvenCharOfParam` in characteristic `2`. -/
theorem irreducibleCharacters_psl_of_char_two (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    TauCeti.irreducibleCharacters ℂ PSL(2, F) =
      Set.range (pslEvenCharOfParam F E hchar hε hη₀) := by
  ext χ; refine ⟨fun hχ => ?_, fun ⟨p, hp⟩ =>
    hp ▸ pslEvenCharOfParam_mem_irreducibleCharacters F E hchar hε hη₀ p⟩
  obtain ⟨p, hp⟩ := (pslEvenIrreducibleCharactersEquiv F E hchar hε hη₀).surjective ⟨χ, hχ⟩
  exact ⟨p, congrArg Subtype.val hp⟩

/-- Explicit four-family membership equivalence for `TauCeti.irreducibleCharacters ℂ PSL(2, F)` in
characteristic `2`. -/
theorem mem_irreducibleCharacters_psl_of_char_two_iff (hchar : ringChar F = 2) {ε η₀ : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1))
    (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) {χ : PSL(2, F) → ℂ} :
    χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) ↔
      χ = 1 ∨ χ = (pslEvenPsiQ F).character ∨
        (∃ k ∈ Finset.Icc 1 (Fintype.card F / 2 - 1),
          χ = (pslEvenPsiPlus F E hε k).character) ∨
        (∃ j, ∃ hj : j ∈ Finset.Icc 1 (Fintype.card F / 2),
          χ = (pslEvenPsiMinus F E hchar hη₀ j (Finset.mem_Icc.mp hj).1
            (Finset.mem_Icc.mp hj).2).character) := by
  rw [irreducibleCharacters_psl_of_char_two F E hchar hε hη₀, Set.mem_range]
  constructor
  · rintro ⟨u | u | k | j, rfl⟩
    · exact Or.inl (pslEvenCharOfParam_inl F E hchar hε hη₀ u)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨k.1, k.2, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j.1, j.2, rfl⟩))
  · rintro (rfl | rfl | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨.inl (), pslEvenCharOfParam_inl F E hchar hε hη₀ ()⟩
    · exact ⟨.inr (.inl ()), rfl⟩
    · exact ⟨.inr (.inr (.inl ⟨k, hk⟩)), rfl⟩
    · exact ⟨.inr (.inr (.inr ⟨j, hj⟩)), rfl⟩

private theorem isFaithfulCharacter_psl_of_char_two_of_ne (hchar : ringChar F = 2)
    {V : FDRep ℂ PSL(2, F)} (hN : V.character pslRepN ≠ V.character pslRepI)
    (hS : ∀ a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1),
      V.character (pslRepS F E a) ≠ V.character pslRepI)
    (hT : ∀ b ∈ Finset.Icc 1 (Fintype.card F / 2),
      V.character (pslRepT F E b) ≠ V.character pslRepI) :
    IsFaithfulCharacter V.character := by
  rw [isFaithfulCharacter_iff]
  intro g hg
  rw [← pslRepI_def] at hg
  obtain ⟨p, hp⟩ := (pslConjClassEquivEven F E hchar).surjective (ConjClasses.mk g)
  rcases p with _ | _ | a | b
  · have hc : IsConj (pslRepI : PSL(2, F)) g :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (by simpa using hp)
    rwa [pslRepI_def, isConj_one_iff_eq_one] at hc
  · have hc : IsConj g pslRepN := (ConjClasses.mk_eq_mk_iff_isConj.mp (by simpa using hp)).symm
    exact (hN ((character_eq_of_isConj V hc).symm.trans hg)).elim
  · have hc : IsConj g (pslRepS F E a.1) :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (by simpa using hp)).symm
    have ha : a.1 ∈ Finset.Icc 1 (Fintype.card F / 2 - 1) := by
      rw [← Icc_sub_two_div_two_eq_div_two_sub_one]; exact a.2
    exact (hS a.1 ha ((character_eq_of_isConj V hc).symm.trans hg)).elim
  · have hc : IsConj g (pslRepT F E b.1) :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (by simpa using hp)).symm
    exact (hT b.1 b.2 ((character_eq_of_isConj V hc).symm.trans hg)).elim

/-- In characteristic `2`, every principal-series character `(pslEvenPsiPlus F E hε k).character`
(`1 ≤ k ≤ q / 2 - 1`) is faithful. -/
theorem isFaithfulCharacter_pslEvenPsiPlus (hchar : ringChar F = 2) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (Fintype.card F - 1)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card F / 2 - 1) :
    IsFaithfulCharacter (pslEvenPsiPlus F E hε k).character := by
  obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp hchar
  have hq4 : 4 ≤ Fintype.card F := by omega
  refine isFaithfulCharacter_psl_of_char_two_of_ne F E hchar ?_ ?_ ?_
  · rw [character_pslEvenPsiPlus_pslRepN, character_pslEvenPsiPlus_pslRepI]
    intro heq
    exact (Nat.cast_ne_zero.mpr (by omega)) (by linear_combination -heq : (Fintype.card F : ℂ) = 0)
  · intro a ha heq
    rw [character_pslEvenPsiPlus_pslRepS_mul F E hchar hε k (Finset.mem_Icc.mp ha).1
      (Finset.mem_Icc.mp ha).2, character_pslEvenPsiPlus_pslRepI] at heq
    have hle := norm_pow_add_inv_le_two (by omega) hε.pow_eq_one (a * k)
    rw [heq, show (Fintype.card F : ℂ) + 1 = ((Fintype.card F + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast] at hle
    have hnat : Fintype.card F + 1 ≤ 2 := by exact_mod_cast hle
    omega
  · intro b hb heq
    rw [character_pslEvenPsiPlus_pslRepT F E hchar hε k (Finset.mem_Icc.mp hb).1
      (Finset.mem_Icc.mp hb).2, character_pslEvenPsiPlus_pslRepI] at heq
    have hadd : ((Fintype.card F + 1 : ℕ) : ℂ) = 0 := by push_cast; exact heq.symm
    exact Nat.succ_ne_zero (Fintype.card F) (Nat.cast_eq_zero.mp hadd)

/-- In characteristic `2` with `#F ≥ 4`, every cuspidal character
`(pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character` (`1 ≤ j ≤ q / 2`) is faithful. -/
theorem isFaithfulCharacter_pslEvenPsiMinus_of_four_le (hchar : ringChar F = 2)
    (hq4 : 4 ≤ Fintype.card F) {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1))
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ Fintype.card F / 2) :
    IsFaithfulCharacter (pslEvenPsiMinus F E hchar hη₀ j hj1 hj2).character := by
  refine isFaithfulCharacter_psl_of_char_two_of_ne F E hchar ?_ ?_ ?_
  · rw [character_pslEvenPsiMinus_pslRepN, character_pslEvenPsiMinus_pslRepI]
    intro heq
    exact (Nat.cast_ne_zero.mpr (by omega)) (by linear_combination -heq : (Fintype.card F : ℂ) = 0)
  · intro a ha heq
    rw [character_pslEvenPsiMinus_pslRepS F E hchar hη₀ j hj1 hj2 (Finset.mem_Icc.mp ha).1
      (Finset.mem_Icc.mp ha).2, character_pslEvenPsiMinus_pslRepI] at heq
    have : Fintype.card F = 1 := by
      have h1 : (Fintype.card F : ℂ) = 1 := by linear_combination -heq
      exact_mod_cast h1
    omega
  · intro b hb heq
    rw [character_pslEvenPsiMinus_pslRepT_mul F E hchar hη₀ j hj1 hj2 (Finset.mem_Icc.mp hb).1
      (Finset.mem_Icc.mp hb).2, character_pslEvenPsiMinus_pslRepI] at heq
    have hn : ‖-(η₀ ^ (b * j) + (η₀ ^ (b * j))⁻¹)‖ ≤ 2 := by
      rw [norm_neg]; exact norm_pow_add_inv_le_two (by omega) hη₀.pow_eq_one (b * j)
    rw [heq, show (Fintype.card F : ℂ) - 1 = ((Fintype.card F - 1 : ℕ) : ℂ) by
      rw [Nat.cast_sub (by omega), Nat.cast_one], Complex.norm_natCast] at hn
    have hnat : Fintype.card F - 1 ≤ 2 := by exact_mod_cast hn
    omega

/-- At `#F = 2` (`PSL(2, 2) ≅ S₃`), the `1`-dimensional cuspidal character `ψ_{q-1}^{(1)}` is the
sign character and is not faithful, taking value `1 = ψ_{q-1}^{(1)}(I)` on `pslRepT F E 1 ≠ 1`. -/
theorem not_isFaithfulCharacter_pslEvenPsiMinus_of_card_eq_two (hchar : ringChar F = 2)
    (hq2 : Fintype.card F = 2) {η₀ : ℂ} (hη₀ : IsPrimitiveRoot η₀ (Fintype.card F + 1)) :
    ¬ IsFaithfulCharacter
      (pslEvenPsiMinus F E hchar hη₀ 1 le_rfl (by omega)).character := by
  rw [isFaithfulCharacter_iff]
  push Not
  refine ⟨pslRepT F E (1 : ℕ), ?_, fun h1 =>
    not_isConj_pslRepI_pslRepT F E (b := (1 : ℤ))
      (by rw [pslRepI_def, ← h1]; simpa using IsConj.refl (pslRepT F E 1))⟩
  rw [character_pslEvenPsiMinus_pslRepT_mul F E hchar hη₀ 1 le_rfl (by omega) le_rfl (by omega),
    ← pslRepI_def, character_pslEvenPsiMinus_pslRepI, hq2, mul_one, pow_one]
  have hη3 : η₀ ^ 3 = 1 := by simpa [hq2] using hη₀.pow_eq_one
  have hne1 : η₀ ≠ 1 := hη₀.ne_one (by omega)
  have h0 : η₀ ≠ 0 := hη₀.ne_zero (by omega)
  have hfac : (η₀ - 1) * (η₀ ^ 2 + η₀ + 1) = 0 := by linear_combination hη3
  have hquad : η₀ ^ 2 + η₀ + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
  have hinv : η₀ * η₀⁻¹ = 1 := mul_inv_cancel₀ h0
  push_cast
  linear_combination -η₀⁻¹ * hquad + (η₀ + 1) * hinv

end WithQuadExt

/-- In characteristic `2`, the Steinberg character `(pslEvenPsiQ F).character` is faithful for
every finite field `F` (including `#F = 2`). -/
theorem isFaithfulCharacter_pslEvenPsiQ (F : Type) [Field F] [Fintype F] (hchar : ringChar F = 2) :
    IsFaithfulCharacter (pslEvenPsiQ F).character := by
  let E := QuadraticExt F
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine isFaithfulCharacter_psl_of_char_two_of_ne F E hchar ?_ ?_ ?_
  · rw [character_pslEvenPsiQ_pslRepN, character_pslEvenPsiQ_pslRepI]
    exact (Nat.cast_ne_zero.mpr (by omega)).symm
  · intro a ha heq
    rw [character_pslEvenPsiQ_pslRepS F E (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2,
      character_pslEvenPsiQ_pslRepI] at heq
    have : Fintype.card F = 1 := by exact_mod_cast heq.symm
    omega
  · intro b hb heq
    rw [character_pslEvenPsiQ_pslRepT F E hchar (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2,
      character_pslEvenPsiQ_pslRepI] at heq
    have hadd : ((Fintype.card F + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination -heq
    exact Nat.succ_ne_zero (Fintype.card F) (Nat.cast_eq_zero.mp hadd)

/-- For `#F ≥ 4` in characteristic `2`, an irreducible complex character `χ` of `PSL(2, F)` is
faithful if and only if `χ ≠ 1`. -/
theorem isFaithfulCharacter_iff_ne_one_of_char_two_of_four_le (F : Type) [Field F] [Fintype F]
    (hchar : ringChar F = 2) (hq4 : 4 ≤ Fintype.card F) {χ : PSL(2, F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) :
    IsFaithfulCharacter χ ↔ χ ≠ 1 := by
  let E := QuadraticExt F
  have hε := Complex.isPrimitiveRoot_exp (Fintype.card F - 1) (by omega)
  have hη₀ := Complex.isPrimitiveRoot_exp (Fintype.card F + 1) (by omega)
  have : Nontrivial PSL(2, F) :=
    ⟨⟨pslRepI, pslRepN, fun h => not_isConj_pslRepI_pslRepN (by rw [h])⟩⟩
  refine ⟨fun hf h1 => not_isFaithfulCharacter_one (h1 ▸ hf), fun hne => ?_⟩
  rcases (mem_irreducibleCharacters_psl_of_char_two_iff F E hchar hε hη₀).mp hχ with
    rfl | rfl | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · exact (hne rfl).elim
  · exact isFaithfulCharacter_pslEvenPsiQ F hchar
  · exact isFaithfulCharacter_pslEvenPsiPlus F E hchar hε
      (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  · exact isFaithfulCharacter_pslEvenPsiMinus_of_four_le F E hchar hq4 hη₀ j
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2

/-- At `#F = 2`, an irreducible complex character `χ` of `PSL(2, F)` is faithful if and only if
`χ = (pslEvenPsiQ F).character`. -/
theorem isFaithfulCharacter_iff_eq_pslEvenPsiQ_of_card_eq_two (F : Type) [Field F] [Fintype F]
    (hq2 : Fintype.card F = 2) {χ : PSL(2, F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) :
    IsFaithfulCharacter χ ↔ χ = (pslEvenPsiQ F).character := by
  have hchar : ringChar F = 2 := ringChar_eq_two_iff_even_card.mpr ⟨1, by omega⟩
  let E := QuadraticExt F
  have hε := Complex.isPrimitiveRoot_exp (Fintype.card F - 1) (by omega)
  have hη₀ := Complex.isPrimitiveRoot_exp (Fintype.card F + 1) (by omega)
  have : Nontrivial PSL(2, F) :=
    ⟨⟨pslRepI, pslRepN, fun h => not_isConj_pslRepI_pslRepN (by rw [h])⟩⟩
  refine ⟨fun hf => ?_, fun h => h ▸ isFaithfulCharacter_pslEvenPsiQ F hchar⟩
  rcases (mem_irreducibleCharacters_psl_of_char_two_iff F E hchar hε hη₀).mp hχ with
    rfl | rfl | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · exact (not_isFaithfulCharacter_one hf).elim
  · rfl
  · exfalso; have := Finset.mem_Icc.mp hk; omega
  · exfalso
    have hj' := Finset.mem_Icc.mp hj
    have hj1 : j = 1 := by omega
    subst hj1
    exact not_isFaithfulCharacter_pslEvenPsiMinus_of_card_eq_two F E hchar hq2 hη₀ hf

end Classification

/-! ### Section 6: Real Conjugacy Classes and Weighted Character-Pairing Expansion -/

section CharacterPairing

/-- `(pslRepI : PSL(2, F))⁻¹ = pslRepI`. -/
@[grind =]
theorem pslRepI_inv {F : Type*} [CommRing F] : (pslRepI : PSL(2, F))⁻¹ = pslRepI := by simp

/-- In characteristic `2`, `pslRepN` is an involution: `pslRepN⁻¹ = pslRepN`. -/
theorem pslRepN_inv_of_char_two {F : Type*} [Field F] (hchar : ringChar F = 2) :
    (pslRepN : PSL(2, F))⁻¹ = pslRepN := by
  have htwo : (2 : F) = 0 := by simpa using (ringChar.spec F 2).mpr (hchar ▸ dvd_rfl)
  refine inv_eq_of_mul_eq_one_right ?_
  rw [pslRepN_def, ← AddChar.map_add_eq_mul, show (1 : F) + 1 = 2 by ring, htwo,
    AddChar.map_zero_eq_one]

private theorem isConj_slDiag_inv_sl {F : Type*} [Field F] (u : Fˣ) :
    IsConj (slDiag u⁻¹) (slDiag u) := by
  let W : SL(2, F) := ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two_of]⟩
  refine isConj_iff.mpr ⟨W, ?_⟩
  have hWmul : W * slDiag u⁻¹ = slDiag u * W := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    have hsl1 : (slDiag u⁻¹ : Matrix (Fin 2) (Fin 2) F) =
        Matrix.of ![![((u⁻¹ : Fˣ) : F), 0], ![0, (u : F)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [coe_slDiag]
    have hsl2 : (slDiag u : Matrix (Fin 2) (Fin 2) F) =
        Matrix.of ![![(u : F), 0], ![0, ((u⁻¹ : Fˣ) : F)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [coe_slDiag]
    rw [hsl1, hsl2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  calc
    W * slDiag u⁻¹ * W⁻¹ = (slDiag u * W) * W⁻¹ := by rw [hWmul]
    _ = slDiag u := by rw [mul_assoc, mul_inv_cancel, mul_one]

/-- For every `a : ℤ`, `(pslRepS F E a)⁻¹` is conjugate to `pslRepS F E a` in `PSL(2, F)`. -/
theorem isConj_pslRepS_inv (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (a : ℤ) :
    IsConj (pslRepS F E a)⁻¹ (pslRepS F E a) := by
  have heq : (pslRepS F E a)⁻¹ = (slDiag ((pslSplitGen F E) ^ a)⁻¹ : PSL(2, F)) := by
    rw [pslRepS_def, map_inv, QuotientGroup.mk_inv]
  rw [heq, pslRepS_def]
  exact (QuotientGroup.mk' _).map_isConj (isConj_slDiag_inv_sl _)

/-- In characteristic `2`, `(pslRepT F E b)⁻¹` is conjugate to `pslRepT F E b` in `PSL(2, F)`. -/
theorem isConj_pslRepT_inv_of_char_two (F : Type) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F = 2) (b : ℤ) :
    IsConj (pslRepT F E b)⁻¹ (pslRepT F E b) := by
  have htwo : (2 : F) = 0 := by simpa using (ringChar.spec F 2).mpr (hchar ▸ dvd_rfl)
  have hdetP : (Matrix.of ![![(0 : F), 1], ![1, 0]]).det = 1 := by
    rw [Matrix.det_fin_two_of]; linear_combination -htwo
  let P : SL(2, F) := ⟨Matrix.of ![![(0 : F), 1], ![1, 0]], hdetP⟩
  set t := pslEllipticTrace F E b
  have hPinv : (P * slCompanion t * P⁻¹) * slCompanion t = 1 := by
    have hPsq : P * P = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    rw [inv_eq_of_mul_eq_one_right hPsq]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, coe_slCompanion_eq_of]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj_sl : IsConj (slCompanion t)⁻¹ (slCompanion t) :=
    isConj_iff.mpr ⟨P⁻¹, by rw [inv_eq_of_mul_eq_one_left hPinv, inv_inv]; group⟩
  have heq : (pslRepT F E b)⁻¹ = ((slCompanion t)⁻¹ : PSL(2, F)) := by
    rw [pslRepT_eq_slCompanion, ← QuotientGroup.mk_inv]
  rw [heq, pslRepT_eq_slCompanion]
  exact (QuotientGroup.mk' _).map_isConj hconj_sl

/-- In characteristic `2`, every element `g : PSL(2, F)` is conjugate to its inverse `g⁻¹`. -/
theorem isConj_inv_self_psl_of_char_two {F : Type} [Field F] [Finite F]
    (hchar : ringChar F = 2) (g : PSL(2, F)) :
    IsConj g⁻¹ g := by
  let _ : Fintype F := Fintype.ofFinite F
  let E := QuadraticExt F
  obtain ⟨p, hp⟩ := (pslConjClassEquivEven F E hchar).surjective (ConjClasses.mk g)
  have hrep : ∀ x : PSL(2, F), IsConj x g → IsConj x⁻¹ x → IsConj g⁻¹ g := by
    intro x hxg hxx
    obtain ⟨c, rfl⟩ := isConj_iff.mp hxg
    exact (isConj_iff.mpr ⟨c, by group⟩).symm.trans (hxx.trans (isConj_iff.mpr ⟨c, rfl⟩))
  rcases p with _ | _ | a | b
  · exact hrep pslRepI (ConjClasses.mk_eq_mk_iff_isConj.mp (by simpa using hp)) (by simp)
  · exact hrep pslRepN (ConjClasses.mk_eq_mk_iff_isConj.mp (by simpa using hp))
      (by rw [pslRepN_inv_of_char_two hchar])
  · exact hrep (pslRepS F E a.1) (ConjClasses.mk_eq_mk_iff_isConj.mp (by simpa using hp))
      (isConj_pslRepS_inv F E a.1)
  · exact hrep (pslRepT F E b.1) (ConjClasses.mk_eq_mk_iff_isConj.mp (by simpa using hp))
      (isConj_pslRepT_inv_of_char_two F E hchar b.1)

/-- Unnormalized class-weighted expansion of `∑ g : PSL(2, F), f g * ψ g⁻¹` for class-invariant
complex functions `f` and `ψ` in characteristic `2`. -/
theorem sum_mul_inv_psl_of_char_two_eq (F : Type) [Field F] [Fintype F] [Fintype PSL(2, F)]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hchar : ringChar F = 2) {f ψ : PSL(2, F) → ℂ}
    (hf : ∀ x y : PSL(2, F), IsConj x y → f x = f y)
    (hψ : ∀ x y : PSL(2, F), IsConj x y → ψ x = ψ y) :
    ∑ g : PSL(2, F), f g * ψ g⁻¹ =
      f pslRepI * ψ pslRepI +
        ((Fintype.card F : ℂ) ^ 2 - 1) * f pslRepN * ψ pslRepN +
        (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
          (∑ a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1),
            f (pslRepS F E a) * ψ (pslRepS F E a)) +
        (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
          (∑ b ∈ Finset.Icc 1 (Fintype.card F / 2),
            f (pslRepT F E b) * ψ (pslRepT F E b)) := by
  classical
  let _ : Fintype (ConjClasses PSL(2, F)) := Fintype.ofFinite _
  let Φ : TauCeti.ClassFunction ℂ PSL(2, F) :=
    ⟨fun g => f g * ψ g, TauCeti.ClassFunction.mem_iff.mpr fun g h => by
      have hc : IsConj (h * g * h⁻¹) g := (isConj_iff.mpr ⟨h, rfl⟩).symm
      rw [hf _ _ hc, hψ _ _ hc]⟩
  have hΦ (x : PSL(2, F)) : Φ.1 x = f x * ψ x := rfl
  have hinv_eq : (∑ g : PSL(2, F), f g * ψ g⁻¹) = ∑ g : PSL(2, F), Φ.1 g :=
    Finset.sum_congr rfl fun g _ => by
      rw [hΦ, hψ _ _ (isConj_inv_self_psl_of_char_two hchar g)]
  rw [hinv_eq, TauCeti.ClassFunction.sum_eq_sum_conjClasses Φ,
    ← Equiv.sum_comp (pslConjClassEquivEven F E hchar),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_unique]
  simp only [pslConjClassEquivEven_apply, pslConjClassOfEvenParam_inl,
    pslConjClassOfEvenParam_inr_inl, pslConjClassOfEvenParam_inr_inr_inl,
    pslConjClassOfEvenParam_inr_inr_inr, TauCeti.ClassFunction.toConjClasses_mk,
    Nat.card_coe_set_eq]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hI : (ConjClasses.mk (pslRepI : PSL(2, F))).carrier.ncard = 1 := by
    rw [pslRepI_def, show (ConjClasses.mk (1 : PSL(2, F))).carrier = {1} by
      ext x
      rw [Set.mem_singleton_iff, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_one_iff_eq_one, eq_comm],
      Set.ncard_singleton]
  have hN : ((ConjClasses.mk (pslRepN : PSL(2, F))).carrier.ncard : ℂ) =
      (Fintype.card F : ℂ) ^ 2 - 1 := by
    rw [ncard_carrier_pslRepN_of_char_two hchar, Nat.cast_sub hq2, Nat.cast_pow, Nat.cast_one]
  have hS : (∑ a : Finset.Icc 1 ((Fintype.card F - 2) / 2),
      ((ConjClasses.mk (pslRepS F E a.1)).carrier.ncard : ℂ) * Φ.1 (pslRepS F E a.1)) =
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
        ∑ a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1),
          f (pslRepS F E a) * ψ (pslRepS F E a) := by
    have hterm : ∀ a : Finset.Icc 1 ((Fintype.card F - 2) / 2),
        ((ConjClasses.mk (pslRepS F E a.1)).carrier.ncard : ℂ) =
          (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) := fun a => by
      have ha := Finset.mem_Icc.mp a.2
      have hne := splitGen_zpow_ne_neg_of_le F E ha.1 (by omega)
      rw [pslRepS_def, ncard_carrier_slDiag_of_char_two hchar (by rwa [ne_eq, zpow_neg] at hne)]
      push_cast; rfl
    simp_rw [hterm, hΦ, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_coe_sort (Finset.Icc 1 ((Fintype.card F - 2) / 2))
      (fun a : ℕ => f (pslRepS F E a) * ψ (pslRepS F E a)),
      Icc_sub_two_div_two_eq_div_two_sub_one]
  have hT : (∑ b : Finset.Icc 1 (Fintype.card F / 2),
      ((ConjClasses.mk (pslRepT F E b.1)).carrier.ncard : ℂ) * Φ.1 (pslRepT F E b.1)) =
      (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
        ∑ b ∈ Finset.Icc 1 (Fintype.card F / 2),
          f (pslRepT F E b) * ψ (pslRepT F E b) := by
    have hterm : ∀ b : Finset.Icc 1 (Fintype.card F / 2),
        ((ConjClasses.mk (pslRepT F E b.1)).carrier.ncard : ℂ) =
          (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) := fun b => by
      have hb := Finset.mem_Icc.mp b.2
      rw [ncard_carrier_pslRepT_of_char_two F E hchar
        (ellipticGen_zpow_notMem_range_of_le F E hchar hb.1 hb.2),
        Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    simp_rw [hterm, hΦ, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_coe_sort (Finset.Icc 1 (Fintype.card F / 2))
      (fun b : ℕ => f (pslRepT F E b) * ψ (pslRepT F E b))
  rw [hI, Nat.cast_one, one_mul, hN, hS, hT, hΦ, hΦ]
  ring

/-- Normalized character-pairing expansion in characteristic `2` over the conjugacy class
representatives `pslRepI`, `pslRepN`, `pslRepS F E a` (`1 ≤ a ≤ q / 2 - 1`), and `pslRepT F E b`
(`1 ≤ b ≤ q / 2`). -/
theorem characterPairing_psl_of_char_two_eq (F : Type) [Field F] [Fintype F] [Fintype PSL(2, F)]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hchar : ringChar F = 2) {f ψ : PSL(2, F) → ℂ}
    (hf : ∀ x y : PSL(2, F), IsConj x y → f x = f y)
    (hψ : ∀ x y : PSL(2, F), IsConj x y → ψ x = ψ y) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g : PSL(2, F), f g * ψ g⁻¹ =
      ((Fintype.card F : ℂ) ^ 3 - Fintype.card F)⁻¹ *
        (f pslRepI * ψ pslRepI +
          ((Fintype.card F : ℂ) ^ 2 - 1) * f pslRepN * ψ pslRepN +
          (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
            (∑ a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1),
              f (pslRepS F E a) * ψ (pslRepS F E a)) +
          (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
            (∑ b ∈ Finset.Icc 1 (Fintype.card F / 2),
              f (pslRepT F E b) * ψ (pslRepT F E b))) := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq3 : Fintype.card F ≤ Fintype.card F ^ 3 := by
    have : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ hq
    nlinarith
  rw [natCard_psl_of_char_two F hchar, Nat.cast_sub hq3, Nat.cast_pow,
    sum_mul_inv_psl_of_char_two_eq F E hchar hf hψ]

/-- Bundled `TauCeti.ClassFunction.characterPairing` version of
`characterPairing_psl_of_char_two_eq`. -/
theorem classFunction_characterPairing_psl_of_char_two_eq (F : Type) [Field F] [Fintype F]
    [Fintype PSL(2, F)] (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hchar : ringChar F = 2) (f ψ : TauCeti.ClassFunction ℂ PSL(2, F)) :
    TauCeti.ClassFunction.characterPairing f ψ =
      ((Fintype.card F : ℂ) ^ 3 - Fintype.card F)⁻¹ *
        (f.1 pslRepI * ψ.1 pslRepI +
          ((Fintype.card F : ℂ) ^ 2 - 1) * f.1 pslRepN * ψ.1 pslRepN +
          (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
            (∑ a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1),
              f.1 (pslRepS F E a) * ψ.1 (pslRepS F E a)) +
          (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
            (∑ b ∈ Finset.Icc 1 (Fintype.card F / 2),
              f.1 (pslRepT F E b) * ψ.1 (pslRepT F E b))) := by
  rw [TauCeti.ClassFunction.characterPairing_apply]
  exact characterPairing_psl_of_char_two_eq F E hchar
    (fun _ _ h => TauCeti.ClassFunction.eq_of_isConj f h)
    (fun _ _ h => TauCeti.ClassFunction.eq_of_isConj ψ h)

/-- Power-covering specialization of `characterPairing_psl_of_char_two_eq` for `(V.character) ^ n`
paired against any irreducible character `ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)`. -/
theorem characterPairing_pow_psl_of_char_two_eq (F : Type) [Field F] [Fintype F]
    [Fintype PSL(2, F)] (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hchar : ringChar F = 2) (V : FDRep ℂ PSL(2, F)) (n : ℕ) {ψ : PSL(2, F) → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) :
    (Nat.card PSL(2, F) : ℂ)⁻¹ * ∑ g : PSL(2, F), V.character g ^ n * ψ g⁻¹ =
      ((Fintype.card F : ℂ) ^ 3 - Fintype.card F)⁻¹ *
        (V.character pslRepI ^ n * ψ pslRepI +
          ((Fintype.card F : ℂ) ^ 2 - 1) * V.character pslRepN ^ n * ψ pslRepN +
          (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) *
            (∑ a ∈ Finset.Icc 1 (Fintype.card F / 2 - 1),
              V.character (pslRepS F E a) ^ n * ψ (pslRepS F E a)) +
          (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) *
            (∑ b ∈ Finset.Icc 1 (Fintype.card F / 2),
              V.character (pslRepT F E b) ^ n * ψ (pslRepT F E b))) :=
  characterPairing_psl_of_char_two_eq F E hchar (f := fun g => V.character g ^ n)
    (fun _ _ h => by rw [character_eq_of_isConj V h])
    (fun _ _ h => eq_of_isConj_of_mem_irreducibleCharacters hψ h)

end CharacterPairing

end Papers.arxiv_2402_10467
