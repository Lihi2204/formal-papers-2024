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

public import PaperLib.RepresentationTheory.Lie.RestrictedCentralExt
public import Papers.arxiv_2402_14249.Cohomology

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Restricted One-Dimensional Central Extensions of `h_m^λ` (`arXiv:2402.14249`)

Formalization of Section 5 of Evans--Fialowski--Yang (`arXiv:2402.14249`): explicit restricted
one-dimensional central extensions of `RestrictedHeisenberg p F m lam` parameterized by
`H^2_*(h_m^λ)` (Hochschild Theorem 3.3), the `(2m + 1)`-dimensional basis of extensions `H_i`
splitting as ordinary Lie algebra central extensions, the `(2m^2 - m - 1)`-dimensional basis of
extensions `H_{s,t}` not splitting as ordinary Lie algebra central extensions in both odd
characteristic (`p > 2`, where `\widetilde{e^{s,t}} = 0`) and characteristic `2` (where
`\widetilde{e^{s,t}}(g) = a_s a_t`), and the direct-sum decomposition for `m ≥ 2`, all proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_14249.HeisenbergCentralExt`,
  `Papers.arxiv_2402_14249.heisenbergCentralExt_bracket`,
  `Papers.arxiv_2402_14249.heisenbergCentralExt_pMap`,
  `Papers.arxiv_2402_14249.heisenbergCentralExt_classification`,
  `Papers.arxiv_2402_14249.heisenbergCentralExt_splits_ordinary_iff`,
  `Papers.arxiv_2402_14249.heisenbergCentralExt_splits_restricted_iff`,
  `Papers.arxiv_2402_14249.heisenbergCentralExt_mem_range_frobeniusToSecond_iff`,
  `Papers.arxiv_2402_14249.heisenbergCentralExt_realization`: general one-dimensional restricted
  central extensions of `h_m^λ` and Hochschild's Theorem 3.3 classification/splitting criteria.
* `Papers.arxiv_2402_14249.splitBasisRestrictedTwoCocycle`,
  `Papers.arxiv_2402_14249.SplitHeisenbergExt`,
  `Papers.arxiv_2402_14249.splitHeisenbergExt_bracket`,
  `Papers.arxiv_2402_14249.splitHeisenbergExt_pMap`,
  `Papers.arxiv_2402_14249.splitHeisenbergExt_pMap_eq_add_smul_centralGen`,
  `Papers.arxiv_2402_14249.splitHeisenbergExt_exists_lieSection`,
  `Papers.arxiv_2402_14249.splitHeisenbergExt_not_exists_restrictedSection`: explicit basis
  extensions `H_i` (`1 ≤ i ≤ 2m + 1`) splitting as ordinary but not restricted Lie extensions.
* `Papers.arxiv_2402_14249.NonSplitHeisenbergExt`,
  `Papers.arxiv_2402_14249.nonSplitHeisenbergExt_bracket`,
  `Papers.arxiv_2402_14249.nonSplitHeisenbergExt_bracket_eq_add_smul_centralGen`,
  `Papers.arxiv_2402_14249.nonSplitHeisenbergExt_pMap_of_two_lt`,
  `Papers.arxiv_2402_14249.eTilde_add_char_two`,
  `Papers.arxiv_2402_14249.nonSplitHeisenbergExt_pMap_char_two`,
  `Papers.arxiv_2402_14249.nonSplitHeisenbergExt_pMap_char_two_eq_add_smul_centralGen`:
  explicit extensions `H_{s,t}` for `p > 2` and `p = 2`.
* `Papers.arxiv_2402_14249.isCompl_range_heisenbergH2Section_frobeniusToSecond`,
  `Papers.arxiv_2402_14249.rangeHeisenbergH2SectionBasis`,
  `Papers.arxiv_2402_14249.finrank_range_heisenbergH2Section`,
  `Papers.arxiv_2402_14249.nonSplitSubspace_not_exists_lieSection`,
  `Papers.arxiv_2402_14249.nonSplitHeisenbergExt_not_exists_lieSection`,
  `Papers.arxiv_2402_14249.nonSplitHeisenbergExt_not_exists_restrictedSection`: direct-sum
  splitting of `H^2_*(h_m^λ)` into the `(2m^2 - m - 1)`-dimensional non-split extension space and
  the `(2m + 1)`-dimensional ordinary-split extension space for `m ≥ 2`.
-/

public section

namespace Papers.arxiv_2402_14249

open LieAlgebra.RestrictedCohomology

/-! ### Part 1: General Restricted One-Dimensional Central Extensions of `h_m^λ` -/

section GeneralExtensions

variable (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p]
  (m : ℕ) (lam : Module.Dual F (Heisenberg F m))

/-- The restricted one-dimensional central extension `h_m^λ ⊕_φ F c` associated to a restricted
`2`-cocycle `z = (φ, ω) ∈ Z^2_*(h_m^λ)` with `c^[p] = 0`. -/
abbrev HeisenbergCentralExt
    (z : RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam)) :=
  RestrictedCentralExt p F (RestrictedHeisenberg p F m lam) z

variable {p F m lam}

/-- Explicit bracket formula in `HeisenbergCentralExt p F m lam z` (paper Eq. `genonedimext`):
`[g, h]_G = [g, h]_{h_m^λ} + φ(g, h) c`. -/
theorem heisenbergCentralExt_bracket
    (z : RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam))
    (g h : RestrictedHeisenberg p F m lam) (r₁ r₂ : F) :
    ⁅(RestrictedCentralExt.ofProd g r₁ : HeisenbergCentralExt p F m lam z),
      (RestrictedCentralExt.ofProd h r₂ : HeisenbergCentralExt p F m lam z)⁆ =
      RestrictedCentralExt.ofProd ⁅g, h⁆ 0 +
        (eval₂ z.1.cochain g h) •
          RestrictedCentralExt.centralGen p F (RestrictedHeisenberg p F m lam) z := by
  ext <;> simp

/-- The central generator `c` is central in `HeisenbergCentralExt p F m lam z`. -/
theorem heisenbergCentralExt_bracket_centralGen
    (z : RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam))
    (u : HeisenbergCentralExt p F m lam z) :
    ⁅u, RestrictedCentralExt.centralGen p F (RestrictedHeisenberg p F m lam) z⁆ = 0 :=
  RestrictedCentralExt.lie_centralGen p F (RestrictedHeisenberg p F m lam) z u

/-- Explicit `[p]`-map formula in `HeisenbergCentralExt p F m lam z` (paper Eq. `genonedimext`):
`g^[p]_G = g^[p]_{h_m^λ} + ω(g) c`. -/
theorem heisenbergCentralExt_pMap
    (z : RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam))
    (g : RestrictedHeisenberg p F m lam) (r : F) :
    LieAlgebra.pMap p F (RestrictedCentralExt.ofProd g r : HeisenbergCentralExt p F m lam z) =
      RestrictedCentralExt.ofProd (LieAlgebra.pMap p F g) 0 +
        (z.1.map g) •
          RestrictedCentralExt.centralGen p F (RestrictedHeisenberg p F m lam) z := by
  ext <;> simp

/-- The `[p]`-map vanishes on the central generator `c` (`c^[p] = 0`). -/
theorem heisenbergCentralExt_pMap_centralGen
    (z : RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam)) :
    LieAlgebra.pMap p F
        (RestrictedCentralExt.centralGen p F (RestrictedHeisenberg p F m lam) z) = 0 :=
  RestrictedCentralExt.pMap_centralGen p F (RestrictedHeisenberg p F m lam) z

/-- **Hochschild's Theorem 3.3 for `h_m^λ`**: two restricted `2`-cocycles define the same class in
`H^2_*(h_m^λ)` iff their restricted one-dimensional central extensions are equivalent via a
restricted Lie algebra isomorphism of the form `(g, r) ↦ (g, r + ψ(g))`. -/
theorem heisenbergCentralExt_classification
    (z z' : RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam)) :
    restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam) z =
        restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam) z' ↔
      ∃ (ψ : ScalarOneCochain F (RestrictedHeisenberg p F m lam))
        (Φ : HeisenbergCentralExt p F m lam z' ≃ₗ⁅F⁆ HeisenbergCentralExt p F m lam z),
        Φ.toLieHom.IsRestricted p ∧
          ∀ (g : RestrictedHeisenberg p F m lam) (r : F),
            Φ (RestrictedCentralExt.ofProd g r) =
              RestrictedCentralExt.ofProd g
                (r + toDual F (RestrictedHeisenberg p F m lam) ψ g) :=
  restrictedSecondCohomologyMk_eq_iff_exists_sectionChange p F
    (RestrictedHeisenberg p F m lam) z z'

/-- Ordinary splitting criterion: `secondForget [z] = 0` iff `HeisenbergCentralExt p F m lam z`
splits as an ordinary Lie algebra central extension. -/
theorem heisenbergCentralExt_splits_ordinary_iff
    (z : RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam)) :
    secondForget p F (RestrictedHeisenberg p F m lam)
        (restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam) z) = 0 ↔
      ∃ s : RestrictedHeisenberg p F m lam →ₗ⁅F⁆ HeisenbergCentralExt p F m lam z,
        (RestrictedCentralExt.proj p F (RestrictedHeisenberg p F m lam) z).comp s =
          LieHom.id :=
  secondForget_mk_eq_zero_iff_exists_lieSection p F (RestrictedHeisenberg p F m lam) z

/-- Restricted splitting criterion: `[z] = 0` in `H^2_*(h_m^λ)` iff
`HeisenbergCentralExt p F m lam z` splits as a restricted Lie algebra central extension. -/
theorem heisenbergCentralExt_splits_restricted_iff
    (z : RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam)) :
    restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam) z = 0 ↔
      ∃ s : RestrictedHeisenberg p F m lam →ₗ⁅F⁆ HeisenbergCentralExt p F m lam z,
        s.IsRestricted p ∧
          (RestrictedCentralExt.proj p F (RestrictedHeisenberg p F m lam) z).comp s =
            LieHom.id :=
  restrictedSecondCohomologyMk_eq_zero_iff_exists_restrictedSection p F
    (RestrictedHeisenberg p F m lam) z

/-- A cohomology class `[z] ∈ H^2_*(h_m^λ)` lies in `range(frobeniusToSecond)` iff the
corresponding restricted one-dimensional central extension splits as an ordinary Lie algebra
extension. -/
theorem heisenbergCentralExt_mem_range_frobeniusToSecond_iff
    (z : RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam)) :
    restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam) z ∈
        LinearMap.range (frobeniusToSecond p F (RestrictedHeisenberg p F m lam)) ↔
      ∃ s : RestrictedHeisenberg p F m lam →ₗ⁅F⁆ HeisenbergCentralExt p F m lam z,
        (RestrictedCentralExt.proj p F (RestrictedHeisenberg p F m lam) z).comp s =
          LieHom.id :=
  mem_range_frobeniusToSecond_iff_exists_lieSection p F (RestrictedHeisenberg p F m lam) z

/-- Every abstract restricted one-dimensional central extension `0 → F → E → h_m^λ → 0` with
trivial `p`-map on the central ideal and an `F`-linear section is realized as
`HeisenbergCentralExt p F m lam z` for some restricted `2`-cocycle `z`. -/
theorem heisenbergCentralExt_realization
    {E : Type*} [LieRing E] [LieAlgebra F E] [LieAlgebra.Restricted p F E]
    (ι : F →ₗ[F] E) (hι_inj : Function.Injective ι)
    (π : E →ₗ⁅F⁆ RestrictedHeisenberg p F m lam)
    (hπ_cent : π.IsCentralExtension) (hπ_res : π.IsRestricted p)
    (hexact : LinearMap.range ι = π.ker.toSubmodule)
    (hι_pMap : ∀ r : F, LieAlgebra.pMap p F (ι r) = 0)
    (s : RestrictedHeisenberg p F m lam →ₗ[F] E)
    (hs : ∀ x : RestrictedHeisenberg p F m lam, π (s x) = x) :
    ∃ (z : RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam))
      (Φ : E ≃ₗ⁅F⁆ HeisenbergCentralExt p F m lam z),
      Φ.toLieHom.IsRestricted p ∧
        (RestrictedCentralExt.proj p F (RestrictedHeisenberg p F m lam) z).comp Φ.toLieHom = π ∧
        ∀ r : F,
          Φ (ι r) = RestrictedCentralExt.incl p F (RestrictedHeisenberg p F m lam) z r :=
  exists_restrictedTwoCocycle_of_centralExt p F (RestrictedHeisenberg p F m lam)
    ι hι_inj π hπ_cent hπ_res hexact hι_pMap s hs

end GeneralExtensions

/-! ### Part 2: Ordinary-Split Basis Extensions `H_i` (`1 ≤ i ≤ 2m + 1`) -/

section SplitExtensions

variable (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p]
  (m : ℕ) (lam : Module.Dual F (Heisenberg F m))

/-- The restricted `2`-cocycle `(0, ē^i)` corresponding to the `i`-th Frobenius dual basis element
on `RestrictedHeisenberg p F m lam`. -/
noncomputable def splitBasisRestrictedTwoCocycle (i : Fin (2 * m + 1)) :
    RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam) :=
  frobeniusToTwoCocycle p F (RestrictedHeisenberg p F m lam)
    (frobeniusDualBasis_heisenberg p F m lam i)

/-- Definitional expansion of `splitBasisRestrictedTwoCocycle`. -/
theorem splitBasisRestrictedTwoCocycle_def (i : Fin (2 * m + 1)) :
    splitBasisRestrictedTwoCocycle p F m lam i =
      frobeniusToTwoCocycle p F (RestrictedHeisenberg p F m lam)
        (frobeniusDualBasis_heisenberg p F m lam i) := (rfl)

@[simp]
theorem splitBasisRestrictedTwoCocycle_cochain (i : Fin (2 * m + 1)) :
    (splitBasisRestrictedTwoCocycle p F m lam i).1.cochain = 0 := by
  rw [splitBasisRestrictedTwoCocycle_def, coe_frobeniusToTwoCocycle,
    TwoCochain.ofFrobeniusHom_cochain]

@[simp]
theorem splitBasisRestrictedTwoCocycle_map (i : Fin (2 * m + 1))
    (g : RestrictedHeisenberg p F m lam) :
    (splitBasisRestrictedTwoCocycle p F m lam i).1.map g =
      (coordEquiv F m g.toHeisenberg i) ^ p := by
  rw [splitBasisRestrictedTwoCocycle_def, coe_frobeniusToTwoCocycle,
    TwoCochain.ofFrobeniusHom_map, frobeniusDualBasis_heisenberg_apply]

/-- The restricted one-dimensional central extension `H_i = h_m^λ ⊕ F c` determined by the
cohomology class of `(0, ē^i)` (`1 ≤ i ≤ 2m + 1`). -/
abbrev SplitHeisenbergExt (i : Fin (2 * m + 1)) :=
  HeisenbergCentralExt p F m lam (splitBasisRestrictedTwoCocycle p F m lam i)

variable {p F m lam}

/-- Explicit Lie bracket in `H_i`: `[g, h]_{H_i} = [g, h]_{h_m^λ}` (zero central cocycle). -/
theorem splitHeisenbergExt_bracket (i : Fin (2 * m + 1))
    (g h : RestrictedHeisenberg p F m lam) (r₁ r₂ : F) :
    ⁅(RestrictedCentralExt.ofProd g r₁ : SplitHeisenbergExt p F m lam i),
      (RestrictedCentralExt.ofProd h r₂ : SplitHeisenbergExt p F m lam i)⁆ =
      RestrictedCentralExt.ofProd ⁅g, h⁆ 0 := by
  ext <;> simp

/-- Explicit `[p]`-operator in `H_i`: `g^[p]_{H_i} = (g^[p]_{h_m^λ}, a_i^p)`. -/
theorem splitHeisenbergExt_pMap (i : Fin (2 * m + 1))
    (g : RestrictedHeisenberg p F m lam) (r : F) :
    LieAlgebra.pMap p F (RestrictedCentralExt.ofProd g r : SplitHeisenbergExt p F m lam i) =
      RestrictedCentralExt.ofProd (LieAlgebra.pMap p F g)
        ((coordEquiv F m g.toHeisenberg i) ^ p) := by
  ext <;> simp

/-- Explicit `[p]`-operator in `H_i` written as `g^[p]_{h_m^λ} + a_i^p c`. -/
theorem splitHeisenbergExt_pMap_eq_add_smul_centralGen (i : Fin (2 * m + 1))
    (g : RestrictedHeisenberg p F m lam) (r : F) :
    LieAlgebra.pMap p F (RestrictedCentralExt.ofProd g r : SplitHeisenbergExt p F m lam i) =
      RestrictedCentralExt.ofProd (LieAlgebra.pMap p F g) 0 +
        ((coordEquiv F m g.toHeisenberg i) ^ p) •
          RestrictedCentralExt.centralGen p F (RestrictedHeisenberg p F m lam)
            (splitBasisRestrictedTwoCocycle p F m lam i) := by
  ext <;> simp

/-- The central generator `c` of `H_i` is central and satisfies `c^[p] = 0`. -/
theorem splitHeisenbergExt_centralGen_props (i : Fin (2 * m + 1))
    (u : SplitHeisenbergExt p F m lam i) :
    ⁅u, RestrictedCentralExt.centralGen p F (RestrictedHeisenberg p F m lam)
          (splitBasisRestrictedTwoCocycle p F m lam i)⁆ = 0 ∧
      LieAlgebra.pMap p F
        (RestrictedCentralExt.centralGen p F (RestrictedHeisenberg p F m lam)
          (splitBasisRestrictedTwoCocycle p F m lam i)) = 0 :=
  ⟨RestrictedCentralExt.lie_centralGen _ _ _ _ u,
   RestrictedCentralExt.pMap_centralGen _ _ _ _⟩

/-- Every extension `H_i` splits as an ordinary Lie algebra central extension of `h_m^λ`. -/
theorem splitHeisenbergExt_exists_lieSection (i : Fin (2 * m + 1)) :
    ∃ s : RestrictedHeisenberg p F m lam →ₗ⁅F⁆ SplitHeisenbergExt p F m lam i,
      (RestrictedCentralExt.proj p F (RestrictedHeisenberg p F m lam)
        (splitBasisRestrictedTwoCocycle p F m lam i)).comp s = LieHom.id := by
  rw [← heisenbergCentralExt_mem_range_frobeniusToSecond_iff]
  exact ⟨frobeniusDualBasis_heisenberg p F m lam i, by
    rw [frobeniusToSecond_apply, splitBasisRestrictedTwoCocycle_def]⟩

/-- For `1 ≤ m` and nontrivial `F`, the extension `H_i` does not split as a restricted Lie algebra
central extension (its class `[(0, ē^i)]` in `H^2_*(h_m^λ)` is nonzero). -/
theorem splitHeisenbergExt_not_exists_restrictedSection [Nontrivial F] (hm : 1 ≤ m)
    (i : Fin (2 * m + 1)) :
    ¬ ∃ s : RestrictedHeisenberg p F m lam →ₗ⁅F⁆ SplitHeisenbergExt p F m lam i,
        s.IsRestricted p ∧
          (RestrictedCentralExt.proj p F (RestrictedHeisenberg p F m lam)
            (splitBasisRestrictedTwoCocycle p F m lam i)).comp s = LieHom.id := by
  rw [← heisenbergCentralExt_splits_restricted_iff]
  have hne : rangeFrobeniusToSecondBasis_heisenberg p F lam hm i ≠ 0 :=
    (rangeFrobeniusToSecondBasis_heisenberg p F lam hm).ne_zero i
  intro hzero
  apply hne
  apply Subtype.ext
  rw [rangeFrobeniusToSecondBasis_heisenberg_apply hm i, frobeniusToSecond_apply,
    ← splitBasisRestrictedTwoCocycle_def, ZeroMemClass.coe_zero]
  exact hzero

/-- The cohomology class of `splitBasisRestrictedTwoCocycle p F m lam i` equals the `i`-th element
of `rangeFrobeniusToSecondBasis_heisenberg p F lam hm` (the basis of the `(2m + 1)`-dimensional
ordinary-split subspace of `H^2_*(h_m^λ)`). -/
@[simp]
theorem splitBasisRestrictedTwoCocycle_mk (hm : 1 ≤ m) (i : Fin (2 * m + 1)) :
    restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam)
        (splitBasisRestrictedTwoCocycle p F m lam i) =
      (rangeFrobeniusToSecondBasis_heisenberg p F lam hm i :
        RestrictedSecondCohomology p F (RestrictedHeisenberg p F m lam)) := by
  rw [rangeFrobeniusToSecondBasis_heisenberg_apply hm i, frobeniusToSecond_apply,
    splitBasisRestrictedTwoCocycle_def]

end SplitExtensions

/-! ### Part 3: Explicit Formulas for Non-Split Extensions `H_{s,t}` (`p > 2` and `p = 2`) -/

section NonSplitExtensions

variable (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p]
  (m : ℕ) (lam : Module.Dual F (Heisenberg F m))

/-- The restricted one-dimensional central extension `H_{s,t} = h_m^λ ⊕ F c` determined by the
restricted `2`-cocycle `(e^{s,t}, \widetilde{e^{s,t}})` (`s, t : Fin (2 * m)`). -/
abbrev NonSplitHeisenbergExt (s t : Fin (2 * m)) :=
  HeisenbergCentralExt p F m lam (basisRestrictedTwoCocycle p F m lam s t)

variable {p F m lam}

/-- Explicit Lie bracket in `H_{s,t}` for any prime characteristic `p`:
`[g, h]_{H_{s,t}} = ([g, h]_{h_m^λ}, a_s b_t - a_t b_s)`. -/
theorem nonSplitHeisenbergExt_bracket (s t : Fin (2 * m))
    (g h : RestrictedHeisenberg p F m lam) (r₁ r₂ : F) :
    ⁅(RestrictedCentralExt.ofProd g r₁ : NonSplitHeisenbergExt p F m lam s t),
      (RestrictedCentralExt.ofProd h r₂ : NonSplitHeisenbergExt p F m lam s t)⁆ =
      RestrictedCentralExt.ofProd ⁅g, h⁆
        (coordEquiv F m g.toHeisenberg ⟨s.1, by omega⟩ *
            coordEquiv F m h.toHeisenberg ⟨t.1, by omega⟩ -
          coordEquiv F m g.toHeisenberg ⟨t.1, by omega⟩ *
            coordEquiv F m h.toHeisenberg ⟨s.1, by omega⟩) := by
  ext <;> simp

/-- Explicit Lie bracket in `H_{s,t}` written as `[g, h]_{h_m^λ} + (a_s b_t - a_t b_s) c`. -/
theorem nonSplitHeisenbergExt_bracket_eq_add_smul_centralGen (s t : Fin (2 * m))
    (g h : RestrictedHeisenberg p F m lam) (r₁ r₂ : F) :
    ⁅(RestrictedCentralExt.ofProd g r₁ : NonSplitHeisenbergExt p F m lam s t),
      (RestrictedCentralExt.ofProd h r₂ : NonSplitHeisenbergExt p F m lam s t)⁆ =
      RestrictedCentralExt.ofProd ⁅g, h⁆ 0 +
        (coordEquiv F m g.toHeisenberg ⟨s.1, by omega⟩ *
            coordEquiv F m h.toHeisenberg ⟨t.1, by omega⟩ -
          coordEquiv F m g.toHeisenberg ⟨t.1, by omega⟩ *
            coordEquiv F m h.toHeisenberg ⟨s.1, by omega⟩) •
          RestrictedCentralExt.centralGen p F (RestrictedHeisenberg p F m lam)
            (basisRestrictedTwoCocycle p F m lam s t) := by
  ext <;> simp

/-- **Case `p > 2`**: in odd prime characteristic, `\widetilde{e^{s,t}} = 0`, so the `[p]`-operator
in `H_{s,t}` is `g^[p]_{H_{s,t}} = g^[p]_{h_m^λ}` (zero central contribution). -/
theorem nonSplitHeisenbergExt_pMap_of_two_lt (hp : 2 < p) (s t : Fin (2 * m))
    (g : RestrictedHeisenberg p F m lam) (r : F) :
    LieAlgebra.pMap p F (RestrictedCentralExt.ofProd g r : NonSplitHeisenbergExt p F m lam s t) =
      RestrictedCentralExt.ofProd (LieAlgebra.pMap p F g) 0 := by
  ext <;> simp [eTilde_of_two_lt hp]

/-- The central generator `c` of `H_{s,t}` is central and satisfies `c^[p] = 0`. -/
theorem nonSplitHeisenbergExt_centralGen_props (s t : Fin (2 * m))
    (u : NonSplitHeisenbergExt p F m lam s t) :
    ⁅u, RestrictedCentralExt.centralGen p F (RestrictedHeisenberg p F m lam)
          (basisRestrictedTwoCocycle p F m lam s t)⁆ = 0 ∧
      LieAlgebra.pMap p F
        (RestrictedCentralExt.centralGen p F (RestrictedHeisenberg p F m lam)
          (basisRestrictedTwoCocycle p F m lam s t)) = 0 :=
  ⟨RestrictedCentralExt.lie_centralGen _ _ _ _ u,
   RestrictedCentralExt.pMap_centralGen _ _ _ _⟩

end NonSplitExtensions

section NonSplitExtensionsCharTwo

/-- **Case `p = 2` additivity relation**: in characteristic `2`, `\widetilde{e^{s,t}}` satisfies
`\widetilde{e^{s,t}}(g + h) = \widetilde{e^{s,t}}(g) + \widetilde{e^{s,t}}(h) +
(a_s b_t - a_t b_s)`. -/
theorem eTilde_add_char_two {F : Type*} [CommRing F] [CharP F 2] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (s t : Fin (2 * m))
    (g h : RestrictedHeisenberg 2 F m lam) :
    eTilde 2 F m lam s t (g + h) =
      eTilde 2 F m lam s t g + eTilde 2 F m lam s t h +
        (coordEquiv F m g.toHeisenberg ⟨s.1, by omega⟩ *
            coordEquiv F m h.toHeisenberg ⟨t.1, by omega⟩ -
          coordEquiv F m g.toHeisenberg ⟨t.1, by omega⟩ *
            coordEquiv F m h.toHeisenberg ⟨s.1, by omega⟩) := by
  simp only [eTilde_char_two, toHeisenberg_add, map_add, Pi.add_apply]
  rw [CharTwo.sub_eq_add]
  ring

/-- **Case `p = 2`**: in characteristic `2`, `\widetilde{e^{s,t}}(g) = a_s a_t`, so the
`[2]`-operator in `H_{s,t}` is `g^[2]_{H_{s,t}} = (g^[2]_{h_m^λ}, a_s a_t)`. -/
theorem nonSplitHeisenbergExt_pMap_char_two {F : Type*} [CommRing F] [CharP F 2] {m : ℕ}
    {lam : Module.Dual F (Heisenberg F m)} (s t : Fin (2 * m))
    (g : RestrictedHeisenberg 2 F m lam) (r : F) :
    LieAlgebra.pMap 2 F (RestrictedCentralExt.ofProd g r : NonSplitHeisenbergExt 2 F m lam s t) =
      RestrictedCentralExt.ofProd (LieAlgebra.pMap 2 F g)
        (coordEquiv F m g.toHeisenberg ⟨s.1, by omega⟩ *
          coordEquiv F m g.toHeisenberg ⟨t.1, by omega⟩) := by
  ext <;> simp

/-- **Case `p = 2`**: `[2]`-operator in `H_{s,t}` written as `g^[2]_{h_m^λ} + a_s a_t c`. -/
theorem nonSplitHeisenbergExt_pMap_char_two_eq_add_smul_centralGen {F : Type*} [CommRing F]
    [CharP F 2] {m : ℕ} {lam : Module.Dual F (Heisenberg F m)} (s t : Fin (2 * m))
    (g : RestrictedHeisenberg 2 F m lam) (r : F) :
    LieAlgebra.pMap 2 F (RestrictedCentralExt.ofProd g r : NonSplitHeisenbergExt 2 F m lam s t) =
      RestrictedCentralExt.ofProd (LieAlgebra.pMap 2 F g) 0 +
        (coordEquiv F m g.toHeisenberg ⟨s.1, by omega⟩ *
            coordEquiv F m g.toHeisenberg ⟨t.1, by omega⟩) •
          RestrictedCentralExt.centralGen 2 F (RestrictedHeisenberg 2 F m lam)
            (basisRestrictedTwoCocycle 2 F m lam s t) := by
  ext <;> simp

end NonSplitExtensionsCharTwo

/-! ### Part 4: Direct-Sum Decomposition and Non-Splitting Basis for `m ≥ 2` -/

section NonSplitBasis

section NonSplitBasisSection

variable (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p]
  {m : ℕ} (lam : Module.Dual F (Heisenberg F m))

/-- The splitting section `heisenbergH2Section : H^2(h_m^λ) →ₗ[F] H^2_*(h_m^λ)` is injective. -/
theorem heisenbergH2Section_injective (hm : 2 ≤ m) :
    Function.Injective (heisenbergH2Section p F lam hm) := by
  intro x y hxy
  have h := congrArg (secondForget p F (RestrictedHeisenberg p F m lam)) hxy
  simpa [secondForget_heisenbergH2Section] using h

/-- For `2 ≤ m`, `H^2_*(h_m^λ)` decomposes as the internal direct sum of the non-split extension
subspace `range(heisenbergH2Section)` and the ordinary-split extension subspace
`range(frobeniusToSecond)`. -/
theorem isCompl_range_heisenbergH2Section_frobeniusToSecond (hm : 2 ≤ m) :
    IsCompl (LinearMap.range (heisenbergH2Section p F lam hm))
      (LinearMap.range (frobeniusToSecond p F (RestrictedHeisenberg p F m lam))) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro y ⟨⟨x, rfl⟩, hy⟩
    rw [SetLike.mem_coe, range_frobeniusToSecond_eq_ker_secondForget, LinearMap.mem_ker,
      secondForget_heisenbergH2Section] at hy
    rw [hy, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    have hmem : y - heisenbergH2Section p F lam hm
        (secondForget p F (RestrictedHeisenberg p F m lam) y) ∈
        LinearMap.range (frobeniusToSecond p F (RestrictedHeisenberg p F m lam)) := by
      rw [range_frobeniusToSecond_eq_ker_secondForget, LinearMap.mem_ker, map_sub,
        secondForget_heisenbergH2Section, sub_self]
    have hsum : heisenbergH2Section p F lam hm
        (secondForget p F (RestrictedHeisenberg p F m lam) y) +
        (y - heisenbergH2Section p F lam hm
          (secondForget p F (RestrictedHeisenberg p F m lam) y)) = y := add_sub_cancel _ _
    rw [← hsum]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ hmem

/-- Explicit `F`-basis `{[(e^{s,t}, \widetilde{e^{s,t}})]}` indexed by `H2BasisPair m` of the
complementary subspace `range(heisenbergH2Section)` of `H^2_*(h_m^λ)` for `2 ≤ m`. -/
noncomputable def rangeHeisenbergH2SectionBasis (hm : 2 ≤ m) :
    Module.Basis (H2BasisPair m) F (LinearMap.range (heisenbergH2Section p F lam hm)) :=
  (heisenbergH2Basis p F lam hm).map
    (LinearEquiv.ofInjective (heisenbergH2Section p F lam hm)
      (heisenbergH2Section_injective p F lam hm))

end NonSplitBasisSection

@[simp]
theorem rangeHeisenbergH2SectionBasis_apply {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F]
    [CharP F p] {m : ℕ} {lam : Module.Dual F (Heisenberg F m)} (hm : 2 ≤ m)
    (q : H2BasisPair m) :
    (rangeHeisenbergH2SectionBasis p F lam hm q :
        RestrictedSecondCohomology p F (RestrictedHeisenberg p F m lam)) =
      restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam)
        (basisRestrictedTwoCocycle p F m lam q.1.1 q.1.2) := by
  rw [rangeHeisenbergH2SectionBasis, Module.Basis.map_apply,
    LinearEquiv.ofInjective_apply, heisenbergH2Section_basis]

/-- Over any field `F` of prime characteristic `p` and `2 ≤ m`, the complementary subspace
`range(heisenbergH2Section)` of non-split central extensions has dimension `2 * m ^ 2 - m - 1`. -/
theorem finrank_range_heisenbergH2Section (p : ℕ) (F : Type*) [Fact p.Prime] [Field F]
    [CharP F p] {m : ℕ} (lam : Module.Dual F (Heisenberg F m)) (hm : 2 ≤ m) :
    Module.finrank F (LinearMap.range (heisenbergH2Section p F lam hm)) =
      2 * m ^ 2 - m - 1 := by
  rw [Module.finrank_eq_card_basis (rangeHeisenbergH2SectionBasis p F lam hm),
    card_H2BasisPair m (by omega)]

/-- Every restricted `2`-cocycle `z` whose cohomology class is a nonzero element of the
complementary subspace `range(heisenbergH2Section)` defines a restricted one-dimensional central
extension that does **not** split as an ordinary Lie algebra central extension. -/
theorem nonSplitSubspace_not_exists_lieSection {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F]
    [CharP F p] {m : ℕ} {lam : Module.Dual F (Heisenberg F m)} (hm : 2 ≤ m)
    {z : RestrictedTwoCocycle p F (RestrictedHeisenberg p F m lam)}
    (hmem : restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam) z ∈
      LinearMap.range (heisenbergH2Section p F lam hm))
    (hne : restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam) z ≠ 0) :
    ¬ ∃ s : RestrictedHeisenberg p F m lam →ₗ⁅F⁆ HeisenbergCentralExt p F m lam z,
        (RestrictedCentralExt.proj p F (RestrictedHeisenberg p F m lam) z).comp s =
          LieHom.id := by
  rw [← heisenbergCentralExt_mem_range_frobeniusToSecond_iff]
  intro hfr
  have hbot : restrictedSecondCohomologyMk p F (RestrictedHeisenberg p F m lam) z ∈
      (⊥ : Submodule F (RestrictedSecondCohomology p F (RestrictedHeisenberg p F m lam))) := by
    have hdisj := (isCompl_range_heisenbergH2Section_frobeniusToSecond p F lam hm).disjoint
    rw [disjoint_iff] at hdisj
    rw [← hdisj]
    exact ⟨hmem, hfr⟩
  exact hne ((Submodule.mem_bot F).mp hbot)

/-- For `2 ≤ m`, nontrivial `F`, and any `q : H2BasisPair m`, the basis extension
`H_{q.1, q.2} = NonSplitHeisenbergExt p F m lam q.1.1 q.1.2` does **not** split as an ordinary Lie
algebra central extension. -/
theorem nonSplitHeisenbergExt_not_exists_lieSection {p : ℕ} {F : Type*} [Fact p.Prime]
    [CommRing F] [CharP F p] [Nontrivial F] {m : ℕ} {lam : Module.Dual F (Heisenberg F m)}
    (hm : 2 ≤ m) (q : H2BasisPair m) :
    ¬ ∃ s : RestrictedHeisenberg p F m lam →ₗ⁅F⁆
          NonSplitHeisenbergExt p F m lam q.1.1 q.1.2,
        (RestrictedCentralExt.proj p F (RestrictedHeisenberg p F m lam)
          (basisRestrictedTwoCocycle p F m lam q.1.1 q.1.2)).comp s = LieHom.id := by
  apply nonSplitSubspace_not_exists_lieSection hm
  · rw [← rangeHeisenbergH2SectionBasis_apply hm q]
    exact (rangeHeisenbergH2SectionBasis p F lam hm q).2
  · intro hzero
    have hne : rangeHeisenbergH2SectionBasis p F lam hm q ≠ 0 :=
      (rangeHeisenbergH2SectionBasis p F lam hm).ne_zero q
    apply hne
    apply Subtype.ext
    rw [rangeHeisenbergH2SectionBasis_apply hm q, ZeroMemClass.coe_zero]
    exact hzero

/-- For `2 ≤ m`, nontrivial `F`, and any `q : H2BasisPair m`, `H_{q.1, q.2}` also does not split
as a restricted Lie algebra central extension. -/
theorem nonSplitHeisenbergExt_not_exists_restrictedSection {p : ℕ} {F : Type*} [Fact p.Prime]
    [CommRing F] [CharP F p] [Nontrivial F] {m : ℕ} {lam : Module.Dual F (Heisenberg F m)}
    (hm : 2 ≤ m) (q : H2BasisPair m) :
    ¬ ∃ s : RestrictedHeisenberg p F m lam →ₗ⁅F⁆
          NonSplitHeisenbergExt p F m lam q.1.1 q.1.2,
        s.IsRestricted p ∧
          (RestrictedCentralExt.proj p F (RestrictedHeisenberg p F m lam)
            (basisRestrictedTwoCocycle p F m lam q.1.1 q.1.2)).comp s = LieHom.id := by
  rintro ⟨s, _, hs⟩
  exact nonSplitHeisenbergExt_not_exists_lieSection hm q ⟨s, hs⟩

end NonSplitBasis

end Papers.arxiv_2402_14249
