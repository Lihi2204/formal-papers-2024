module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pavez-Cornejo, "On the
   abelianization of certain groups of formal power series", arXiv:2407.14019,
   https://arxiv.org/abs/2407.14019v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14019.LargeCommutators
public import Papers.arxiv_2407_14019.LargeTorsion
public import Papers.arxiv_2407_14019.SmallCases

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Full Abelianization of `Jk ℤ k` for All `2 ≤ k` and Sharpness of `commutatorBound`

This module completes the formalization of `arXiv:2407.14019` (`v1`), combining the small-order
computations (`k ∈ {2, 3, 4}`), the general torsion classification (`5 ≤ k`), and the free
direct-product splitting over `ℤ` to establish the full structure of `JenningsAbelianization ℤ k`
(`H_1(\mathcal{J}_k(\mathbb{Z}))`) and its torsion subgroup for every integer `2 ≤ k`, together
with the sharpness of the commutator containment index `commutatorBound k` (`c_k`) over `ℤ`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_14019.orderOf_jenningsAbelianizationMk_two_five` and
  `Papers.arxiv_2407_14019.jenningsAbelianizationMk_two_seven_not_mem_zpowers_five`:
  order `2` of `\pi(X + X^5)` and cyclic independence of `\pi(X + X^7)` in
  `JenningsAbelianization ℤ 2`.
* `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntTwoEquivProd`,
  `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntTwoEquiv`,
  `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntFourEquivProd`,
  `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntFourEquiv`,
  `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntThreeEquivProd`, and
  `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntThreeEquiv`: explicit torsion
  subgroup isomorphisms for `k = 2`, `k = 4`, and `k = 3`.
* `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntModThreeEquiv`,
  `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntModTwoEquiv`,
  `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntModOneEquiv`, and
  `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntModZeroEquiv`: unified torsion
  isomorphisms for `CommGroup.torsion (JenningsAbelianization ℤ k)` for all `2 ≤ k`.
* `Papers.arxiv_2407_14019.jenningsAbelianizationIntModThreeEquiv`,
  `Papers.arxiv_2407_14019.jenningsAbelianizationIntModThreeAddEquiv`,
  `Papers.arxiv_2407_14019.jenningsAbelianizationIntModTwoEquiv`,
  `Papers.arxiv_2407_14019.jenningsAbelianizationIntModTwoAddEquiv`,
  `Papers.arxiv_2407_14019.jenningsAbelianizationIntModOneEquiv`,
  `Papers.arxiv_2407_14019.jenningsAbelianizationIntModOneAddEquiv`,
  `Papers.arxiv_2407_14019.jenningsAbelianizationIntModZeroEquiv`, and
  `Papers.arxiv_2407_14019.jenningsAbelianizationIntModZeroAddEquiv`: multiplicative and
  additive group isomorphisms classifying `H_1(\mathcal{J}_k(\mathbb{Z}))` for all `2 ≤ k`
  across the four residue classes of `k` modulo `4`.
* `Papers.arxiv_2407_14019.jkNormalSubgroup_commutatorBound_ssubset_jkDerivedClosure_int` and
  `Papers.arxiv_2407_14019.not_jkNormalSubgroup_commutatorBound_pred_le_jkDerivedClosure_int`:
  strict containment `\mathcal{J}_{c_k}(\mathbb{Z}) < [\mathcal{J}_k(\mathbb{Z}),
  \mathcal{J}_k(\mathbb{Z})]` and failure of containment at index `c_k - 1` for all `2 ≤ k`.

## Source correspondence

* Section 1, Theorem 1.2 (`\label{thm:princ}`, `arXiv:2407.14019v1`, lines 84–95; restated in
  Section 3, lines 530–540): `jenningsAbelianizationIntMod{Three,Two,One,Zero}{,Add}Equiv`.
* Section 1, line 80 and Section 2.2, line 523 (`\mathcal{J}_{c_k}(\mathbb{Z}) \subsetneq
  [\mathcal{J}_k(\mathbb{Z}), \mathcal{J}_k(\mathbb{Z})]` and minimality of `c_k`):
  `jkNormalSubgroup_commutatorBound_ssubset_jkDerivedClosure_int` and
  `not_jkNormalSubgroup_commutatorBound_pred_le_jkDerivedClosure_int`.
* Section 3.3.2, Propositions on `k = 2` and `k = 4` (`arXiv:2407.14019v1`, lines 1068–1128 and
  1158): `orderOf_jenningsAbelianizationMk_two_five`,
  `jenningsAbelianizationMk_two_seven_not_mem_zpowers_five`,
  `torsionJenningsAbelianizationIntTwoEquivProd`, `torsionJenningsAbelianizationIntTwoEquiv`,
  `torsionJenningsAbelianizationIntFourEquivProd`, and
  `torsionJenningsAbelianizationIntFourEquiv`.
* Section 3.3.3, Proposition on `k = 3` (`arXiv:2407.14019v1`, line 1181):
  `torsionJenningsAbelianizationIntThreeEquivProd` and
  `torsionJenningsAbelianizationIntThreeEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14019

open PowerSeries
open scoped commutatorElement

/-! ### Small-case torsion and generator results in `JenningsAbelianization ℤ k` -/

private noncomputable def gammaQuotCommutatorEquivAbelianization {k : ℕ} (hk : 2 ≤ k) :
    (GammaGroup ℤ k hk ⧸ commutator (GammaGroup ℤ k hk)) ≃* JenningsAbelianization ℤ k :=
  (QuotientGroup.quotientMulEquivOfEq (ker_gammaToAbelianization (R := ℤ) hk).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (gammaToAbelianization ℤ k hk)
      (gammaToAbelianization_surjective ℤ k hk))

private theorem gammaQuotCommutatorEquivAbelianization_mk_jkToGamma {k : ℕ} (hk : 2 ≤ k)
    (f : Jk ℤ k) :
    gammaQuotCommutatorEquivAbelianization hk
      (QuotientGroup.mk' (commutator (GammaGroup ℤ k hk)) (jkToGamma ℤ k hk f)) =
      jenningsAbelianizationMk ℤ k f :=
  gammaToAbelianization_jkToGamma hk f

/-- In `JenningsAbelianization ℤ 2`, the elementary class `\pi(X + X^5)` has order `2`. -/
theorem orderOf_jenningsAbelianizationMk_two_five :
    orderOf (jenningsAbelianizationMk ℤ 2 (jkElem ℤ (by decide) 5 (by decide) 1)) = 2 := by
  have hk : (2 : ℕ) ≤ 2 := by decide
  rw [← gammaQuotCommutatorEquivAbelianization_mk_jkToGamma hk,
    MulEquiv.orderOf_eq (gammaQuotCommutatorEquivAbelianization hk)]
  exact orderOf_gammaTwo_coset_five

/-- In `JenningsAbelianization ℤ 2`, the elementary class `\pi(X + X^7)` does not belong to the
cyclic subgroup generated by `\pi(X + X^5)`. -/
theorem jenningsAbelianizationMk_two_seven_not_mem_zpowers_five :
    jenningsAbelianizationMk ℤ 2 (jkElem ℤ (by decide) 7 (by decide) 1) ∉
      Subgroup.zpowers
        (jenningsAbelianizationMk ℤ 2 (jkElem ℤ (by decide) 5 (by decide) 1)) := by
  have hk : (2 : ℕ) ≤ 2 := by decide
  rintro ⟨n, hn⟩
  apply gammaTwo_coset_seven_not_mem_zpowers_five
  refine ⟨n, (gammaQuotCommutatorEquivAbelianization hk).injective ?_⟩
  rw [map_zpow, gammaQuotCommutatorEquivAbelianization_mk_jkToGamma hk,
    gammaQuotCommutatorEquivAbelianization_mk_jkToGamma hk]
  exact hn

/-- Explicit isomorphism `T(H_1(\mathcal{J}_2(\mathbb{Z}))) ≃*
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} × \mathbb{Z}/2\mathbb{Z})`. -/
noncomputable def torsionJenningsAbelianizationIntTwoEquivProd :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ 2)) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  (gammaTwoMulQuotCommutatorEquivTorsion (R := ℤ) (k := 2) (by decide)).symm.trans
    gammaTwoTorsionQuotEquivProd

/-- Explicit isomorphism `T(H_1(\mathcal{J}_2(\mathbb{Z}))) ≃*
\mathrm{Multiplicative}(\mathrm{Fin}\,2 → \mathbb{Z}/2\mathbb{Z})`. -/
noncomputable def torsionJenningsAbelianizationIntTwoEquiv :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ 2)) ≃* Multiplicative (Fin 2 → ZMod 2) :=
  (gammaTwoMulQuotCommutatorEquivTorsion (R := ℤ) (k := 2) (by decide)).symm.trans
    gammaTwoTorsionQuotEquiv

private def zmodTwoEquivFinOnePi : ZMod 2 ≃+ (Fin 1 → ZMod 2) where
  toFun z _ := z
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by fin_cases i; rfl
  map_add' _ _ := rfl

/-- Explicit isomorphism `T(H_1(\mathcal{J}_4(\mathbb{Z}))) ≃*
\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z} × \mathbb{Z}/2\mathbb{Z})`. -/
noncomputable def torsionJenningsAbelianizationIntFourEquivProd :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ 4)) ≃* Multiplicative (ZMod 4 × ZMod 2) :=
  (gammaTwoMulQuotCommutatorEquivTorsion (R := ℤ) (k := 4) (by decide)).symm.trans
    gammaFourTorsionQuotEquiv

/-- Explicit isomorphism `T(H_1(\mathcal{J}_4(\mathbb{Z}))) ≃*
\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z} × (\mathrm{Fin}\,1 → \mathbb{Z}/2\mathbb{Z}))`. -/
noncomputable def torsionJenningsAbelianizationIntFourEquiv :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ 4)) ≃*
      Multiplicative (ZMod 4 × (Fin 1 → ZMod 2)) :=
  torsionJenningsAbelianizationIntFourEquivProd.trans
    (AddEquiv.toMultiplicative (AddEquiv.prodCongr (AddEquiv.refl (ZMod 4)) zmodTwoEquivFinOnePi))

/-- Explicit isomorphism `T(H_1(\mathcal{J}_3(\mathbb{Z}))) ≃*
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} × \mathbb{Z}/2\mathbb{Z})`. -/
noncomputable def torsionJenningsAbelianizationIntThreeEquivProd :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ 3)) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  (gammaTwoMulQuotCommutatorEquivTorsion (R := ℤ) (k := 3) (by decide)).symm.trans
    gammaThreeTorsionQuotEquivProd

/-- Explicit isomorphism `T(H_1(\mathcal{J}_3(\mathbb{Z}))) ≃*
\mathrm{Multiplicative}(\mathrm{Fin}\,2 → \mathbb{Z}/2\mathbb{Z})`. -/
noncomputable def torsionJenningsAbelianizationIntThreeEquiv :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ 3)) ≃* Multiplicative (Fin 2 → ZMod 2) :=
  (gammaTwoMulQuotCommutatorEquivTorsion (R := ℤ) (k := 3) (by decide)).symm.trans
    gammaThreeTorsionQuotEquiv

/-! ### Unified torsion subgroup classification for all `2 ≤ k` -/

/-- Torsion subgroup isomorphism for every `2 ≤ k` with `k % 4 = 3`:
`T(H_1(\mathcal{J}_k(\mathbb{Z}))) ≃* Multiplicative (Fin ((k + 1) / 2) → ZMod 2)`. -/
noncomputable def torsionJenningsAbelianizationIntModThreeEquiv {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 3) :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ k)) ≃*
      Multiplicative (Fin ((k + 1) / 2) → ZMod 2) := by
  by_cases hk5 : k < 5
  · obtain rfl : k = 3 := by omega
    exact torsionJenningsAbelianizationIntThreeEquiv
  · exact torsionJenningsAbelianizationIntGeFiveModThreeEquiv (by omega) hk4

/-- Torsion subgroup isomorphism for every `2 ≤ k` with `k % 4 = 2`:
`T(H_1(\mathcal{J}_k(\mathbb{Z}))) ≃* Multiplicative (Fin ((k + 2) / 2) → ZMod 2)`. -/
noncomputable def torsionJenningsAbelianizationIntModTwoEquiv {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 2) :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ k)) ≃*
      Multiplicative (Fin ((k + 2) / 2) → ZMod 2) := by
  by_cases hk5 : k < 5
  · obtain rfl : k = 2 := by omega
    exact torsionJenningsAbelianizationIntTwoEquiv
  · exact torsionJenningsAbelianizationIntGeFiveModTwoEquiv (by omega) hk4

/-- Torsion subgroup isomorphism for every `2 ≤ k` with `k % 4 = 1`:
`T(H_1(\mathcal{J}_k(\mathbb{Z}))) ≃* Multiplicative (ZMod 4 × (Fin ((k - 3) / 2) → ZMod 2))`. -/
noncomputable def torsionJenningsAbelianizationIntModOneEquiv {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 1) :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ k)) ≃*
      Multiplicative (ZMod 4 × (Fin ((k - 3) / 2) → ZMod 2)) :=
  torsionJenningsAbelianizationIntGeFiveModOneEquiv (by omega) hk4

/-- Torsion subgroup isomorphism for every `2 ≤ k` with `k % 4 = 0`:
`T(H_1(\mathcal{J}_k(\mathbb{Z}))) ≃* Multiplicative (ZMod 4 × (Fin ((k - 2) / 2) → ZMod 2))`. -/
noncomputable def torsionJenningsAbelianizationIntModZeroEquiv {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 0) :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ k)) ≃*
      Multiplicative (ZMod 4 × (Fin ((k - 2) / 2) → ZMod 2)) := by
  by_cases hk5 : k < 5
  · obtain rfl : k = 4 := by omega
    exact torsionJenningsAbelianizationIntFourEquiv
  · exact torsionJenningsAbelianizationIntGeFiveModZeroEquiv (by omega) hk4

/-! ### Full abelianization `H_1(\mathcal{J}_k(\mathbb{Z}))` for all `2 ≤ k` -/

private def multiplicativeProdEquiv {A B : Type*} [Add A] [Add B] :
    Multiplicative A × Multiplicative B ≃* Multiplicative (A × B) where
  toFun p := Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
  invFun q := (Multiplicative.ofAdd q.toAdd.1, Multiplicative.ofAdd q.toAdd.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def addEquivOfMulEquivMultiplicative {G A : Type*} [Mul G] [Add A]
    (e : G ≃* Multiplicative A) : Additive G ≃+ A where
  toFun g := (e g.toMul).toAdd
  invFun a := Additive.ofMul (e.symm (Multiplicative.ofAdd a))
  left_inv g := by simp
  right_inv a := by simp
  map_add' g₁ g₂ := congrArg Multiplicative.toAdd (e.map_mul g₁.toMul g₂.toMul)

private noncomputable def jenningsAbelianizationIntEquivOfTorsion {k : ℕ} (hk : 2 ≤ k)
    {A : Type*} [AddGroup A]
    (eT : ↥(CommGroup.torsion (JenningsAbelianization ℤ k)) ≃* Multiplicative A) :
    JenningsAbelianization ℤ k ≃* Multiplicative ((Fin k → ℤ) × A) :=
  (jenningsAbelianizationIntSplitEquiv hk).trans
    ((MulEquiv.prodCongr (jenningsQuotTwoMulIntEquiv k hk) eT).trans multiplicativeProdEquiv)

/-- Multiplicative abelianization isomorphism for `2 ≤ k` with `k % 4 = 3`:
`H_1(\mathcal{J}_k(\mathbb{Z})) ≃*
Multiplicative ((Fin k → ℤ) × (Fin ((k + 1) / 2) → ZMod 2))`. -/
noncomputable def jenningsAbelianizationIntModThreeEquiv {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 3) :
    JenningsAbelianization ℤ k ≃*
      Multiplicative ((Fin k → ℤ) × (Fin ((k + 1) / 2) → ZMod 2)) :=
  jenningsAbelianizationIntEquivOfTorsion hk
    (torsionJenningsAbelianizationIntModThreeEquiv hk hk4)

/-- Additive abelianization isomorphism for `2 ≤ k` with `k % 4 = 3`:
`Additive (H_1(\mathcal{J}_k(\mathbb{Z}))) ≃+ (Fin k → ℤ) × (Fin ((k + 1) / 2) → ZMod 2)`. -/
noncomputable def jenningsAbelianizationIntModThreeAddEquiv {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 3) :
    Additive (JenningsAbelianization ℤ k) ≃+ (Fin k → ℤ) × (Fin ((k + 1) / 2) → ZMod 2) :=
  addEquivOfMulEquivMultiplicative (jenningsAbelianizationIntModThreeEquiv hk hk4)

/-- Multiplicative abelianization isomorphism for `2 ≤ k` with `k % 4 = 2`:
`H_1(\mathcal{J}_k(\mathbb{Z})) ≃*
Multiplicative ((Fin k → ℤ) × (Fin ((k + 2) / 2) → ZMod 2))`. -/
noncomputable def jenningsAbelianizationIntModTwoEquiv {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 2) :
    JenningsAbelianization ℤ k ≃*
      Multiplicative ((Fin k → ℤ) × (Fin ((k + 2) / 2) → ZMod 2)) :=
  jenningsAbelianizationIntEquivOfTorsion hk
    (torsionJenningsAbelianizationIntModTwoEquiv hk hk4)

/-- Additive abelianization isomorphism for `2 ≤ k` with `k % 4 = 2`:
`Additive (H_1(\mathcal{J}_k(\mathbb{Z}))) ≃+ (Fin k → ℤ) × (Fin ((k + 2) / 2) → ZMod 2)`. -/
noncomputable def jenningsAbelianizationIntModTwoAddEquiv {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 2) :
    Additive (JenningsAbelianization ℤ k) ≃+ (Fin k → ℤ) × (Fin ((k + 2) / 2) → ZMod 2) :=
  addEquivOfMulEquivMultiplicative (jenningsAbelianizationIntModTwoEquiv hk hk4)

/-- Multiplicative abelianization isomorphism for `2 ≤ k` with `k % 4 = 1`:
`H_1(\mathcal{J}_k(\mathbb{Z})) ≃*
Multiplicative ((Fin k → ℤ) × ZMod 4 × (Fin ((k - 3) / 2) → ZMod 2))`. -/
noncomputable def jenningsAbelianizationIntModOneEquiv {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 1) :
    JenningsAbelianization ℤ k ≃*
      Multiplicative ((Fin k → ℤ) × ZMod 4 × (Fin ((k - 3) / 2) → ZMod 2)) :=
  jenningsAbelianizationIntEquivOfTorsion hk
    (torsionJenningsAbelianizationIntModOneEquiv hk hk4)

/-- Additive abelianization isomorphism for `2 ≤ k` with `k % 4 = 1`:
`Additive (H_1(\mathcal{J}_k(\mathbb{Z}))) ≃+
(Fin k → ℤ) × ZMod 4 × (Fin ((k - 3) / 2) → ZMod 2)`. -/
noncomputable def jenningsAbelianizationIntModOneAddEquiv {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 1) :
    Additive (JenningsAbelianization ℤ k) ≃+
      (Fin k → ℤ) × ZMod 4 × (Fin ((k - 3) / 2) → ZMod 2) :=
  addEquivOfMulEquivMultiplicative (jenningsAbelianizationIntModOneEquiv hk hk4)

/-- Multiplicative abelianization isomorphism for `2 ≤ k` with `k % 4 = 0`:
`H_1(\mathcal{J}_k(\mathbb{Z})) ≃*
Multiplicative ((Fin k → ℤ) × ZMod 4 × (Fin ((k - 2) / 2) → ZMod 2))`. -/
noncomputable def jenningsAbelianizationIntModZeroEquiv {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 0) :
    JenningsAbelianization ℤ k ≃*
      Multiplicative ((Fin k → ℤ) × ZMod 4 × (Fin ((k - 2) / 2) → ZMod 2)) :=
  jenningsAbelianizationIntEquivOfTorsion hk
    (torsionJenningsAbelianizationIntModZeroEquiv hk hk4)

/-- Additive abelianization isomorphism for `2 ≤ k` with `k % 4 = 0`:
`Additive (H_1(\mathcal{J}_k(\mathbb{Z}))) ≃+
(Fin k → ℤ) × ZMod 4 × (Fin ((k - 2) / 2) → ZMod 2)`. -/
noncomputable def jenningsAbelianizationIntModZeroAddEquiv {k : ℕ} (hk : 2 ≤ k)
    (hk4 : k % 4 = 0) :
    Additive (JenningsAbelianization ℤ k) ≃+
      (Fin k → ℤ) × ZMod 4 × (Fin ((k - 2) / 2) → ZMod 2) :=
  addEquivOfMulEquivMultiplicative (jenningsAbelianizationIntModZeroEquiv hk hk4)

/-! ### Sharpness of `commutatorBound k` (`c_k`) over `ℤ` -/

/-- Strict containment `\mathcal{J}_{c_k}(\mathbb{Z}) < [\mathcal{J}_k(\mathbb{Z}),
\mathcal{J}_k(\mathbb{Z})]` for every `2 ≤ k`. -/
theorem jkNormalSubgroup_commutatorBound_ssubset_jkDerivedClosure_int {k : ℕ} (hk : 2 ≤ k) :
    jkNormalSubgroup ℤ k (commutatorBound k) < jkDerivedClosure ℤ k := by
  refine lt_of_le_not_ge (jkNormalSubgroup_commutatorBound_le_jkDerivedClosure hk) fun hge ↦ ?_
  obtain ⟨u, hu_mem, -, hu_coeff⟩ := exists_jkDerivedClosure_coeff_two_mul (R := ℤ) hk le_rfl 1
  have hu_cb : u.1 ∈ jenningsSubgroup ℤ (commutatorBound k) :=
    mem_jkNormalSubgroup_iff.mp (hge hu_mem)
  have hzero : coeff (2 * k) u.1.val = 0 :=
    mem_jenningsSubgroup_iff_coeff.mp hu_cb (2 * k) (by omega) (two_mul_lt_commutatorBound k)
  exact one_ne_zero (hu_coeff.symm.trans hzero)

private noncomputable abbrev cExactInt {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (hi : i < reductionBound k)
    (x : GammaGroup ℤ k hk) : ℤ :=
  GammaGroup.exactCoeff hk i hi x

private noncomputable abbrev cMod2Int {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) (x : GammaGroup ℤ k hk) : ZMod 2 :=
  GammaGroup.zmodTwoCoeff hk i hid hic hodd x

private theorem jkElem_congr_deg_int {k n₁ n₂ : ℕ} (hk : 2 ≤ k) (h₁ : k ≤ n₁) (h₂ : k ≤ n₂)
    (hn : n₁ = n₂) :
    jkElem ℤ hk n₁ h₁ 1 = jkElem ℤ hk n₂ h₂ 1 := by
  subst hn; rfl

private theorem commutator_subgroupOf_le_ker_local {G Q : Type*} [Group G] [Group Q]
    {H : Subgroup G} (hle : commutator G ≤ H) (φ : H →* Q)
    (hcomm : ∀ f g : G,
      φ ⟨⁅f, g⁆, hle (Subgroup.commutator_mem_commutator trivial trivial)⟩ = 1) :
    (commutator G).subgroupOf H ≤ φ.ker := by
  have hK : commutator G ≤ φ.ker.map H.subtype := by
    rw [commutator_def, Subgroup.commutator_le]
    intro f _ g _
    exact ⟨⟨⁅f, g⁆, hle (Subgroup.commutator_mem_commutator trivial trivial)⟩, hcomm f g, rfl⟩
  rintro ⟨x, hxH⟩ hxN
  obtain ⟨⟨_, _⟩, hy_ker, rfl⟩ := hK hxN
  exact hy_ker

private theorem ofCoeffs_jkElem_local {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (hkn : k ≤ n) :
    jkToGamma ℤ k hk (jkElem ℤ hk n hkn 1) =
      GammaGroup.ofCoeffs ℤ k hk (fun i ↦ if i = n then 1 else 0) := by
  rw [GammaGroup.ext_coords hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_jkToGamma, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid, jkElem_coe,
      coeff_jenningsElem, ite_eq_right (by omega), zero_add]
  · rw [GammaGroup.modTwoCoeff_jkToGamma, GammaGroup.modTwoCoeff_ofCoeffs hk _ hid hic hodd,
      jkElem_coe, coeff_jenningsElem, ite_eq_right (by have := le_reductionBound k; omega),
      zero_add]

private theorem jenningsAbelianizationMk_three_nine_ne_one :
    jenningsAbelianizationMk ℤ 3 (jkElem ℤ (by decide) 9 (by decide) 1) ≠ 1 := by
  have hk : (2 : ℕ) ≤ 3 := by decide
  let φ : ↥(gammaTwoMulSubgroup ℤ 3 hk) →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd
        ((cExactInt hk 6 (by decide) x.1 : ZMod 2) +
          cMod2Int hk 9 (by decide) (by decide) (by decide) x.1)
      map_one' := by
        apply Multiplicative.toAdd.injective
        simp [cExactInt, cMod2Int]
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, toAdd_mul, Subgroup.coe_mul, cExactInt, cMod2Int,
          exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk x.2 y.2 (i := 6) (by decide) (by decide),
          zmodTwoCoeff_mul_of_mem_gammaTwoMulSubgroup hk x.2 y.2 (i := 9) (by decide) (by decide)
            (by decide),
          Int.cast_add]
        ring }
  have hle :
      (commutator (GammaGroup ℤ 3 hk)).subgroupOf (gammaTwoMulSubgroup ℤ 3 hk) ≤ φ.ker := by
    refine commutator_subgroupOf_le_ker_local
      (commutator_gammaGroup_le_gammaTwoMulSubgroup (R := ℤ) hk) φ fun f g ↦ ?_
    obtain ⟨α, rfl⟩ := GammaGroup.exists_ofCoeffs hk f
    obtain ⟨β, rfl⟩ := GammaGroup.exists_ofCoeffs hk g
    apply Multiplicative.toAdd.injective
    dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, cExactInt, cMod2Int]
    rw [gammaThree_ofCoeffs_commutator,
      GammaGroup.exactCoeff_ofCoeffs hk _ (i := 6) (by decide) (by decide),
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ (i := 9) (by decide) (by decide) (by decide)]
    simp +decide only [gammaThreeCommCoeffs_def, reduceIte]
    exact (by decide : ∀ z : ZMod 2, z + z = 0) _
  intro h1
  have hmem_comm : jkToGamma ℤ 3 hk (jkElem ℤ hk 9 (by decide) 1) ∈
      commutator (GammaGroup ℤ 3 hk) := by
    rw [← ker_gammaToAbelianization (R := ℤ) hk, MonoidHom.mem_ker,
      gammaToAbelianization_jkToGamma]
    exact h1
  have hx9_mem : jkToGamma ℤ 3 hk (jkElem ℤ hk 9 (by decide) 1) ∈ gammaTwoMulSubgroup ℤ 3 hk :=
    commutator_gammaGroup_le_gammaTwoMulSubgroup (R := ℤ) hk hmem_comm
  have hker : φ ⟨jkToGamma ℤ 3 hk (jkElem ℤ hk 9 (by decide) 1), hx9_mem⟩ = 1 :=
    hle hmem_comm
  have hval := congrArg Multiplicative.toAdd hker
  dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, cExactInt,
    cMod2Int] at hval
  rw [ofCoeffs_jkElem_local hk 9 (by decide),
    GammaGroup.exactCoeff_ofCoeffs hk _ (i := 6) (by decide) (by decide),
    GammaGroup.zmodTwoCoeff_ofCoeffs hk _ (i := 9) (by decide) (by decide) (by decide)] at hval
  revert hval; decide

private def zmodTwoToFourLocal (z : ZMod 2) : ZMod 4 := (2 : ZMod 4) * (z.val : ZMod 4)

private theorem zmodTwoToFourLocal_zero : zmodTwoToFourLocal 0 = 0 := by decide

private theorem zmodTwoToFourLocal_add (z₁ z₂ : ZMod 2) :
    zmodTwoToFourLocal (z₁ + z₂) = zmodTwoToFourLocal z₁ + zmodTwoToFourLocal z₂ := by
  revert z₁ z₂; decide

private theorem zmodTwoToFourLocal_intCast (n : ℤ) :
    zmodTwoToFourLocal (n : ZMod 2) = (2 : ZMod 4) * (n : ZMod 4) := by
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm2 : ((m + m : ℤ) : ZMod 2) = 0 := by
      push_cast; exact (by decide : ∀ z : ZMod 2, z + z = 0) _
    rw [hm2, zmodTwoToFourLocal_zero]; push_cast
    rw [show (2 : ZMod 4) * ((m : ZMod 4) + (m : ZMod 4)) = (4 : ZMod 4) * (m : ZMod 4) by ring,
      show (4 : ZMod 4) = 0 by decide, zero_mul]
  · have hm2 : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by
      push_cast
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    rw [hm2, show zmodTwoToFourLocal 1 = 2 by decide]; push_cast
    rw [show (2 : ZMod 4) * (2 * (m : ZMod 4) + 1) = (4 : ZMod 4) * (m : ZMod 4) + 2 by ring,
      show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]

private theorem two_dvd_sq_sub_self_local (a : ℤ) : 2 ∣ a ^ 2 - a := by
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m ^ 2 - m, by ring⟩
  · exact ⟨2 * m ^ 2 + m, by ring⟩

private theorem jenningsAbelianizationMk_four_fifteen_ne_one :
    jenningsAbelianizationMk ℤ 4 (jkElem ℤ (by decide) 15 (by decide) 1) ≠ 1 := by
  have hk : (2 : ℕ) ≤ 4 := by decide
  let φ : ↥(gammaTwoMulSubgroup ℤ 4 hk) →* Multiplicative (ZMod 4) :=
    { toFun := fun x ↦ Multiplicative.ofAdd
        ((cExactInt hk 11 (by decide) x.1 : ZMod 4) -
          2 * (cExactInt hk 8 (by decide) x.1 : ZMod 4) +
          zmodTwoToFourLocal (cMod2Int hk 15 (by decide) (by decide) (by decide) x.1))
      map_one' := by
        apply Multiplicative.toAdd.injective
        simp [cExactInt, cMod2Int, zmodTwoToFourLocal_zero]
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, toAdd_mul, Subgroup.coe_mul, cExactInt, cMod2Int,
          exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk x.2 y.2 (i := 11) (by decide) (by decide),
          exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk x.2 y.2 (i := 8) (by decide) (by decide),
          zmodTwoCoeff_mul_of_mem_gammaTwoMulSubgroup hk x.2 y.2 (i := 15) (by decide) (by decide)
            (by decide),
          Int.cast_add, zmodTwoToFourLocal_add]
        ring }
  have hle :
      (commutator (GammaGroup ℤ 4 hk)).subgroupOf (gammaTwoMulSubgroup ℤ 4 hk) ≤ φ.ker := by
    refine commutator_subgroupOf_le_ker_local
      (commutator_gammaGroup_le_gammaTwoMulSubgroup (R := ℤ) hk) φ fun f g ↦ ?_
    obtain ⟨α, rfl⟩ := GammaGroup.exists_ofCoeffs hk f
    obtain ⟨β, rfl⟩ := GammaGroup.exists_ofCoeffs hk g
    apply Multiplicative.toAdd.injective
    dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, cExactInt, cMod2Int]
    rw [gammaFour_ofCoeffs_commutator,
      GammaGroup.exactCoeff_ofCoeffs hk _ (i := 11) (by decide) (by decide),
      GammaGroup.exactCoeff_ofCoeffs hk _ (i := 8) (by decide) (by decide),
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ (i := 15) (by decide) (by decide) (by decide),
      zmodTwoToFourLocal_intCast]
    simp +decide only [gammaFourCommCoeffs_def, reduceIte]
    obtain ⟨mβ, hmβ⟩ := two_dvd_sq_sub_self_local (β 4)
    obtain ⟨mα, hmα⟩ := two_dvd_sq_sub_self_local (α 4)
    have hdvd4 : (4 : ℤ) ∣
        (4 * (α 8 * β 4 - β 8 * α 4) + 2 * (α 7 * β 5 - β 7 * α 5) +
            2 * (α 5 * β 4 ^ 2 - β 5 * α 4 ^ 2) + 20 * α 4 * β 4 * (β 5 - α 5)) -
          2 * (α 5 * β 4 - β 5 * α 4) + 2 * (α 7 * β 5 - β 7 * α 5) :=
      ⟨(α 8 * β 4 - β 8 * α 4) + (α 7 * β 5 - β 7 * α 5) + α 5 * mβ - β 5 * mα +
        5 * α 4 * β 4 * (β 5 - α 5), by linear_combination 2 * α 5 * hmβ - 2 * β 5 * hmα⟩
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hdvd4
    push_cast at hz0 ⊢; exact hz0
  intro h1
  have hmem_comm : jkToGamma ℤ 4 hk (jkElem ℤ hk 15 (by decide) 1) ∈
      commutator (GammaGroup ℤ 4 hk) := by
    rw [← ker_gammaToAbelianization (R := ℤ) hk, MonoidHom.mem_ker,
      gammaToAbelianization_jkToGamma]
    exact h1
  have hx15_mem : jkToGamma ℤ 4 hk (jkElem ℤ hk 15 (by decide) 1) ∈ gammaTwoMulSubgroup ℤ 4 hk :=
    commutator_gammaGroup_le_gammaTwoMulSubgroup (R := ℤ) hk hmem_comm
  have hker : φ ⟨jkToGamma ℤ 4 hk (jkElem ℤ hk 15 (by decide) 1), hx15_mem⟩ = 1 :=
    hle hmem_comm
  have hval := congrArg Multiplicative.toAdd hker
  dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, cExactInt,
    cMod2Int] at hval
  rw [ofCoeffs_jkElem_local hk 15 (by decide),
    GammaGroup.exactCoeff_ofCoeffs hk _ (i := 11) (by decide) (by decide),
    GammaGroup.exactCoeff_ofCoeffs hk _ (i := 8) (by decide) (by decide),
    GammaGroup.zmodTwoCoeff_ofCoeffs hk _ (i := 15) (by decide) (by decide) (by decide)] at hval
  revert hval; decide

private theorem ne_one_of_orderOf_eq_two {G : Type*} [Group G] {g : G} (h : orderOf g = 2) :
    g ≠ 1 := fun h1 ↦ by
  rw [h1, orderOf_one] at h
  exact (by decide : (1 : ℕ) ≠ 2) h

private theorem jenningsAbelianizationMk_commutatorBound_pred_ne_one {k : ℕ} (hk : 2 ≤ k) :
    jenningsAbelianizationMk ℤ k
      (jkElem ℤ hk (commutatorBound k - 1)
        (by have := (commutatorBound_bounds k).1; omega) 1) ≠ 1 := by
  rcases lt_or_ge k 5 with hk5 | hk5
  · have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · intro h1
      refine jenningsAbelianizationMk_two_seven_not_mem_zpowers_five ?_
      rw [show jkElem ℤ (by decide) 7 (by decide) (1 : ℤ) =
          jkElem ℤ hk (commutatorBound 2 - 1) _ 1 from rfl, h1]
      exact Subgroup.one_mem _
    · simpa [commutatorBound_three] using jenningsAbelianizationMk_three_nine_ne_one
    · simpa [commutatorBound_four] using jenningsAbelianizationMk_four_fifteen_ne_one
  · have hmod : k % 4 = 3 ∨ k % 4 = 2 ∨ k % 4 = 1 ∨ k % 4 = 0 := by omega
    rcases hmod with hk4 | hk4 | hk4 | hk4
    · have hcb : commutatorBound k - 1 = 2 * ((3 * k - 1) / 2) + 1 := by
        rw [commutatorBound_def]; split_ifs <;> omega
      rw [jkElem_congr_deg_int hk _ (by omega) hcb]
      exact ne_one_of_orderOf_eq_two
        (orderOf_piElem_of_mod_four_three hk5 hk4 (i := (3 * k - 1) / 2) (by omega) le_rfl)
    · have hcb : commutatorBound k - 1 = 2 * (3 * k / 2) + 1 := by
        rw [commutatorBound_def]; split_ifs <;> omega
      rw [jkElem_congr_deg_int hk _ (by omega) hcb]
      exact ne_one_of_orderOf_eq_two
        (orderOf_piElem_of_mod_four_two hk5 hk4 (i := 3 * k / 2) (by omega) le_rfl)
    · have hcb : commutatorBound k - 1 = 3 * k := by
        rw [commutatorBound_def]; split_ifs <;> omega
      rw [jkElem_congr_deg_int hk _ (by omega) hcb]
      exact piElem_three_mul_ne_one_of_mod_four_one hk5 hk4
    · have hcb : commutatorBound k - 1 = 3 * k + 3 := by
        rw [commutatorBound_def]; split_ifs <;> omega
      rw [jkElem_congr_deg_int hk _ (by omega) hcb]
      exact piElem_three_mul_add_three_ne_one_of_mod_four_zero hk5 hk4

/-- Sharpness of `commutatorBound k` (`c_k`) over `ℤ`: for every `2 ≤ k`, the filtration subgroup
`\mathcal{J}_{c_k - 1}(\mathbb{Z})` is not contained in the closed commutator subgroup
`[\mathcal{J}_k(\mathbb{Z}), \mathcal{J}_k(\mathbb{Z})]`. -/
theorem not_jkNormalSubgroup_commutatorBound_pred_le_jkDerivedClosure_int {k : ℕ} (hk : 2 ≤ k) :
    ¬ jkNormalSubgroup ℤ k (commutatorBound k - 1) ≤ jkDerivedClosure ℤ k := fun hle ↦ by
  have hk_le : k ≤ commutatorBound k - 1 := by
    have := (commutatorBound_bounds k).1; omega
  have hmem : jkElem ℤ hk (commutatorBound k - 1) hk_le 1 ∈
      jkNormalSubgroup ℤ k (commutatorBound k - 1) :=
    mem_jkNormalSubgroup_iff.mpr (jkElem_mem_jenningsSubgroup hk hk_le le_rfl 1)
  exact jenningsAbelianizationMk_commutatorBound_pred_ne_one hk
    (jenningsAbelianizationMk_eq_one_iff.mpr (hle hmem))

end Papers.arxiv_2407_14019
