module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v1), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01634.TypeAStraightening

import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Minimal Gröbner Bases for Simple $\mathfrak{sl}_{n+1}$-Modules (Type $A_n$)

Proves linear independence of the fundamental FFLV monomials in $\bigwedge^{k+1}(K^{n+1})$,
instantiates `StraighteningGroebnerPackage` for $\mathfrak{sl}_{n+1}(K)$ and every good root
ordering `g : GoodOrderTypeA n`, establishes the Type $A_n$ specializations of the Introductory
Theorem, Theorem 2.1, the FFLV ideal generator presentation (`main.tex:104`), Definition 2.4,
Theorem 2.5, and Corollary 2.6, and formalizes the concrete $\mathfrak{sl}_3$ (`main.tex:50-52`)
and $\mathfrak{sl}_4$ non-reducedness (`main.tex:57-61`) examples together with Case-1 errata
counterexamples.

## Main declarations

* `Papers.«arxiv-2401.01634».typeA_fundamental_evalNeg_linearIndependent`: linear independence of
  fundamental FFLV PBW monomials in $V(\omega_k)$ via $\bigwedge^{k+1}(K^{n+1})$.
* `Papers.«arxiv-2401.01634».typeAGroebnerPackage`: bundled `StraighteningGroebnerPackage` for
  $\mathfrak{sl}_{n+1}(K)$ under any `g : GoodOrderTypeA n`.
* `Papers.«arxiv-2401.01634».typeAGroebnerSet`: minimal Gröbner basis $M_\lambda$ in Type $A_n$
  (Definition 2.4).
* `Papers.«arxiv-2401.01634».typeA_isMinimalPBWLeftGrobnerBasis` /
  `typeA_exists_minimalGrobnerBasis_of_isDominantIntegral` /
  `typeA_inducedStandardBasis_eq_fflvBasis`: Theorem 2.5 and Introductory Theorem in Type $A_n$.
* `Papers.«arxiv-2401.01634».typeA_fflvDegenerateBasis` / `typeA_fflvOrderedModuleBasis` /
  `typeA_pbwDegenerateIdeal_eq_span_fflv`: Theorem 2.1 and ideal generators of $I^a(\lambda)$ in
  Type $A_n$.
* `Papers.«arxiv-2401.01634».typeA_isMinimalPBWLeftGrobnerBasis_kaLeftIdeal` /
  `typeA_isMinimalPBWLeftGrobnerBasis_kaDefiningIdeal`: Corollary 2.6 in Type $A_n$.
* `Papers.«arxiv-2401.01634».sl3_adjoint_straightening_monic_eq` &
  `Papers.«arxiv-2401.01634».sl4_groebnerSet_not_tailReduced`: explicit $\mathfrak{sl}_3$
  (`main.tex:50-52`) and $\mathfrak{sl}_4$ (`main.tex:57-61`) witnesses over `ℚ`.

## Source correspondence

* Section 1 (`main.tex:46-61`), Section 2.1 (`main.tex:96-104`), Section 2.2 (`\label{defn-gb}`,
  `\label{thm:main}`, Corollary 2.6), and Section 3 (`\label{sec-main}`) of `arXiv:2401.01634v1`,
  verified under standard Lean axioms.

## Formalization notes

* Formalizes concrete counterexamples `erratum_dyck_order_not_antisymm` (`main.tex:86`),
  `erratum_allPosCoroots_not_minimal_sl3` (`main.tex:162`), and
  `erratum_literal_abs_sub_not_in_ideal_sl3` (`main.tex:165-166`).
-/

public section

namespace Papers.arxiv_2401_01634

open LieAlgebra LieModule Module UniversalEnvelopingAlgebra
open LieAlgebra.SpecialLinear
open MvPolynomial (monomial homogeneousComponent)
open TauCeti (specialLinearDiagonalCartan specialLinearFundamentalWeight irreducibleQuotient
  IsDominantIntegral positiveNilradical negativeNilradical borelSubalgebra)
open TauCeti.UniversalEnvelopingAlgebra (representation pbwFiltration)
open scoped LieAlgebra.SpecialLinear Matrix MonomialOrder

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] exteriorPower.glLieRingModule exteriorPower.glLieModule

/-! ### Part 1: Polytope Helpers & Fundamental Linear Independence in Type $A_n$ -/

section TypeAFundamental

/-- At weight `0`, `typeAFFLVSet 0 = {0}`. -/
theorem typeAFFLVSet_zero (n : ℕ) : typeAFFLVSet (0 : Fin n → ℕ) = {0} := by
  ext s
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hs ↦ ?_, fun h ↦ h ▸ zero_mem_typeAFFLVSet 0⟩
  rw [mem_typeAFFLVSet_iff] at hs
  ext α
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨M, hh, hl, hp, hsub⟩ := exists_chain_list_between (C := {α})
    (by simp) (typeASimpleRoot_le_iff.mpr α.2)
    (fun γ hγ ↦ by
      rw [Finset.mem_singleton.mp hγ, typeAPosRoot_le_iff]; exact ⟨by simp, by simpa using α.2⟩)
    (fun γ hγ ↦ by
      rw [Finset.mem_singleton.mp hγ, typeAPosRoot_le_iff]; exact ⟨by simpa using α.2, by simp⟩)
  let p : TypeADyckPath n α.1.1 α.1.2 := ⟨M, hh, hl, hp⟩
  have hle := hs α.1.1 α.1.2 α.2 p
  have hα_mem : α ∈ p.roots.toFinset := List.mem_toFinset.mpr (hsub α (Finset.mem_singleton_self α))
  have hsingle := Finset.single_le_sum (f := fun γ ↦ s γ) (fun _ _ ↦ Nat.zero_le _) hα_mem
  rw [typeADyckBound_zero] at hle
  exact Nat.eq_zero_of_le_zero (hsingle.trans hle)

/-- `s ∈ typeAFFLVSet m` if and only if no minimal violation `t ∈ typeAMinimalViolations m`
divides `s` componentwise. -/
theorem mem_typeAFFLVSet_iff_forall_minViol {n : ℕ} (m : Fin n → ℕ) (s : TypeAPosRoot n →₀ ℕ) :
    s ∈ typeAFFLVSet m ↔ ∀ t ∈ typeAMinimalViolations m, ¬ (t ≤ s) := by
  refine ⟨fun hs t ht hts ↦ ?_, fun hall ↦ ?_⟩
  · rw [mem_typeAMinimalViolations_iff] at ht
    obtain ⟨i, j, hij, p, hsupp, hdeg⟩ := ht.1
    have hsum_t : ∑ α ∈ p.roots.toFinset, t α = expDegree t :=
      (expDegree_eq_sum_toFinset hsupp).symm
    have hle_ts : ∑ α ∈ p.roots.toFinset, t α ≤ ∑ α ∈ p.roots.toFinset, s α :=
      Finset.sum_le_sum fun α _ ↦ hts α
    have hle_s := (mem_typeAFFLVSet_iff.mp hs) i j hij p
    omega
  · by_contra hnot
    obtain ⟨t, ht, hts⟩ := exists_mem_typeAMinimalViolations_le hnot
    exact hall t ht hts

private noncomputable def sortSupport {PosRoot : Type*} [LinearOrder PosRoot]
    (s : PosRoot →₀ ℕ) : List PosRoot :=
  s.support.sort (· ≤ ·)

private theorem sortSupport_nodup {PosRoot : Type*} [LinearOrder PosRoot]
    (s : PosRoot →₀ ℕ) : (sortSupport s).Nodup :=
  Finset.sort_nodup _ _

private theorem mem_sortSupport {PosRoot : Type*} [LinearOrder PosRoot]
    (s : PosRoot →₀ ℕ) (α : PosRoot) : α ∈ sortSupport s ↔ α ∈ s.support :=
  Finset.mem_sort _

/-- Linear independence of the fundamental FFLV PBW monomials in $V(\omega_k)$ for
$\mathfrak{sl}_{n+1}(K)$, proved via the exterior power $\bigwedge^{k+1}(K^{n+1})$. -/
theorem typeA_fundamental_evalNeg_linearIndependent (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeA n) (k : Fin n) :
    let _ : LinearOrder (TypeAPosRoot n) := dualPosRootLinearOrder g.linOrder
    let D := typeATriangularLieData n K
    LinearIndependent K (fun s : typeAFFLVSet (Pi.single k 1) ↦
      evalNeg (specialLinearKillingBase n K) (D.fundWeight k) (D.negBasis.pbwBasis s.1)) := by
  intro _ D
  let lo : LinearOrder (TypeAPosRoot n) := dualPosRootLinearOrder g.linOrder
  let d : ℕ := k.1 + 1
  let m : ℕ := n + 1
  have hd : d ≤ m := Nat.succ_le_succ k.isLt.le
  let S₀ : Finset (Fin m) := Finset.map ⟨Fin.castLE hd, Fin.castLE_injective hd⟩ Finset.univ
  have hS₀ : S₀.card = d := by simp [S₀]
  have mem_S₀ : ∀ x : Fin m, x ∈ S₀ ↔ x.1 < d := fun x ↦ by
    simp only [S₀, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.isLt, fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩⟩
  set B := (Pi.basisFun K (Fin m)).exteriorPower d
  let w₀ : ⋀[K]^d (Fin m → K) := B (mkPowersetCard S₀ hS₀)
  have hw₀_bw : w₀ = exteriorPower.basisWedge K S₀ hS₀ := by
    have hmk : mkPowersetCard S₀ hS₀ = ⟨S₀, hS₀⟩ := Subtype.ext (coe_mkPowersetCard S₀ hS₀)
    dsimp only [w₀, B]
    rw [hmk, exteriorPower.basis_apply, ← exteriorPower.basisWedge_eq_ιMulti_family]
  have hw₀_hw : TauCeti.IsHighestWeightVector (specialLinearKillingBase n K) (D.fundWeight k) w₀ :=
    isHighestWeightVector_of_simpleCoroot_and_rootVecE D (B.ne_zero (mkPowersetCard S₀ hS₀))
      (fun i ↦ by
        rw [D.fundWeight_apply_simpleCoroot, LieSubalgebra.coe_bracket_of_module,
          show (D.simpleCoroot i : sl (Fin m) K) = singleSubSingle i.castSucc i.succ 1 from
            val_typeASimpleCoroot n K i,
          val_singleSubSingle, sub_lie, hw₀_bw,
          exteriorPower.lie_single_self_basisWedge, exteriorPower.lie_single_self_basisWedge,
          ← sub_smul]
        congr 1
        simp only [mem_S₀, Fin.val_castSucc, Fin.val_succ, d, Fin.ext_iff]
        by_cases hik : i.1 = k.1
        · simp [hik]
        · by_cases hlt : i.1 < k.1
          · have h1 : i.1 < k.1 + 1 := Nat.lt_succ_of_lt hlt
            have h2 : i.1 + 1 < k.1 + 1 := Nat.succ_lt_succ hlt
            simp [hik, h1, h2]
          · have h1 : ¬ (i.1 < k.1 + 1) := by omega
            have h2 : ¬ (i.1 + 1 < k.1 + 1) := by omega
            simp [hik, h1, h2])
      (fun α ↦ by
        rw [LieSubalgebra.coe_bracket_of_module,
          show D.rootVecE α = typeARootVecE n K α from typeATriangularLieData_rootVecE n K α,
          val_typeARootVecE, hw₀_bw]
        exact exteriorPower.lie_single_basisWedge_eq_zero_of_ne_of_mem_imp_mem S₀ hS₀
          (Fin.lt_def.mpr (Nat.lt_succ_of_le α.2)).ne fun hj ↦
          (mem_S₀ _).mpr (Nat.lt_of_le_of_lt (Nat.le_succ_of_le α.2) ((mem_S₀ _).mp hj)))
  refine linearIndependent_evalNeg_of_highestWeightVector (specialLinearKillingBase n K) hw₀_hw
    (fun s : typeAFFLVSet (Pi.single k 1) ↦
      (let _ : LinearOrder (TypeAPosRoot n) := lo; D.negBasis.pbwBasis s.1)) ?_
  let u : TypeAPosRoot n → Fin m := fun α ↦ α.1.1.castSucc
  let v : TypeAPosRoot n → Fin m := fun α ↦ α.1.2.succ
  let M : TypeAPosRoot n → Matrix (Fin m) (Fin m) K := fun α ↦ Matrix.single (v α) (u α) 1
  have hfund : ∀ s : typeAFFLVSet (Pi.single k 1),
      (∀ α, s.1 α ≤ 1) ∧ (∀ α ∈ s.1.support, α.1.1 ≤ k ∧ k ≤ α.1.2) ∧
        (∀ α ∈ s.1.support, ∀ β ∈ s.1.support, ¬ (α < β)) :=
    fun s ↦ (typeAFFLVSet_fundamental_iff k s.1).mp s.2
  have hA_props : ∀ s : typeAFFLVSet (Pi.single k 1),
      let A := s.1.support.image fun α ↦ (u α, v α)
      (∀ p ∈ A, p.1 ∈ S₀) ∧ (∀ p ∈ A, p.2 ∉ S₀) ∧
        (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) := fun s ↦ by
    obtain ⟨_, hrk, hanti⟩ := hfund s
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
      exact (mem_S₀ _).mpr (Nat.lt_succ_of_le (Fin.le_def.mp (hrk α hα).1))
    · intro p hp hmem
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
      have hlt := (mem_S₀ _).mp hmem
      have hge : k.1 ≤ α.1.2.1 := Fin.le_def.mp (hrk α hα).2
      change α.1.2.1 + 1 < k.1 + 1 at hlt
      omega
    · intro p hp q hq hne ⟨hle1, hle2⟩
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hq
      have hαβ_ne : α ≠ β := fun heq ↦ hne (congrArg (fun γ ↦ (u γ, v γ)) heq)
      have hαβ_le : α ≤ β := (typeAPosRoot_le_iff α β).mpr
        ⟨Fin.castSucc_le_castSucc_iff.mp hle1, Fin.succ_le_succ_iff.mp hle2⟩
      exact hanti α hα β hβ (lt_of_le_of_ne hαβ_le hαβ_ne)
  let lOf (s : typeAFFLVSet (Pi.single k 1)) : List (TypeAPosRoot n) :=
    @sortSupport (TypeAPosRoot n) lo s.1
  have hA_eq : ∀ s : typeAFFLVSet (Pi.single k 1),
      ((lOf s).map fun α ↦ (u α, v α)).toFinset = s.1.support.image fun α ↦ (u α, v α) := fun s ↦ by
    ext p
    simp only [lOf, List.mem_toFinset, List.mem_map, Finset.mem_image]
    exact exists_congr fun α ↦ and_congr_left fun _ ↦ @mem_sortSupport (TypeAPosRoot n) lo s.1 α
  have hpivot_all : ∀ s : typeAFFLVSet (Pi.single k 1),
      ∃ T : Set.powersetCard (Fin m) d,
        T.1 = antichainSwapSet S₀ (s.1.support.image fun α ↦ (u α, v α)) ∧
        (let x := representation K (sl (Fin m) K) (⋀[K]^d (Fin m → K))
            (TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical _ _).incl
              (let _ : LinearOrder (TypeAPosRoot n) := lo; D.negBasis.pbwBasis s.1)) w₀
         B.repr x T ≠ 0 ∧
           ∀ S' ∈ (B.repr x).support, S' = T ∨ finsetSqScore T.1 < finsetSqScore S'.1) := fun s ↦ by
    obtain ⟨hs01, hrk, hanti⟩ := hfund s
    obtain ⟨T, hT_set, hpivot, hscore⟩ := foldr_lie_sqScore_pivot (K := K) S₀ hS₀ u v M (lOf s)
      (@sortSupport_nodup (TypeAPosRoot n) lo s.1)
      (fun α hα ↦ by
        have hαs := (@mem_sortSupport (TypeAPosRoot n) lo s.1 α).mp hα
        exact (mem_S₀ _).mpr (Nat.lt_succ_of_le (Fin.le_def.mp (hrk α hαs).1)))
      (fun α hα hmem ↦ by
        have hαs := (@mem_sortSupport (TypeAPosRoot n) lo s.1 α).mp hα
        have hlt := (mem_S₀ _).mp hmem
        have hge : k.1 ≤ α.1.2.1 := Fin.le_def.mp (hrk α hαs).2
        change α.1.2.1 + 1 < k.1 + 1 at hlt; omega)
      (fun α hα β hβ heq ↦ by
        have hαs := (@mem_sortSupport (TypeAPosRoot n) lo s.1 α).mp hα
        have hβs := (@mem_sortSupport (TypeAPosRoot n) lo s.1 β).mp hβ
        have h1 : α.1.1 = β.1.1 := Fin.castSucc_injective n heq
        by_contra hne
        rcases le_total α.1.2 β.1.2 with hle | hle
        · exact hanti α hαs β hβs (lt_of_le_of_ne ((typeAPosRoot_le_iff α β).mpr ⟨h1.le, hle⟩) hne)
        · exact hanti β hβs α hαs
            (lt_of_le_of_ne ((typeAPosRoot_le_iff β α).mpr ⟨h1.symm.le, hle⟩) (Ne.symm hne)))
      (fun α hα β hβ heq ↦ by
        have hαs := (@mem_sortSupport (TypeAPosRoot n) lo s.1 α).mp hα
        have hβs := (@mem_sortSupport (TypeAPosRoot n) lo s.1 β).mp hβ
        have h2 : α.1.2 = β.1.2 := Fin.succ_injective n heq
        by_contra hne
        rcases le_total α.1.1 β.1.1 with hle | hle
        · exact hanti α hαs β hβs (lt_of_le_of_ne ((typeAPosRoot_le_iff α β).mpr ⟨hle, h2.le⟩) hne)
        · exact hanti β hβs α hαs
            (lt_of_le_of_ne ((typeAPosRoot_le_iff β α).mpr ⟨hle, h2.symm.le⟩) (Ne.symm hne)))
      (fun α _ ↦ ⟨1, 0, u α, v α, one_ne_zero, by simp [M], Or.inl rfl⟩)
    have hvec_eq : representation K (sl (Fin m) K) (⋀[K]^d (Fin m → K))
        (TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical _ _).incl
          (let _ : LinearOrder (TypeAPosRoot n) := lo; D.negBasis.pbwBasis s.1)) w₀ =
        (lOf s).foldr (fun α y ↦ ⁅M α, y⁆) (B (mkPowersetCard S₀ hS₀)) := by
      let _ : LinearOrder (TypeAPosRoot n) := lo
      rw [representation_map_incl_pbwBasis_of_le_one D w₀ hs01]
      change (@sortSupport (TypeAPosRoot n) lo s.1).foldr (fun α v ↦ ⁅D.rootVecF α, v⁆) w₀ = _
      congr 1
      funext α y
      rw [LieSubalgebra.coe_bracket_of_module,
        show D.rootVecF α = typeARootVecF n K α from typeATriangularLieData_rootVecF n K α,
        val_typeARootVecF]
    exact ⟨T, hT_set.trans (congrArg (antichainSwapSet S₀) (hA_eq s)),
      by dsimp only; rw [hvec_eq]; exact ⟨hpivot, hscore⟩⟩
  classical
  choose T hT_set hT_piv using hpivot_all
  have hT_inj : Function.Injective T := fun s₁ s₂ heq ↦ by
    have hswap : antichainSwapSet S₀ (s₁.1.support.image fun α ↦ (u α, v α)) =
        antichainSwapSet S₀ (s₂.1.support.image fun α ↦ (u α, v α)) :=
      (hT_set s₁).symm.trans ((congrArg Subtype.val heq).trans (hT_set s₂))
    obtain ⟨hf₁, hs₁_p, ha₁⟩ := hA_props s₁
    obtain ⟨hf₂, hs₂_p, ha₂⟩ := hA_props s₂
    have himg_eq := antichain_eq_of_antichainSwapSet_eq hf₁ hs₁_p ha₁ hf₂ hs₂_p ha₂ hswap
    have huv_inj : Function.Injective (fun α : TypeAPosRoot n ↦ (u α, v α)) := fun α β h ↦
      Subtype.ext (Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst h))
        (Fin.succ_injective n (congrArg Prod.snd h)))
    have hsupp_eq : s₁.1.support = s₂.1.support := by
      ext α
      have hmem := Finset.ext_iff.mp himg_eq (u α, v α)
      simpa only [Finset.mem_image, huv_inj.eq_iff, exists_eq_right] using hmem
    apply Subtype.ext; ext α
    have h01_1 := (hfund s₁).1 α
    have h01_2 := (hfund s₂).1 α
    by_cases hα : α ∈ s₁.1.support
    · have hα2 : α ∈ s₂.1.support := hsupp_eq ▸ hα
      have hne1 := Finsupp.mem_support_iff.mp hα
      have hne2 := Finsupp.mem_support_iff.mp hα2
      omega
    · have hα2 : α ∉ s₂.1.support := hsupp_eq ▸ hα
      rw [Finsupp.notMem_support_iff.mp hα, Finsupp.notMem_support_iff.mp hα2]
  exact linearIndependent_exteriorPower_of_sqScore_pivots _ T hT_inj
    (fun s ↦ (hT_piv s).1) (fun s ↦ (hT_piv s).2)

end TypeAFundamental

/-! ### Part 2: Type $A_n$ Gröbner Package & Main Theorems -/

section TypeAMain

/-- Complete `StraighteningGroebnerPackage` for $\mathfrak{sl}_{n+1}(K)$ ($n \ge 1$) and any good
linear ordering `g : GoodOrderTypeA n`. -/
noncomputable def typeAGroebnerPackage (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeA n) :
    StraighteningGroebnerPackage K (sl (Fin (n + 1)) K) (specialLinearDiagonalCartan n K)
      (specialLinearKillingBase n K) (TypeAPosRoot n) n where
  lieData := typeATriangularLieData n K
  goodOrder := g.linOrder
  simplePosRoot := typeASimpleRoot
  posRootEquiv_simplePosRoot := typeAPosRootEquiv_simple n K
  fflvSet := typeAFFLVSet
  minViol := typeAMinimalViolations
  startRoot := typeAStartRoot
  diffOps := typeADiffOps n K
  fflvSet_zero := typeAFFLVSet_zero n
  fflvSet_minkowski _ _ _ hs := typeAFFLVSet_minkowski hs
  mem_fflvSet_iff_forall_minViol := mem_typeAFFLVSet_iff_forall_minViol
  ne_zero_of_mem_minViol := ne_zero_of_mem_typeAMinimalViolations
  not_le_of_mem_minViol_of_ne := not_le_of_mem_typeAMinimalViolations_of_ne
  simple_pow_mem_minViol := typeA_simple_pow_start_and_diff n K
  coroot_startRoot_of_mem_minViol m {s} hs := by
    have hs_ne := ne_zero_of_mem_typeAMinimalViolations hs
    obtain ⟨_, _, hdeg⟩ := exists_canonical_path_of_mem_typeAMinimalViolations hs
    refine ⟨typeADyckBound m (typeAMinLeft s hs_ne) (typeAMinRight s hs_ne), ?_, hdeg⟩
    have hst : typeAStartRoot s =
        ⟨(typeAMinLeft s hs_ne, typeAMinRight s hs_ne), typeAMinLeft_le_typeAMinRight hs_ne⟩ := by
      rw [typeAStartRoot_def, dite_eq_right hs_ne]
    rw [hst]
    exact typeA_sum_fundWeight_coroot n K m _
  straightening_leading hs := typeA_straightening_leading n K g hs
  fundamental_evalNeg_linearIndependent k := typeA_fundamental_evalNeg_linearIndependent n K g k

@[simp] theorem typeAGroebnerPackage_lieData (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeA n) :
    (typeAGroebnerPackage n K g).lieData = typeATriangularLieData n K := id rfl

@[simp] theorem typeAGroebnerPackage_goodOrder (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeA n) :
    (typeAGroebnerPackage n K g).goodOrder = g.linOrder := id rfl

@[simp] theorem typeAGroebnerPackage_fflvSet (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeA n) :
    (typeAGroebnerPackage n K g).fflvSet = typeAFFLVSet := id rfl

/-- **Definition 2.4 (`\label{defn-gb}`, `main.tex:161-170`) in Type $A_n$**: the minimal Gröbner
basis $M_\lambda \subseteq U(\mathfrak{sl}_{n+1}(K))$ for $\lambda = \sum_r m_r \omega_r$. -/
noncomputable def typeAGroebnerSet (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeA n) (m : Fin n → ℕ) :
    Set (_root_.UniversalEnvelopingAlgebra K (sl (Fin (n + 1)) K)) :=
  (typeAGroebnerPackage n K g).groebnerSet m

theorem typeAGroebnerSet_def (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeA n) (m : Fin n → ℕ) :
    typeAGroebnerSet n K g m = (typeAGroebnerPackage n K g).groebnerSet m := id rfl

/-- **Theorem 2.1 (Degenerate half, `main.tex:96-102`) in Type $A_n$**: the FFLV monomials form a
`K`-basis of the PBW-degenerate module $V^a(\lambda)$ for $\mathfrak{sl}_{n+1}(K)$. -/
noncomputable def typeA_fflvDegenerateBasis (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeA n) (m : Fin n → ℕ) :
    let _ : LinearOrder (TypeAPosRoot n) := dualPosRootLinearOrder g.linOrder
    Basis (typeAFFLVSet m) K
      (MvPolynomial (TypeAPosRoot n) K ⧸
        (pbwDegenerateIdeal (specialLinearKillingBase n K)
          (typeATriangularLieData n K).negBasis
          ((typeAGroebnerPackage n K g).weightOfCoord m)).restrictScalars K) :=
  (typeAGroebnerPackage n K g).fflvDegenerateBasis m

/-- **Theorem 2.1 (Module half for any fixed root ordering, `main.tex:96-102`) in Type $A_n$**:
for any fixed ordering `enum : Fin k ≃ TypeAPosRoot n`, the ordered FFLV monomials form a `K`-basis
of $V(\lambda)$ for $\mathfrak{sl}_{n+1}(K)$. -/
noncomputable def typeA_fflvOrderedModuleBasis (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeA n) (m : Fin n → ℕ) {k : ℕ} (enum : Fin k ≃ TypeAPosRoot n) :
    Basis (typeAFFLVSet m) K
      (irreducibleQuotient (specialLinearKillingBase n K)
        ((typeAGroebnerPackage n K g).weightOfCoord m)) :=
  (typeAGroebnerPackage n K g).fflvOrderedModuleBasis m enum

/-- **FFLV Ideal Generator Presentation (`main.tex:104`) in Type $A_n$**:
$I^a(\lambda) = \langle U(\mathfrak{n}^+) \cdot f_\alpha^{\lambda(h_\alpha)+1} \rangle$ in
$S(\mathfrak{n}^-)$ for $\mathfrak{sl}_{n+1}(K)$. -/
theorem typeA_pbwDegenerateIdeal_eq_span_fflv (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeA n) (m : Fin n → ℕ) :
    let _ : LinearOrder (TypeAPosRoot n) := dualPosRootLinearOrder g.linOrder
    pbwDegenerateIdeal (specialLinearKillingBase n K) (typeATriangularLieData n K).negBasis
        ((typeAGroebnerPackage n K g).weightOfCoord m) =
      Ideal.span (fflvDegenerateGenerators (typeATriangularLieData n K)
        ((typeAGroebnerPackage n K g).weightOfCoord m)) :=
  (typeAGroebnerPackage n K g).pbwDegenerateIdeal_eq_span_fflv m

/-- **Step 1 (`main.tex:200, 204-210`) in Type $A_n$**: `typeAGroebnerSet` generates the defining
left ideal $I_\lambda$ of $V(\lambda)$ in $U(\mathfrak{sl}_{n+1}(K))$. -/
theorem typeA_span_groebnerSet_eq_definingIdeal (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [CharZero K] (g : GoodOrderTypeA n) (m : Fin n → ℕ) :
    Submodule.span (_root_.UniversalEnvelopingAlgebra K (sl (Fin (n + 1)) K))
      (typeAGroebnerSet n K g m) =
      definingIdeal (specialLinearKillingBase n K)
        ((typeAGroebnerPackage n K g).weightOfCoord m) :=
  (typeAGroebnerPackage n K g).span_groebnerSet_eq_definingIdeal m

/-- **Theorem 2.5 (`\label{thm:main}`, `main.tex:172-174`) in Type $A_n$**: `typeAGroebnerSet` is a
minimal left PBW Gröbner basis of $I_\lambda$ for $\mathfrak{sl}_{n+1}(K)$. -/
theorem typeA_isMinimalPBWLeftGrobnerBasis (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeA n) (m : Fin n → ℕ) :
    let _ : LinearOrder (TriangularPBWIndex (TypeAPosRoot n) n) :=
      triangularPBWLinearOrder g.linOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeAPosRoot n) n) := Finite.to_wellFoundedGT
    IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex
      (typeATriangularLieData n K).triangularBasis
      (definingIdeal (specialLinearKillingBase n K)
        ((typeAGroebnerPackage n K g).weightOfCoord m))
      (typeAGroebnerSet n K g m) :=
  (typeAGroebnerPackage n K g).isMinimalPBWLeftGrobnerBasis_groebnerSet m

/-- **Dominant-Integral Formulation of Theorem 2.5 in Type $A_n$**: for every dominant integral
weight `lam` of $\mathfrak{sl}_{n+1}(K)$, there exists `m : Fin n → ℕ` such that
`typeAGroebnerSet n K g m` generates `definingIdeal _ lam`, is a minimal left PBW Gröbner basis of
`definingIdeal _ lam`, and has standard monomials `embedNegExponents '' typeAFFLVSet m`. -/
theorem typeA_exists_minimalGrobnerBasis_of_isDominantIntegral (n : ℕ) [NeZero n] (K : Type*)
    [Field K] [CharZero K] (g : GoodOrderTypeA n)
    {lam : Dual K (specialLinearDiagonalCartan n K)}
    (hlam : IsDominantIntegral (specialLinearKillingBase n K) lam) :
    let _ : LinearOrder (TriangularPBWIndex (TypeAPosRoot n) n) :=
      triangularPBWLinearOrder g.linOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeAPosRoot n) n) := Finite.to_wellFoundedGT
    ∃ m : Fin n → ℕ,
      lam = (typeAGroebnerPackage n K g).weightOfCoord m ∧
      Submodule.span (_root_.UniversalEnvelopingAlgebra K (sl (Fin (n + 1)) K))
        (typeAGroebnerSet n K g m) = definingIdeal (specialLinearKillingBase n K) lam ∧
      IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex
        (typeATriangularLieData n K).triangularBasis
        (definingIdeal (specialLinearKillingBase n K) lam) (typeAGroebnerSet n K g m) ∧
      pbwStandardMonomials TauCeti.MonomialOrder.degRevLex
        (typeATriangularLieData n K).triangularBasis (typeAGroebnerSet n K g m) =
        embedNegExponents '' typeAFFLVSet m :=
  (typeAGroebnerPackage n K g).exists_minimalGrobnerBasis_of_isDominantIntegral hlam

/-- **Introductory Theorem (`main.tex:46-48`) in Type $A_n$**: the standard monomial basis induced
by `typeAGroebnerSet` transports via `quotientDefiningIdealEquiv` to the FFLV basis of
$V(\lambda)$. -/
theorem typeA_inducedStandardBasis_eq_fflvBasis (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [CharZero K] (g : GoodOrderTypeA n) (m : Fin n → ℕ) :
    let P := typeAGroebnerPackage n K g
    let _ : LinearOrder (TypeAPosRoot n) := dualPosRootLinearOrder P.goodOrder
    let _ : LinearOrder (TriangularPBWIndex (TypeAPosRoot n) n) :=
      triangularPBWLinearOrder P.goodOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeAPosRoot n) n) := Finite.to_wellFoundedGT
    let mo := TauCeti.MonomialOrder.degRevLex (σ := TriangularPBWIndex (TypeAPosRoot n) n)
    let emb : P.fflvSet m ≃
        pbwStandardMonomials mo P.lieData.triangularBasis (P.groebnerSet m) :=
      StraighteningGroebnerPackage.imageSubsetEquiv extractNegExponents_embedNegExponents
        (P.pbwStandardMonomials_groebnerSet m)
    ∀ s : P.fflvSet m,
      quotientDefiningIdealEquiv (specialLinearKillingBase n K) (P.weightOfCoord m)
          (pbwStandardMonomialBasis mo P.lieData.triangularBasis
            (isPBWCompatibleOrder_degRevLex P.lieData.triangularBasis)
            (P.isPBWLeftGrobnerBasis_groebnerSet m) (emb s)) =
        P.fflvPBWModuleBasis m s :=
  (typeAGroebnerPackage n K g).inducedStandardBasis_eq_fflvBasis m

/-- **Corollary 2.6 (literal $K^a(\lambda)$ formulation, `main.tex:176-178`) in Type $A_n$**:
the straightening subset of $M_\lambda^a$ generates $K^a(\lambda)$ and is a minimal left PBW
Gröbner basis of $K^a(\lambda)$. -/
theorem typeA_isMinimalPBWLeftGrobnerBasis_kaLeftIdeal (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [CharZero K] (g : GoodOrderTypeA n) (m : Fin n → ℕ) :
    let P := typeAGroebnerPackage n K g
    let _ : LinearOrder (TriangularPBWIndex (TypeAPosRoot n) n) :=
      triangularPBWLinearOrder g.linOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeAPosRoot n) n) := Finite.to_wellFoundedGT
    Submodule.span
        (_root_.UniversalEnvelopingAlgebra K
          (TriangularDegenerateLie (specialLinearKillingBase n K)))
        (P.groebnerNegSetDegenerate m) = P.kaLeftIdeal m ∧
      IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex
        (triangularDegenerateBasis P.lieData) (P.kaLeftIdeal m) (P.groebnerNegSetDegenerate m) :=
  (typeAGroebnerPackage n K g).isMinimalPBWLeftGrobnerBasis_kaLeftIdeal m

/-- **Corollary 2.6 (full defining ideal $K^a_{\mathrm{def}}(\lambda)$ formulation,
`main.tex:176-178`) in Type $A_n$**: the full set $M_\lambda^a$ generates
$K^a_{\mathrm{def}}(\lambda)$ and is a minimal left PBW Gröbner basis of
$K^a_{\mathrm{def}}(\lambda)$. -/
theorem typeA_isMinimalPBWLeftGrobnerBasis_kaDefiningIdeal (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [CharZero K] (g : GoodOrderTypeA n) (m : Fin n → ℕ) :
    let P := typeAGroebnerPackage n K g
    let _ : LinearOrder (TriangularPBWIndex (TypeAPosRoot n) n) :=
      triangularPBWLinearOrder g.linOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeAPosRoot n) n) := Finite.to_wellFoundedGT
    Submodule.span
        (_root_.UniversalEnvelopingAlgebra K
          (TriangularDegenerateLie (specialLinearKillingBase n K)))
        (P.groebnerSetDegenerate m) = P.kaDefiningIdeal m ∧
      IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex
        (triangularDegenerateBasis P.lieData) (P.kaDefiningIdeal m) (P.groebnerSetDegenerate m) ∧
      pbwStandardMonomials TauCeti.MonomialOrder.degRevLex
        (triangularDegenerateBasis P.lieData) (P.groebnerSetDegenerate m) =
        embedNegExponents '' typeAFFLVSet m :=
  (typeAGroebnerPackage n K g).isMinimalPBWLeftGrobnerBasis_kaDefiningIdeal m

end TypeAMain

/-! ### Part 3: Concrete Worked Examples (`main.tex:50-61`) & Case-1 Errata Witnesses -/

section ConcreteWitnesses

/-- Concrete non-degeneracy witness for $\mathfrak{sl}_3(\mathbb{Q})$ at the adjoint highest weight
$\lambda = \omega_1 + \omega_2$: `definingIdeal` is a proper ideal (`≠ ⊤`), `typeAGroebnerSet` is
nonempty, and `typeAGroebnerSet` is a minimal left PBW Gröbner basis of `definingIdeal`. -/
theorem sl3_adjoint_minimalGrobnerBasis_witness :
    let P := typeAGroebnerPackage 2 ℚ (canonicalGoodOrderTypeA 2)
    let m : Fin 2 → ℕ := ![1, 1]
    let _ : LinearOrder (TriangularPBWIndex (TypeAPosRoot 2) 2) :=
      triangularPBWLinearOrder (canonicalGoodOrderTypeA 2).linOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeAPosRoot 2) 2) := Finite.to_wellFoundedGT
    definingIdeal (specialLinearKillingBase 2 ℚ) (P.weightOfCoord m) ≠ ⊤ ∧
      (typeAGroebnerSet 2 ℚ (canonicalGoodOrderTypeA 2) m).Nonempty ∧
      IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex
        (typeATriangularLieData 2 ℚ).triangularBasis
        (definingIdeal (specialLinearKillingBase 2 ℚ) (P.weightOfCoord m))
        (typeAGroebnerSet 2 ℚ (canonicalGoodOrderTypeA 2) m) := by
  intro P m _ _
  refine ⟨definingIdeal_ne_top (specialLinearKillingBase 2 ℚ) (P.weightOfCoord m),
    ⟨ι ℚ (typeARootVecE 2 ℚ (typeASimpleRoot 0)), ?_⟩,
    typeA_isMinimalPBWLeftGrobnerBasis 2 ℚ (canonicalGoodOrderTypeA 2) m⟩
  rw [typeAGroebnerSet_def, P.groebnerSet_def, P.groebnerRaiseSet_def]
  exact Or.inl (Or.inl ⟨typeASimpleRoot 0, by simp [P]⟩)

/-- The non-simple minimal violation $\mathbf{s}_{121} = (1, 1, 1)$ for $\mathfrak{sl}_3$ at
$\lambda = \omega_1 + \omega_2$ (`main.tex:50-52`). -/
noncomputable def sl3AdjointViolation : TypeAPosRoot 2 →₀ ℕ :=
  Finsupp.single (typeASimpleRoot 0) 1 +
    Finsupp.single (⟨(0, 1), by decide⟩ : TypeAPosRoot 2) 1 +
    Finsupp.single (typeASimpleRoot 1) 1

/-- `sl3AdjointViolation` belongs to `typeAMinimalViolations ![1, 1]` and its normalized
straightening generator in $U(\mathfrak{sl}_3(\mathbb{Q}))$, after right-reducing $h_{\alpha_1}$
against $h_{\alpha_1} - 1 \in M_\lambda$, equals the exact monic element
$f_{\alpha_2} f_{\alpha_1+\alpha_2} f_{\alpha_1} + \frac{1}{2} f_{\alpha_1+\alpha_2}^2$ displayed in
`main.tex:51` (with Chevalley $f_{\alpha_1+\alpha_2} = [f_{\alpha_1}, f_{\alpha_2}] = -E_{2,0}$). -/
theorem sl3_adjoint_straightening_monic_eq :
    let D := typeATriangularLieData 2 ℚ
    let α₁ : TypeAPosRoot 2 := typeASimpleRoot 0
    let α₂ : TypeAPosRoot 2 := typeASimpleRoot 1
    let α₁₂ : TypeAPosRoot 2 := ⟨(0, 1), by decide⟩
    let f₁ : sl (Fin 3) ℚ := D.rootVecF α₁
    let f₂ : sl (Fin 3) ℚ := D.rootVecF α₂
    let fChev₁₂ : sl (Fin 3) ℚ := ⁅f₁, f₂⁆
    let h₁ : sl (Fin 3) ℚ := (D.simpleCoroot 0 : sl (Fin 3) ℚ)
    sl3AdjointViolation ∈ typeAMinimalViolations ![1, 1] ∧
      fChev₁₂ = -D.rootVecF α₁₂ ∧
      (1 / 6 : ℚ) • straighteningElem D typeAStartRoot (typeADiffOps 2 ℚ) sl3AdjointViolation -
          (1 / 2 : ℚ) • (ι ℚ fChev₁₂ ^ 2 * (ι ℚ h₁ - 1)) =
        ι ℚ f₂ * ι ℚ fChev₁₂ * ι ℚ f₁ + (1 / 2 : ℚ) • ι ℚ fChev₁₂ ^ 2 := by
  intro D α₁ α₂ α₁₂ f₁ f₂ fChev₁₂ h₁
  have hs_val : ∀ γ : TypeAPosRoot 2, sl3AdjointViolation γ = 1 := fun ⟨⟨a, b⟩, hab⟩ ↦ by
    fin_cases a <;> fin_cases b
    · simp [sl3AdjointViolation, typeASimpleRoot_def, Subtype.ext_iff]
    · simp [sl3AdjointViolation, typeASimpleRoot_def, Subtype.ext_iff]
    · exact absurd hab (by decide)
    · simp [sl3AdjointViolation, typeASimpleRoot_def, Subtype.ext_iff]
  have hs_min : sl3AdjointViolation ∈ typeAMinimalViolations ![1, 1] := by
    let p₀ : TypeADyckPath 2 0 1 :=
      ⟨[α₁, α₁₂, α₂], rfl, rfl, by
        simp [List.pairwise_cons, α₁, α₁₂, α₂, typeASimpleRoot_def, typeAPosRoot_lt_iff]⟩
    have hdeg_s : expDegree sl3AdjointViolation = 3 := by
      rw [expDegree_def, Finsupp.sum]
      have hsupp_univ : sl3AdjointViolation.support = Finset.univ := by
        ext γ; simp [hs_val]
      have hcard3 : (Finset.univ : Finset (TypeAPosRoot 2)).card = 3 := by decide
      rw [hsupp_univ, Finset.sum_congr rfl (fun γ _ ↦ hs_val γ), Finset.sum_const, hcard3]; rfl
    rw [mem_typeAMinimalViolations_iff]
    refine ⟨⟨0, 1, by decide, p₀, (isSupportedOn_def _ _).mpr fun γ _ ↦ ?_, ?_⟩,
      fun t hne hts a b hab q htq ↦ ?_⟩
    · rcases γ with ⟨⟨x, y⟩, hxy⟩
      fin_cases x <;> fin_cases y
      · simp [p₀, α₁, typeASimpleRoot_def]
      · simp [p₀, α₁₂]
      · exact absurd hxy (by decide)
      · simp [p₀, α₂, typeASimpleRoot_def]
    · rw [hdeg_s, typeADyckBound_def]; decide
    · have htq' := (isSupportedOn_def _ _).mp htq
      fin_cases a <;> fin_cases b <;> dsimp only at *
      · have ht_supp : ∀ γ : TypeAPosRoot 2, γ ≠ α₁ → t γ = 0 := fun γ hγ ↦ by
          by_contra hne0
          have hmem := q.mem_bounds (htq' γ hne0)
          rcases γ with ⟨⟨x, y⟩, hxy⟩
          fin_cases x <;> fin_cases y
          · exact hγ (Subtype.ext (by simp [α₁, typeASimpleRoot_def]))
          · have h2 := Fin.le_def.mp hmem.2; dsimp at h2; omega
          · exact absurd hxy (by decide)
          · have h2 := Fin.le_def.mp hmem.2; dsimp at h2; omega
        have hdeg_t : expDegree t = t α₁ := by
          rw [expDegree_def, Finsupp.sum]
          by_cases h0 : t α₁ = 0
          · rw [Finset.sum_eq_zero fun γ hγ ↦ by
              by_cases h : γ = α₁
              · exact h ▸ h0
              · exact ht_supp γ h]
            exact h0.symm
          · rw [Finset.sum_eq_single α₁ (fun γ _ h ↦ ht_supp γ h)
              (fun hnot ↦ absurd (Finsupp.mem_support_iff.mpr h0) hnot)]
        have hle1 : t α₁ ≤ 1 := (hts α₁).trans (hs_val α₁).le
        rw [hdeg_t, show typeADyckBound ![1, 1] _ _ = 1 by rw [typeADyckBound_def]; decide]
        exact hle1
      · have hlt_deg : expDegree t < expDegree sl3AdjointViolation := by
          by_contra hge
          exact hne (eq_of_le_of_expDegree_eq hts (le_antisymm (expDegree_le_expDegree hts)
            (not_lt.mp hge)))
        rw [show typeADyckBound ![1, 1] _ _ = 2 by rw [typeADyckBound_def]; decide]
        omega
      · exact absurd hab (by decide)
      · have ht_supp : ∀ γ : TypeAPosRoot 2, γ ≠ α₂ → t γ = 0 := fun γ hγ ↦ by
          by_contra hne0
          have hmem := q.mem_bounds (htq' γ hne0)
          rcases γ with ⟨⟨x, y⟩, hxy⟩
          fin_cases x <;> fin_cases y
          · have h1 := Fin.le_def.mp hmem.1; dsimp at h1; omega
          · have h1 := Fin.le_def.mp hmem.1; dsimp at h1; omega
          · exact absurd hxy (by decide)
          · exact hγ (Subtype.ext (by simp [α₂, typeASimpleRoot_def]))
        have hdeg_t : expDegree t = t α₂ := by
          rw [expDegree_def, Finsupp.sum]
          by_cases h0 : t α₂ = 0
          · rw [Finset.sum_eq_zero fun γ hγ ↦ by
              by_cases h : γ = α₂
              · exact h ▸ h0
              · exact ht_supp γ h]
            exact h0.symm
          · rw [Finset.sum_eq_single α₂ (fun γ _ h ↦ ht_supp γ h)
              (fun hnot ↦ absurd (Finsupp.mem_support_iff.mpr h0) hnot)]
        have hle1 : t α₂ ≤ 1 := (hts α₂).trans (hs_val α₂).le
        rw [hdeg_t, show typeADyckBound ![1, 1] _ _ = 1 by rw [typeADyckBound_def]; decide]
        exact hle1
  have hfChev_eq : fChev₁₂ = -D.rootVecF α₁₂ := by
    apply Subtype.ext
    dsimp only [fChev₁₂, f₁, f₂, D]
    rw [LieSubalgebra.coe_bracket, NegMemClass.coe_neg, typeATriangularLieData_rootVecF,
      typeATriangularLieData_rootVecF, typeATriangularLieData_rootVecF, val_typeARootVecF,
      val_typeARootVecF, val_typeARootVecF, Matrix.lie_single_single]
    ext i j; fin_cases i <;> fin_cases j <;> simp [α₁, α₂, α₁₂, typeASimpleRoot_def]
  refine ⟨hs_min, hfChev_eq, ?_⟩
  let e₁ : sl (Fin 3) ℚ := D.rootVecE α₁
  let e₂ : sl (Fin 3) ℚ := D.rootVecE α₂
  let f₁₂ : sl (Fin 3) ℚ := D.rootVecF α₁₂
  have hs_ne : sl3AdjointViolation ≠ 0 := ne_zero_of_mem_typeAMinimalViolations hs_min
  have hL : typeAMinLeft sl3AdjointViolation hs_ne = 0 := by
    have hm1 : typeAMinLeft sl3AdjointViolation hs_ne ≤ α₁.1.1 :=
      typeAMinLeft_le hs_ne (Finsupp.mem_support_iff.mpr (by rw [hs_val]; decide))
    exact le_antisymm (by simpa [α₁] using hm1) (Fin.zero_le _)
  have hR : typeAMinRight sl3AdjointViolation hs_ne = 1 := by
    have hm2 : α₂.1.2 ≤ typeAMinRight sl3AdjointViolation hs_ne :=
      le_typeAMinRight hs_ne (Finsupp.mem_support_iff.mpr (by rw [hs_val]; decide))
    exact le_antisymm (Fin.le_last _) (by simpa [α₂] using hm2)
  have hstart : typeAStartRoot sl3AdjointViolation = α₁₂ := by
    simp [typeAStartRoot_def, dite_eq_right hs_ne, hL, hR, α₁₂]
  have hcol0 : typeAColSum sl3AdjointViolation 0 = 1 := by
    have hfilt : (Finset.univ.filter fun γ : TypeAPosRoot 2 ↦ γ.1.2 = 0) = {α₁} := by
      ext ⟨⟨x, y⟩, hxy⟩
      fin_cases x <;> fin_cases y <;>
        first | exact absurd hxy (by decide) | simp [α₁, typeASimpleRoot_def]
    rw [typeAColSum_def, hfilt, Finset.sum_singleton, hs_val]
  have hrow1 : typeARowSum sl3AdjointViolation 1 = 1 := by
    have hfilt : (Finset.univ.filter fun γ : TypeAPosRoot 2 ↦ γ.1.1 = 1) = {α₂} := by
      ext ⟨⟨x, y⟩, hxy⟩
      fin_cases x <;> fin_cases y <;>
        first | exact absurd hxy (by decide) | simp [α₂, typeASimpleRoot_def]
    rw [typeARowSum_def, hfilt, Finset.sum_singleton, hs_val]
  have hdiff : (typeADiffOps 2 ℚ sl3AdjointViolation).map Subtype.val = [e₁, e₂] := by
    have hfr : List.finRange 2 = [0, 1] := rfl
    rw [typeADiffOps_def, dite_eq_right hs_ne, hL, hR, hfr]
    simp [typeAStage2Block_def, typeAStage1Block_def, hcol0, hrow1, e₁, e₂, α₁, α₂,
      typeASimpleRoot_def, D]
  have hdeg_s : expDegree sl3AdjointViolation = 3 := by
    rw [expDegree_def, Finsupp.sum]
    have hsupp_univ : sl3AdjointViolation.support = Finset.univ := by ext γ; simp [hs_val]
    have hcard3 : (Finset.univ : Finset (TypeAPosRoot 2)).card = 3 := by decide
    rw [hsupp_univ, Finset.sum_congr rfl (fun γ _ ↦ hs_val γ), Finset.sum_const, hcard3]; rfl
  have hstr_unfold : straighteningElem D typeAStartRoot (typeADiffOps 2 ℚ) sl3AdjointViolation =
      adU e₁ (adU e₂ (ι ℚ f₁₂ ^ 3)) := by
    have hfold_map : ∀ (xs : List (positiveNilradical (specialLinearDiagonalCartan 2 ℚ)
          (specialLinearKillingBase 2 ℚ)))
        (u₀ : _root_.UniversalEnvelopingAlgebra ℚ (sl (Fin 3) ℚ)),
        xs.foldr (fun x v ↦ adU x.val v) u₀ =
          (xs.map Subtype.val).foldr (fun y v ↦ adU y v) u₀ := by
      intro xs u₀; induction xs with
      | nil => rfl
      | cons x tl ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, ih]
    rw [straighteningElem_def, hfold_map, hdiff, hstart, hdeg_s]
    rfl
  have hbr_e₂_f₁₂ : ⁅e₂, f₁₂⁆ = f₁ := by
    apply Subtype.ext; dsimp only [e₂, f₁₂, f₁, D]
    rw [LieSubalgebra.coe_bracket, typeATriangularLieData_rootVecE,
      typeATriangularLieData_rootVecF, typeATriangularLieData_rootVecF, val_typeARootVecE,
      val_typeARootVecF, val_typeARootVecF, Matrix.lie_single_single]
    ext i j; fin_cases i <;> fin_cases j <;> simp [α₁, α₂, α₁₂, typeASimpleRoot_def]
  have hbr_f₁_f₁₂ : ⁅f₁, f₁₂⁆ = 0 := by
    apply Subtype.ext; dsimp only [f₁, f₁₂, D]
    rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, typeATriangularLieData_rootVecF,
      typeATriangularLieData_rootVecF, val_typeARootVecF, val_typeARootVecF,
      Matrix.lie_single_single]
    ext i j; fin_cases i <;> fin_cases j <;> simp [α₁, α₁₂, typeASimpleRoot_def]
  have hcomm_f₁_f₁₂ : ι ℚ f₁ * ι ℚ f₁₂ = ι ℚ f₁₂ * ι ℚ f₁ := by
    have h := ((ι ℚ).map_lie f₁ f₁₂).symm
    rw [hbr_f₁_f₁₂, map_zero, LieRing.of_associative_ring_bracket, sub_eq_zero] at h
    exact h
  have hbr_e₁_f₁₂ : ⁅e₁, f₁₂⁆ = -f₂ := by
    apply Subtype.ext; dsimp only [e₁, f₁₂, f₂, D]
    rw [LieSubalgebra.coe_bracket, NegMemClass.coe_neg, typeATriangularLieData_rootVecE,
      typeATriangularLieData_rootVecF, typeATriangularLieData_rootVecF, val_typeARootVecE,
      val_typeARootVecF, val_typeARootVecF, Matrix.lie_single_single]
    ext i j; fin_cases i <;> fin_cases j <;> simp [α₁, α₂, α₁₂, typeASimpleRoot_def]
  have hbr_e₁_f₁ : ⁅e₁, f₁⁆ = h₁ := by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket,
      show h₁ = singleSubSingle 0 1 1 from val_typeASimpleCoroot 2 ℚ 0]
    dsimp only [e₁, f₁, D]
    rw [typeATriangularLieData_rootVecE, typeATriangularLieData_rootVecF, val_typeARootVecE,
      val_typeARootVecF, val_singleSubSingle, Matrix.lie_single_single]
    ext i j; fin_cases i <;> fin_cases j <;> simp [α₁, typeASimpleRoot_def]
  have hbr_f₂_f₁₂ : ⁅f₂, f₁₂⁆ = 0 := by
    apply Subtype.ext; dsimp only [f₂, f₁₂, D]
    rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, typeATriangularLieData_rootVecF,
      typeATriangularLieData_rootVecF, val_typeARootVecF, val_typeARootVecF,
      Matrix.lie_single_single]
    ext i j; fin_cases i <;> fin_cases j <;> simp [α₂, α₁₂, typeASimpleRoot_def]
  have hcomm_f₂_f₁₂ : ι ℚ f₁₂ * ι ℚ f₂ = ι ℚ f₂ * ι ℚ f₁₂ := by
    have h := ((ι ℚ).map_lie f₂ f₁₂).symm
    rw [hbr_f₂_f₁₂, map_zero, LieRing.of_associative_ring_bracket, sub_eq_zero] at h
    exact h.symm
  have had_e₂ : adU e₂ (ι ℚ f₁₂ ^ 3) = (3 : ℚ) • (ι ℚ f₁₂ ^ 2 * ι ℚ f₁) := by
    rw [pow_succ, pow_succ, pow_one, adU_mul, adU_mul, adU_ι, hbr_e₂_f₁₂]
    have hc1 : ι ℚ f₁ * ι ℚ f₁₂ * ι ℚ f₁₂ = ι ℚ f₁₂ * ι ℚ f₁₂ * ι ℚ f₁ := by
      rw [hcomm_f₁_f₁₂, mul_assoc, hcomm_f₁_f₁₂, ← mul_assoc]
    have hc2 : ι ℚ f₁₂ * ι ℚ f₁ * ι ℚ f₁₂ = ι ℚ f₁₂ * ι ℚ f₁₂ * ι ℚ f₁ := by
      rw [mul_assoc, hcomm_f₁_f₁₂, ← mul_assoc]
    rw [add_mul, hc1, hc2, show (3 : ℚ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  have had_e₁ : adU e₁ ((3 : ℚ) • (ι ℚ f₁₂ ^ 2 * ι ℚ f₁)) =
      (-6 : ℚ) • (ι ℚ f₂ * ι ℚ f₁₂ * ι ℚ f₁) + (3 : ℚ) • (ι ℚ f₁₂ ^ 2 * ι ℚ h₁) := by
    rw [map_smul, adU_mul, sq, adU_mul, adU_ι, hbr_e₁_f₁₂, adU_ι, hbr_e₁_f₁, map_neg]
    simp only [neg_mul, mul_neg, hcomm_f₂_f₁₂, add_mul, smul_add, smul_neg, neg_smul]
    rw [show (6 : ℚ) = (3 : ℚ) + 3 by norm_num, add_smul]
    abel
  rw [hstr_unfold, had_e₂, had_e₁, hfChev_eq, map_neg]
  simp only [mul_neg, neg_mul, neg_sq, mul_sub, mul_one, smul_add, smul_sub, smul_smul]
  norm_num
  abel

/-- Non-simple minimal violation $\mathbf{s}_{\mathrm{nr}} = 2 e_{\alpha_{2,3}} + e_{\alpha_{1,3}} +
2 e_{\alpha_{1,2}}$ for $\mathfrak{sl}_4$ at $\lambda = \omega_1 + \omega_2 + 2\omega_3$
(`main.tex:57-61`). -/
noncomputable def sl4NonReducedViolation : TypeAPosRoot 3 →₀ ℕ :=
  2 • Finsupp.single (⟨(1, 2), by decide⟩ : TypeAPosRoot 3) 1 +
    Finsupp.single (⟨(0, 2), by decide⟩ : TypeAPosRoot 3) 1 +
    2 • Finsupp.single (⟨(0, 1), by decide⟩ : TypeAPosRoot 3) 1

/-- **Non-Reducedness Witness (`main.tex:57-61`)**: for $\mathfrak{sl}_4(\mathbb{Q})$ at
$\lambda = \omega_1 + \omega_2 + 2\omega_3$, both `g_nr` (corresponding to `sl4NonReducedViolation`)
and `g_simple = f_{\alpha_2}^2` belong to `typeAGroebnerSet`, and the PBW polynomial expansion of
`g_nr` contains the tail monomial $f_{\alpha_2}^2 f_{\alpha_1+\alpha_2+\alpha_3}^3$ whose exponent
vector is divisible by the leading exponent of `g_simple` — proving that $M_\lambda$ is minimal
but NOT tail-reduced. -/
theorem sl4_groebnerSet_not_tailReduced :
    let D := typeATriangularLieData 3 ℚ
    let gOrd := canonicalGoodOrderTypeA 3
    let _ : LinearOrder (TriangularPBWIndex (TypeAPosRoot 3) 3) :=
      triangularPBWLinearOrder gOrd.linOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeAPosRoot 3) 3) := Finite.to_wellFoundedGT
    let m : Fin 3 → ℕ := ![1, 1, 2]
    let α₂ : TypeAPosRoot 3 := typeASimpleRoot 1
    let α₁₃ : TypeAPosRoot 3 := ⟨(0, 2), by decide⟩
    let s_simple : TypeAPosRoot 3 →₀ ℕ := 2 • Finsupp.single α₂ 1
    let g_nr := straighteningElem D typeAStartRoot (typeADiffOps 3 ℚ) sl4NonReducedViolation
    let g_simple := straighteningElem D typeAStartRoot (typeADiffOps 3 ℚ) s_simple
    let tailExp := embedNegExponents (2 • Finsupp.single α₂ 1 + 3 • Finsupp.single α₁₃ 1)
    g_nr ∈ typeAGroebnerSet 3 ℚ gOrd m ∧
      g_simple ∈ typeAGroebnerSet 3 ℚ gOrd m ∧
      g_nr ≠ g_simple ∧
      tailExp ≠ pbwDegree TauCeti.MonomialOrder.degRevLex D.triangularBasis g_nr ∧
      tailExp ∈ (D.triangularBasis.pbwEquiv g_nr).support ∧
      pbwDegree TauCeti.MonomialOrder.degRevLex D.triangularBasis g_simple ≤ tailExp := by
  intro D gOrd _ _ m α₂ α₁₃ s_simple g_nr g_simple tailExp
  let _ : LinearOrder (TypeAPosRoot 3) := dualPosRootLinearOrder gOrd.linOrder
  let α₁ : TypeAPosRoot 3 := typeASimpleRoot 0
  let α₃ : TypeAPosRoot 3 := typeASimpleRoot 2
  let α₁₂ : TypeAPosRoot 3 := ⟨(0, 1), by decide⟩
  let α₂₃ : TypeAPosRoot 3 := ⟨(1, 2), by decide⟩
  have hs_nr_val : ∀ γ : TypeAPosRoot 3,
      sl4NonReducedViolation γ =
        if γ = α₂₃ then 2 else if γ = α₁₃ then 1 else if γ = α₁₂ then 2 else 0 := by
    rintro ⟨⟨x, y⟩, hxy⟩
    fin_cases x <;> fin_cases y <;>
      first | exact absurd hxy (by decide) |
        simp [sl4NonReducedViolation, α₂₃, α₁₃, α₁₂, Subtype.ext_iff]
  have hs_nr_min : sl4NonReducedViolation ∈ typeAMinimalViolations m := by
    let p₀ : TypeADyckPath 3 0 2 :=
      ⟨[α₁, α₁₂, α₁₃, α₂₃, α₃], rfl, rfl, by
        simp [List.pairwise_cons, α₁, α₁₂, α₁₃, α₂₃, α₃, typeASimpleRoot_def, typeAPosRoot_lt_iff]⟩
    have hdeg_nr : expDegree sl4NonReducedViolation = 5 := by
      simp [sl4NonReducedViolation]
    rw [mem_typeAMinimalViolations_iff]
    refine ⟨⟨0, 2, by decide, p₀, (isSupportedOn_def _ _).mpr fun γ hγ ↦ ?_, ?_⟩,
      fun t hne hts a b hab q htq ↦ ?_⟩
    · rw [hs_nr_val] at hγ
      by_cases h1 : γ = α₂₃
      · subst h1; simp [p₀]
      · by_cases h2 : γ = α₁₃
        · subst h2; simp [p₀]
        · by_cases h3 : γ = α₁₂
          · subst h3; simp [p₀]
          · simp [h1, h2, h3] at hγ
    · rw [hdeg_nr, typeADyckBound_def]; decide
    · have htq' := (isSupportedOn_def _ _).mp htq
      have ht_zero_other : ∀ γ : TypeAPosRoot 3,
          γ ≠ α₂₃ → γ ≠ α₁₃ → γ ≠ α₁₂ → t γ = 0 := fun γ h1 h2 h3 ↦ by
        have hle := hts γ
        rw [hs_nr_val, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hle
        omega
      have ht_deg_sum : expDegree t = t α₂₃ + t α₁₃ + t α₁₂ := by
        rw [expDegree_def, Finsupp.sum]
        have hsub : t.support ⊆ {α₂₃, α₁₃, α₁₂} := fun γ hγ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hall; push Not at hall
          exact Finsupp.mem_support_iff.mp hγ (ht_zero_other γ hall.1 hall.2.1 hall.2.2)
        rw [Finset.sum_subset hsub (fun _ _ hnot ↦ Finsupp.notMem_support_iff.mp hnot)]
        have hn1 : α₂₃ ∉ ({α₁₃, α₁₂} : Finset (TypeAPosRoot 3)) := by decide
        have hn2 : α₁₃ ∉ ({α₁₂} : Finset (TypeAPosRoot 3)) := by decide
        rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton, add_assoc]
      fin_cases a <;> fin_cases b <;> dsimp only at *
      · have h0_23 : t α₂₃ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₂₃ hne0)).2 (by decide)
        have h0_13 : t α₁₃ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₁₃ hne0)).2 (by decide)
        have h0_12 : t α₁₂ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₁₂ hne0)).2 (by decide)
        omega
      · have h0_23 : t α₂₃ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₂₃ hne0)).2 (by decide)
        have h0_13 : t α₁₃ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₁₃ hne0)).2 (by decide)
        have hle_12 : t α₁₂ ≤ 2 := (hts α₁₂).trans (by rw [hs_nr_val]; decide)
        rw [ht_deg_sum, h0_23, h0_13,
          show typeADyckBound m _ _ = 2 by rw [typeADyckBound_def]; dsimp only [m]; decide]
        omega
      · have hlt_deg : expDegree t < expDegree sl4NonReducedViolation := by
          by_contra hge
          exact hne (eq_of_le_of_expDegree_eq hts (le_antisymm (expDegree_le_expDegree hts)
            (not_lt.mp hge)))
        rw [show typeADyckBound m _ _ = 4 by rw [typeADyckBound_def]; dsimp only [m]; decide]
        omega
      · exact absurd hab (by decide)
      · have h0_23 : t α₂₃ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₂₃ hne0)).2 (by decide)
        have h0_13 : t α₁₃ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₁₃ hne0)).1 (by decide)
        have h0_12 : t α₁₂ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₁₂ hne0)).1 (by decide)
        omega
      · have h0_13 : t α₁₃ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₁₃ hne0)).1 (by decide)
        have h0_12 : t α₁₂ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₁₂ hne0)).1 (by decide)
        have hle_23 : t α₂₃ ≤ 2 := (hts α₂₃).trans (by rw [hs_nr_val]; decide)
        rw [ht_deg_sum, h0_13, h0_12,
          show typeADyckBound m _ _ = 3 by rw [typeADyckBound_def]; dsimp only [m]; decide]
        omega
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · have h0_23 : t α₂₃ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₂₃ hne0)).1 (by decide)
        have h0_13 : t α₁₃ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₁₃ hne0)).1 (by decide)
        have h0_12 : t α₁₂ = 0 := by_contra fun hne0 ↦
          absurd (q.mem_bounds (htq' α₁₂ hne0)).1 (by decide)
        omega
  have hs_simple_min : s_simple ∈ typeAMinimalViolations m :=
    smul_single_typeASimpleRoot_mem_typeAMinimalViolations m 1
  let P := typeAGroebnerPackage 3 ℚ gOrd
  have hg_nr_mem : g_nr ∈ typeAGroebnerSet 3 ℚ gOrd m := by
    rw [typeAGroebnerSet_def, P.groebnerSet_def, P.groebnerNegSet_def]
    exact Or.inr ⟨sl4NonReducedViolation, hs_nr_min, by simp [P, D, g_nr, typeAGroebnerPackage]⟩
  have hg_simple_mem : g_simple ∈ typeAGroebnerSet 3 ℚ gOrd m := by
    rw [typeAGroebnerSet_def, P.groebnerSet_def, P.groebnerNegSet_def]
    exact Or.inr ⟨s_simple, hs_simple_min, by simp [P, D, g_simple, typeAGroebnerPackage]⟩
  have hdeg_gen : ∀ {s : TypeAPosRoot 3 →₀ ℕ} (hs : s ∈ typeAMinimalViolations m)
      (lo_p : LinearOrder (TypeAPosRoot 3)) (_ : P.goodOrder = lo_p)
      (wf_p : @WellFoundedGT _ (triangularPBWLinearOrder lo_p).toLT),
      @pbwDegree _ _ _ _ _ _ (triangularPBWLinearOrder lo_p)
        (@TauCeti.MonomialOrder.degRevLex _ (triangularPBWLinearOrder lo_p) wf_p)
        D.triangularBasis (straighteningElem D typeAStartRoot (typeADiffOps 3 ℚ) s) =
        embedNegExponents s := by
    rintro s hs _ rfl wf_p
    simpa [P, D, typeAGroebnerPackage] using (P.pbwDegree_straighteningElem hs).2
  have hdeg_nr : pbwDegree TauCeti.MonomialOrder.degRevLex D.triangularBasis g_nr =
      embedNegExponents sl4NonReducedViolation :=
    hdeg_gen hs_nr_min gOrd.linOrder (typeAGroebnerPackage_goodOrder 3 ℚ gOrd) _
  have hdeg_simple : pbwDegree TauCeti.MonomialOrder.degRevLex D.triangularBasis g_simple =
      embedNegExponents s_simple :=
    hdeg_gen hs_simple_min gOrd.linOrder (typeAGroebnerPackage_goodOrder 3 ℚ gOrd) _
  have hne_g : g_nr ≠ g_simple := fun heq ↦ by
    have h1 := (hdeg_nr.symm.trans (congrArg _ heq)).trans hdeg_simple
    have h2 := DFunLike.congr_fun (embedNegExponents_injective h1) α₂
    simp [s_simple, hs_nr_val, α₂, α₂₃, α₁₃, α₁₂, typeASimpleRoot_def, Subtype.ext_iff] at h2
  have htail_ne_lead : tailExp ≠ pbwDegree TauCeti.MonomialOrder.degRevLex D.triangularBasis g_nr :=
    fun heq ↦ by
      have h1 := DFunLike.congr_fun (embedNegExponents_injective (heq.trans hdeg_nr)) α₂
      simp [hs_nr_val, α₂, α₂₃, α₁₃, α₁₂, typeASimpleRoot_def, Subtype.ext_iff] at h1
  have hdiv : pbwDegree TauCeti.MonomialOrder.degRevLex D.triangularBasis g_simple ≤ tailExp := by
    rw [hdeg_simple, embedNegExponents_le_iff]
    exact le_self_add
  refine ⟨hg_nr_mem, hg_simple_mem, hne_g, htail_ne_lead, ?_, hdiv⟩
  -- Compute `(straighteningPoly ... sl4NonReducedViolation).coeff tailNeg = 40 ≠ 0`:
  let tailNeg : TypeAPosRoot 3 →₀ ℕ := 2 • Finsupp.single α₂ 1 + 3 • Finsupp.single α₁₃ 1
  have hs_ne : sl4NonReducedViolation ≠ 0 := ne_zero_of_mem_typeAMinimalViolations hs_nr_min
  have hL : typeAMinLeft sl4NonReducedViolation hs_ne = 0 := by
    have hm1 : typeAMinLeft sl4NonReducedViolation hs_ne ≤ α₁₂.1.1 :=
      typeAMinLeft_le hs_ne (Finsupp.mem_support_iff.mpr (by rw [hs_nr_val]; decide))
    exact le_antisymm (by simpa [α₁₂] using hm1) (Fin.zero_le _)
  have hR : typeAMinRight sl4NonReducedViolation hs_ne = 2 := by
    have hm2 : α₁₃.1.2 ≤ typeAMinRight sl4NonReducedViolation hs_ne :=
      le_typeAMinRight hs_ne (Finsupp.mem_support_iff.mpr (by rw [hs_nr_val]; decide))
    exact le_antisymm (Fin.le_last _) (by simpa [α₁₃] using hm2)
  have hstart : typeAStartRoot sl4NonReducedViolation = α₁₃ := by
    simp [typeAStartRoot_def, dite_eq_right hs_ne, hL, hR, α₁₃]
  have hcol0 : typeAColSum sl4NonReducedViolation 0 = 0 := by
    have hfilt : (Finset.univ.filter fun γ : TypeAPosRoot 3 ↦ γ.1.2 = 0) = {α₁} := by
      ext ⟨⟨x, y⟩, hxy⟩
      fin_cases x <;> fin_cases y <;>
        first | exact absurd hxy (by decide) | simp [α₁, typeASimpleRoot_def]
    rw [typeAColSum_def, hfilt, Finset.sum_singleton, hs_nr_val]
    simp [α₁, α₂₃, α₁₃, α₁₂, typeASimpleRoot_def, Subtype.ext_iff]
  have hcol1 : typeAColSum sl4NonReducedViolation 1 = 2 := by
    have hfilt : (Finset.univ.filter fun γ : TypeAPosRoot 3 ↦ γ.1.2 = 1) = {α₁₂, α₂} := by
      ext ⟨⟨x, y⟩, hxy⟩
      fin_cases x <;> fin_cases y <;>
        first | exact absurd hxy (by decide) | simp [α₁₂, α₂, typeASimpleRoot_def]
    have hne_pair : α₁₂ ≠ α₂ := by simp [α₁₂, α₂, typeASimpleRoot_def]
    rw [typeAColSum_def, hfilt, Finset.sum_pair hne_pair, hs_nr_val, hs_nr_val]
    simp [α₂, α₂₃, α₁₃, α₁₂, typeASimpleRoot_def, Subtype.ext_iff]
  have hrow1 : typeARowSum sl4NonReducedViolation 1 = 2 := by
    have hfilt : (Finset.univ.filter fun γ : TypeAPosRoot 3 ↦ γ.1.1 = 1) = {α₂, α₂₃} := by
      ext ⟨⟨x, y⟩, hxy⟩
      fin_cases x <;> fin_cases y <;>
        first | exact absurd hxy (by decide) | simp [α₂, α₂₃, typeASimpleRoot_def]
    have hne_pair : α₂ ≠ α₂₃ := by simp [α₂, α₂₃, typeASimpleRoot_def]
    rw [typeARowSum_def, hfilt, Finset.sum_pair hne_pair, hs_nr_val, hs_nr_val]
    simp [α₂, α₂₃, α₁₃, α₁₂, typeASimpleRoot_def, Subtype.ext_iff]
  have hrow2 : typeARowSum sl4NonReducedViolation 2 = 0 := by
    have hfilt : (Finset.univ.filter fun γ : TypeAPosRoot 3 ↦ γ.1.1 = 2) = {α₃} := by
      ext ⟨⟨x, y⟩, hxy⟩
      fin_cases x <;> fin_cases y <;>
        first | exact absurd hxy (by decide) | simp [α₃, typeASimpleRoot_def]
    rw [typeARowSum_def, hfilt, Finset.sum_singleton, hs_nr_val]
    simp [α₃, α₂₃, α₁₃, α₁₂, typeASimpleRoot_def, Subtype.ext_iff]
  let e₁ : sl (Fin 4) ℚ := D.rootVecE α₁
  let e₃ : sl (Fin 4) ℚ := D.rootVecE α₃
  have hdiff : (typeADiffOps 3 ℚ sl4NonReducedViolation).map Subtype.val = [e₁, e₁, e₃, e₃] := by
    have hfr : List.finRange 3 = [0, 1, 2] := rfl
    rw [typeADiffOps_def, dite_eq_right hs_ne, hL, hR, hfr]
    simp [typeAStage2Block_def, typeAStage1Block_def, hcol0, hcol1, hrow1, hrow2, e₁, e₃, α₁, α₃,
      typeASimpleRoot_def, D]
  -- Evaluate `straighteningPoly` explicitly (`120 X_{2,3}^2 X_{1,3} X_{1,2}^2 +
  -- 240 X_{2,3} X_2 X_{1,3}^2 X_{1,2} + 40 X_2^2 X_{1,3}^3`, matching `main.tex:59` × 120):
  have hd_e₃_13 : negDeriv D e₃ (MvPolynomial.X α₁₃) = MvPolynomial.X α₁₂ := by
    simpa only [one_smul] using negDeriv_X_eq_smul_of_eq_smul_rootVecF D (c := (1 : ℚ)) <| by
      apply Subtype.ext; dsimp only [e₃, D]
      rw [LieSubalgebra.coe_bracket, SetLike.val_smul, typeATriangularLieData_rootVecE,
        typeATriangularLieData_rootVecF, typeATriangularLieData_rootVecF, val_typeARootVecE,
        val_typeARootVecF, one_smul, val_typeARootVecF, Matrix.lie_single_single]
      simp [α₃, α₁₃, α₁₂, typeASimpleRoot_def]
  have hd_e₃_12 : negDeriv D e₃ (MvPolynomial.X α₁₂) = 0 :=
    negDeriv_X_eq_zero_of_mem_borel D <| by
      have h0 : ⁅e₃, D.rootVecF α₁₂⁆ = 0 := by
        apply Subtype.ext; dsimp only [e₃, D]
        rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, typeATriangularLieData_rootVecE,
          typeATriangularLieData_rootVecF, val_typeARootVecE, val_typeARootVecF,
          Matrix.lie_single_single]
        simp [α₃, α₁₂, typeASimpleRoot_def]
      rw [h0]; exact (borelSubalgebra _ _).zero_mem
  have hd_e₁_13 : negDeriv D e₁ (MvPolynomial.X α₁₃) = -MvPolynomial.X α₂₃ := by
    simpa only [neg_one_smul] using negDeriv_X_eq_smul_of_eq_smul_rootVecF D (c := (-1 : ℚ)) <| by
      apply Subtype.ext; dsimp only [e₁, D]
      rw [LieSubalgebra.coe_bracket, SetLike.val_smul, typeATriangularLieData_rootVecE,
        typeATriangularLieData_rootVecF, typeATriangularLieData_rootVecF, val_typeARootVecE,
        val_typeARootVecF, val_typeARootVecF, Matrix.lie_single_single]
      ext i j; fin_cases i <;> fin_cases j <;> simp [α₁, α₁₃, α₂₃, typeASimpleRoot_def]
  have hd_e₁_12 : negDeriv D e₁ (MvPolynomial.X α₁₂) = -MvPolynomial.X α₂ := by
    simpa only [neg_one_smul] using negDeriv_X_eq_smul_of_eq_smul_rootVecF D (c := (-1 : ℚ)) <| by
      apply Subtype.ext; dsimp only [e₁, D]
      rw [LieSubalgebra.coe_bracket, SetLike.val_smul, typeATriangularLieData_rootVecE,
        typeATriangularLieData_rootVecF, typeATriangularLieData_rootVecF, val_typeARootVecE,
        val_typeARootVecF, val_typeARootVecF, Matrix.lie_single_single]
      ext i j; fin_cases i <;> fin_cases j <;> simp [α₁, α₁₂, α₂, typeASimpleRoot_def]
  have hd_e₁_23 : negDeriv D e₁ (MvPolynomial.X α₂₃) = 0 :=
    negDeriv_X_eq_zero_of_mem_borel D <| by
      have h0 : ⁅e₁, D.rootVecF α₂₃⁆ = 0 := by
        apply Subtype.ext; dsimp only [e₁, D]
        rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, typeATriangularLieData_rootVecE,
          typeATriangularLieData_rootVecF, val_typeARootVecE, val_typeARootVecF,
          Matrix.lie_single_single]
        simp [α₁, α₂₃, typeASimpleRoot_def]
      rw [h0]; exact (borelSubalgebra _ _).zero_mem
  have hd_e₁_2 : negDeriv D e₁ (MvPolynomial.X α₂) = 0 :=
    negDeriv_X_eq_zero_of_mem_borel D <| by
      have h0 : ⁅e₁, D.rootVecF α₂⁆ = 0 := by
        apply Subtype.ext; dsimp only [e₁, D]
        rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, typeATriangularLieData_rootVecE,
          typeATriangularLieData_rootVecF, val_typeARootVecE, val_typeARootVecF,
          Matrix.lie_single_single]
        simp [α₁, α₂, typeASimpleRoot_def]
      rw [h0]; exact (borelSubalgebra _ _).zero_mem
  have hpow_deriv : ∀ (d₀ : Derivation ℚ (MvPolynomial (TypeAPosRoot 3) ℚ)
        (MvPolynomial (TypeAPosRoot 3) ℚ)) (f : MvPolynomial (TypeAPosRoot 3) ℚ) (k : ℕ),
      d₀ (f ^ (k + 1)) = ((k + 1 : ℕ) : ℚ) • (f ^ k * d₀ f) := by
    intro d₀ f k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, d₀.leibniz, ih, pow_succ]
      simp only [smul_eq_mul, Algebra.smul_def, Nat.cast_add, Nat.cast_one, map_add, map_one,
        map_natCast]
      ring
  have hpoly_explicit :
      straighteningPoly D typeAStartRoot (typeADiffOps 3 ℚ) sl4NonReducedViolation =
        (120 : ℚ) • (MvPolynomial.X α₂₃ ^ 2 * MvPolynomial.X α₁₃ * MvPolynomial.X α₁₂ ^ 2) +
          (240 : ℚ) • (MvPolynomial.X α₂₃ * MvPolynomial.X α₂ *
            MvPolynomial.X α₁₃ ^ 2 * MvPolynomial.X α₁₂) +
          (40 : ℚ) • (MvPolynomial.X α₂ ^ 2 * MvPolynomial.X α₁₃ ^ 3) := by
    have hfold_map : ∀ (xs : List (positiveNilradical (specialLinearDiagonalCartan 3 ℚ)
          (specialLinearKillingBase 3 ℚ)))
        (q₀ : MvPolynomial (TypeAPosRoot 3) ℚ),
        xs.foldr (fun x q ↦ negDeriv D x.val q) q₀ =
          (xs.map Subtype.val).foldr (fun y q ↦ negDeriv D y q) q₀ := by
      intro xs q₀; induction xs with
      | nil => rfl
      | cons x tl ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, ih]
    have hdeg5 : expDegree sl4NonReducedViolation = 5 := by simp [sl4NonReducedViolation]
    rw [straighteningPoly_def, hfold_map, hdiff, hstart, hdeg5]
    simp only [List.foldr_cons, List.foldr_nil]
    have hs1 : negDeriv D e₃ (MvPolynomial.X α₁₃ ^ 5) =
        (5 : ℚ) • (MvPolynomial.X α₁₃ ^ 4 * MvPolynomial.X α₁₂) := by
      simpa [hd_e₃_13] using hpow_deriv (negDeriv D e₃) (MvPolynomial.X α₁₃) 4
    have hs2 : negDeriv D e₃ ((5 : ℚ) • (MvPolynomial.X α₁₃ ^ 4 * MvPolynomial.X α₁₂)) =
        (20 : ℚ) • (MvPolynomial.X α₁₃ ^ 3 * MvPolynomial.X α₁₂ ^ 2) := by
      rw [(negDeriv D e₃).map_smul, (negDeriv D e₃).leibniz,
        hpow_deriv (negDeriv D e₃) (MvPolynomial.X α₁₃) 3, hd_e₃_13, hd_e₃_12]
      simp only [smul_eq_mul, Algebra.smul_def, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        map_add, map_ofNat, map_one]
      ring
    have hs3 : negDeriv D e₁ ((20 : ℚ) • (MvPolynomial.X α₁₃ ^ 3 * MvPolynomial.X α₁₂ ^ 2)) =
        (-60 : ℚ) • (MvPolynomial.X α₂₃ * MvPolynomial.X α₁₃ ^ 2 * MvPolynomial.X α₁₂ ^ 2) +
          (-40 : ℚ) • (MvPolynomial.X α₁₃ ^ 3 * MvPolynomial.X α₂ * MvPolynomial.X α₁₂) := by
      rw [(negDeriv D e₁).map_smul, (negDeriv D e₁).leibniz,
        hpow_deriv (negDeriv D e₁) (MvPolynomial.X α₁₃) 2,
        hpow_deriv (negDeriv D e₁) (MvPolynomial.X α₁₂) 1, hd_e₁_13, hd_e₁_12]
      simp only [smul_eq_mul, Algebra.smul_def, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        map_add, map_neg, map_ofNat, map_one]
      ring
    rw [hs1, hs2, hs3, map_add, (negDeriv D e₁).map_smul, (negDeriv D e₁).map_smul]
    simp only [(negDeriv D e₁).leibniz, hpow_deriv (negDeriv D e₁) (MvPolynomial.X α₁₃) 1,
      hpow_deriv (negDeriv D e₁) (MvPolynomial.X α₁₂) 1,
      hpow_deriv (negDeriv D e₁) (MvPolynomial.X α₁₃) 2,
      hd_e₁_23, hd_e₁_13, hd_e₁_12, hd_e₁_2, smul_eq_mul, Algebra.smul_def, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one, map_add, map_neg, map_ofNat, map_one]
    ring
  have hpoly_coeff_ne :
      (straighteningPoly D typeAStartRoot (typeADiffOps 3 ℚ) sl4NonReducedViolation).coeff
        tailNeg ≠ 0 := by
    let e1 := Finsupp.single α₂₃ 2 + Finsupp.single α₁₃ 1 + Finsupp.single α₁₂ 2
    let e2 := Finsupp.single α₂₃ 1 + Finsupp.single α₂ 1 +
      Finsupp.single α₁₃ 2 + Finsupp.single α₁₂ 1
    let e3 := Finsupp.single α₂ 2 + Finsupp.single α₁₃ 3
    have hm1 : MvPolynomial.X α₂₃ ^ 2 * MvPolynomial.X α₁₃ * MvPolynomial.X α₁₂ ^ 2 =
        monomial e1 (1 : ℚ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
    have hm2 : MvPolynomial.X α₂₃ * MvPolynomial.X α₂ *
        MvPolynomial.X α₁₃ ^ 2 * MvPolynomial.X α₁₂ = monomial e2 (1 : ℚ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, mul_one, mul_one]
    have hm3 : MvPolynomial.X α₂ ^ 2 * MvPolynomial.X α₁₃ ^ 3 = monomial e3 (1 : ℚ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    have htail_e3 : tailNeg = e3 := by simp [tailNeg, e3]
    have hne1 : e1 ≠ e3 := fun h ↦ by
      have hc := DFunLike.congr_fun h α₂
      simp [e1, e3, α₂, α₂₃, α₁₃, α₁₂, typeASimpleRoot_def, Subtype.ext_iff] at hc
    have hne2 : e2 ≠ e3 := fun h ↦ by
      have hc := DFunLike.congr_fun h α₂₃
      simp [e2, e3, α₂, α₂₃, α₁₃, α₁₂, typeASimpleRoot_def, Subtype.ext_iff] at hc
    rw [hpoly_explicit, hm1, hm2, hm3, htail_e3]
    simp [MvPolynomial.coeff_monomial, hne1, hne2]
  -- Transfer nonvanishing of `tailNeg` from `straighteningPoly` to `pbwEquiv g_nr`:
  let u₀ : _root_.UniversalEnvelopingAlgebra ℚ (sl (Fin (3 + 1)) ℚ) := ι ℚ (D.rootVecF α₁₃) ^ 5
  have hu₀_filt : u₀ ∈ pbwFiltration ℚ (sl (Fin (3 + 1)) ℚ) 5 := by
    rw [show u₀ = ι ℚ (D.triangularBasis (.neg α₁₃)) ^ 5 by simp [u₀],
      ← D.triangularBasis.pbwBasis_single (.neg α₁₃) 5,
      mem_pbwFiltration_iff_pbwEquiv D.triangularBasis,
      D.triangularBasis.pbwEquiv_apply, D.triangularBasis.pbwEval_pbwBasis]
    intro γ hγ
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ), Finsupp.degree_single]
  have hpres : ∀ y ∈ (typeADiffOps 3 ℚ sl4NonReducedViolation).map Subtype.val,
      ∀ i, ¬ IsNegPBWIndex i → ∀ j, IsNegPBWIndex j →
        D.triangularBasis.repr ⁅y, D.triangularBasis i⁆ j = 0 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    exact (repr_bracket_eq_zero_of_adapted (negativeNilradical _ _) (borelSubalgebra _ _)
      (TauCeti.isCompl_negativeNilradical_borelSubalgebra _ _) D.triangularBasis
      (fun _ hx ↦ D.triangularBasis_mem_neg hx)
      (fun _ hx ↦ D.triangularBasis_mem_borel hx)
      ⟨x.val, TauCeti.positiveNilradical_le_borelSubalgebra _ _ x.2⟩).1
  have ⟨_, htop⟩ := iterated_adU_top_pure_component D.triangularBasis hu₀_filt
    ((typeADiffOps 3 ℚ sl4NonReducedViolation).map Subtype.val) hpres
  have hdeg5 : expDegree sl4NonReducedViolation = 5 := by simp [sl4NonReducedViolation]
  have hg_nr_def : g_nr = ((typeADiffOps 3 ℚ sl4NonReducedViolation).map Subtype.val).foldr
      (fun x v ↦ adU x v) u₀ := by
    rw [List.foldr_map,
      show g_nr = straighteningElem D typeAStartRoot (typeADiffOps 3 ℚ) sl4NonReducedViolation
        from rfl,
      straighteningElem_def, hstart, hdeg5]
  have hinit := projPure_homogeneousComponent_pbwEquiv_ι_pow (P := IsNegPBWIndex)
    D.triangularBasis (isNegPBWIndex_neg α₁₃) 5
  simp only [D.triangularBasis_neg] at hinit
  have hproj_eq :
      projPure IsNegPBWIndex (homogeneousComponent 5 (D.triangularBasis.pbwEquiv g_nr)) =
      liftFromNegPoly
        (straighteningPoly D typeAStartRoot (typeADiffOps 3 ℚ) sl4NonReducedViolation) := by
    rw [hg_nr_def, htop, hinit]
    have hpow : (MvPolynomial.X (.neg α₁₃ : TriangularPBWIndex (TypeAPosRoot 3) 3) :
        MvPolynomial (TriangularPBWIndex (TypeAPosRoot 3) 3) ℚ) ^ 5 =
        liftFromNegPoly (MvPolynomial.X α₁₃ ^ 5 : MvPolynomial (TypeAPosRoot 3) ℚ) := by simp
    rw [hpow, ← liftFromNegPoly_foldr_negDeriv, List.foldr_map, straighteningPoly_def, hstart,
      hdeg5]
  have htail_deg : tailExp.degree = 5 := by
    rw [degree_embedNegExponents, ← expDegree_eq_degree]
    simp
  have htail_pure : ∀ x ∈ tailExp.support, IsNegPBWIndex x :=
    support_embedNegExponents_pure tailNeg
  rw [MvPolynomial.mem_support_iff]
  have hcoeff_chain : (D.triangularBasis.pbwEquiv g_nr).coeff tailExp =
      (straighteningPoly D typeAStartRoot (typeADiffOps 3 ℚ) sl4NonReducedViolation).coeff
        tailNeg := by
    have hc1 : (homogeneousComponent 5 (D.triangularBasis.pbwEquiv g_nr)).coeff tailExp =
        (D.triangularBasis.pbwEquiv g_nr).coeff tailExp := by
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left htail_deg]
    have hc2 : (projPure IsNegPBWIndex
        (homogeneousComponent 5 (D.triangularBasis.pbwEquiv g_nr))).coeff tailExp =
        (homogeneousComponent 5 (D.triangularBasis.pbwEquiv g_nr)).coeff tailExp :=
      coeff_projPure_of_pure _ htail_pure
    rw [← hc1, ← hc2, hproj_eq, coeff_liftFromNegPoly_embedNegExponents]
  rw [hcoeff_chain]
  exact hpoly_coeff_ne

/-- **Case-1 Statement Discrepancy Witness 1 (`main.tex:86`)**: the literal formula
`α.1.1 ≤ α.1.2 ∧ α.1.2 ≤ β.1.2` (`i ≤ j ∧ j ≤ ℓ`) printed on `main.tex:86` is not antisymmetric on
`TypeAPosRoot 2`. -/
theorem erratum_dyck_order_not_antisymm :
    let litLE (α β : TypeAPosRoot 2) : Prop := α.1.1 ≤ α.1.2 ∧ α.1.2 ≤ β.1.2
    ∃ α β : TypeAPosRoot 2, α ≠ β ∧ litLE α β ∧ litLE β α :=
  ⟨⟨(0, 1), by decide⟩, ⟨(1, 1), by decide⟩, by decide, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩⟩

private theorem typeA_coroot_eq_sum (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {D₀ : TriangularLieData K (sl (Fin (n + 1)) K) (specialLinearDiagonalCartan n K)
      (specialLinearKillingBase n K) (TypeAPosRoot n) n}
    (hD₀ : D₀ = typeATriangularLieData n K) (α : TypeAPosRoot n) :
    (IsKilling.rootSystem (specialLinearDiagonalCartan n K)).coroot
      (D₀.posRootEquiv α : (specialLinearDiagonalCartan n K).root) =
      ∑ r ∈ Finset.Icc α.1.1 α.1.2, D₀.simpleCoroot r := by
  subst hD₀
  apply Subtype.ext
  rw [typeATriangularLieData_posRootEquiv, coe_typeAPosRootEquiv_apply,
    coroot_specialLinearRootEquivPairs, Submodule.coe_sum]
  simp only [val_typeASimpleCoroot, typeAPosPair_fst, typeAPosPair_snd]
  rw [← TauCeti.sum_Icc_specialLinearCoroot n K α.1.1 α.1.2 α.2]
  exact Finset.sum_congr rfl fun r _ ↦ TauCeti.specialLinearCorootBasis_apply n K r

private theorem typeA_allPosCoroots_not_minimal_of_two_le (n : ℕ) (hn : 2 ≤ n)
    (K : Type*) [Field K] [CharZero K]
    [LinearOrder (TriangularPBWIndex (TypeAPosRoot n) n)]
    [WellFoundedGT (TriangularPBWIndex (TypeAPosRoot n) n)]
    (P : StraighteningGroebnerPackage K (sl (Fin (n + 1)) K) (specialLinearDiagonalCartan n K)
      (specialLinearKillingBase n K) (TypeAPosRoot n) n)
    (hP : P.lieData = typeATriangularLieData n K) (m : Fin n → ℕ) :
    ¬ IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex P.lieData.triangularBasis
        (definingIdeal (specialLinearKillingBase n K) (P.weightOfCoord m))
        (P.groebnerSetAllPosCoroots m) := by
  intro hmin
  classical
  rw [isMinimalPBWLeftGrobnerBasis_def] at hmin
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀_ne_i₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let α₀₁ : TypeAPosRoot n := ⟨(i₀, i₁), by simp [i₀, i₁, Fin.le_def]⟩
  let lam := P.weightOfCoord m
  let g_coroot (i : Fin n) :=
    ι K (P.lieData.simpleCoroot i).val - algebraMap K _ (lam (P.lieData.simpleCoroot i))
  let c₀₁ := (IsKilling.rootSystem (specialLinearDiagonalCartan n K)).coroot
    (P.lieData.posRootEquiv α₀₁ : (specialLinearDiagonalCartan n K).root)
  let g₀₁ := ι K c₀₁.val - algebraMap K _ (lam c₀₁)
  have hg_mem : ∀ i : Fin n, g_coroot i ∈ P.groebnerSetAllPosCoroots m := fun i ↦ by
    rw [P.groebnerSetAllPosCoroots_def, P.groebnerCartanAllPosSet_def]
    refine Or.inl (Or.inr ⟨P.simplePosRoot i, ?_⟩)
    dsimp only [g_coroot, lam]
    rw [P.posRootEquiv_simplePosRoot i, ← P.lieData.simpleCoroot_def i]
  have hg₀₁_mem : g₀₁ ∈ P.groebnerSetAllPosCoroots m := by
    rw [P.groebnerSetAllPosCoroots_def, P.groebnerCartanAllPosSet_def]
    exact Or.inl (Or.inr ⟨α₀₁, rfl⟩)
  have hIcc : Finset.Icc i₀ i₁ = ({i₀, i₁} : Finset (Fin n)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Fin.le_def, Fin.ext_iff,
      i₀, i₁]
    omega
  have hcoroot₀₁ : c₀₁ = P.lieData.simpleCoroot i₀ + P.lieData.simpleCoroot i₁ := by
    dsimp only [c₀₁]
    rw [typeA_coroot_eq_sum n K hP α₀₁]
    change ∑ r ∈ Finset.Icc i₀ i₁, P.lieData.simpleCoroot r = _
    rw [hIcc, Finset.sum_pair hi₀_ne_i₁]
  have hpbw_cartan : ∀ i : Fin n,
      P.lieData.triangularBasis.pbwEquiv (ι K (P.lieData.simpleCoroot i).val) =
        monomial (Finsupp.single (.cartan i) 1) 1 := fun i ↦ by
    rw [← P.lieData.triangularBasis_cartan, ← pow_one (ι K _),
      ← P.lieData.triangularBasis.pbwBasis_single,
      P.lieData.triangularBasis.pbwEquiv_apply, P.lieData.triangularBasis.pbwEval_pbwBasis]
  have hpbw_const : ∀ c : K,
      P.lieData.triangularBasis.pbwEquiv (algebraMap K _ c) = monomial 0 c := fun c ↦ by
    rw [Algebra.algebraMap_eq_smul_one, ← P.lieData.triangularBasis.pbwBasis_zero, map_smul,
      P.lieData.triangularBasis.pbwEquiv_apply, P.lieData.triangularBasis.pbwEval_pbwBasis,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  let e₀ : TriangularPBWIndex (TypeAPosRoot n) n →₀ ℕ := Finsupp.single (.cartan i₀) 1
  let e₁ : TriangularPBWIndex (TypeAPosRoot n) n →₀ ℕ := Finsupp.single (.cartan i₁) 1
  have hg_pbw : ∀ i : Fin n, P.lieData.triangularBasis.pbwEquiv (g_coroot i) =
      monomial (Finsupp.single (.cartan i) 1) 1 -
        monomial 0 (lam (P.lieData.simpleCoroot i)) :=
    fun i ↦ by dsimp only [g_coroot]; rw [map_sub, hpbw_cartan, hpbw_const]
  have hg₀₁_pbw : P.lieData.triangularBasis.pbwEquiv g₀₁ =
      monomial e₀ 1 + monomial e₁ 1 -
        monomial 0 (lam (P.lieData.simpleCoroot i₀ + P.lieData.simpleCoroot i₁)) := by
    dsimp only [g₀₁, e₀, e₁]
    rw [hcoroot₀₁, AddMemClass.coe_add, map_add, map_sub, map_add, hpbw_cartan, hpbw_cartan,
      hpbw_const]
  have he₀_ne_e₁ : e₀ ≠ e₁ := fun h ↦ by
    have hc := DFunLike.congr_fun h (.cartan i₀)
    simp [e₀, e₁, hi₀_ne_i₁] at hc
  have h0_ne_e₀ : (0 : TriangularPBWIndex (TypeAPosRoot n) n →₀ ℕ) ≠ e₀ := fun h ↦ by
    have hc := DFunLike.congr_fun h (.cartan i₀)
    simp [e₀] at hc
  have h0_ne_e₁ : (0 : TriangularPBWIndex (TypeAPosRoot n) n →₀ ℕ) ≠ e₁ := fun h ↦ by
    have hc := DFunLike.congr_fun h (.cartan i₁)
    simp [e₁] at hc
  have hne_g0 : g_coroot i₀ ≠ g₀₁ := fun heq ↦ by
    have hc := congrArg (fun u ↦ (P.lieData.triangularBasis.pbwEquiv u).coeff e₁) heq
    rw [hg_pbw i₀, hg₀₁_pbw] at hc
    change (monomial e₀ (1 : K) - monomial 0 (lam (P.lieData.simpleCoroot i₀))).coeff e₁ =
      (monomial e₀ 1 + monomial e₁ 1 -
        monomial 0 (lam (P.lieData.simpleCoroot i₀ + P.lieData.simpleCoroot i₁))).coeff e₁ at hc
    simp [MvPolynomial.coeff_monomial, he₀_ne_e₁, h0_ne_e₁] at hc
  have hne_g1 : g_coroot i₁ ≠ g₀₁ := fun heq ↦ by
    have hc := congrArg (fun u ↦ (P.lieData.triangularBasis.pbwEquiv u).coeff e₀) heq
    rw [hg_pbw i₁, hg₀₁_pbw] at hc
    change (monomial e₁ (1 : K) - monomial 0 (lam (P.lieData.simpleCoroot i₁))).coeff e₀ =
      (monomial e₀ 1 + monomial e₁ 1 -
        monomial 0 (lam (P.lieData.simpleCoroot i₀ + P.lieData.simpleCoroot i₁))).coeff e₀ at hc
    simp [MvPolynomial.coeff_monomial, he₀_ne_e₁.symm, h0_ne_e₀] at hc
  set m0 := TauCeti.MonomialOrder.degRevLex (σ := TriangularPBWIndex (TypeAPosRoot n) n)
  have hdeg_g : ∀ i : Fin n,
      pbwDegree m0 P.lieData.triangularBasis (g_coroot i) = Finsupp.single (.cartan i) 1 :=
    fun i ↦ by
      rw [pbwDegree_def, hg_pbw i]
      by_cases hc0 : lam (P.lieData.simpleCoroot i) = 0
      · simp [hc0, m0.degree_monomial]
      · rw [m0.degree_sub_of_lt]
        · simp [m0.degree_monomial]
        · rw [m0.degree_monomial, m0.degree_monomial, ite_eq_right one_ne_zero, ite_eq_right hc0,
            TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff]
          exact Or.inl (by simp)
  have hdeg₀₁_of : ∀ {a b : TriangularPBWIndex (TypeAPosRoot n) n →₀ ℕ},
      a.degree = 1 →
      m0.degree (monomial e₀ (1 : K) + monomial e₁ 1) = a →
      b = a →
      pbwDegree m0 P.lieData.triangularBasis g₀₁ = b := fun {a b} ha hd_sum hba ↦ by
    subst hba
    rw [pbwDegree_def, hg₀₁_pbw]
    by_cases hc0 : lam (P.lieData.simpleCoroot i₀ + P.lieData.simpleCoroot i₁) = 0
    · simpa [hc0] using hd_sum
    · rw [m0.degree_sub_of_lt]
      · exact hd_sum
      · rw [hd_sum, m0.degree_monomial, ite_eq_right hc0,
          TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff]
        exact Or.inl (by simp [ha])
  rcases lt_or_gt_of_ne (m0.toSyn.injective.ne he₀_ne_e₁) with hlt | hgt
  · have hd_sum : m0.degree (monomial e₀ (1 : K) + monomial e₁ 1) = e₁ := by
      rw [add_comm, m0.degree_add_of_lt]
      · simp [m0.degree_monomial]
      · simpa [m0.degree_monomial] using hlt
    have hdeg₀₁ := hdeg₀₁_of (by simp [e₁]) hd_sum rfl
    have hdeg_g1 : pbwDegree m0 P.lieData.triangularBasis (g_coroot i₁) = e₁ := hdeg_g i₁
    exact hmin.2.2 (g_coroot i₁) (hg_mem i₁) g₀₁ hg₀₁_mem hne_g1 (by rw [hdeg_g1, hdeg₀₁])
  · have hd_sum : m0.degree (monomial e₀ (1 : K) + monomial e₁ 1) = e₀ := by
      rw [m0.degree_add_of_lt]
      · simp [m0.degree_monomial]
      · simpa [m0.degree_monomial] using hgt
    have hdeg₀₁ := hdeg₀₁_of (by simp [e₀]) hd_sum rfl
    have hdeg_g0 : pbwDegree m0 P.lieData.triangularBasis (g_coroot i₀) = e₀ := hdeg_g i₀
    exact hmin.2.2 (g_coroot i₀) (hg_mem i₀) g₀₁ hg₀₁_mem hne_g0 (by rw [hdeg_g0, hdeg₀₁])

/-- **Case-1 Statement Discrepancy Witness 2 (`main.tex:162`)**: including all positive coroots
(`groebnerSetAllPosCoroots`) violates minimality in $\mathfrak{sl}_3(\mathbb{Q})$ at
$\lambda = \omega_1 + \omega_2$. -/
theorem erratum_allPosCoroots_not_minimal_sl3 :
    let P := typeAGroebnerPackage 2 ℚ (canonicalGoodOrderTypeA 2)
    let _ : LinearOrder (TriangularPBWIndex (TypeAPosRoot 2) 2) :=
      triangularPBWLinearOrder (canonicalGoodOrderTypeA 2).linOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeAPosRoot 2) 2) := Finite.to_wellFoundedGT
    ¬ IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex
        (typeATriangularLieData 2 ℚ).triangularBasis
        (definingIdeal (specialLinearKillingBase 2 ℚ) (P.weightOfCoord ![1, 1]))
        (P.groebnerSetAllPosCoroots ![1, 1]) := by
  intro P _ _
  have hP : P.lieData = typeATriangularLieData 2 ℚ :=
    typeAGroebnerPackage_lieData 2 ℚ (canonicalGoodOrderTypeA 2)
  rw [← hP]
  exact typeA_allPosCoroots_not_minimal_of_two_le 2 le_rfl ℚ P hP ![1, 1]

/-- **Case-1 Statement Discrepancy Witness 3 (`main.tex:108, 165-166`)**: for
$\mathfrak{sl}_3(\mathbb{Q})$ at $\lambda = \omega_1 + \omega_2$ (`m = ![1, 1]`), the literal
formula $|\lambda_1 - \lambda_1| + 1 = 1$ gives $f_{\alpha_1}^1 \notin I_\lambda$, whereas the
intended bound $\lambda_1 - \lambda_2 + 1 = m_1 + 1 = 2$ gives $f_{\alpha_1}^2 \in I_\lambda$. -/
theorem erratum_literal_abs_sub_not_in_ideal_sl3 :
    let P := typeAGroebnerPackage 2 ℚ (canonicalGoodOrderTypeA 2)
    let D := typeATriangularLieData 2 ℚ
    let m : Fin 2 → ℕ := ![1, 1]
    typeAPartition m 0 - typeAPartition m 0 + 1 = 1 ∧
      typeAPartition m 0 - typeAPartition m 1 + 1 = 2 ∧
      (ι ℚ (D.rootVecF (typeASimpleRoot 0)) ^ 1 :
        _root_.UniversalEnvelopingAlgebra ℚ (sl (Fin 3) ℚ)) ∉
        definingIdeal (specialLinearKillingBase 2 ℚ) (P.weightOfCoord m) ∧
      (ι ℚ (D.rootVecF (typeASimpleRoot 0)) ^ 2 :
        _root_.UniversalEnvelopingAlgebra ℚ (sl (Fin 3) ℚ)) ∈
        definingIdeal (specialLinearKillingBase 2 ℚ) (P.weightOfCoord m) := by
  intro P D m
  let _ : LinearOrder (TypeAPosRoot 2) :=
    dualPosRootLinearOrder (canonicalGoodOrderTypeA 2).linOrder
  refine ⟨by rw [typeAPartition_def]; dsimp only [m]; decide,
    by rw [typeAPartition_def, typeAPartition_def]; dsimp only [m]; decide, ?_, ?_⟩
  · intro hmem
    let s₁ : TypeAPosRoot 2 →₀ ℕ := Finsupp.single (typeASimpleRoot 0) 1
    have hs₁_fflv : s₁ ∈ P.fflvSet m := by
      rw [show P.fflvSet m = typeAFFLVSet m by simp [P], mem_typeAFFLVSet_iff]
      intro i j hij p
      have hsub : ∑ α ∈ p.roots.toFinset, s₁ α ≤ 1 := by
        by_cases hmem_p : typeASimpleRoot 0 ∈ p.roots.toFinset
        · rw [Finset.sum_eq_single (typeASimpleRoot 0)
            (fun α _ hne ↦ by simp [s₁, Ne.symm hne])
            (fun h ↦ absurd hmem_p h)]
          simp [s₁]
        · rw [Finset.sum_eq_zero fun α hα ↦ by
            have hne : α ≠ typeASimpleRoot 0 := fun h ↦ hmem_p (h ▸ hα)
            simp [s₁, Ne.symm hne]]
          decide
      have hb_pos : 1 ≤ typeADyckBound m i j := by
        fin_cases i <;> fin_cases j <;> dsimp only [m] at *
        · rw [typeADyckBound_def]; decide
        · rw [typeADyckBound_def]; decide
        · exact absurd hij (by decide)
        · rw [typeADyckBound_def]; decide
      omega
    have hvec_eq : P.fflvPBWModuleBasis m ⟨s₁, hs₁_fflv⟩ =
        evalNeg (specialLinearKillingBase 2 ℚ) (P.weightOfCoord m)
          (P.lieData.negBasis.pbwBasis s₁) :=
      P.fflvPBWModuleBasis_apply m ⟨s₁, hs₁_fflv⟩
    have hpbw1 : P.lieData.negBasis.pbwBasis s₁ =
        ι ℚ (⟨D.rootVecF (typeASimpleRoot 0),
          D.rootVecF_mem_negativeNilradical (typeASimpleRoot 0)⟩ : negativeNilradical _ _) := by
      have hnb : P.lieData.negBasis (typeASimpleRoot 0) =
          ⟨D.rootVecF (typeASimpleRoot 0), D.rootVecF_mem_negativeNilradical _⟩ :=
        Subtype.ext (by simp [P, D])
      simp [s₁, hnb]
    have heval0 : evalNeg (specialLinearKillingBase 2 ℚ) (P.weightOfCoord m)
        (P.lieData.negBasis.pbwBasis s₁) = 0 := by
      rw [hpbw1, evalNeg_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι]
      simpa [mem_definingIdeal_iff, pow_one] using hmem
    exact (P.fflvPBWModuleBasis m).ne_zero ⟨s₁, hs₁_fflv⟩ (hvec_eq.trans heval0)
  · have hmem_G : straighteningElem D typeAStartRoot (typeADiffOps 2 ℚ)
        ((m (0 : Fin 2) + 1) • Finsupp.single (typeASimpleRoot (0 : Fin 2)) 1) ∈
        typeAGroebnerSet 2 ℚ (canonicalGoodOrderTypeA 2) m := by
      rw [typeAGroebnerSet_def, P.groebnerSet_def, P.groebnerNegSet_def]
      exact Or.inr ⟨_, (typeA_simple_pow_start_and_diff 2 ℚ m (0 : Fin 2)).1,
        by simp [P, D, typeAGroebnerPackage]⟩
    have hspan := typeA_span_groebnerSet_eq_definingIdeal 2 ℚ (canonicalGoodOrderTypeA 2) m
    have hin : straighteningElem D typeAStartRoot (typeADiffOps 2 ℚ)
        ((m (0 : Fin 2) + 1) • Finsupp.single (typeASimpleRoot (0 : Fin 2)) 1) ∈
        definingIdeal (specialLinearKillingBase 2 ℚ) (P.weightOfCoord m) :=
      hspan ▸ Submodule.subset_span hmem_G
    obtain ⟨_, hst, hdf⟩ := typeA_simple_pow_start_and_diff 2 ℚ m (0 : Fin 2)
    have hexp : expDegree
        ((m (0 : Fin 2) + 1) • Finsupp.single (typeASimpleRoot (0 : Fin 2)) 1) = 2 := by simp [m]
    rwa [straighteningElem_def, hdf, List.foldr_nil, hst, hexp] at hin

end ConcreteWitnesses

end Papers.arxiv_2401_01634
