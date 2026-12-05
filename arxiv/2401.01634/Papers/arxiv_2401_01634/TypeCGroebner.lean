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

public import Papers.arxiv_2401_01634.TypeCStraightening

import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Minimal Gröbner Bases for Simple $\mathfrak{sp}_{2n}$-Modules (Type $C_n$)

Proves linear independence of the fundamental FFLV monomials in $\bigwedge^{k+1}(K^{2n})$,
instantiates `StraighteningGroebnerPackage` for $\mathfrak{sp}_{2n}(K)$ and every good root ordering
`g : GoodOrderTypeC n`, establishes the Type $C_n$ specializations of the Introductory Theorem,
Theorem 2.1, the FFLV ideal generator presentation (`main.tex:104`), Definition 2.4, Theorem 2.5,
and Corollary 2.6, and formalizes concrete $\mathfrak{sp}_4(\mathbb{Q})$ witnesses together with
the Case-1 long-end starting-root counterexample (`main.tex:164, 208`).

## Main declarations

* `Papers.«arxiv-2401.01634».typeC_fundamental_evalNeg_linearIndependent`: linear independence of
  fundamental FFLV PBW monomials in $V(\omega_k)$ for $\mathfrak{sp}_{2n}(K)$ via
  $\bigwedge^{k+1}(K^{2n})$.
* `Papers.«arxiv-2401.01634».typeCGroebnerPackage`: bundled `StraighteningGroebnerPackage` for
  $\mathfrak{sp}_{2n}(K)$ under any `g : GoodOrderTypeC n`.
* `Papers.«arxiv-2401.01634».typeCGroebnerSet`: minimal Gröbner basis $M_\lambda$ in Type $C_n$
  (Definition 2.4).
* `Papers.«arxiv-2401.01634».typeC_isMinimalPBWLeftGrobnerBasis` /
  `typeC_exists_minimalGrobnerBasis_of_isDominantIntegral` /
  `typeC_inducedStandardBasis_eq_fflvBasis`: Theorem 2.5 and Introductory Theorem in Type $C_n$.
* `Papers.«arxiv-2401.01634».typeC_fflvDegenerateBasis` / `typeC_fflvOrderedModuleBasis` /
  `typeC_pbwDegenerateIdeal_eq_span_fflv`: Theorem 2.1 and ideal generators of $I^a(\lambda)$ in
  Type $C_n$.
* `Papers.«arxiv-2401.01634».typeC_isMinimalPBWLeftGrobnerBasis_kaLeftIdeal` /
  `typeC_isMinimalPBWLeftGrobnerBasis_kaDefiningIdeal`: Corollary 2.6 in Type $C_n$.
* `Papers.«arxiv-2401.01634».sp4_minimalGrobnerBasis_witness` &
  `Papers.«arxiv-2401.01634».erratum_sp4_short_root_pow_not_in_ideal`: concrete
  $\mathfrak{sp}_4(\mathbb{Q})$ witnesses.

## Source correspondence

* Section 1 (`main.tex:46-48`), Section 2.1 (`main.tex:96-104, 128-140`), Section 2.2
  (`\label{defn-gb}`, `\label{thm:main}`, Corollary 2.6), and Section 3 (`\label{sec-main}`) of
  `arXiv:2401.01634v1`, verified under standard Lean axioms.

## Formalization notes

* Formalizes `erratum_sp4_short_root_pow_not_in_ideal` (`main.tex:164, 208`), proving over
  $\mathfrak{sp}_4(\mathbb{Q})$ at $\lambda = \omega_2$ that $2 e_{\alpha_{\mathrm{short}}} \in
  \mathrm{minViol}(\omega_2)$ has $f_{\alpha_{\mathrm{short}}}^2 \notin I_{\omega_2}$, whereas the
  repaired starting power $f_{\alpha_{\mathrm{long}}}^2 \in I_{\omega_2}$ straightens to the monic
  generator in `typeCGroebnerSet`.
-/

public section

namespace Papers.arxiv_2401_01634

open LieAlgebra LieModule Module UniversalEnvelopingAlgebra
open LieAlgebra.Symplectic
open MvPolynomial (monomial)
open TauCeti (irreducibleQuotient IsDominantIntegral positiveNilradical negativeNilradical
  borelSubalgebra)
open TauCeti.GLSymplecticFin (RootSubgroupIndex)
open TauCeti.UniversalEnvelopingAlgebra (representation)
open scoped Matrix MonomialOrder

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] exteriorPower.glLieRingModule exteriorPower.glLieModule

/-! ### Part 1: Polytope Helpers & Fundamental Linear Independence in Type $C_n$ -/

section TypeCFundamental

/-- At weight `0`, `typeCFFLVSet 0 = {0}`. -/
theorem typeCFFLVSet_zero (n : ℕ) : typeCFFLVSet (0 : Fin n → ℕ) = {0} := by
  ext s
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hs ↦ ?_, fun h ↦ h ▸ zero_mem_typeCFFLVSet 0⟩
  rw [mem_typeCFFLVSet_iff] at hs
  ext α
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨M, hh, hl, hp, hsub⟩ := exists_chain_list_between (C := {α})
    (by simp) (typeCSimpleRoot_le_typeCHighestSubRoot (le_rfl : α.1.1 ≤ α.1.1))
    (fun γ hγ ↦ by
      rw [Finset.mem_singleton.mp hγ, typeCPosRoot_le_iff]
      exact ⟨by simp, by simpa using α.2.1⟩)
    (fun γ hγ ↦ by
      rw [Finset.mem_singleton.mp hγ, typeCPosRoot_le_iff]
      exact ⟨by simp, by simpa using α.2.2⟩)
  let p : TypeCDyckPath n α.1.1 α.1.1 := ⟨true, M, hh, hl, hp⟩
  have hle := hs α.1.1 α.1.1 le_rfl p
  have hα_mem : α ∈ p.roots.toFinset := List.mem_toFinset.mpr (hsub α (Finset.mem_singleton_self α))
  have hsingle := Finset.single_le_sum (f := fun γ ↦ s γ) (fun _ _ ↦ Nat.zero_le _) hα_mem
  rw [typeCDyckBound_zero] at hle
  exact Nat.eq_zero_of_le_zero (hsingle.trans hle)

/-- `s ∈ typeCFFLVSet m` if and only if no minimal violation `t ∈ typeCMinimalViolations m`
divides `s` componentwise. -/
theorem mem_typeCFFLVSet_iff_forall_minViol {n : ℕ} (m : Fin n → ℕ) (s : TypeCPosRoot n →₀ ℕ) :
    s ∈ typeCFFLVSet m ↔ ∀ t ∈ typeCMinimalViolations m, ¬ (t ≤ s) := by
  refine ⟨fun hs t ht hts ↦ ?_, fun hall ↦ ?_⟩
  · rw [mem_typeCMinimalViolations_iff] at ht
    obtain ⟨i, j, hij, p, hsupp, hdeg⟩ := ht.1
    have hsum_t : ∑ α ∈ p.roots.toFinset, t α = expDegree t :=
      (expDegree_eq_sum_toFinset hsupp).symm
    have hle_ts : ∑ α ∈ p.roots.toFinset, t α ≤ ∑ α ∈ p.roots.toFinset, s α :=
      Finset.sum_le_sum fun α _ ↦ hts α
    have hle_s := (mem_typeCFFLVSet_iff.mp hs) i j hij p
    omega
  · by_contra hnot
    obtain ⟨t, ht, hts⟩ := exists_mem_typeCMinimalViolations_le hnot
    exact hall t ht hts

/-- Ordered symplectic basis bijection `Fin n ⊕ Fin n ≃ Fin (2 * n)` sending `.inl i ↦ i` and
`.inr i ↦ 2n - 1 - i` so that raising root vectors of `sp (Fin n) K` become strictly
upper-triangular. -/
def spCoordEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | .inl i => ⟨i.1, by omega⟩
    | .inr i => ⟨2 * n - 1 - i.1, by omega⟩
  invFun x :=
    if hx : x.1 < n then .inl ⟨x.1, hx⟩
    else .inr ⟨2 * n - 1 - x.1, by omega⟩
  left_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr i =>
      have hnot : ¬ (2 * n - 1 - i.1 < n) := by have := i.isLt; omega
      simp only [hnot, ↓reduceDIte, Sum.inr.injEq]
      exact Fin.ext (by dsimp; have := i.isLt; omega)
  right_inv x := by
    dsimp only
    split_ifs with hx
    · exact Fin.ext rfl
    · simp only
      exact Fin.ext (by dsimp; have := x.isLt; omega)

@[simp] theorem spCoordEquiv_inl_val {n : ℕ} (i : Fin n) :
    (spCoordEquiv n (.inl i)).1 = i.1 := id rfl

@[simp] theorem spCoordEquiv_inr_val {n : ℕ} (i : Fin n) :
    (spCoordEquiv n (.inr i)).1 = 2 * n - 1 - i.1 := id rfl

private theorem reindex_single {α β R : Type*} [DecidableEq α] [DecidableEq β] [Semiring R]
    (e : α ≃ β) (a b : α) (c : R) :
    Matrix.reindex e e (Matrix.single a b c) = Matrix.single (e a) (e b) c := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.single_apply]
  have h1 : a = e.symm x ↔ e a = x :=
    ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by rw [← h, e.symm_apply_apply]⟩
  have h2 : b = e.symm y ↔ e b = y :=
    ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by rw [← h, e.symm_apply_apply]⟩
  simp [h1, h2]

private theorem reindex_add {α β R : Type*} [Add R] (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e (A + B) = Matrix.reindex e e A + Matrix.reindex e e B := by
  ext x y; rfl

private theorem reindex_sub {α β R : Type*} [Sub R] (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e (A - B) = Matrix.reindex e e A - Matrix.reindex e e B := by
  ext x y; rfl

private noncomputable def spToMatLieHom (n : ℕ) (K : Type*) [CommRing K] :
    sp (Fin n) K →ₗ⁅K⁆ Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
  (Matrix.reindexLieEquiv (spCoordEquiv n)).toLieHom.comp (sp (Fin n) K).incl

private theorem spToMatLieHom_apply (n : ℕ) (K : Type*) [CommRing K] (X : sp (Fin n) K) :
    spToMatLieHom n K X = Matrix.reindex (spCoordEquiv n) (spCoordEquiv n) X.1 :=
  id rfl

@[instance_reducible]
private noncomputable def spExtLieRingModule (n d : ℕ) (K : Type*) [CommRing K] :
    LieRingModule (sp (Fin n) K) (⋀[K]^d (Fin (2 * n) → K)) :=
  LieRingModule.compLieHom _ ((exteriorPower.glLieMap d).comp (spToMatLieHom n K))

private theorem spExtLieModule (n d : ℕ) (K : Type*) [CommRing K] :
    let _ := spExtLieRingModule n d K
    LieModule K (sp (Fin n) K) (⋀[K]^d (Fin (2 * n) → K)) := by
  intro _
  exact LieModule.compLieHom _ ((exteriorPower.glLieMap d).comp (spToMatLieHom n K))

private theorem spExt_lie_eq (n d : ℕ) (K : Type*) [CommRing K] (X : sp (Fin n) K)
    (w : ⋀[K]^d (Fin (2 * n) → K)) :
    let _ := spExtLieRingModule n d K
    ⁅X, w⁆ = ⁅spToMatLieHom n K X, w⁆ :=
  id rfl

private noncomputable def sortSupportTypeC {PosRoot : Type*} [LinearOrder PosRoot]
    (s : PosRoot →₀ ℕ) : List PosRoot :=
  s.support.sort (· ≤ ·)

private theorem sortSupportTypeC_nodup {PosRoot : Type*} [LinearOrder PosRoot]
    (s : PosRoot →₀ ℕ) : (sortSupportTypeC s).Nodup :=
  Finset.sort_nodup _ _

private theorem mem_sortSupportTypeC {PosRoot : Type*} [LinearOrder PosRoot]
    (s : PosRoot →₀ ℕ) (α : PosRoot) : α ∈ sortSupportTypeC s ↔ α ∈ s.support :=
  Finset.mem_sort _

private theorem sqScore_spFlip_gt {n : ℕ} {u v : Fin (2 * n)} (huv : u < v)
    (hsum : u.1 + v.1 < 2 * n - 1) :
    spFlip u ≠ spFlip v ∧
      ((v : ℕ) : ℤ) ^ 2 - ((u : ℕ) : ℤ) ^ 2 <
        ((spFlip u : ℕ) : ℤ) ^ 2 - ((spFlip v : ℕ) : ℤ) ^ 2 := by
  have hlt_nat : u.1 < v.1 := Fin.lt_def.mp huv
  have hu_lt : u.1 < 2 * n := u.isLt
  have hv_lt : v.1 < 2 * n := v.isLt
  refine ⟨fun heq ↦ by
    have hv_eq := congrArg Fin.val heq
    simp only [spFlip_val] at hv_eq; omega, ?_⟩
  simp only [spFlip_val]
  have hfu : ((2 * n - 1 - u.1 : ℕ) : ℤ) = (2 * n - 1 : ℤ) - (u.1 : ℤ) := by omega
  have hfv : ((2 * n - 1 - v.1 : ℕ) : ℤ) = (2 * n - 1 : ℤ) - (v.1 : ℤ) := by omega
  rw [hfu, hfv]
  have h1 : (1 : ℤ) ≤ (v.1 : ℤ) - (u.1 : ℤ) := by omega
  have h2 : (1 : ℤ) ≤ (2 * n - 1 : ℤ) - ((u.1 : ℤ) + (v.1 : ℤ)) := by omega
  nlinarith

/-- Linear independence of the fundamental FFLV PBW monomials in $V(\omega_k)$ for
$\mathfrak{sp}_{2n}(K)$, proved via the exterior power $\bigwedge^{k+1}(K^{2n})$ in the ordered
symplectic basis `spCoordEquiv n`. -/
theorem typeC_fundamental_evalNeg_linearIndependent (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeC n) (k : Fin n) :
    let _ : LinearOrder (TypeCPosRoot n) := dualPosRootLinearOrder g.linOrder
    let D := typeCTriangularLieData n K
    LinearIndependent K (fun s : typeCFFLVSet (Pi.single k 1) ↦
      evalNeg (spKillingBase n K) (D.fundWeight k) (D.negBasis.pbwBasis s.1)) := by
  intro _ D
  let lo : LinearOrder (TypeCPosRoot n) := dualPosRootLinearOrder g.linOrder
  let d : ℕ := k.1 + 1
  let m : ℕ := 2 * n
  have hd : d ≤ m := by have := k.isLt; omega
  let _ : LieRingModule (sp (Fin n) K) (⋀[K]^d (Fin m → K)) := spExtLieRingModule n d K
  have _ : LieModule K (sp (Fin n) K) (⋀[K]^d (Fin m → K)) := spExtLieModule n d K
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
  have hlie_upper : ∀ {p q : Fin m}, p < q → ⁅Matrix.single p q (1 : K), w₀⁆ = 0 :=
    fun {p q} hpq ↦ by
      rw [hw₀_bw]
      exact exteriorPower.lie_single_basisWedge_eq_zero_of_ne_of_mem_imp_mem S₀ hS₀ hpq.ne
        fun hq ↦ (mem_S₀ p).mpr (Nat.lt_trans (Fin.lt_def.mp hpq) ((mem_S₀ q).mp hq))
  have hcartan_unit : ∀ a : Fin n,
      ⁅(spCartanUnit n K a : sp (Fin n) K), w₀⁆ = (if a ≤ k then (1 : K) else 0) • w₀ := fun a ↦ by
    rw [spExt_lie_eq, spToMatLieHom_apply, val_spCartanUnit, reindex_sub, reindex_single,
      reindex_single, sub_lie, hw₀_bw, exteriorPower.lie_single_self_basisWedge,
      exteriorPower.lie_single_self_basisWedge, ← sub_smul]
    congr 1
    have hinl : spCoordEquiv n (.inl a) ∈ S₀ ↔ a ≤ k := by
      rw [mem_S₀, spCoordEquiv_inl_val, Fin.le_def]; dsimp [d]; omega
    have hinr : spCoordEquiv n (.inr a) ∉ S₀ := by
      rw [mem_S₀, spCoordEquiv_inr_val]; dsimp [d]; have := a.isLt; have := k.isLt; omega
    by_cases hak : a ≤ k <;> simp [hinl, hinr, hak]
  have hw₀_hw : TauCeti.IsHighestWeightVector (spKillingBase n K) (D.fundWeight k) w₀ :=
    isHighestWeightVector_of_simpleCoroot_and_rootVecE D (B.ne_zero (mkPowersetCard S₀ hS₀))
      (fun i ↦ by
        rw [D.fundWeight_apply_simpleCoroot]
        have hsc : D.simpleCoroot i = (typeCTriangularLieData n K).simpleCoroot i := rfl
        rw [hsc, typeCSimpleCoroot_eq]
        by_cases hi : i.1 + 1 < n
        · rw [dite_eq_left hi]
          change ⁅(spCartanUnit n K i : sp (Fin n) K) -
              (spCartanUnit n K ⟨i.1 + 1, hi⟩ : sp (Fin n) K), w₀⁆ = _
          rw [sub_lie, hcartan_unit, hcartan_unit, ← sub_smul]
          congr 1
          by_cases hik_eq : i = k
          · subst hik_eq
            have hnot : ¬ ((⟨i.1 + 1, hi⟩ : Fin n) ≤ i) := by simp [Fin.le_def]
            simp [hnot]
          · simp only [hik_eq, ↓reduceIte]
            by_cases hik : i ≤ k
            · have hlt : i.1 < k.1 :=
                lt_of_le_of_ne (Fin.le_def.mp hik) (Fin.val_ne_of_ne hik_eq)
              have hle2 : (⟨i.1 + 1, hi⟩ : Fin n) ≤ k := Fin.le_def.mpr hlt
              simp [hik, hle2]
            · have hnot2 : ¬ ((⟨i.1 + 1, hi⟩ : Fin n) ≤ k) := fun h ↦
                hik (Fin.le_def.mpr (Nat.le_of_succ_le (Fin.le_def.mp h)))
              simp [hik, hnot2]
        · rw [dite_eq_right hi, hcartan_unit]
          congr 1
          have hi_last : i.1 = n - 1 := by have := i.isLt; omega
          by_cases hik_eq : i = k
          · subst hik_eq; simp
          · have hnot : ¬ (i ≤ k) := fun h ↦ hik_eq (Fin.ext (by
              have := Fin.le_def.mp h; have := k.isLt; omega))
            simp [hik_eq, hnot])
      (fun α ↦ by
        rw [spExt_lie_eq, spToMatLieHom_apply,
          show D.rootVecE α = typeCRootVecE n K α from typeCTriangularLieData_rootVecE n K α,
          typeCRootVecE_def, val_spRootVec]
        have hr := isSpPositiveSubgroup_typeCToSubgroup α
        cases hsub : typeCToSubgroup α with
        | positiveLong a =>
          rw [RootSubgroupIndex.tangentMatrix_positiveLong, reindex_single]
          exact hlie_upper (Fin.lt_def.mpr (by
            simp only [spCoordEquiv_inl_val, spCoordEquiv_inr_val]; have := a.isLt; omega))
        | difference a b hab =>
          rw [hsub] at hr
          have hab_lt : a < b := (isSpPositiveSubgroup_difference hab).mp hr
          rw [RootSubgroupIndex.tangentMatrix_difference, reindex_sub, reindex_single,
            reindex_single, sub_lie,
            hlie_upper (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hab_lt)),
            hlie_upper (Fin.lt_def.mpr (by
              simp only [spCoordEquiv_inr_val]
              have := Fin.lt_def.mp hab_lt; have := b.isLt; omega)),
            sub_zero]
        | positiveSum a b hab =>
          rw [RootSubgroupIndex.tangentMatrix_positiveSum, reindex_add, reindex_single,
            reindex_single, add_lie,
            hlie_upper (Fin.lt_def.mpr (by
              simp only [spCoordEquiv_inl_val, spCoordEquiv_inr_val]; have := a.isLt;
              have := b.isLt; omega)),
            hlie_upper (Fin.lt_def.mpr (by
              simp only [spCoordEquiv_inl_val, spCoordEquiv_inr_val]; have := a.isLt;
              have := b.isLt; omega)),
            add_zero]
        | negativeLong _ =>
          rw [hsub] at hr; exact absurd hr (not_isSpPositiveSubgroup_negativeLong _)
        | negativeSum _ _ _ =>
          rw [hsub] at hr; exact absurd hr (not_isSpPositiveSubgroup_negativeSum _))
  refine linearIndependent_evalNeg_of_highestWeightVector (spKillingBase n K) hw₀_hw
    (fun s : typeCFFLVSet (Pi.single k 1) ↦
      (let _ : LinearOrder (TypeCPosRoot n) := lo; D.negBasis.pbwBasis s.1)) ?_
  let u : TypeCPosRoot n → Fin m := fun α ↦ (typeCPrimaryPair α).1
  let v : TypeCPosRoot n → Fin m := fun α ↦ (typeCPrimaryPair α).2
  let M : TypeCPosRoot n → Matrix (Fin m) (Fin m) K := fun α ↦ spToMatLieHom n K (D.rootVecF α)
  have hfund : ∀ s : typeCFFLVSet (Pi.single k 1),
      (∀ α, s.1 α ≤ 1) ∧ (∀ α ∈ s.1.support, α.1.1 ≤ k ∧ typeCLeftEnd k ≤ α.1.2) ∧
        (∀ α ∈ s.1.support, ∀ β ∈ s.1.support, ¬ (α < β)) :=
    fun s ↦ (typeCFFLVSet_fundamental_iff k s.1).mp s.2
  have hA_props : ∀ s : typeCFFLVSet (Pi.single k 1),
      let A := s.1.support.image fun α ↦ (u α, v α)
      (∀ p ∈ A, p.1 ∈ S₀) ∧ (∀ p ∈ A, p.2 ∉ S₀) ∧
        (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) := fun s ↦ by
    obtain ⟨_, hrk, hanti⟩ := hfund s
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
      rw [mem_S₀]
      dsimp only [u, d]
      rw [typeCPrimaryPair_fst_val]
      exact Nat.lt_succ_of_le (Fin.le_def.mp (hrk α hα).1)
    · intro p hp hmem
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
      have hlt := (mem_S₀ _).mp hmem
      have hge : k.1 ≤ α.1.2.1 := by simpa [Fin.le_def] using (hrk α hα).2
      simp only [v, typeCPrimaryPair_snd_val, d] at hlt
      omega
    · intro p hp q hq hne ⟨hle1, hle2⟩
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hq
      have hαβ_ne : α ≠ β := fun heq ↦ hne (congrArg (fun γ ↦ (u γ, v γ)) heq)
      have h1 : α.1.1.1 ≤ β.1.1.1 := by
        simpa only [u, typeCPrimaryPair_fst_val] using Fin.le_def.mp hle1
      have h2 : α.1.2.1 + 1 ≤ β.1.2.1 + 1 := by
        simpa only [v, typeCPrimaryPair_snd_val] using Fin.le_def.mp hle2
      have hαβ_le : α ≤ β := (typeCPosRoot_le_iff α β).mpr
        ⟨Fin.le_def.mpr h1, Fin.le_def.mpr (Nat.le_of_succ_le_succ h2)⟩
      exact hanti α hα β hβ (lt_of_le_of_ne hαβ_le hαβ_ne)
  have hM_form : ∀ α : TypeCPosRoot n,
      ∃ (c₁ c₂ : K) (u' v' : Fin m), c₁ ≠ 0 ∧
        M α = c₁ • Matrix.single (v α) (u α) 1 + c₂ • Matrix.single v' u' 1 ∧
        (c₂ = 0 ∨ (v' ≠ u' ∧ (((v α : ℕ) : ℤ) ^ 2 - ((u α : ℕ) : ℤ) ^ 2 <
          ((v' : ℕ) : ℤ) ^ 2 - ((u' : ℕ) : ℤ) ^ 2))) := fun α ↦ by
    have huv_lt : u α < v α := (typeCPrimaryPair_bounds α).1
    have hM_unfold : M α = Matrix.reindex (spCoordEquiv n) (spCoordEquiv n)
        ((spRootOpposite (typeCToSubgroup α)).tangentMatrix 1) := by
      dsimp only [M, D]
      rw [spToMatLieHom_apply, typeCTriangularLieData_rootVecF, typeCRootVecF_def, val_spRootVec]
    rw [hM_unfold, typeCToSubgroup_def]
    split_ifs with hb hlong
    · refine ⟨1, -1, spFlip (v α), spFlip (u α), one_ne_zero, ?_, Or.inr ?_⟩
      · rw [spRootOpposite_difference, RootSubgroupIndex.tangentMatrix_difference,
          reindex_sub, reindex_single, reindex_single]
        have he_v : spCoordEquiv n (.inl ⟨α.1.2.1 + 1, by omega⟩) = v α :=
          Fin.ext (by simp [v])
        have he_u : spCoordEquiv n (.inl α.1.1) = u α := Fin.ext (by simp [u])
        have he_fu : spCoordEquiv n (.inr α.1.1) = spFlip (u α) :=
          Fin.ext (by simp [u, spFlip_val])
        have he_fv : spCoordEquiv n (.inr ⟨α.1.2.1 + 1, by omega⟩) = spFlip (v α) :=
          Fin.ext (by simp [v, spFlip_val])
        rw [he_v, he_u, he_fu, he_fv, one_smul, neg_one_smul, sub_eq_add_neg]
      · refine sqScore_spFlip_gt huv_lt ?_
        simp only [u, v, typeCPrimaryPair_fst_val, typeCPrimaryPair_snd_val]
        have := Fin.le_def.mp α.2.1; simp only [typeCLeftEnd_val] at this; omega
    · refine ⟨1, 0, u α, u α, one_ne_zero, ?_, Or.inl rfl⟩
      rw [spRootOpposite_positiveLong, RootSubgroupIndex.tangentMatrix_negativeLong,
        reindex_single]
      have he_v : spCoordEquiv n (.inr α.1.1) = v α := Fin.ext (by
        simp only [spCoordEquiv_inr_val, v, typeCPrimaryPair_snd_val, hlong]
        have := α.1.1.isLt; omega)
      have he_u : spCoordEquiv n (.inl α.1.1) = u α := Fin.ext (by simp [u])
      rw [he_v, he_u, one_smul, zero_smul, add_zero]
    · refine ⟨1, 1, spFlip (v α), spFlip (u α), one_ne_zero, ?_, Or.inr ?_⟩
      · rw [spRootOpposite_positiveSum, RootSubgroupIndex.tangentMatrix_negativeSum,
          reindex_add, reindex_single, reindex_single]
        have he_fu : spCoordEquiv n (.inr α.1.1) = spFlip (u α) :=
          Fin.ext (by simp [u, spFlip_val])
        have he_fv : spCoordEquiv n (.inl ⟨2 * n - 2 - α.1.2.1,
            by have := α.1.1.isLt; have := α.1.2.isLt; omega⟩) = spFlip (v α) :=
          Fin.ext <| by
            simp only [spCoordEquiv_inl_val, spFlip_val, v, typeCPrimaryPair_snd_val]
            have := α.1.2.isLt; omega
        have he_v : spCoordEquiv n (.inr ⟨2 * n - 2 - α.1.2.1,
            by have := α.1.1.isLt; have := α.1.2.isLt; omega⟩) = v α :=
          Fin.ext <| by
            simp only [spCoordEquiv_inr_val, v, typeCPrimaryPair_snd_val]
            have := α.1.2.isLt; omega
        have he_u : spCoordEquiv n (.inl α.1.1) = u α := Fin.ext (by simp [u])
        rw [he_fu, he_fv, he_v, he_u, one_smul, one_smul, add_comm]
      · refine sqScore_spFlip_gt huv_lt ?_
        simp only [u, v, typeCPrimaryPair_fst_val, typeCPrimaryPair_snd_val]
        have hle := Fin.le_def.mp α.2.2
        simp only [typeCRightEnd_val] at hle
        have := α.1.1.isLt; omega
  let lOf (s : typeCFFLVSet (Pi.single k 1)) : List (TypeCPosRoot n) :=
    @sortSupportTypeC (TypeCPosRoot n) lo s.1
  have hA_eq : ∀ s : typeCFFLVSet (Pi.single k 1),
      ((lOf s).map fun α ↦ (u α, v α)).toFinset = s.1.support.image fun α ↦ (u α, v α) := fun s ↦ by
    ext p
    simp only [lOf, List.mem_toFinset, List.mem_map, Finset.mem_image]
    exact exists_congr fun α ↦
      and_congr_left fun _ ↦ @mem_sortSupportTypeC (TypeCPosRoot n) lo s.1 α
  have hpivot_all : ∀ s : typeCFFLVSet (Pi.single k 1),
      ∃ T : Set.powersetCard (Fin m) d,
        T.1 = antichainSwapSet S₀ (s.1.support.image fun α ↦ (u α, v α)) ∧
        (let x := representation K (sp (Fin n) K) (⋀[K]^d (Fin m → K))
            (TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical _ _).incl
              (let _ : LinearOrder (TypeCPosRoot n) := lo; D.negBasis.pbwBasis s.1)) w₀
         B.repr x T ≠ 0 ∧
           ∀ S' ∈ (B.repr x).support, S' = T ∨ finsetSqScore T.1 < finsetSqScore S'.1) := fun s ↦ by
    obtain ⟨hs01, hrk, hanti⟩ := hfund s
    obtain ⟨T, hT_set, hpivot, hscore⟩ := foldr_lie_sqScore_pivot (K := K) S₀ hS₀ u v M (lOf s)
      (@sortSupportTypeC_nodup (TypeCPosRoot n) lo s.1)
      (fun α hα ↦ by
        have hαs := (@mem_sortSupportTypeC (TypeCPosRoot n) lo s.1 α).mp hα
        rw [mem_S₀]
        dsimp only [u, d]
        rw [typeCPrimaryPair_fst_val]
        exact Nat.lt_succ_of_le (Fin.le_def.mp (hrk α hαs).1))
      (fun α hα hmem ↦ by
        have hαs := (@mem_sortSupportTypeC (TypeCPosRoot n) lo s.1 α).mp hα
        have hlt := (mem_S₀ _).mp hmem
        have hge : k.1 ≤ α.1.2.1 := by simpa [Fin.le_def] using (hrk α hαs).2
        simp only [v, typeCPrimaryPair_snd_val, d] at hlt; omega)
      (fun α hα β hβ heq ↦ by
        have hαs := (@mem_sortSupportTypeC (TypeCPosRoot n) lo s.1 α).mp hα
        have hβs := (@mem_sortSupportTypeC (TypeCPosRoot n) lo s.1 β).mp hβ
        have h1 : α.1.1 = β.1.1 := Fin.ext (by
          simpa [u] using congrArg Fin.val heq)
        by_contra hne
        rcases le_total α.1.2 β.1.2 with hle | hle
        · exact hanti α hαs β hβs (lt_of_le_of_ne ((typeCPosRoot_le_iff α β).mpr ⟨h1.le, hle⟩) hne)
        · exact hanti β hβs α hαs
            (lt_of_le_of_ne ((typeCPosRoot_le_iff β α).mpr ⟨h1.symm.le, hle⟩) (Ne.symm hne)))
      (fun α hα β hβ heq ↦ by
        have hαs := (@mem_sortSupportTypeC (TypeCPosRoot n) lo s.1 α).mp hα
        have hβs := (@mem_sortSupportTypeC (TypeCPosRoot n) lo s.1 β).mp hβ
        have h2 : α.1.2 = β.1.2 := Fin.ext (Nat.succ_injective (by
          simpa [v] using congrArg Fin.val heq))
        by_contra hne
        rcases le_total α.1.1 β.1.1 with hle | hle
        · exact hanti α hαs β hβs (lt_of_le_of_ne ((typeCPosRoot_le_iff α β).mpr ⟨hle, h2.le⟩) hne)
        · exact hanti β hβs α hαs
            (lt_of_le_of_ne ((typeCPosRoot_le_iff β α).mpr ⟨hle, h2.symm.le⟩) (Ne.symm hne)))
      (fun α _ ↦ hM_form α)
    have hvec_eq : representation K (sp (Fin n) K) (⋀[K]^d (Fin m → K))
        (TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical _ _).incl
          (let _ : LinearOrder (TypeCPosRoot n) := lo; D.negBasis.pbwBasis s.1)) w₀ =
        (lOf s).foldr (fun α y ↦ ⁅M α, y⁆) (B (mkPowersetCard S₀ hS₀)) := by
      let _ : LinearOrder (TypeCPosRoot n) := lo
      exact representation_map_incl_pbwBasis_of_le_one D w₀ hs01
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
    have huv_inj : Function.Injective (fun α : TypeCPosRoot n ↦ (u α, v α)) :=
      typeCPrimaryPair_injective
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

end TypeCFundamental

/-! ### Part 2: Type $C_n$ Gröbner Package & Main Theorems -/

section TypeCMain

/-- Complete `StraighteningGroebnerPackage` for $\mathfrak{sp}_{2n}(K)$ ($n \ge 1$) and any good
linear ordering `g : GoodOrderTypeC n`. -/
noncomputable def typeCGroebnerPackage (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeC n) :
    StraighteningGroebnerPackage K (sp (Fin n) K) (spDiagonalCartan n K)
      (spKillingBase n K) (TypeCPosRoot n) n where
  lieData := typeCTriangularLieData n K
  goodOrder := g.linOrder
  simplePosRoot := typeCSimpleRoot
  posRootEquiv_simplePosRoot := typeCPosRootEquiv_simple n K
  fflvSet := typeCFFLVSet
  minViol := typeCMinimalViolations
  startRoot := typeCStartRoot
  diffOps := typeCDiffOps n K
  fflvSet_zero := typeCFFLVSet_zero n
  fflvSet_minkowski _ _ _ hs := typeCFFLVSet_minkowski hs
  mem_fflvSet_iff_forall_minViol := mem_typeCFFLVSet_iff_forall_minViol
  ne_zero_of_mem_minViol := ne_zero_of_mem_typeCMinimalViolations
  not_le_of_mem_minViol_of_ne := not_le_of_mem_typeCMinimalViolations_of_ne
  simple_pow_mem_minViol := typeC_simple_pow_start_and_diff n K
  coroot_startRoot_of_mem_minViol m {s} hs := by
    have hs_ne := ne_zero_of_mem_typeCMinimalViolations hs
    obtain ⟨p_can, hp_long, _, hdeg⟩ := exists_canonical_path_of_mem_typeCMinimalViolations hs
    rw [hp_long] at hdeg
    let ℓ := typeCMinLeft s hs_ne
    let j := typeCCanonicalRight s hs_ne
    refine ⟨typeCDyckBound m ℓ j (typeCIsLong s hs_ne), ?_, hdeg⟩
    by_cases hbl : typeCIsLong s hs_ne = true
    · have hst : typeCStartRoot s = typeCHighestSubRoot ℓ := by
        rw [typeCStartRoot_def, dite_eq_right hs_ne, ite_eq_left hbl]
      have hnb : ¬ ((typeCHighestSubRoot ℓ).1.2.1 < n - 1) := by
        simp only [typeCHighestSubRoot_snd, typeCRightEnd_val]; have := ℓ.isLt; omega
      have hlong_eq : (typeCHighestSubRoot ℓ).1.2.1 =
          2 * n - 2 - (typeCHighestSubRoot ℓ).1.1.1 := by simp
      rw [hst, typeC_sum_fundWeight_coroot n K m (typeCHighestSubRoot ℓ), dite_eq_right hnb,
        ite_eq_left hlong_eq, hbl]
      simp [typeCDyckBound_def]
    · have hbl_f : typeCIsLong s hs_ne = false := Bool.eq_false_iff.mpr hbl
      have hnot_long : ¬ (n - 1 ≤ (typeCMaxRight s hs_ne).1) := by
        simpa [typeCIsLong_eq_true_iff] using hbl
      have hj_val : j.1 = (typeCMaxRight s hs_ne).1 := by
        simp [j, typeCCanonicalRight_def, hnot_long]
      have hj_lt : j.1 < n - 1 := by omega
      let α₀ : TypeCPosRoot n :=
        ⟨(ℓ, typeCLeftEnd j),
         ⟨(typeCLeftEnd_le_iff _ _).mpr (typeCMinLeft_le_typeCCanonicalRight hs_ne),
          typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
      have hst : typeCStartRoot s = α₀ := by
        rw [typeCStartRoot_def, dite_eq_right hs_ne, ite_eq_right hbl]
      have hb₀ : α₀.1.2.1 < n - 1 := by simpa [α₀] using hj_lt
      rw [hst, typeC_sum_fundWeight_coroot n K m α₀, dite_eq_left hb₀, hbl_f]
      congr 2
      exact Fin.ext (by simp [α₀])
  straightening_leading hs := typeC_straightening_leading n K g hs
  fundamental_evalNeg_linearIndependent k := typeC_fundamental_evalNeg_linearIndependent n K g k

@[simp] theorem typeCGroebnerPackage_lieData (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeC n) :
    (typeCGroebnerPackage n K g).lieData = typeCTriangularLieData n K := id rfl

@[simp] theorem typeCGroebnerPackage_goodOrder (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeC n) :
    (typeCGroebnerPackage n K g).goodOrder = g.linOrder := id rfl

@[simp] theorem typeCGroebnerPackage_fflvSet (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeC n) :
    (typeCGroebnerPackage n K g).fflvSet = typeCFFLVSet := id rfl

/-- **Definition 2.4 (`\label{defn-gb}`, `main.tex:161-170`) in Type $C_n$**: the minimal Gröbner
basis $M_\lambda \subseteq U(\mathfrak{sp}_{2n}(K))$ for $\lambda = \sum_r m_r \omega_r$. -/
noncomputable def typeCGroebnerSet (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeC n) (m : Fin n → ℕ) :
    Set (_root_.UniversalEnvelopingAlgebra K (sp (Fin n) K)) :=
  (typeCGroebnerPackage n K g).groebnerSet m

theorem typeCGroebnerSet_def (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeC n) (m : Fin n → ℕ) :
    typeCGroebnerSet n K g m = (typeCGroebnerPackage n K g).groebnerSet m := id rfl

/-- **Theorem 2.1 (Degenerate half, `main.tex:96-102`) in Type $C_n$**: the FFLV monomials form a
`K`-basis of the PBW-degenerate module $V^a(\lambda)$ for $\mathfrak{sp}_{2n}(K)$. -/
noncomputable def typeC_fflvDegenerateBasis (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeC n) (m : Fin n → ℕ) :
    let _ : LinearOrder (TypeCPosRoot n) := dualPosRootLinearOrder g.linOrder
    Basis (typeCFFLVSet m) K
      (MvPolynomial (TypeCPosRoot n) K ⧸
        (pbwDegenerateIdeal (spKillingBase n K)
          (typeCTriangularLieData n K).negBasis
          ((typeCGroebnerPackage n K g).weightOfCoord m)).restrictScalars K) :=
  (typeCGroebnerPackage n K g).fflvDegenerateBasis m

/-- **Theorem 2.1 (Module half for any fixed root ordering, `main.tex:96-102`) in Type $C_n$**:
for any fixed ordering `enum : Fin k ≃ TypeCPosRoot n`, the ordered FFLV monomials form a `K`-basis
of $V(\lambda)$ for $\mathfrak{sp}_{2n}(K)$. -/
noncomputable def typeC_fflvOrderedModuleBasis (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeC n) (m : Fin n → ℕ) {k : ℕ} (enum : Fin k ≃ TypeCPosRoot n) :
    Basis (typeCFFLVSet m) K
      (irreducibleQuotient (spKillingBase n K)
        ((typeCGroebnerPackage n K g).weightOfCoord m)) :=
  (typeCGroebnerPackage n K g).fflvOrderedModuleBasis m enum

/-- **FFLV Ideal Generator Presentation (`main.tex:104`) in Type $C_n$**:
$I^a(\lambda) = \langle U(\mathfrak{n}^+) \cdot f_\alpha^{\lambda(h_\alpha)+1} \rangle$ in
$S(\mathfrak{n}^-)$ for $\mathfrak{sp}_{2n}(K)$. -/
theorem typeC_pbwDegenerateIdeal_eq_span_fflv (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeC n) (m : Fin n → ℕ) :
    let _ : LinearOrder (TypeCPosRoot n) := dualPosRootLinearOrder g.linOrder
    pbwDegenerateIdeal (spKillingBase n K) (typeCTriangularLieData n K).negBasis
        ((typeCGroebnerPackage n K g).weightOfCoord m) =
      Ideal.span (fflvDegenerateGenerators (typeCTriangularLieData n K)
        ((typeCGroebnerPackage n K g).weightOfCoord m)) :=
  (typeCGroebnerPackage n K g).pbwDegenerateIdeal_eq_span_fflv m

/-- **Step 1 (`main.tex:200, 204-210`) in Type $C_n$**: `typeCGroebnerSet` generates the defining
left ideal $I_\lambda$ of $V(\lambda)$ in $U(\mathfrak{sp}_{2n}(K))$. -/
theorem typeC_span_groebnerSet_eq_definingIdeal (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [CharZero K] (g : GoodOrderTypeC n) (m : Fin n → ℕ) :
    Submodule.span (_root_.UniversalEnvelopingAlgebra K (sp (Fin n) K))
      (typeCGroebnerSet n K g m) =
      definingIdeal (spKillingBase n K)
        ((typeCGroebnerPackage n K g).weightOfCoord m) :=
  (typeCGroebnerPackage n K g).span_groebnerSet_eq_definingIdeal m

/-- **Theorem 2.5 (`\label{thm:main}`, `main.tex:172-174`) in Type $C_n$**: `typeCGroebnerSet` is a
minimal left PBW Gröbner basis of $I_\lambda$ for $\mathfrak{sp}_{2n}(K)$. -/
theorem typeC_isMinimalPBWLeftGrobnerBasis (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeC n) (m : Fin n → ℕ) :
    let _ : LinearOrder (TriangularPBWIndex (TypeCPosRoot n) n) :=
      triangularPBWLinearOrder g.linOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeCPosRoot n) n) := Finite.to_wellFoundedGT
    IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex
      (typeCTriangularLieData n K).triangularBasis
      (definingIdeal (spKillingBase n K)
        ((typeCGroebnerPackage n K g).weightOfCoord m))
      (typeCGroebnerSet n K g m) :=
  (typeCGroebnerPackage n K g).isMinimalPBWLeftGrobnerBasis_groebnerSet m

/-- **Dominant-Integral Formulation of Theorem 2.5 in Type $C_n$**: for every dominant integral
weight `lam` of $\mathfrak{sp}_{2n}(K)$, there exists `m : Fin n → ℕ` such that
`typeCGroebnerSet n K g m` generates `definingIdeal _ lam`, is a minimal left PBW Gröbner basis of
`definingIdeal _ lam`, and has standard monomials `embedNegExponents '' typeCFFLVSet m`. -/
theorem typeC_exists_minimalGrobnerBasis_of_isDominantIntegral (n : ℕ) [NeZero n] (K : Type*)
    [Field K] [CharZero K] (g : GoodOrderTypeC n)
    {lam : Dual K (spDiagonalCartan n K)}
    (hlam : IsDominantIntegral (spKillingBase n K) lam) :
    let _ : LinearOrder (TriangularPBWIndex (TypeCPosRoot n) n) :=
      triangularPBWLinearOrder g.linOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeCPosRoot n) n) := Finite.to_wellFoundedGT
    ∃ m : Fin n → ℕ,
      lam = (typeCGroebnerPackage n K g).weightOfCoord m ∧
      Submodule.span (_root_.UniversalEnvelopingAlgebra K (sp (Fin n) K))
        (typeCGroebnerSet n K g m) = definingIdeal (spKillingBase n K) lam ∧
      IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex
        (typeCTriangularLieData n K).triangularBasis
        (definingIdeal (spKillingBase n K) lam) (typeCGroebnerSet n K g m) ∧
      pbwStandardMonomials TauCeti.MonomialOrder.degRevLex
        (typeCTriangularLieData n K).triangularBasis (typeCGroebnerSet n K g m) =
        embedNegExponents '' typeCFFLVSet m :=
  (typeCGroebnerPackage n K g).exists_minimalGrobnerBasis_of_isDominantIntegral hlam

/-- **Introductory Theorem (`main.tex:46-48`) in Type $C_n$**: the standard monomial basis induced
by `typeCGroebnerSet` transports via `quotientDefiningIdealEquiv` to the FFLV basis of
$V(\lambda)$. -/
theorem typeC_inducedStandardBasis_eq_fflvBasis (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [CharZero K] (g : GoodOrderTypeC n) (m : Fin n → ℕ) :
    let P := typeCGroebnerPackage n K g
    let _ : LinearOrder (TypeCPosRoot n) := dualPosRootLinearOrder P.goodOrder
    let _ : LinearOrder (TriangularPBWIndex (TypeCPosRoot n) n) :=
      triangularPBWLinearOrder P.goodOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeCPosRoot n) n) := Finite.to_wellFoundedGT
    let mo := TauCeti.MonomialOrder.degRevLex (σ := TriangularPBWIndex (TypeCPosRoot n) n)
    let emb : P.fflvSet m ≃
        pbwStandardMonomials mo P.lieData.triangularBasis (P.groebnerSet m) :=
      StraighteningGroebnerPackage.imageSubsetEquiv extractNegExponents_embedNegExponents
        (P.pbwStandardMonomials_groebnerSet m)
    ∀ s : P.fflvSet m,
      quotientDefiningIdealEquiv (spKillingBase n K) (P.weightOfCoord m)
          (pbwStandardMonomialBasis mo P.lieData.triangularBasis
            (isPBWCompatibleOrder_degRevLex P.lieData.triangularBasis)
            (P.isPBWLeftGrobnerBasis_groebnerSet m) (emb s)) =
        P.fflvPBWModuleBasis m s :=
  (typeCGroebnerPackage n K g).inducedStandardBasis_eq_fflvBasis m

/-- **Corollary 2.6 (literal $K^a(\lambda)$ formulation, `main.tex:176-178`) in Type $C_n$**:
the straightening subset of $M_\lambda^a$ generates $K^a(\lambda)$ and is a minimal left PBW
Gröbner basis of $K^a(\lambda)$. -/
theorem typeC_isMinimalPBWLeftGrobnerBasis_kaLeftIdeal (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [CharZero K] (g : GoodOrderTypeC n) (m : Fin n → ℕ) :
    let P := typeCGroebnerPackage n K g
    let _ : LinearOrder (TriangularPBWIndex (TypeCPosRoot n) n) :=
      triangularPBWLinearOrder g.linOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeCPosRoot n) n) := Finite.to_wellFoundedGT
    Submodule.span
        (_root_.UniversalEnvelopingAlgebra K (TriangularDegenerateLie (spKillingBase n K)))
        (P.groebnerNegSetDegenerate m) = P.kaLeftIdeal m ∧
      IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex
        (triangularDegenerateBasis P.lieData) (P.kaLeftIdeal m) (P.groebnerNegSetDegenerate m) :=
  (typeCGroebnerPackage n K g).isMinimalPBWLeftGrobnerBasis_kaLeftIdeal m

/-- **Corollary 2.6 (full defining ideal $K^a_{\mathrm{def}}(\lambda)$ formulation,
`main.tex:176-178`) in Type $C_n$**: the full set $M_\lambda^a$ generates
$K^a_{\mathrm{def}}(\lambda)$ and is a minimal left PBW Gröbner basis of
$K^a_{\mathrm{def}}(\lambda)$. -/
theorem typeC_isMinimalPBWLeftGrobnerBasis_kaDefiningIdeal (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [CharZero K] (g : GoodOrderTypeC n) (m : Fin n → ℕ) :
    let P := typeCGroebnerPackage n K g
    let _ : LinearOrder (TriangularPBWIndex (TypeCPosRoot n) n) :=
      triangularPBWLinearOrder g.linOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeCPosRoot n) n) := Finite.to_wellFoundedGT
    Submodule.span
        (_root_.UniversalEnvelopingAlgebra K (TriangularDegenerateLie (spKillingBase n K)))
        (P.groebnerSetDegenerate m) = P.kaDefiningIdeal m ∧
      IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex
        (triangularDegenerateBasis P.lieData) (P.kaDefiningIdeal m) (P.groebnerSetDegenerate m) ∧
      pbwStandardMonomials TauCeti.MonomialOrder.degRevLex
        (triangularDegenerateBasis P.lieData) (P.groebnerSetDegenerate m) =
        embedNegExponents '' typeCFFLVSet m :=
  (typeCGroebnerPackage n K g).isMinimalPBWLeftGrobnerBasis_kaDefiningIdeal m

end TypeCMain

/-! ### Part 3: Concrete $\mathfrak{sp}_4(\mathbb{Q})$ Witnesses & Case-1 Erratum Counterexample -/

section TypeCWitnesses

/-- Concrete non-degeneracy witness for $\mathfrak{sp}_4(\mathbb{Q})$ at $\lambda = \omega_1 +
\omega_2$: `definingIdeal` is a proper ideal (`≠ ⊤`), `typeCGroebnerSet` is nonempty, and
`typeCGroebnerSet` is a minimal left PBW Gröbner basis of `definingIdeal`. -/
theorem sp4_minimalGrobnerBasis_witness :
    let P := typeCGroebnerPackage 2 ℚ (canonicalGoodOrderTypeC 2)
    let m : Fin 2 → ℕ := ![1, 1]
    let _ : LinearOrder (TriangularPBWIndex (TypeCPosRoot 2) 2) :=
      triangularPBWLinearOrder (canonicalGoodOrderTypeC 2).linOrder
    let _ : WellFoundedGT (TriangularPBWIndex (TypeCPosRoot 2) 2) := Finite.to_wellFoundedGT
    definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m) ≠ ⊤ ∧
      (typeCGroebnerSet 2 ℚ (canonicalGoodOrderTypeC 2) m).Nonempty ∧
      IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex
        (typeCTriangularLieData 2 ℚ).triangularBasis
        (definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m))
        (typeCGroebnerSet 2 ℚ (canonicalGoodOrderTypeC 2) m) := by
  intro P m _ _
  refine ⟨definingIdeal_ne_top (spKillingBase 2 ℚ) (P.weightOfCoord m),
    ⟨ι ℚ (typeCRootVecE 2 ℚ (typeCSimpleRoot 0)), ?_⟩,
    typeC_isMinimalPBWLeftGrobnerBasis 2 ℚ (canonicalGoodOrderTypeC 2) m⟩
  rw [typeCGroebnerSet_def, P.groebnerSet_def, P.groebnerRaiseSet_def]
  exact Or.inl (Or.inl ⟨typeCSimpleRoot 0, by simp [P]⟩)

private theorem adU_sq_of_sl2_triple {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (e f h : L) (hef : ⁅e, f⁆ = h) (hhf : ⁅h, f⁆ = (-2 : ℚ) • f) :
    adU e (ι ℚ f ^ 2) =
      ((2 : ℚ) • ι ℚ f) *
          (ι ℚ h - algebraMap ℚ (_root_.UniversalEnvelopingAlgebra ℚ L) 2) +
        (2 : ℚ) • ι ℚ f := by
  have hcomm_hf : ι ℚ h * ι ℚ f = ι ℚ f * ι ℚ h + (-2 : ℚ) • ι ℚ f := by
    have h1 := ((ι ℚ).map_lie h f).symm
    rw [hhf, map_smul, LieRing.of_associative_ring_bracket, sub_eq_iff_eq_add] at h1
    rw [h1, add_comm]
  rw [sq, adU_mul, adU_ι, hef, hcomm_hf, Algebra.algebraMap_eq_smul_one]
  simp only [mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, neg_smul]
  rw [show ((2 : ℚ) * 2) = 2 + 2 by norm_num, add_smul, two_smul ℚ (ι ℚ f * ι ℚ h)]
  abel

private theorem pow_highestSubRoot_mem_definingIdeal (n : ℕ)
    (K : Type*) [Field K] [CharZero K]
    (P : StraighteningGroebnerPackage K (sp (Fin n) K) (spDiagonalCartan n K)
      (spKillingBase n K) (TypeCPosRoot n) n)
    (hP_lie : P.lieData = typeCTriangularLieData n K)
    (m : Fin n → ℕ) (ℓ : Fin n) {d : ℕ} (hd : typeCDyckBound m ℓ ℓ true + 1 = d) :
    (ι K (P.lieData.rootVecF (typeCHighestSubRoot ℓ)) ^ d :
      _root_.UniversalEnvelopingAlgebra K (sp (Fin n) K)) ∈
      definingIdeal (spKillingBase n K) (P.weightOfCoord m) := by
  subst hd
  refine pow_ι_mem_definingIdeal_of_mem_posRoots (spKillingBase n K)
    (P.isDominantIntegral_weightOfCoord m) (P.lieData.posRootEquiv (typeCHighestSubRoot ℓ)).2
    (P.lieData.rootVecF_mem (typeCHighestSubRoot ℓ)) ?_
  rw [P.weightOfCoord_def, hP_lie]
  have hnb : ¬ ((typeCHighestSubRoot ℓ).1.2.1 < n - 1) := by
    simp only [typeCHighestSubRoot_snd, typeCRightEnd_val]; have := ℓ.isLt; omega
  have hlong_eq : (typeCHighestSubRoot ℓ).1.2.1 =
      2 * n - 2 - (typeCHighestSubRoot ℓ).1.1.1 := by simp
  rw [typeC_sum_fundWeight_coroot n K m (typeCHighestSubRoot ℓ), dite_eq_right hnb,
    ite_eq_left hlong_eq, typeCHighestSubRoot_fst]

private theorem erratum_sp4_short_root_pow_aux
    (P : StraighteningGroebnerPackage ℚ (sp (Fin 2) ℚ) (spDiagonalCartan 2 ℚ)
      (spKillingBase 2 ℚ) (TypeCPosRoot 2) 2)
    (hP_lie : P.lieData = typeCTriangularLieData 2 ℚ)
    (hP_fflv : P.fflvSet = typeCFFLVSet) :
    let m : Fin 2 → ℕ := ![0, 1]
    let α_short : TypeCPosRoot 2 := ⟨(0, 1), by simp [typeCLeftEnd_def, typeCRightEnd_def]⟩
    let α_long : TypeCPosRoot 2 := typeCHighestSubRoot 0
    let s_viol : TypeCPosRoot 2 →₀ ℕ := 2 • Finsupp.single α_short 1
    s_viol ∈ typeCMinimalViolations m ∧
      typeCStartRoot s_viol = α_long ∧
      (ι ℚ (P.lieData.rootVecF α_long) ^ 2 :
        _root_.UniversalEnvelopingAlgebra ℚ (sp (Fin 2) ℚ)) ∈
        definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m) ∧
      (ι ℚ (P.lieData.rootVecF α_short) ^ 2 :
        _root_.UniversalEnvelopingAlgebra ℚ (sp (Fin 2) ℚ)) ∉
        definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m) := by
  intro m α_short α_long s_viol
  let _ : LinearOrder (TypeCPosRoot 2) := dualPosRootLinearOrder P.goodOrder
  have hs_val : ∀ γ : TypeCPosRoot 2, s_viol γ = if γ = α_short then 2 else 0 := fun γ ↦ by
    by_cases h : γ = α_short
    · subst h; simp [s_viol]
    · simp [s_viol, h]
  have hs_min : s_viol ∈ typeCMinimalViolations m := by
    let p₀ : TypeCDyckPath 2 0 1 :=
      ⟨false, [typeCSimpleRoot 0, α_short, typeCSimpleRoot 1], rfl, rfl, by
        have h01 : typeCSimpleRoot (n := 2) 0 < α_short := by
          rw [typeCPosRoot_lt_iff]
          simp [α_short, typeCSimpleRoot_fst, typeCSimpleRoot_snd, typeCLeftEnd_def]
        have h12 : α_short < typeCSimpleRoot (n := 2) 1 := by
          rw [typeCPosRoot_lt_iff]
          simp [α_short, typeCSimpleRoot_fst, typeCSimpleRoot_snd, typeCLeftEnd_def]
        have h02 : typeCSimpleRoot (n := 2) 0 < typeCSimpleRoot 1 := lt_trans h01 h12
        simp [List.pairwise_cons, h01, h02, h12]⟩
    have hdeg_s : expDegree s_viol = 2 := by simp [s_viol]
    rw [mem_typeCMinimalViolations_iff]
    refine ⟨⟨0, 1, by decide, p₀, (isSupportedOn_def _ _).mpr fun γ hγ ↦ ?_, ?_⟩,
      fun t hne hts a b hab q htq ↦ ?_⟩
    · rw [hs_val] at hγ
      by_cases h : γ = α_short
      · subst h; simp [p₀]
      · simp [h] at hγ
    · rw [hdeg_s, typeCDyckBound_def]; dsimp only [p₀, m]; decide
    · have htq' := (isSupportedOn_def _ _).mp htq
      have ht_single : t = Finsupp.single α_short (t α_short) := by
        ext γ
        by_cases h : γ = α_short
        · subst h; simp
        · have hle := hts γ; rw [hs_val, ite_eq_right h] at hle
          rw [Finsupp.single_eq_of_ne h]; omega
      have ht_le1 : t α_short ≤ 1 := by
        have hle := hts α_short; rw [hs_val, ite_eq_left rfl] at hle
        by_contra hgt
        exact hne (by
          ext γ; rw [ht_single, hs_val]
          by_cases h : γ = α_short
          · subst h; simp; omega
          · simp [h])
      have ht_deg : expDegree t = t α_short := by simpa using congrArg expDegree ht_single
      by_cases ht0 : t α_short = 0
      · omega
      · have hmem := q.mem_bounds (htq' α_short ht0)
        have ha0 : a = 0 := Fin.ext (by
          have := Fin.le_def.mp hmem.1; simp only [α_short] at this; omega)
        subst ha0
        cases hlong_q : q.isLongEnd
        · rw [hlong_q] at hmem
          have hb1 : b = 1 := Fin.ext (by
            have hle_b : (1 : ℕ) ≤ b.1 := by simpa [α_short] using Fin.le_def.mp hmem.2.2.2
            have := b.isLt; omega)
          subst hb1
          have hbnd : typeCDyckBound m 0 1 false = 1 := by
            rw [typeCDyckBound_def]; dsimp only [m]; decide
          omega
        · have hbnd : typeCDyckBound m 0 b true = 1 := by
            rw [typeCDyckBound_def, ite_eq_left rfl]; dsimp only [m]; decide
          omega
  have hs_ne : s_viol ≠ 0 := ne_zero_of_mem_typeCMinimalViolations hs_min
  have hsupp_s : s_viol.support = {α_short} := by
    ext γ; simp [Finsupp.mem_support_iff, hs_val]
  have hL : typeCMinLeft s_viol hs_ne = 0 := by
    simp [typeCMinLeft_def, hsupp_s, α_short]
  have hMR : typeCMaxRight s_viol hs_ne = 1 := by
    simp [typeCMaxRight_def, hsupp_s, α_short]
  have hlong_s : typeCIsLong s_viol hs_ne = true := by
    simp [typeCIsLong_def, hMR]
  have hstart : typeCStartRoot s_viol = α_long := by
    rw [typeCStartRoot_def, dite_eq_right hs_ne, ite_eq_left hlong_s, hL]
  have hlong_mem := pow_highestSubRoot_mem_definingIdeal 2 ℚ P hP_lie m 0 (d := 2)
    (by rw [typeCDyckBound_def, ite_eq_left rfl]; dsimp only [m]; decide)
  refine ⟨hs_min, hstart, hlong_mem, ?_⟩
  intro hshort_mem
  let e_s : sp (Fin 2) ℚ := P.lieData.rootVecE α_short
  let f_s : sp (Fin 2) ℚ := P.lieData.rootVecF α_short
  let h_s : spDiagonalCartan 2 ℚ := spCartanUnit 2 ℚ 0 + spCartanUnit 2 ℚ 1
  have had_mem : adU e_s (ι ℚ f_s ^ 2) ∈
      definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m) := by
    rw [adU_apply]
    exact commutator_mem_definingIdeal_of_mem_positiveNilradical (spKillingBase 2 ℚ)
      (P.weightOfCoord m) (P.lieData.rootVecE_mem_positiveNilradical α_short) hshort_mem
  have hsub_α : typeCToSubgroup α_short = .positiveSum 0 1 (by decide) := by
    rw [typeCToSubgroup_def]
    have hnb : ¬ (α_short.1.2.1 < 2 - 1) := by simp [α_short]
    have hnl : α_short.1.2.1 ≠ 2 * 2 - 2 - α_short.1.1.1 := by simp [α_short]
    rw [dite_eq_right hnb, dite_eq_right hnl]
    rfl
  have hbr_ef : ⁅e_s, f_s⁆ = (h_s : sp (Fin 2) ℚ) := by
    apply Subtype.ext
    dsimp only [e_s, f_s, h_s]
    rw [hP_lie, LieSubalgebra.coe_bracket, AddMemClass.coe_add, AddMemClass.coe_add,
      typeCTriangularLieData_rootVecE, typeCTriangularLieData_rootVecF, typeCRootVecE_def,
      typeCRootVecF_def, hsub_α, spRootOpposite_positiveSum, val_spRootVec, val_spRootVec,
      RootSubgroupIndex.tangentMatrix_positiveSum, RootSubgroupIndex.tangentMatrix_negativeSum,
      val_spCartanUnit, val_spCartanUnit]
    ext x y
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.lie_single_single]
  have hbr_hf : ⁅(h_s : sp (Fin 2) ℚ), f_s⁆ = (-2 : ℚ) • f_s := by
    apply Subtype.ext
    dsimp only [f_s, h_s]
    rw [hP_lie, LieSubalgebra.coe_bracket, AddMemClass.coe_add, AddMemClass.coe_add,
      SetLike.val_smul, typeCTriangularLieData_rootVecF, typeCRootVecF_def, hsub_α,
      spRootOpposite_positiveSum, val_spRootVec, RootSubgroupIndex.tangentMatrix_negativeSum,
      val_spCartanUnit, val_spCartanUnit]
    ext x y
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.lie_single_single] <;> norm_num
  have had_eq := adU_sq_of_sl2_triple e_s f_s (h_s : sp (Fin 2) ℚ) hbr_ef hbr_hf
  have hlam_hs : (P.weightOfCoord m) h_s = 2 := by
    rw [P.weightOfCoord_def, hP_lie, map_add, sum_fundWeight_spCartanUnit,
      sum_fundWeight_spCartanUnit]
    have hs0 : ∑ r ∈ Finset.Ici (0 : Fin 2), m r = 1 := by dsimp only [m]; decide
    have hs1 : ∑ r ∈ Finset.Ici (1 : Fin 2), m r = 1 := by dsimp only [m]; decide
    rw [hs0, hs1]; norm_num
  have hcart_mem : ι ℚ (h_s : sp (Fin 2) ℚ) - algebraMap ℚ _ 2 ∈
      definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m) := by
    rw [← hlam_hs]
    exact ι_sub_algebraMap_mem_definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m) h_s
  have hprod_mem : ((2 : ℚ) • ι ℚ f_s) * (ι ℚ (h_s : sp (Fin 2) ℚ) - algebraMap ℚ _ 2) ∈
      definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m) :=
    (definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m)).smul_mem ((2 : ℚ) • ι ℚ f_s) hcart_mem
  rw [had_eq] at had_mem
  have h2fs_mem : (2 : ℚ) • ι ℚ f_s ∈
      definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m) := by
    have hsub := sub_mem had_mem hprod_mem
    simpa using hsub
  have hfs_mem : ι ℚ f_s ∈ definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m) := by
    have hsm := (definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m)).smul_mem
      (algebraMap ℚ _ (1 / 2 : ℚ)) h2fs_mem
    rw [smul_eq_mul, ← Algebra.smul_def, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num,
      one_smul] at hsm
    exact hsm
  let s₁ : TypeCPosRoot 2 →₀ ℕ := Finsupp.single α_short 1
  have hs₁_fflv : s₁ ∈ P.fflvSet m := by
    rw [hP_fflv, mem_typeCFFLVSet_iff]
    intro i j hij p
    by_cases hmem_p : α_short ∈ p.roots.toFinset
    · have hsum1 : ∑ α ∈ p.roots.toFinset, s₁ α = 1 := by
        rw [Finset.sum_eq_single α_short (fun α _ hne ↦ by simp [s₁, Ne.symm hne])
          (fun h ↦ absurd hmem_p h)]
        simp [s₁]
      have hbounds := p.mem_bounds (List.mem_toFinset.mp hmem_p)
      have hi0 : i = 0 := Fin.ext (by
        have := Fin.le_def.mp hbounds.1; simp only [α_short] at this; omega)
      subst hi0
      cases hlp : p.isLongEnd
      · rw [hlp] at hbounds
        have hj1 : j = 1 := Fin.ext (by
          have hle_j : (1 : ℕ) ≤ j.1 := by simpa [α_short] using Fin.le_def.mp hbounds.2.2.2
          have := j.isLt; omega)
        subst hj1
        have hbnd : typeCDyckBound m 0 1 false = 1 := by
          rw [typeCDyckBound_def]; dsimp only [m]; decide
        omega
      · have hbnd : typeCDyckBound m 0 j true = 1 := by
          rw [typeCDyckBound_def, ite_eq_left rfl]; dsimp only [m]; decide
        omega
    · have hsum0 : ∑ α ∈ p.roots.toFinset, s₁ α = 0 :=
        Finset.sum_eq_zero fun α hα ↦ by
          have hne : α ≠ α_short := fun h ↦ hmem_p (h ▸ hα)
          simp [s₁, Ne.symm hne]
      omega
  have hvec_eq : P.fflvPBWModuleBasis m ⟨s₁, hs₁_fflv⟩ =
      evalNeg (spKillingBase 2 ℚ) (P.weightOfCoord m) (P.lieData.negBasis.pbwBasis s₁) :=
    P.fflvPBWModuleBasis_apply m ⟨s₁, hs₁_fflv⟩
  have hpbw1 : P.lieData.negBasis.pbwBasis s₁ =
      ι ℚ (⟨f_s, P.lieData.rootVecF_mem_negativeNilradical α_short⟩ : negativeNilradical _ _) := by
    have hnb : P.lieData.negBasis α_short =
        ⟨f_s, P.lieData.rootVecF_mem_negativeNilradical α_short⟩ :=
      Subtype.ext (P.lieData.coe_negBasis_apply α_short)
    simp [s₁, hnb]
  have heval0 : evalNeg (spKillingBase 2 ℚ) (P.weightOfCoord m)
      (P.lieData.negBasis.pbwBasis s₁) = 0 := by
    rw [hpbw1, evalNeg_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι]
    simpa [mem_definingIdeal_iff] using hfs_mem
  exact (P.fflvPBWModuleBasis m).ne_zero ⟨s₁, hs₁_fflv⟩ (hvec_eq.trans heval0)

/-- **Case-1 Statement Discrepancy Witness 4 (`main.tex:164, 208`)**: for
$\mathfrak{sp}_4(\mathbb{Q})$ at $\lambda = \omega_2$ (`m = ![0, 1]`) and the minimal violation
$\mathbf{s} = 2 e_{\alpha_{\mathrm{short}}}$ (`α_short = ε₀ + ε₁`, minimal left index `0`, maximal
right endpoint `1`), the shorthand starting root power $f_{\alpha_{\mathrm{short}}}^2$ does NOT
belong to `definingIdeal`, whereas the repaired long-root starting power
$f_{\alpha_{\mathrm{long}}}^2$ (`α_long = 2ε₀ = typeCStartRoot s`) belongs to `definingIdeal` and
straightens to an element of `typeCGroebnerSet`. -/
theorem erratum_sp4_short_root_pow_not_in_ideal :
    let P := typeCGroebnerPackage 2 ℚ (canonicalGoodOrderTypeC 2)
    let D := typeCTriangularLieData 2 ℚ
    let m : Fin 2 → ℕ := ![0, 1]
    let α_short : TypeCPosRoot 2 := ⟨(0, 1), by simp [typeCLeftEnd_def, typeCRightEnd_def]⟩
    let α_long : TypeCPosRoot 2 := typeCHighestSubRoot 0
    let s_viol : TypeCPosRoot 2 →₀ ℕ := 2 • Finsupp.single α_short 1
    s_viol ∈ typeCMinimalViolations m ∧
      typeCStartRoot s_viol = α_long ∧
      (ι ℚ (D.rootVecF α_long) ^ 2 : _root_.UniversalEnvelopingAlgebra ℚ (sp (Fin 2) ℚ)) ∈
        definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m) ∧
      (ι ℚ (D.rootVecF α_short) ^ 2 : _root_.UniversalEnvelopingAlgebra ℚ (sp (Fin 2) ℚ)) ∉
        definingIdeal (spKillingBase 2 ℚ) (P.weightOfCoord m) := by
  intro P D m α_short α_long s_viol
  have hP_lie : P.lieData = D := typeCGroebnerPackage_lieData 2 ℚ (canonicalGoodOrderTypeC 2)
  rw [← hP_lie]
  exact erratum_sp4_short_root_pow_aux P hP_lie
    (typeCGroebnerPackage_fflvSet 2 ℚ (canonicalGoodOrderTypeC 2))

end TypeCWitnesses

end Papers.arxiv_2401_01634
