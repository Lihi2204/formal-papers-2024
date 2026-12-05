module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18141.FermionWedge
public import Papers.arxiv_2403_18141.SchurMeasures

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MurnaghanNakayama

/-!
# Charge-Shifted Young--Maya Dictionary, Boson--Fermion Mode Action, and Algebraic Vertex Operators

This module formalizes the charge-shifted Young--Maya bijection $\Lambda(\mathbb{Z}') \simeq
\mathbb{Z} \times \mathbb{Y}$, the symmetric-function-to-Fock-space linear embedding with its
Murnaghan--Nakayama bosonic mode identities for $\alpha_{\pm r}$, and the algebraic positive vertex
operator $\Gamma_+(t)$ together with its homogeneous components, charged-vacuum invariance,
semigroup law, shift invariance, and skew-Schur action from Pierre Lazag's *The 2D Toda lattice
hierarchy for multiplicative statistics of Schur measures* (`arXiv:2403.18141v3`,
Sections 4.1--4.2).

## Main declarations

* `Papers.«arxiv-2403.18141».mayaOfShiftedYoung`,
  `Papers.«arxiv-2403.18141».mayaStateEquivIntProdYoung`: charge-shifted embedding
  $(c, \mu) \mapsto \mathfrak{S}_c(\mu)$ and equivalence $\Lambda(\mathbb{Z}') \simeq \mathbb{Z}
  \times \mathbb{Y}$.
* `Papers.«arxiv-2403.18141».fockPairing_alphaEnd`, `Papers.«arxiv-2403.18141».symmToFock`,
  `Papers.«arxiv-2403.18141».fockPairing_symmToFock`,
  `Papers.«arxiv-2403.18141».alphaEnd_neg_symmToFock`,
  `Papers.«arxiv-2403.18141».alphaEnd_pos_symmToFock`: symmetric-pairing adjointness of bosonic
  modes, Hall inner-product isometry, and Murnaghan--Nakayama intertwining with $p_r$ and
  $r \partial_{p_r}$.
* `Papers.«arxiv-2403.18141».gammaPlusHomog`, `Papers.«arxiv-2403.18141».gammaMinusHomog`,
  `Papers.«arxiv-2403.18141».gammaPlusEnd`,
  `Papers.«arxiv-2403.18141».gammaPlusEnd_mayaOfShiftedYoung`,
  `Papers.«arxiv-2403.18141».gammaPlusEnd_chargeVacuum`,
  `Papers.«arxiv-2403.18141».gammaPlusEnd_add`,
  `Papers.«arxiv-2403.18141».shiftEnd_comp_gammaPlusEnd`: homogeneous mode components of
  $\Gamma_\pm$, algebraic positive vertex operator $\Gamma_+(t)$, skew-Schur expansion on shifted
  Young-diagram states, vacuum invariance $\Gamma_+(t) v_m = v_m$, semigroup law, and shift
  invariance.

## Source correspondence

* Section 4.1 (`2D_Toda_mult._schur._main_1_.tex:411--420`): `mayaOfShiftedYoung`,
  `mayaStateEquivIntProdYoung`.
* Section 4.2 (`2D_Toda_mult._schur._main_1_.tex:474--504`): `fockPairing_alphaEnd`,
  `symmToFock`, `fockPairing_symmToFock`, `alphaEnd_neg_symmToFock`, `alphaEnd_pos_symmToFock`,
  `gammaPlusHomog`, `gammaMinusHomog`, `gammaPlusEnd`, `gammaPlusEnd_mayaOfShiftedYoung`,
  `gammaPlusEnd_chargeVacuum` (`eq:vertexcharge`), `gammaPlusEnd_add`,
  `shiftEnd_comp_gammaPlusEnd`.
-/

public section

namespace Papers.arxiv_2403_18141

open Complex DirectSum Filter Finset Topology
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Charge-shifted Young--Maya dictionary -/

/-- Charge-shifted Maya state $\mathfrak{S}_c(\mu)$ associated to charge $c \in \mathbb{Z}$ and
Young diagram $\mu \in \mathbb{Y}$. -/
def mayaOfShiftedYoung (c : ℤ) (μ : YoungDiagram) : LaurentSeries.MayaState :=
  shiftMaya c (LaurentSeries.mayaOfYoungDiagram μ)

/-- Definitional expansion of `mayaOfShiftedYoung`. -/
lemma mayaOfShiftedYoung_def (c : ℤ) (μ : YoungDiagram) :
    mayaOfShiftedYoung c μ = shiftMaya c (LaurentSeries.mayaOfYoungDiagram μ) := by rfl

@[simp, grind =]
theorem mayaOfShiftedYoung_zero (μ : YoungDiagram) :
    mayaOfShiftedYoung 0 μ = LaurentSeries.mayaOfYoungDiagram μ := by
  rw [mayaOfShiftedYoung_def, shiftMaya_zero]

@[simp, grind =]
theorem mayaOfShiftedYoung_bot (c : ℤ) :
    mayaOfShiftedYoung c ⊥ = chargeVacuum c := by
  rw [mayaOfShiftedYoung_def, mayaOfYoungDiagram_bot_eq_chargeVacuum, shiftMaya_chargeVacuum,
    zero_add]

@[simp, grind =]
theorem mayaOfShiftedYoung_charge (c : ℤ) (μ : YoungDiagram) :
    (mayaOfShiftedYoung c μ).charge = c := by
  rw [mayaOfShiftedYoung_def, shiftMaya_charge, LaurentSeries.mayaOfYoungDiagram_charge, zero_add]

@[simp, grind =]
theorem shiftMaya_mayaOfShiftedYoung (m c : ℤ) (μ : YoungDiagram) :
    shiftMaya m (mayaOfShiftedYoung c μ) = mayaOfShiftedYoung (c + m) μ := by
  rw [mayaOfShiftedYoung_def, mayaOfShiftedYoung_def, ← shiftMaya_add, add_comm]

theorem mayaOfShiftedYoung_injective : Function.Injective2 mayaOfShiftedYoung := by
  intro c₁ c₂ μ₁ μ₂ h
  have hc : c₁ = c₂ := by
    have := congrArg LaurentSeries.MayaState.charge h
    simpa only [mayaOfShiftedYoung_charge] using this
  subst hc
  rw [mayaOfShiftedYoung_def, mayaOfShiftedYoung_def] at h
  exact ⟨rfl, LaurentSeries.mayaOfYoungDiagram_injective ((shiftMaya c₁).injective h)⟩

@[simp, grind =]
theorem mayaOfShiftedYoung_inj {c₁ c₂ : ℤ} {μ₁ μ₂ : YoungDiagram} :
    mayaOfShiftedYoung c₁ μ₁ = mayaOfShiftedYoung c₂ μ₂ ↔ c₁ = c₂ ∧ μ₁ = μ₂ :=
  ⟨fun h ↦ mayaOfShiftedYoung_injective h, fun ⟨hc, hμ⟩ ↦ hc ▸ hμ ▸ rfl⟩

/-- Membership in `mayaOfShiftedYoung c μ` matches `shiftedSchurConfig c μ`. -/
theorem mayaMem_mayaOfShiftedYoung_iff (c : ℤ) (μ : YoungDiagram) (x : HalfInt) :
    mayaMem (mayaOfShiftedYoung c μ) x = true ↔ x ∈ shiftedSchurConfig c μ := by
  rw [mayaOfShiftedYoung_def, mayaMem_shiftMaya, mayaMem_def, shiftedSchurConfig_addInt,
    mem_shiftedSchurConfig_zero_iff_occ]
  rfl

@[simp, grind =]
theorem mayaEnergy_mayaOfShiftedYoung (c : ℤ) (μ : YoungDiagram) :
    mayaEnergy (mayaOfShiftedYoung c μ) = (μ.card : ℝ) + (c : ℝ) ^ 2 / 2 := by
  rw [mayaOfShiftedYoung_def, mayaEnergy_shiftMaya_mayaOfYoungDiagram]

/-- Bijection $\Lambda(\mathbb{Z}') \simeq \mathbb{Z} \times \mathbb{Y}$ decomposing every Maya
state into its fermionic charge and underlying Young diagram. -/
def mayaStateEquivIntProdYoung : LaurentSeries.MayaState ≃ ℤ × YoungDiagram where
  toFun S := (S.charge, LaurentSeries.youngDiagramOfChargeZeroMaya (shiftMaya (-S.charge) S)
    (by rw [shiftMaya_charge, add_neg_cancel]))
  invFun p := mayaOfShiftedYoung p.1 p.2
  left_inv S := by
    dsimp only
    rw [mayaOfShiftedYoung_def, LaurentSeries.mayaOfYoungDiagram_youngDiagramOfChargeZeroMaya,
      ← shiftMaya_add, add_neg_cancel, shiftMaya_zero]
  right_inv p := by
    rcases p with ⟨c, μ⟩
    refine Prod.ext (mayaOfShiftedYoung_charge c μ) ?_
    dsimp only
    have hshift : shiftMaya (-(mayaOfShiftedYoung c μ).charge) (mayaOfShiftedYoung c μ) =
        LaurentSeries.mayaOfYoungDiagram μ := by
      rw [mayaOfShiftedYoung_charge, shiftMaya_mayaOfShiftedYoung, add_neg_cancel,
        mayaOfShiftedYoung_zero]
    apply LaurentSeries.mayaOfYoungDiagram_injective
    rw [LaurentSeries.mayaOfYoungDiagram_youngDiagramOfChargeZeroMaya, hshift]

@[simp, grind =]
theorem mayaStateEquivIntProdYoung_apply (S : LaurentSeries.MayaState) :
    mayaStateEquivIntProdYoung S =
      (S.charge, LaurentSeries.youngDiagramOfChargeZeroMaya (shiftMaya (-S.charge) S)
        (by rw [shiftMaya_charge, add_neg_cancel])) := by
  simp [mayaStateEquivIntProdYoung]

@[simp, grind =]
theorem mayaStateEquivIntProdYoung_symm_apply (p : ℤ × YoungDiagram) :
    mayaStateEquivIntProdYoung.symm p = mayaOfShiftedYoung p.1 p.2 := by
  simp [mayaStateEquivIntProdYoung]

/-! ### 2. Murnaghan--Nakayama & bosonic mode action -/

private lemma fockPairing_add_left (u₁ u₂ v : WedgeHilbert) :
    fockPairing (u₁ + u₂) v = fockPairing u₁ v + fockPairing u₂ v := by
  have hs1 : Summable (fun S : LaurentSeries.MayaState ↦ u₁ S * v S) :=
    .of_norm (summable_norm_mul_of_wedgeHilbert u₁ v)
  have hs2 : Summable (fun S : LaurentSeries.MayaState ↦ u₂ S * v S) :=
    .of_norm (summable_norm_mul_of_wedgeHilbert u₂ v)
  rw [fockPairing_def, fockPairing_def, fockPairing_def, ← hs1.tsum_add hs2]
  exact tsum_congr fun S ↦ by simp [add_mul]

private lemma fockPairing_smul_left (a : ℂ) (u v : WedgeHilbert) :
    fockPairing (a • u) v = a * fockPairing u v := by
  rw [fockPairing_def, fockPairing_def, ← tsum_mul_left]
  exact tsum_congr fun S ↦ by simp [mul_assoc]

private lemma fockPairing_zero_left (v : WedgeHilbert) : fockPairing 0 v = 0 := by
  simp [fockPairing_def]

private lemma fockPairing_add_right (u v₁ v₂ : WedgeHilbert) :
    fockPairing u (v₁ + v₂) = fockPairing u v₁ + fockPairing u v₂ := by
  rw [fockPairing_comm, fockPairing_add_left, fockPairing_comm v₁ u, fockPairing_comm v₂ u]

private lemma fockPairing_smul_right (a : ℂ) (u v : WedgeHilbert) :
    fockPairing u (a • v) = a * fockPairing u v := by
  rw [fockPairing_comm, fockPairing_smul_left, fockPairing_comm v u]

private lemma fockPairing_zero_right (u : WedgeHilbert) : fockPairing u 0 = 0 := by
  simp [fockPairing_def]

private lemma fockPairing_sum_left {ι : Type*} (s : Finset ι) (f : ι → WedgeHilbert)
    (v : WedgeHilbert) :
    fockPairing (∑ i ∈ s, f i) v = ∑ i ∈ s, fockPairing (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fockPairing_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, fockPairing_add_left, ih, Finset.sum_insert hi]

private lemma fockPairing_sum_right {ι : Type*} (s : Finset ι) (u : WedgeHilbert)
    (f : ι → WedgeHilbert) :
    fockPairing u (∑ i ∈ s, f i) = ∑ i ∈ s, fockPairing u (f i) := by
  rw [fockPairing_comm, fockPairing_sum_left]
  exact Finset.sum_congr rfl fun _ _ ↦ fockPairing_comm _ _

private lemma fockPairing_psiStarCLM_left (k : HalfInt) (u v : WedgeHilbert) :
    fockPairing (psiStarCLM k u) v = fockPairing u (psiCLM k v) := by
  rw [fockPairing_comm, ← fockPairing_psiCLM_left, fockPairing_comm]

/-- Symmetric-pairing adjointness of bosonic modes: for $n \ne 0$,
$\langle\!\langle \alpha_n x, y \rangle\!\rangle =
\langle\!\langle x, \alpha_{-n} y \rangle\!\rangle$. -/
theorem fockPairing_alphaEnd {n : ℤ} (hn : n ≠ 0) (x y : LaurentSeries.FermionFock ℂ) :
    fockPairing (fockToHilbert (alphaEnd n x)) (fockToHilbert y) =
      fockPairing (fockToHilbert x) (fockToHilbert (alphaEnd (-n) y)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [fockPairing_zero_left]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, fockPairing_add_left, hx₁, hx₂]
  | single S₁ c₁ =>
    rw [← mul_one c₁, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
      fockPairing_smul_left, fockPairing_smul_left]
    congr 1
    induction y using Finsupp.induction_linear with
    | zero => simp [fockPairing_zero_right]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, fockPairing_add_right, hy₁, hy₂]
    | single S₂ c₂ =>
      rw [← mul_one c₂, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
        fockPairing_smul_right, fockPairing_smul_right]
      congr 1
      let B : ℕ := max (LaurentSeries.mayaBound S₁) (LaurentSeries.mayaBound S₂) + n.natAbs + 2
      have hn1 : -n ≤ (n.natAbs : ℤ) := by
        have := Int.natCast_natAbs n; rcases le_abs.mp (le_abs_self (-n)) <;> omega
      have hn2 : n ≤ (n.natAbs : ℤ) := by
        have := Int.natCast_natAbs n; rcases le_abs.mp (le_abs_self n) <;> omega
      rw [alphaEnd_def, alphaEnd_def,
        LaurentSeries.fermJ_single_eq_sum_Ico ℂ n S₁ 1
          (a := -(B : ℤ)) (b := (B : ℤ)) (by omega) (by omega) (by omega),
        LaurentSeries.fermJ_single_eq_sum_Ico ℂ (-n) S₂ 1
          (a := -(B : ℤ) + n) (b := (B : ℤ) + n) (by omega) (by omega) (by omega),
        map_sum, map_sum, fockPairing_sum_left, fockPairing_sum_right]
      refine Finset.sum_bij (fun m _ ↦ m + n)
        (fun m hm ↦ by simp only [Finset.mem_Ico] at hm ⊢; omega)
        (fun a _ b _ hab ↦ by omega)
        (fun m' hm' ↦ ⟨m' - n, by simp only [Finset.mem_Ico] at hm' ⊢; omega, by omega⟩)
        fun m _ ↦ ?_
      rw [LaurentSeries.fermNormalPair_def, LaurentSeries.fermNormalPair_def,
        ite_eq_right (by omega), ite_eq_right (by omega), show m + n + -n = m by omega]
      let km := halfIntToSite.symm m
      let kmn := halfIntToSite.symm (m + n)
      have hc_m : LaurentSeries.fermCreate ℂ m = psiEnd km := by
        rw [psiEnd_def, Equiv.apply_symm_apply]
      have ha_m : LaurentSeries.fermAnnih ℂ m = psiStarEnd km := by
        rw [psiStarEnd_def, Equiv.apply_symm_apply]
      have hc_mn : LaurentSeries.fermCreate ℂ (m + n) = psiEnd kmn := by
        rw [psiEnd_def, Equiv.apply_symm_apply]
      have ha_mn : LaurentSeries.fermAnnih ℂ (m + n) = psiStarEnd kmn := by
        rw [psiStarEnd_def, Equiv.apply_symm_apply]
      change fockPairing
          (fockToHilbert (LaurentSeries.fermCreate ℂ (m + n)
            (LaurentSeries.fermAnnih ℂ m (Finsupp.single S₁ 1))))
          (fockToHilbert (Finsupp.single S₂ 1)) =
        fockPairing (fockToHilbert (Finsupp.single S₁ 1))
          (fockToHilbert (LaurentSeries.fermCreate ℂ m
            (LaurentSeries.fermAnnih ℂ (m + n) (Finsupp.single S₂ 1))))
      rw [hc_mn, ha_m, hc_m, ha_mn, fockToHilbert_psiEnd, fockToHilbert_psiStarEnd,
        fockToHilbert_psiEnd, fockToHilbert_psiStarEnd, fockPairing_psiCLM_left,
        fockPairing_psiStarCLM_left]

private noncomputable abbrev sfOf (n : ℕ) (f : TauCeti.stableSymmetricSubmodule ℂ n) :
    TauCeti.SymmetricFunction ℂ :=
  DirectSum.of (fun k ↦ TauCeti.stableSymmetricSubmodule ℂ k) n f

private noncomputable abbrev sfSchur (μ : YoungDiagram) : TauCeti.SymmetricFunction ℂ :=
  sfOf μ.card (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ))

private lemma sfSchur_ofPartition {n : ℕ} (lam : n.Partition) :
    sfSchur (YoungDiagram.ofPartition lam) = sfOf n (TauCeti.stableSchur ℂ lam) :=
  TauCeti.SymmetricFunction.ext_specialization fun _ ↦ by
    simp [sfSchur, sfOf, TauCeti.schurPoly_eq_rename]

private lemma symmLinearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {L₁ L₂ : TauCeti.SymmetricFunction ℂ →ₗ[ℂ] M}
    (h : ∀ μ : YoungDiagram, L₁ (sfSchur μ) = L₂ (sfSchur μ)) : L₁ = L₂ := by
  refine DirectSum.linearMap_ext ℂ fun n ↦ (TauCeti.stableSchurBasis ℂ n).ext fun lam ↦ ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, TauCeti.stableSchurBasis_apply]
  rw [← sfOf, ← sfSchur_ofPartition, h]

/-- Charge-$c$ linear embedding $\Lambda_{\mathbb{C}} \to \mathcal{F}_{\mathbb{C}}$ sending the
Schur basis element $s_\mu$ to $v_{\mathfrak{S}_c(\mu)}$. -/
noncomputable def symmToFock (c : ℤ) :
    TauCeti.SymmetricFunction ℂ →ₗ[ℂ] LaurentSeries.FermionFock ℂ :=
  DirectSum.toModule ℂ ℕ (LaurentSeries.FermionFock ℂ) fun n ↦
    (TauCeti.stableSchurBasis ℂ n).constr ℂ fun lam : n.Partition ↦
      LaurentSeries.fermBasis ℂ (mayaOfShiftedYoung c (YoungDiagram.ofPartition lam))

/-- Definitional expansion of `symmToFock`. -/
lemma symmToFock_def (c : ℤ) :
    symmToFock c = DirectSum.toModule ℂ ℕ (LaurentSeries.FermionFock ℂ) fun n ↦
      (TauCeti.stableSchurBasis ℂ n).constr ℂ fun lam : n.Partition ↦
        LaurentSeries.fermBasis ℂ (mayaOfShiftedYoung c (YoungDiagram.ofPartition lam)) := by rfl

private lemma symmToFock_of_stableSchur (c : ℤ) {n : ℕ} (lam : n.Partition) :
    symmToFock c (sfOf n (TauCeti.stableSchur ℂ lam)) =
      LaurentSeries.fermBasis ℂ (mayaOfShiftedYoung c (YoungDiagram.ofPartition lam)) := by
  rw [symmToFock_def, sfOf,
    ← DirectSum.lof_eq_of ℂ ℕ (fun k ↦ TauCeti.stableSymmetricSubmodule ℂ k) n,
    DirectSum.toModule_lof, ← TauCeti.stableSchurBasis_apply, Module.Basis.constr_basis]

@[simp, grind =]
theorem symmToFock_stableSchur (c : ℤ) (μ : YoungDiagram) :
    symmToFock c (DirectSum.of _ μ.card (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ))) =
      LaurentSeries.fermBasis ℂ (mayaOfShiftedYoung c μ) := by
  simpa only [TauCeti.ofPartition_shapePartition] using
    symmToFock_of_stableSchur c (TauCeti.shapePartition μ)

@[simp, grind =]
theorem shiftEnd_symmToFock (m c : ℤ) (f : TauCeti.SymmetricFunction ℂ) :
    shiftEnd m (symmToFock c f) = symmToFock (c + m) f := by
  refine DFunLike.congr_fun
    (symmLinearMap_ext (L₁ := shiftEnd m ∘ₗ symmToFock c) (L₂ := symmToFock (c + m)) fun μ ↦ ?_) f
  simp only [LinearMap.comp_apply, sfSchur, sfOf, symmToFock_stableSchur, shiftEnd_fermBasis,
    shiftMaya_mayaOfShiftedYoung]

private lemma hallInner_sfSchur (μ ν : YoungDiagram) :
    TauCeti.SymmetricFunction.hallInner ℂ (sfSchur μ) (sfSchur ν) = if μ = ν then 1 else 0 := by
  by_cases h : μ = ν
  · subst h; rw [ite_eq_left rfl, TauCeti.SymmetricFunction.hallInner_of_same,
      TauCeti.stableHallInner_stableSchur, ite_eq_left rfl]
  · rw [ite_eq_right h]
    by_cases hc : μ.card = ν.card
    · let p : μ.card.Partition := ν.toPartition hc.symm
      have hof : sfSchur ν = sfOf μ.card (TauCeti.stableSchur ℂ p) := by
        have hp := sfSchur_ofPartition p
        rwa [YoungDiagram.ofPartition_toPartition] at hp
      have hne : TauCeti.shapePartition μ ≠ p := fun hp ↦ h <| by
        have := congrArg YoungDiagram.ofPartition hp; simpa [p] using this
      rw [hof, TauCeti.SymmetricFunction.hallInner_of_same, TauCeti.stableHallInner_stableSchur,
        ite_eq_right hne]
    · exact TauCeti.SymmetricFunction.hallInner_of_ne hc _ _

/-- Hall inner-product isometry: `symmToFock` sends distinct charge sectors to orthogonal
subspaces and intertwines `hallInner ℂ` with `fockPairing`. -/
theorem fockPairing_symmToFock (c c' : ℤ) (f g : TauCeti.SymmetricFunction ℂ) :
    fockPairing (fockToHilbert (symmToFock c f)) (fockToHilbert (symmToFock c' g)) =
      if c = c' then TauCeti.SymmetricFunction.hallInner ℂ f g else 0 := by
  let L₁ : TauCeti.SymmetricFunction ℂ →ₗ[ℂ] TauCeti.SymmetricFunction ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            fockPairing (fockToHilbert (symmToFock c x)) (fockToHilbert (symmToFock c' y))
          map_add' := fun y₁ y₂ ↦ by simp [fockPairing_add_right]
          map_smul' := fun a y ↦ by simp [fockPairing_smul_right] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp [fockPairing_add_left]
      map_smul' := fun a x ↦ LinearMap.ext fun y ↦ by simp [fockPairing_smul_left] }
  let L₂ : TauCeti.SymmetricFunction ℂ →ₗ[ℂ] TauCeti.SymmetricFunction ℂ →ₗ[ℂ] ℂ :=
    if c = c' then TauCeti.SymmetricFunction.hallInner ℂ else 0
  have heq : L₁ = L₂ := symmLinearMap_ext fun μ ↦ symmLinearMap_ext fun ν ↦ by
    dsimp [L₁, L₂]
    rw [sfSchur, sfOf, symmToFock_stableSchur, symmToFock_stableSchur, fockToHilbert_fermBasis,
      fockToHilbert_fermBasis, fockPairing_wedgeBasis_left, wedgeBasis_apply]
    simp only [mayaOfShiftedYoung_inj]
    change (if c = c' ∧ μ = ν then (1 : ℂ) else 0) =
      ((if c = c' then TauCeti.SymmetricFunction.hallInner ℂ else 0) (sfSchur μ)) (sfSchur ν)
    by_cases hcc : c = c'
    · rw [ite_eq_left hcc, hallInner_sfSchur]
      by_cases hμν : μ = ν <;> simp [hcc, hμν]
    · simp [hcc]
  have hfg := DFunLike.congr_fun (DFunLike.congr_fun heq f) g
  dsimp [L₁, L₂] at hfg
  rw [hfg]; split_ifs <;> rfl

private lemma psumMulOp_sfSchur (r : ℕ+) (ν : YoungDiagram) :
    TauCeti.SymmetricFunction.psumMulOp ℂ r (sfSchur ν) =
      ∑ μ : {μ : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + (r : ℕ)},
        ((-1 : ℂ) ^ (μ.1.rimHookHeight ν)) • sfSchur μ.1 := by
  classical
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [TauCeti.SymmetricFunction.psumMulOp_apply, map_mul, map_sum,
    TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stablePsum,
    sfSchur, sfOf, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableSchur]
  have hp := TauCeti.psum_mul_schurPoly (σ := Fin d) (R := ℂ) (TauCeti.shapePartition ν) r.pos
  rw [TauCeti.ofPartition_shapePartition] at hp
  rw [hp]
  refine (Finset.sum_bij
    (fun (μ : {μ : YoungDiagram // μ.IsRimHook ν ∧ μ.card = ν.card + (r : ℕ)}) _ ↦
      μ.1.toPartition μ.2.2)
    (fun μ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using μ.2.1⟩)
    (fun μ₁ _ μ₂ _ h ↦ Subtype.ext <| by
      have := congrArg YoungDiagram.ofPartition h
      simpa using this)
    (fun p hp ↦ ⟨⟨YoungDiagram.ofPartition p, (Finset.mem_filter.mp hp).2,
      YoungDiagram.card_ofPartition p⟩, Finset.mem_univ _, YoungDiagram.toPartition_ofPartition⟩)
    fun μ _ ↦ ?_).symm
  have hsch : sfSchur μ.1 =
      sfOf (ν.card + (r : ℕ)) (TauCeti.stableSchur ℂ (μ.1.toPartition μ.2.2)) := by
    have h := sfSchur_ofPartition (μ.1.toPartition μ.2.2)
    rwa [YoungDiagram.ofPartition_toPartition] at h
  rw [map_smul, hsch, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableSchur, Algebra.smul_def, map_pow, map_neg, map_one,
    YoungDiagram.ofPartition_toPartition]

/-- Murnaghan--Nakayama creation identity: for all $r \in \mathbb{N}_+$, $\alpha_{-r}$ intertwines
multiplication by the $r$-th power sum $p_r$ under `symmToFock c`. -/
theorem alphaEnd_neg_symmToFock (r : ℕ+) (c : ℤ) (f : TauCeti.SymmetricFunction ℂ) :
    alphaEnd (-(r : ℤ)) (symmToFock c f) =
      symmToFock c (TauCeti.SymmetricFunction.psumMulOp ℂ r f) := by
  have hr_ne : (-(r : ℤ)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr r.ne_zero)
  have h0 : alphaEnd (-(r : ℤ)) ∘ₗ symmToFock 0 =
      symmToFock 0 ∘ₗ TauCeti.SymmetricFunction.psumMulOp ℂ r := by
    refine symmLinearMap_ext fun ν ↦ ?_
    simp only [LinearMap.comp_apply, psumMulOp_sfSchur, map_sum, map_smul, sfSchur, sfOf,
      symmToFock_stableSchur, mayaOfShiftedYoung_zero, alphaEnd_def, LaurentSeries.fermBasis_def,
      LaurentSeries.fermJ_neg_mayaOfYoungDiagram ℂ ν r.pos]
  have hshift := DFunLike.congr_fun (shiftEnd_comp_alphaEnd (m := c) hr_ne) (symmToFock 0 f)
  have h0f := DFunLike.congr_fun h0 f
  simp only [LinearMap.comp_apply] at hshift h0f
  rw [← zero_add c, ← shiftEnd_symmToFock c 0 f, ← shiftEnd_symmToFock c 0
    (TauCeti.SymmetricFunction.psumMulOp ℂ r f), ← hshift, h0f]

/-- Murnaghan--Nakayama annihilation identity: for all $r \in \mathbb{N}_+$, $\alpha_r$ intertwines
the power-sum adjoint derivation $r \partial_{p_r}$ (`psumAdjOp ℂ r`) under `symmToFock c`. -/
theorem alphaEnd_pos_symmToFock (r : ℕ+) (c : ℤ) (f : TauCeti.SymmetricFunction ℂ) :
    alphaEnd (r : ℤ) (symmToFock c f) =
      symmToFock c (TauCeti.SymmetricFunction.psumAdjOp ℂ r f) := by
  have hr_ne : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr r.ne_zero
  apply fockToHilbert_injective
  ext S
  obtain ⟨⟨c', μ⟩, rfl⟩ := mayaStateEquivIntProdYoung.symm.surjective S
  rw [mayaStateEquivIntProdYoung_symm_apply]
  have hbasis : wedgeBasis (mayaOfShiftedYoung c' μ) =
      fockToHilbert (symmToFock c' (sfSchur μ)) := by
    rw [sfSchur, sfOf, symmToFock_stableSchur, fockToHilbert_fermBasis]
  rw [← fockPairing_wedgeBasis_right _ (mayaOfShiftedYoung c' μ),
    ← fockPairing_wedgeBasis_right _ (mayaOfShiftedYoung c' μ), hbasis,
    fockPairing_alphaEnd hr_ne, alphaEnd_neg_symmToFock, fockPairing_symmToFock,
    fockPairing_symmToFock, TauCeti.SymmetricFunction.hallInner_comm f,
    TauCeti.SymmetricFunction.hallInner_psumMulOp, TauCeti.SymmetricFunction.hallInner_comm]

/-! ### 3. Algebraic vertex operator $\Gamma_+(t)$ and homogeneous modes -/

/-- Homogeneous degree-$d$ component of $\Gamma_+(t) = \exp(\sum_{n \ge 1} t_n \alpha_n)$. -/
noncomputable def gammaPlusHomog (t : ParamSeq) :
    ℕ → Module.End ℂ (LaurentSeries.FermionFock ℂ)
  | 0 => 1
  | d + 1 => ((d + 1 : ℂ))⁻¹ • ∑ j ∈ Finset.range (d + 1),
      (((j + 1 : ℂ) * t ⟨j + 1, Nat.succ_pos j⟩) •
        (alphaEnd (j + 1 : ℤ) * gammaPlusHomog t (d - j)))

/-- Homogeneous degree-$d$ component of $\Gamma_-(t') = \exp(\sum_{n \ge 1} t'_n \alpha_{-n})$. -/
noncomputable def gammaMinusHomog (t' : ParamSeq) :
    ℕ → Module.End ℂ (LaurentSeries.FermionFock ℂ)
  | 0 => 1
  | d + 1 => ((d + 1 : ℂ))⁻¹ • ∑ j ∈ Finset.range (d + 1),
      (((j + 1 : ℂ) * t' ⟨j + 1, Nat.succ_pos j⟩) •
        (alphaEnd (-(j + 1 : ℤ)) * gammaMinusHomog t' (d - j)))

@[simp, grind =]
theorem gammaPlusHomog_zero (t : ParamSeq) : gammaPlusHomog t 0 = 1 := by
  simp [gammaPlusHomog]

theorem gammaPlusHomog_succ (t : ParamSeq) (d : ℕ) :
    gammaPlusHomog t (d + 1) = ((d + 1 : ℂ))⁻¹ • ∑ j ∈ Finset.range (d + 1),
      (((j + 1 : ℂ) * t ⟨j + 1, Nat.succ_pos j⟩) •
        (alphaEnd (j + 1 : ℤ) * gammaPlusHomog t (d - j))) := by
  simp [gammaPlusHomog]

@[simp, grind =]
theorem gammaMinusHomog_zero (t' : ParamSeq) : gammaMinusHomog t' 0 = 1 := by
  simp [gammaMinusHomog]

theorem gammaMinusHomog_succ (t' : ParamSeq) (d : ℕ) :
    gammaMinusHomog t' (d + 1) = ((d + 1 : ℂ))⁻¹ • ∑ j ∈ Finset.range (d + 1),
      (((j + 1 : ℂ) * t' ⟨j + 1, Nat.succ_pos j⟩) •
        (alphaEnd (-(j + 1 : ℤ)) * gammaMinusHomog t' (d - j))) := by
  simp [gammaMinusHomog]

private lemma mem_support_finset_sum {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) {a : α} (ha : a ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, a ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert i s his ih =>
    rw [Finset.sum_insert his] at ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with hi | hs
    · exact ⟨i, Finset.mem_insert_self i s, hi⟩
    · obtain ⟨j, hj, hja⟩ := ih hs; exact ⟨j, Finset.mem_insert_of_mem hj, hja⟩

private lemma mem_support_linearMap_apply {f : Module.End ℂ (LaurentSeries.FermionFock ℂ)}
    {x : LaurentSeries.FermionFock ℂ} {S' : LaurentSeries.MayaState}
    (hS' : S' ∈ (f x).support) :
    ∃ T ∈ x.support, S' ∈ (f (LaurentSeries.fermBasis ℂ T)).support := by
  have hx : x = ∑ T ∈ x.support, x T • LaurentSeries.fermBasis ℂ T := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [LaurentSeries.fermBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hx, map_sum] at hS'
  obtain ⟨T, hT, hST⟩ := mem_support_finset_sum x.support _ hS'
  rw [map_smul] at hST
  exact ⟨T, hT, Finsupp.support_smul hST⟩

/-- Every Maya state in the support of `gammaPlusHomog t d (Finsupp.single S 1)` has energy
`mayaEnergy S - d`. -/
theorem mayaEnergy_of_mem_support_gammaPlusHomog (t : ParamSeq) (d : ℕ)
    {S S' : LaurentSeries.MayaState}
    (hS' : S' ∈ (gammaPlusHomog t d (Finsupp.single S 1)).support) :
    mayaEnergy S' = mayaEnergy S - (d : ℝ) := by
  induction d using Nat.strong_induction_on generalizing S' with
  | _ d ih =>
    rcases d with _ | d
    · simp only [gammaPlusHomog_zero, one_apply_eq_self, Finsupp.mem_support_iff, ne_eq] at hS'
      by_cases h : S' = S
      · subst h; simp
      · simp [h] at hS'
    · rw [gammaPlusHomog_succ, LinearMap.smul_apply, LinearMap.sum_apply] at hS'
      obtain ⟨j, hj, hSj⟩ := mem_support_finset_sum _ _ (Finsupp.support_smul hS')
      rw [LinearMap.smul_apply, mul_apply_eq_comp] at hSj
      obtain ⟨T, hT, hST⟩ := mem_support_linearMap_apply (Finsupp.support_smul hSj)
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : ((j : ℤ) + 1) ≠ 0 := by omega
      have h1 := mayaEnergy_of_mem_support_alphaEnd hne T S' hST
      have h2 := ih (d - j) (by omega) hT
      rw [h1, h2, Nat.cast_sub hj_le]; push_cast; ring

/-- `gammaPlusHomog t d` annihilates `Finsupp.single S 1` whenever `⌊mayaEnergy S⌋₊ < d`. -/
theorem gammaPlusHomog_eq_zero_of_floor_lt (t : ParamSeq) {d : ℕ}
    {S : LaurentSeries.MayaState} (hd : ⌊mayaEnergy S⌋₊ < d) :
    gammaPlusHomog t d (Finsupp.single S 1) = 0 := by
  by_contra hne
  obtain ⟨S', hS'⟩ := Finsupp.support_nonempty_iff.mpr hne
  have he := mayaEnergy_of_mem_support_gammaPlusHomog t d hS'
  have hlt : mayaEnergy S < (d : ℝ) :=
    (Nat.lt_floor_add_one (mayaEnergy S)).trans_le (by exact_mod_cast hd)
  linarith [mayaEnergy_nonneg S']

/-- Every Maya state in the support of `gammaMinusHomog t' d (Finsupp.single S 1)` has energy
`mayaEnergy S + d`. -/
theorem mayaEnergy_of_mem_support_gammaMinusHomog (t' : ParamSeq) (d : ℕ)
    {S S' : LaurentSeries.MayaState}
    (hS' : S' ∈ (gammaMinusHomog t' d (Finsupp.single S 1)).support) :
    mayaEnergy S' = mayaEnergy S + (d : ℝ) := by
  induction d using Nat.strong_induction_on generalizing S' with
  | _ d ih =>
    rcases d with _ | d
    · simp only [gammaMinusHomog_zero, one_apply_eq_self, Finsupp.mem_support_iff, ne_eq] at hS'
      by_cases h : S' = S
      · subst h; simp
      · simp [h] at hS'
    · rw [gammaMinusHomog_succ, LinearMap.smul_apply, LinearMap.sum_apply] at hS'
      obtain ⟨j, hj, hSj⟩ := mem_support_finset_sum _ _ (Finsupp.support_smul hS')
      rw [LinearMap.smul_apply, mul_apply_eq_comp] at hSj
      obtain ⟨T, hT, hST⟩ := mem_support_linearMap_apply (Finsupp.support_smul hSj)
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : -((j : ℤ) + 1) ≠ 0 := by omega
      have h1 := mayaEnergy_of_mem_support_alphaEnd hne T S' hST
      have h2 := ih (d - j) (by omega) hT
      rw [h1, h2, Nat.cast_sub hj_le]; push_cast; ring

/-- `gammaPlusHomog t d` intertwines `plethysticExpCoeff ℂ (fun k ↦ k * t k) d` under
`symmToFock c`. -/
theorem gammaPlusHomog_symmToFock (t : ParamSeq) (d : ℕ) (c : ℤ)
    (f : TauCeti.SymmetricFunction ℂ) :
    gammaPlusHomog t d (symmToFock c f) =
      symmToFock c (TauCeti.SymmetricFunction.plethysticExpCoeff ℂ (fun k ↦ (k : ℂ) * t k) d f) :=
  by
  let s : ℕ+ → ℂ := fun k ↦ (k : ℂ) * t k
  induction d using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    rcases d with _ | d
    · simp
    · rw [gammaPlusHomog_succ, TauCeti.SymmetricFunction.plethysticExpCoeff_succ]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp, map_smul, map_sum,
        show algebraMap ℚ ℂ ((d + 1 : ℕ) : ℚ)⁻¹ = ((d + 1 : ℂ))⁻¹ by simp]
      congr 1
      have hIcc : Finset.Icc 1 (d + 1) =
          (Finset.range (d + 1)).map ⟨fun j ↦ j + 1, add_left_injective 1⟩ := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨r - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
      rw [hIcc, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let jp : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
      change ((j + 1 : ℂ) * t jp) •
          alphaEnd (j + 1 : ℤ) (gammaPlusHomog t (d - j) (symmToFock c f)) =
        symmToFock c (TauCeti.SymmetricFunction.psumShiftDerivSeq ℂ s (jp : ℕ)
          (TauCeti.SymmetricFunction.plethysticExpCoeff ℂ s (d + 1 - (j + 1)) f))
      rw [Nat.succ_sub_succ_eq_sub d j, TauCeti.SymmetricFunction.psumShiftDerivSeq_pnat,
        LinearMap.smul_apply, map_smul, ih (d - j) (by omega), ← alphaEnd_pos_symmToFock jp c]
      simp [s, jp]

/-- Algebraic positive vertex operator $\Gamma_+(t) = \exp(\sum_{n \ge 1} t_n \alpha_n)$ on
`LaurentSeries.FermionFock ℂ`, locally finite by `gammaPlusHomog_eq_zero_of_floor_lt`. -/
noncomputable def gammaPlusEnd (t : ParamSeq) : Module.End ℂ (LaurentSeries.FermionFock ℂ) :=
  Finsupp.linearCombination ℂ fun S : LaurentSeries.MayaState ↦
    ∑ d ∈ Finset.range (⌊mayaEnergy S⌋₊ + 1),
      gammaPlusHomog t d (LaurentSeries.fermBasis ℂ S)

/-- Definitional expansion of `gammaPlusEnd`. -/
lemma gammaPlusEnd_def (t : ParamSeq) :
    gammaPlusEnd t = Finsupp.linearCombination ℂ fun S : LaurentSeries.MayaState ↦
      ∑ d ∈ Finset.range (⌊mayaEnergy S⌋₊ + 1),
        gammaPlusHomog t d (LaurentSeries.fermBasis ℂ S) := by rfl

/-- Evaluation of `gammaPlusEnd t` on a basis vector `fermBasis ℂ S` as a finite sum up to
`⌊mayaEnergy S⌋₊`. -/
theorem gammaPlusEnd_fermBasis (t : ParamSeq) (S : LaurentSeries.MayaState) :
    gammaPlusEnd t (LaurentSeries.fermBasis ℂ S) =
      ∑ d ∈ Finset.range (⌊mayaEnergy S⌋₊ + 1),
        gammaPlusHomog t d (LaurentSeries.fermBasis ℂ S) := by
  rw [gammaPlusEnd_def, LaurentSeries.fermBasis_def, Finsupp.linearCombination_single, one_smul]
  simp_rw [LaurentSeries.fermBasis_def]

/-- Truncation invariance: for any `N ≥ ⌊mayaEnergy S⌋₊` on all `S ∈ x.support`,
`gammaPlusEnd t x` equals the finite sum of `gammaPlusHomog t d x` over `d ∈ range (N + 1)`. -/
theorem gammaPlusEnd_eq_sum_range (t : ParamSeq) (x : LaurentSeries.FermionFock ℂ) {N : ℕ}
    (hN : ∀ S ∈ x.support, ⌊mayaEnergy S⌋₊ ≤ N) :
    gammaPlusEnd t x = ∑ d ∈ Finset.range (N + 1), gammaPlusHomog t d x := by
  have hx : x = ∑ S ∈ x.support, x S • LaurentSeries.fermBasis ℂ S := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [LaurentSeries.fermBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hrhs : (∑ d ∈ Finset.range (N + 1), gammaPlusHomog t d x) =
      ∑ d ∈ Finset.range (N + 1),
        ∑ S ∈ x.support, x S • gammaPlusHomog t d (LaurentSeries.fermBasis ℂ S) :=
    Finset.sum_congr rfl fun d _ ↦ by conv_lhs => rw [hx]; simp [map_sum, map_smul]
  rw [hrhs]; conv_lhs => rw [hx]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [map_smul, ← Finset.smul_sum, gammaPlusEnd_fermBasis]
  congr 1
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hN S hS))) fun d _ hd ↦ ?_
  rw [LaurentSeries.fermBasis_def]
  exact gammaPlusHomog_eq_zero_of_floor_lt t (not_lt.mp fun hlt ↦ hd (Finset.mem_range.mpr hlt))

private noncomputable def shiftEvalHom (t : ParamSeq) :
    TauCeti.SymmetricFunction ℂ →ₐ[ℂ] TauCeti.SymmetricFunction ℂ :=
  ((Polynomial.aeval (R := TauCeti.SymmetricFunction ℂ)
    (1 : TauCeti.SymmetricFunction ℂ)).restrictScalars ℂ).comp
    (TauCeti.SymmetricFunction.plethysticShiftAlgHom ℂ fun k ↦ (k : ℂ) * t k)

private lemma shiftEvalHom_eq_comul (t : ParamSeq) :
    shiftEvalHom t = (Algebra.TensorProduct.productMap (AlgHom.id ℂ _)
      ((Algebra.ofId ℂ (TauCeti.SymmetricFunction ℂ)).comp (okounkovEval t))).comp
      (Bialgebra.comulAlgHom ℂ (TauCeti.SymmetricFunction ℂ)) :=
  TauCeti.SymmetricFunction.algHom_ext_psum fun _ ↦ by
    simp [shiftEvalHom, Algebra.algebraMap_eq_smul_one]

private lemma shiftEvalHom_comp (t₁ t₂ : ParamSeq) :
    (shiftEvalHom t₁).comp (shiftEvalHom t₂) = shiftEvalHom (t₁ + t₂) :=
  TauCeti.SymmetricFunction.algHom_ext_psum fun k ↦ by
    simp [shiftEvalHom, Pi.add_apply, mul_add, add_assoc]

private lemma shiftEvalHom_sfSchur (μ : YoungDiagram) (t : ParamSeq) :
    shiftEvalHom t (sfSchur μ) = ∑ κ ∈ μ.subdiagrams, skewSchurSpec κ μ t • sfSchur κ := by
  rw [shiftEvalHom_eq_comul, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    TauCeti.SymmetricFunction.comul_of_stableSchur_shapePartition, map_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.comp_apply,
    Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, ← skewSchurSpec_def, mul_smul_comm, mul_one]

private lemma gammaPlusEnd_symmToFock (t : ParamSeq) (c : ℤ) (f : TauCeti.SymmetricFunction ℂ) :
    gammaPlusEnd t (symmToFock c f) = symmToFock c (shiftEvalHom t f) := by
  refine DFunLike.congr_fun
    (symmLinearMap_ext (L₁ := gammaPlusEnd t ∘ₗ symmToFock c)
      (L₂ := symmToFock c ∘ₗ (shiftEvalHom t).toLinearMap) fun μ ↦ ?_) f
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  let N : ℕ := ⌊mayaEnergy (mayaOfShiftedYoung c μ)⌋₊
  have hμN : μ.card ≤ N := by
    refine Nat.le_floor ?_
    rw [mayaEnergy_mayaOfShiftedYoung]
    have : 0 ≤ (c : ℝ) ^ 2 / 2 := by positivity
    linarith
  have hdeg : ∀ n : ℕ, N < n → (sfSchur μ) n = 0 := fun n hn ↦
    DirectSum.of_eq_of_ne _ _ _ (by omega)
  dsimp only [sfSchur, sfOf]
  rw [symmToFock_stableSchur, gammaPlusEnd_fermBasis, ← symmToFock_stableSchur,
    ← sfOf, ← sfSchur]
  simp_rw [gammaPlusHomog_symmToFock]
  rw [← map_sum (symmToFock c), shiftEvalHom, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    TauCeti.SymmetricFunction.plethysticShiftAlgHom_eq_plethysticExpPoly ℂ _ hdeg,
    TauCeti.SymmetricFunction.plethysticExpPoly_def]
  congr 1
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by simp

/-- Skew-Schur action of $\Gamma_+(t)$ on shifted Young-diagram basis states:
$\Gamma_+(t) v_{\mathfrak{S}_c(\mu)} = \sum_{\kappa \subseteq \mu} s_{\mu \setminus \kappa}(t)
v_{\mathfrak{S}_c(\kappa)}$. -/
theorem gammaPlusEnd_mayaOfShiftedYoung (t : ParamSeq) (c : ℤ) (μ : YoungDiagram) :
    gammaPlusEnd t (LaurentSeries.fermBasis ℂ (mayaOfShiftedYoung c μ)) =
      ∑ κ ∈ μ.subdiagrams,
        skewSchurSpec κ μ t • LaurentSeries.fermBasis ℂ (mayaOfShiftedYoung c κ) := by
  rw [← symmToFock_stableSchur, ← sfOf, ← sfSchur, gammaPlusEnd_symmToFock, shiftEvalHom_sfSchur,
    map_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [map_smul, sfSchur, sfOf, symmToFock_stableSchur]

/-- Charged-vacuum invariance: $\Gamma_+(t) v_m = v_m$ for every $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem gammaPlusEnd_chargeVacuum (t : ParamSeq) (m : ℤ) :
    gammaPlusEnd t (LaurentSeries.fermBasis ℂ (chargeVacuum m)) =
      LaurentSeries.fermBasis ℂ (chargeVacuum m) := by
  rw [← mayaOfShiftedYoung_bot, gammaPlusEnd_mayaOfShiftedYoung, YoungDiagram.subdiagrams_bot,
    Finset.sum_singleton, skewSchurSpec_self, one_smul]

@[simp, grind =]
theorem gammaPlusEnd_zero : gammaPlusEnd 0 = 1 := by
  refine Finsupp.lhom_ext fun S a ↦ ?_
  rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]; congr 1
  obtain ⟨⟨c, μ⟩, rfl⟩ := mayaStateEquivIntProdYoung.symm.surjective S
  rw [mayaStateEquivIntProdYoung_symm_apply, ← LaurentSeries.fermBasis_def,
    gammaPlusEnd_mayaOfShiftedYoung, one_apply_eq_self,
    Finset.sum_eq_single μ]
  · rw [skewSchurSpec_zero, ite_eq_left rfl, one_smul]
  · intro κ _ hκ; rw [skewSchurSpec_zero, ite_eq_right hκ, zero_smul]
  · exact fun hnot ↦ absurd (YoungDiagram.self_mem_subdiagrams μ) hnot

/-- Semigroup law $\Gamma_+(t_1 + t_2) = \Gamma_+(t_1) \Gamma_+(t_2)$ on `FermionFock ℂ`. -/
theorem gammaPlusEnd_add (t₁ t₂ : ParamSeq) :
    gammaPlusEnd (t₁ + t₂) = gammaPlusEnd t₁ * gammaPlusEnd t₂ := by
  refine Finsupp.lhom_ext fun S a ↦ ?_
  rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]; congr 1
  obtain ⟨⟨c, μ⟩, rfl⟩ := mayaStateEquivIntProdYoung.symm.surjective S
  rw [mayaStateEquivIntProdYoung_symm_apply, ← LaurentSeries.fermBasis_def,
    ← symmToFock_stableSchur, ← sfOf, ← sfSchur, mul_apply_eq_comp, gammaPlusEnd_symmToFock,
    gammaPlusEnd_symmToFock, gammaPlusEnd_symmToFock, ← shiftEvalHom_comp, AlgHom.comp_apply]

/-- Shift invariance $R^m \Gamma_+(t) = \Gamma_+(t) R^m$ on `FermionFock ℂ`. -/
theorem shiftEnd_comp_gammaPlusEnd (m : ℤ) (t : ParamSeq) :
    shiftEnd m ∘ₗ gammaPlusEnd t = gammaPlusEnd t ∘ₗ shiftEnd m := by
  refine Finsupp.lhom_ext fun S a ↦ ?_
  rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]; congr 1
  obtain ⟨⟨c, μ⟩, rfl⟩ := mayaStateEquivIntProdYoung.symm.surjective S
  rw [mayaStateEquivIntProdYoung_symm_apply, ← LaurentSeries.fermBasis_def,
    ← symmToFock_stableSchur, ← sfOf, ← sfSchur, LinearMap.comp_apply, LinearMap.comp_apply,
    gammaPlusEnd_symmToFock, shiftEnd_symmToFock, shiftEnd_symmToFock, gammaPlusEnd_symmToFock]

end Papers.arxiv_2403_18141
