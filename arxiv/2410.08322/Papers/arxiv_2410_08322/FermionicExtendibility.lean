module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08322.FermionicAlgebra
public import Papers.arxiv_2410_08322.FermionicTwoSite
public import Papers.arxiv_2410_08322.QuantumDeFinetti
public import Papers.arxiv_2410_08322.QuantumDefs

import Mathlib.Data.Fintype.Order
import Mathlib.GroupTheory.Perm.Fin
import Papers.arxiv_2410_08322.FermionicMonogamy

/-!
# Symmetric Extendibility of Fermionic States

Formalizes symmetric `(n, k)`-extendibility for fermionic states and its comparison with
distinguishable particles from Section 6 of Krumnow–Zimborás–Eisert, `arXiv:2410.08322v1`:
- Jordan–Wigner bridge identifying `spinTwoSiteRdm` with `twoSiteRdm` and reducing
  `fermionicTwoSiteRdm` to `twoSiteRdm` on totally even states;
- Single-site physical fermionic states `IsSingleSiteFermionicState` and bipartite separable
  fermionic states `IsFermionicBipartiteSeparable`, including trace-norm contractivity of
  `twoSiteParityChannel` and the parity-invariance characterization;
- Fermionic `(n, k)`-extendibility `IsFermionicExtendible`, construction from complete-bipartite
  fermionic extensions on arbitrary finite ordered site sets, and reduction of
  `twoSiteParityChannel` marginals to `IsDistinguishableExtendible`;
- One-sided (`(1, k)`) and two-sided (`(n, k)` and `(k, k)`) fermionic de Finetti bounds.
All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_08322

/-! ### 1. Spin and Fermionic Two-Site Reduced Density Matrix Bridge -/

private lemma trace_mul_single_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (a b : n) :
    (M * Matrix.single b a (1 : ℂ)).trace = M a b := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  · intro x _ hx; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hx.symm]
  · intro hm; exact absurd (Finset.mem_univ a) hm

private lemma eq_of_trace_mul_eq_local {n : Type*} [Fintype n] {X Y : Matrix n n ℂ}
    (h : ∀ A : Matrix n n ℂ, (X * A).trace = (Y * A).trace) : X = Y := by
  classical
  ext a b
  simpa [trace_mul_single_eq] using h (Matrix.single b a (1 : ℂ))

/-- The distinguishable spin two-site reduced density matrix `spinTwoSiteRdm` coincides with
`twoSiteRdm` on `FockConfig V p = V → SiteConfig p`. -/
theorem spinTwoSiteRdm_eq_twoSiteRdm {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) (hij : i ≠ j) :
    spinTwoSiteRdm ρ i j hij = twoSiteRdm ρ i j hij := by
  ext a b
  rw [← trace_mul_single_eq (spinTwoSiteRdm ρ i j hij) a b, trace_spinTwoSiteRdm_mul,
    twoSiteRdm_apply]
  let mkCfg : (SiteConfig p × SiteConfig p) ×
      ({v : V // v ∉ ({i, j} : Finset V)} → SiteConfig p) ≃ FockConfig V p :=
    { toFun := fun ⟨r, ζ⟩ v ↦ if h₁ : v = i then r.1 else if h₂ : v = j then r.2
        else ζ ⟨v, by simp [h₁, h₂]⟩
      invFun := fun x ↦ ((x i, x j), fun v ↦ x v.1)
      left_inv := fun ⟨⟨r₁, r₂⟩, ζ⟩ ↦ by
        refine Prod.ext (Prod.ext (by simp) (by simp [hij.symm])) ?_
        ext v α
        have h₁ : v.1 ≠ i := fun h ↦ v.2 (by simp [h])
        have h₂ : v.1 ≠ j := fun h ↦ v.2 (by simp [h])
        simp [h₁, h₂]
      right_inv := fun x ↦ by
        ext v α; by_cases h₁ : v = i <;> by_cases h₂ : v = j <;> simp [h₁, h₂, hij.symm] }
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, spinTwoSiteLift_apply,
    Matrix.single_apply]
  rw [← mkCfg.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [← mkCfg.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single ζ]
      · have hr : (fun k : {k : V // k ≠ i ∧ k ≠ j} ↦ mkCfg (b, ζ) k.1) =
            (fun k ↦ mkCfg (a, ζ) k.1) := by
          ext k α; simp [mkCfg, k.2.1, k.2.2]
        have ha : a = (mkCfg (a, ζ) i, mkCfg (a, ζ) j) := by
          rcases a with ⟨a₁, a₂⟩; simp [mkCfg, hij.symm]
        have hb : b = (mkCfg (b, ζ) i, mkCfg (b, ζ) j) := by
          rcases b with ⟨b₁, b₂⟩; simp [mkCfg, hij.symm]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hb, ha⟩ h, mul_one]
        rfl
      · intro ζ' _ hζ'
        have hne : (fun k : {k : V // k ≠ i ∧ k ≠ j} ↦ mkCfg (b, ζ') k.1) ≠
            (fun k ↦ mkCfg (a, ζ) k.1) := fun h ↦ hζ' <| by
          ext v α
          have h₁ : v.1 ≠ i := fun hi ↦ v.2 (by simp [hi])
          have h₂ : v.1 ≠ j := fun hj ↦ v.2 (by simp [hj])
          simpa [mkCfg, h₁, h₂] using congrFun (congrFun h ⟨v.1, h₁, h₂⟩) α
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ ζ) hm
    · intro r _ hr
      refine Finset.sum_eq_zero fun ζ' _ ↦ ?_
      have hrb : b ≠ (mkCfg (r, ζ') i, mkCfg (r, ζ') j) := by
        rcases r with ⟨r₁, r₂⟩; simp [mkCfg, hij.symm, hr.symm]
      split_ifs <;> simp_all
    · intro hm; exact absurd (Finset.mem_univ b) hm
  · intro r _ hr
    refine Finset.sum_eq_zero fun ζ _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    have hra : a ≠ (mkCfg (r, ζ) i, mkCfg (r, ζ) j) := by
      rcases r with ⟨r₁, r₂⟩; simp [mkCfg, hij.symm, hr.symm]
    split_ifs <;> simp_all
  · intro hm; exact absurd (Finset.mem_univ a) hm

/-- On any totally even global operator `σ`, the fermionic two-site reduced density matrix
coincides with the distinguishable `twoSiteRdm`. -/
theorem fermionicTwoSiteRdm_eq_twoSiteRdm_of_isTotallyEven {V : Type*} [Fintype V]
    [LinearOrder V] {p : ℕ} {σ : Matrix (FockConfig V p) (FockConfig V p) ℂ}
    (hσ : IsTotallyEven σ) (i j : V) (hij : i ≠ j) :
    fermionicTwoSiteRdm σ i j hij = twoSiteRdm σ i j hij :=
  (fermionicTwoSiteRdm_eq_spinTwoSiteRdm_of_isTotallyEven hσ i j hij).trans
    (spinTwoSiteRdm_eq_twoSiteRdm σ i j hij)

/-! ### 2. Single-Site Physical States and Bipartite Separable Fermionic States -/

private lemma parityChannelSiteSingle_apply {p : ℕ}
    (A : Matrix (SiteConfig p) (SiteConfig p) ℂ) (a b : SiteConfig p) :
    parityChannelSiteSingle A a b =
      ((1 + siteParitySign a * siteParitySign b) / 2) * A a b := by
  have h := congrFun (congrFun
    (parityChannel_piKronecker (V := Fin 1) (p := p) (fun _ ↦ A)) (fun _ ↦ a)) (fun _ ↦ b)
  simpa only [parityChannel_apply, Matrix.piKronecker_apply, Fin.prod_univ_one] using h.symm

private lemma twoSiteParityChannel_idem {p : ℕ}
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    twoSiteParityChannel (twoSiteParityChannel A) = twoSiteParityChannel A := by
  rw [twoSiteParityChannel_eq_equiv, twoSiteParityChannel_eq_equiv,
    StarAlgEquiv.symm_apply_apply, parityChannel_idem]

private lemma fin_two_zero_ne_one_local : (0 : Fin 2) ≠ 1 := by decide

private lemma trace_fermionicTwoSiteLift_fin2 {p : ℕ}
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    (fermionicTwoSiteLift (V := Fin 2) 0 1 fin_two_zero_ne_one_local A).trace = A.trace := by
  let h01 := fin_two_zero_ne_one_local
  let L := fermionicTwoSiteLift (V := Fin 2) (p := p) 0 1 h01
  let M := fermionicTwoSiteRdm (1 : Matrix (FockConfig (Fin 2) p) _ ℂ) 0 1 h01
  have hMtr : ∀ X, (M * X).trace = (L X).trace := fun X ↦ by
    change (M * X).trace = (fermionicTwoSiteLift (V := Fin 2) 0 1 h01 X).trace
    rw [← Matrix.one_mul (fermionicTwoSiteLift _ _ _ X), ← trace_fermionicTwoSiteRdm_mul]
  have hcomm : ∀ X, M * X = X * M := fun X ↦ eq_of_trace_mul_eq_local fun Y ↦ by
    calc (M * X * Y).trace = (L (X * Y)).trace := by rw [Matrix.mul_assoc, hMtr]
      _ = (L (Y * X)).trace := by rw [map_mul, Matrix.trace_mul_comm, ← map_mul]
      _ = (X * M * Y).trace := by
          rw [← hMtr, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  let a₀ : SiteConfig p × SiteConfig p := (fun _ ↦ false, fun _ ↦ false)
  have hMscal : M = (M a₀ a₀) • 1 := by
    ext x y
    have hxy := congrFun (congrFun (hcomm (Matrix.single y a₀ (1 : ℂ))) x) a₀
    simp only [Matrix.mul_apply, Matrix.single_apply] at hxy
    rw [Finset.sum_eq_single y (fun _ _ hz ↦ by simp [hz.symm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single a₀ (fun _ _ hz ↦ by simp [hz.symm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hxy
    by_cases h : x = y
    · subst h; simp only [ite_true, and_self, mul_one, one_mul] at hxy
      simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hxy
    · simp only [Ne.symm h, ite_false, ite_true, and_true, mul_one, zero_mul] at hxy
      simpa only [Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul, mul_zero] using hxy
  have htr1 : M.trace = (2 ^ (2 * p) : ℂ) := by
    rw [trace_fermionicTwoSiteRdm, Matrix.trace_one, card_fockConfig, Fintype.card_fin, mul_comm]
    push_cast; rfl
  have hcard : Fintype.card (SiteConfig p) = 2 ^ p := by
    change Fintype.card (Fin p → Bool) = 2 ^ p; simp
  have htr2 : M.trace = M a₀ a₀ * (2 ^ (2 * p) : ℂ) := by
    conv_lhs => rw [hMscal]
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_prod, hcard]
    push_cast; rw [← pow_add, ← two_mul]
  have hsc : M a₀ a₀ = 1 :=
    mul_right_cancel₀ (by positivity : (2 ^ (2 * p) : ℂ) ≠ 0) (by simpa using htr2.symm.trans htr1)
  rw [← hMtr A, hMscal, hsc, one_smul, Matrix.one_mul]

private lemma spinTwoSiteLift_fin2_spinTwoSiteRdm {p : ℕ}
    (Z : Matrix (FockConfig (Fin 2) p) (FockConfig (Fin 2) p) ℂ) :
    spinTwoSiteLift (V := Fin 2) 0 1 fin_two_zero_ne_one_local
      (spinTwoSiteRdm Z 0 1 fin_two_zero_ne_one_local) = Z := by
  have hEmpty : IsEmpty {v : Fin 2 // v ∉ ({0, 1} : Finset (Fin 2))} :=
    ⟨fun ⟨v, hv⟩ ↦ hv (by fin_cases v <;> simp)⟩
  have hUnique : Unique ({v : Fin 2 // v ∉ ({0, 1} : Finset (Fin 2))} → SiteConfig p) :=
    Pi.uniqueOfIsEmpty _
  ext x y
  have hcond : (fun k : {k : Fin 2 // k ≠ 0 ∧ k ≠ 1} ↦ x k.1) = (fun k ↦ y k.1) := by
    ext ⟨k, hk⟩; exfalso; fin_cases k <;> simp_all
  rw [spinTwoSiteLift_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
    spinTwoSiteRdm_eq_twoSiteRdm, twoSiteRdm_apply, Fintype.sum_unique]
  congr 1 <;> (ext k α; fin_cases k <;> simp)

private lemma spinTwoSiteRdm_fin2_spinTwoSiteLift {p : ℕ}
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    spinTwoSiteRdm
      (spinTwoSiteLift (V := Fin 2) 0 1 fin_two_zero_ne_one_local A)
      0 1 fin_two_zero_ne_one_local = A := by
  have hEmpty : IsEmpty {v : Fin 2 // v ∉ ({0, 1} : Finset (Fin 2))} :=
    ⟨fun ⟨v, hv⟩ ↦ hv (by fin_cases v <;> simp)⟩
  have hUnique : Unique ({v : Fin 2 // v ∉ ({0, 1} : Finset (Fin 2))} → SiteConfig p) :=
    Pi.uniqueOfIsEmpty _
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [spinTwoSiteRdm_eq_twoSiteRdm, twoSiteRdm_apply, Fintype.sum_unique, spinTwoSiteLift_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd (by ext ⟨k, hk⟩; exfalso; fin_cases k <;> simp_all) h]
  simp

private lemma spinTwoSiteLift_fin2_twoSiteParityChannel {p : ℕ}
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    spinTwoSiteLift (V := Fin 2) 0 1 fin_two_zero_ne_one_local (twoSiteParityChannel A) =
      parityChannel (spinTwoSiteLift (V := Fin 2) 0 1 fin_two_zero_ne_one_local A) := by
  let h01 := fin_two_zero_ne_one_local
  have hstar : parityChannel (spinTwoSiteLift (V := Fin 2) 0 1 h01 A) =
      fermionicTwoSiteLift (V := Fin 2) 0 1 h01 (twoSiteParityChannel A) :=
    eq_of_trace_mul_eq_local fun ρ ↦ by
      rw [Matrix.trace_mul_comm, ← trace_parityChannel_mul, ← trace_spinTwoSiteRdm_mul,
        ← fermionicTwoSiteRdm_eq_spinTwoSiteRdm_of_isTotallyEven (parityChannel_idem ρ),
        fermionicTwoSiteRdm_parityChannel, trace_twoSiteParityChannel_mul,
        trace_fermionicTwoSiteRdm_mul, Matrix.trace_mul_comm]
  let B := twoSiteParityChannel A
  let Y := fermionicTwoSiteLift (V := Fin 2) 0 1 h01 B
  have hYeven : IsTotallyEven Y := by
    change parityChannel Y = Y
    rw [parityChannel_fermionicTwoSiteLift, twoSiteParityChannel_idem]
  have hYrdm : fermionicTwoSiteRdm Y 0 1 h01 = B :=
    eq_of_trace_mul_eq_local fun C ↦ by
      rw [trace_fermionicTwoSiteRdm_mul, show Y * fermionicTwoSiteLift 0 1 h01 C =
        fermionicTwoSiteLift 0 1 h01 (B * C) from (map_mul _ B C).symm,
        trace_fermionicTwoSiteLift_fin2]
  have hYsrdm : spinTwoSiteRdm Y 0 1 h01 = B :=
    (fermionicTwoSiteRdm_eq_spinTwoSiteRdm_of_isTotallyEven hYeven 0 1 h01).symm.trans hYrdm
  calc spinTwoSiteLift (V := Fin 2) 0 1 h01 B
      = spinTwoSiteLift (V := Fin 2) 0 1 h01 (spinTwoSiteRdm Y 0 1 h01) := by rw [hYsrdm]
    _ = Y := spinTwoSiteLift_fin2_spinTwoSiteRdm Y
    _ = parityChannel (spinTwoSiteLift (V := Fin 2) 0 1 h01 A) := hstar.symm

private lemma twoSiteParityChannel_apply {p : ℕ}
    (X : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ)
    (a b : SiteConfig p × SiteConfig p) :
    twoSiteParityChannel X a b =
      ((1 + siteParitySign a.1 * siteParitySign b.1) / 2) *
        ((1 + siteParitySign a.2 * siteParitySign b.2) / 2) * X a b := by
  let x : FockConfig (Fin 2) p := fun i ↦ if i = 0 then a.1 else a.2
  let y : FockConfig (Fin 2) p := fun i ↦ if i = 0 then b.1 else b.2
  have h := congrFun (congrFun (spinTwoSiteLift_fin2_twoSiteParityChannel X) x) y
  have hr : (fun k : {k : Fin 2 // k ≠ 0 ∧ k ≠ 1} ↦ x k.1) = (fun k ↦ y k.1) := by
    ext ⟨k, hk⟩; exfalso; fin_cases k <;> simp_all
  rw [spinTwoSiteLift_apply, parityChannel_apply, spinTwoSiteLift_apply,
    ite_eq_left_iff.mpr (fun hc ↦ absurd hr hc),
    ite_eq_left_iff.mpr (fun hc ↦ absurd hr hc), Fin.prod_univ_two] at h
  simpa [x, y] using h

/-- A single-site operator `α` on `SiteConfig p` is a physical fermionic state if it is a
density matrix fixed by the single-site parity channel `parityChannelSiteSingle`. -/
def IsSingleSiteFermionicState {p : ℕ} (α : Matrix (SiteConfig p) (SiteConfig p) ℂ) : Prop :=
  α.IsDensityMatrix ∧ parityChannelSiteSingle α = α

/-- Characterization of `IsSingleSiteFermionicState`. -/
@[simp] theorem isSingleSiteFermionicState_iff {p : ℕ}
    (α : Matrix (SiteConfig p) (SiteConfig p) ℂ) :
    IsSingleSiteFermionicState α ↔ α.IsDensityMatrix ∧ parityChannelSiteSingle α = α := Iff.rfl

/-- A two-site state `σ` on `SiteConfig p × SiteConfig p` is bipartite fermionic separable if it
lies in the real convex hull of tensor products `α ⊗ₖ β` of single-site physical fermionic
states. -/
def IsFermionicBipartiteSeparable {p : ℕ}
    (σ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) : Prop :=
  σ ∈ convexHull ℝ {τ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ |
    ∃ α β : Matrix (SiteConfig p) (SiteConfig p) ℂ,
      IsSingleSiteFermionicState α ∧ IsSingleSiteFermionicState β ∧ τ = α ⊗ₖ β}

/-- Convex-hull definition of `IsFermionicBipartiteSeparable`. -/
theorem isFermionicBipartiteSeparable_def {p : ℕ}
    (σ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    IsFermionicBipartiteSeparable σ ↔
      σ ∈ convexHull ℝ
        {τ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ |
          ∃ α β : Matrix (SiteConfig p) (SiteConfig p) ℂ,
            IsSingleSiteFermionicState α ∧ IsSingleSiteFermionicState β ∧ τ = α ⊗ₖ β} :=
  Iff.rfl

/-- `twoSiteParityChannel` factorizes across Kronecker products as `parityChannelSiteSingle`
on each factor. -/
theorem twoSiteParityChannel_kronecker {p : ℕ}
    (α β : Matrix (SiteConfig p) (SiteConfig p) ℂ) :
    twoSiteParityChannel (α ⊗ₖ β) = parityChannelSiteSingle α ⊗ₖ parityChannelSiteSingle β := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [twoSiteParityChannel_apply, Matrix.kroneckerMap_apply, parityChannelSiteSingle_apply]
  ring

private def twoSiteParityUnitary {p : ℕ} (s : Bool × Bool) :
    Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ :=
  Matrix.diagonal fun a ↦
    (if s.1 then siteParitySign a.1 else 1) * (if s.2 then siteParitySign a.2 else 1)

private lemma twoSiteParityUnitary_mem_unitaryGroup {p : ℕ} (s : Bool × Bool) :
    twoSiteParityUnitary (p := p) s ∈
      Matrix.unitaryGroup (SiteConfig p × SiteConfig p) ℂ := by
  rcases s with ⟨b₁, b₂⟩
  have hH : (twoSiteParityUnitary (p := p) (b₁, b₂)).IsHermitian := by
    rw [twoSiteParityUnitary, Matrix.isHermitian_diagonal_iff]
    intro a; rw [IsSelfAdjoint, star_mul]
    cases b₁ <;> cases b₂ <;> simp [mul_comm]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hH.eq]
  ext a b
  simp only [twoSiteParityUnitary, Matrix.diagonal_mul_diagonal]
  by_cases h : a = b
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    cases b₁ <;> cases b₂
    · simp
    · simp
    · simp
    · simp only [ite_true]
      calc (siteParitySign a.1 * siteParitySign a.2) *
            (siteParitySign a.1 * siteParitySign a.2)
          = (siteParitySign a.1 * siteParitySign a.1) *
              (siteParitySign a.2 * siteParitySign a.2) := by ring
        _ = 1 := by simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

private lemma twoSiteParityChannel_eq_kraus_sum {p : ℕ}
    (X : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    twoSiteParityChannel X =
      ∑ s : Bool × Bool, (1 / 4 : ℝ) •
        (twoSiteParityUnitary s * X * twoSiteParityUnitary s) := by
  ext a b
  simp only [twoSiteParityChannel_apply, Matrix.sum_apply, Matrix.smul_apply, twoSiteParityUnitary,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Fintype.sum_prod_type, Fintype.sum_bool,
    ite_true, Bool.false_eq_true, ite_false]
  ring

/-- `twoSiteParityChannel` is a contraction in Schatten `1`-norm (trace norm). -/
theorem schattenNorm_one_twoSiteParityChannel_le {p : ℕ}
    (X : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    Matrix.schattenNorm 1 (twoSiteParityChannel X) ≤ Matrix.schattenNorm 1 X := by
  rw [twoSiteParityChannel_eq_kraus_sum]
  refine (schattenNorm_one_sum_smul_le Finset.univ (fun _ ↦ (1 / 4 : ℝ))
    (fun s ↦ twoSiteParityUnitary s * X * twoSiteParityUnitary s)).trans ?_
  have heq : ∀ s : Bool × Bool,
      Matrix.schattenNorm 1 (twoSiteParityUnitary s * X * twoSiteParityUnitary s) =
        Matrix.schattenNorm 1 X := fun s ↦ by
    let U : Matrix.unitaryGroup (SiteConfig p × SiteConfig p) ℂ :=
      ⟨twoSiteParityUnitary s, twoSiteParityUnitary_mem_unitaryGroup s⟩
    exact (Matrix.schattenNorm_mul_unitary 1 (twoSiteParityUnitary s * X) U).trans
      (Matrix.schattenNorm_unitary_mul 1 U X)
  have hw₁ : ∑ _s : Bool × Bool, |(1 / 4 : ℝ)| = 1 := by norm_num
  simp_rw [heq, ← Finset.sum_mul, hw₁, one_mul]
  exact le_rfl

private lemma isSingleSiteFermionicState_parityChannelSiteSingle {p : ℕ}
    {α : Matrix (SiteConfig p) (SiteConfig p) ℂ} (hα : α.IsDensityMatrix) :
    IsSingleSiteFermionicState (parityChannelSiteSingle α) := by
  let P : Matrix (SiteConfig p) (SiteConfig p) ℂ := Matrix.diagonal siteParitySign
  have hPH : P.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]; intro a; simp [IsSelfAdjoint]
  have hPsq : P * P = 1 := by
    ext a b; simp only [P, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  have heq : parityChannelSiteSingle α = (1 / 2 : ℝ) • α + (1 / 2 : ℝ) • (P * α * P) := by
    ext a b
    simp only [parityChannelSiteSingle_apply, P, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hPAP : (P * α * P).IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
    · simpa [hPH.eq] using hα.posSemidef.mul_mul_conjTranspose_same P
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPsq, Matrix.one_mul, hα.trace]
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact Matrix.convex_setOf_isDensityMatrix hα hPAP (by norm_num) (by norm_num) (by norm_num)
  · ext a b
    simp only [parityChannelSiteSingle_apply]
    rcases siteParitySign_eq_one_or_neg_one a with ha | ha <;>
      rcases siteParitySign_eq_one_or_neg_one b with hb | hb <;> rw [ha, hb] <;> ring

private def twoSiteParityChannelLinearMap (p : ℕ) :
    Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ →ₗ[ℝ]
      Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ where
  toFun := twoSiteParityChannel
  map_add' X Y := by ext a b; simp only [twoSiteParityChannel_apply, Matrix.add_apply]; ring
  map_smul' r X := by
    ext a b
    simp only [twoSiteParityChannel_apply, Matrix.smul_apply, RingHom.id_apply, Complex.real_smul]
    ring

/-- Applying `twoSiteParityChannel` to any bipartite separable state yields a bipartite
fermionic separable state. -/
theorem IsBipartiteSeparable.twoSiteParityChannel_isFermionicBipartiteSeparable {p : ℕ}
    {τ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hτ : IsBipartiteSeparable τ) :
    IsFermionicBipartiteSeparable (twoSiteParityChannel τ) := by
  let f := twoSiteParityChannelLinearMap p
  have hmem : f τ ∈ convexHull ℝ (f '' {ω : Matrix (SiteConfig p × SiteConfig p) _ ℂ |
      ∃ α β : Matrix (SiteConfig p) (SiteConfig p) ℂ,
        α.IsDensityMatrix ∧ β.IsDensityMatrix ∧ ω = α ⊗ₖ β}) := by
    rw [← LinearMap.image_convexHull]; exact Set.mem_image_of_mem f hτ
  refine convexHull_mono ?_ hmem
  rintro _ ⟨_, ⟨α, β, hα, hβ, rfl⟩, rfl⟩
  exact ⟨parityChannelSiteSingle α, parityChannelSiteSingle β,
    isSingleSiteFermionicState_parityChannelSiteSingle hα,
    isSingleSiteFermionicState_parityChannelSiteSingle hβ,
    twoSiteParityChannel_kronecker α β⟩

/-- Every bipartite fermionic separable state is bipartite separable as a distinguishable state. -/
theorem IsFermionicBipartiteSeparable.isBipartiteSeparable {p : ℕ}
    {σ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hσ : IsFermionicBipartiteSeparable σ) : IsBipartiteSeparable σ :=
  convexHull_mono (by rintro _ ⟨α, β, hα, hβ, rfl⟩; exact ⟨α, β, hα.1, hβ.1, rfl⟩) hσ

/-- Every bipartite fermionic separable state is invariant under `twoSiteParityChannel`
(totally even). -/
theorem IsFermionicBipartiteSeparable.twoSiteParityChannel_eq {p : ℕ}
    {σ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hσ : IsFermionicBipartiteSeparable σ) : twoSiteParityChannel σ = σ := by
  let f := twoSiteParityChannelLinearMap p - LinearMap.id
  have hconv : Convex ℝ {τ : Matrix (SiteConfig p × SiteConfig p) _ ℂ |
      twoSiteParityChannel τ = τ} := by
    convert (LinearMap.ker f).convex using 1
    ext τ
    change (twoSiteParityChannel τ = τ) ↔ f τ = 0
    simp [f, twoSiteParityChannelLinearMap, sub_eq_zero]
  refine convexHull_min ?_ hconv hσ
  rintro _ ⟨α, β, hα, hβ, rfl⟩
  change twoSiteParityChannel (α ⊗ₖ β) = α ⊗ₖ β
  rw [twoSiteParityChannel_kronecker, hα.2, hβ.2]

/-- Every bipartite fermionic separable state is a physical two-site fermionic state. -/
theorem IsFermionicBipartiteSeparable.isTwoSiteFermionicState {p : ℕ}
    {σ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hσ : IsFermionicBipartiteSeparable σ) : IsTwoSiteFermionicState σ := by
  let h01 := fin_two_zero_ne_one_local
  let e : FockConfig (Fin 2) p ≃ SiteConfig p × SiteConfig p :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun ab i ↦ if i = 0 then ab.1 else ab.2
      left_inv := fun x ↦ by ext i α; fin_cases i <;> rfl
      right_inv := fun ab ↦ by cases ab; rfl }
  let ρ : Matrix (FockConfig (Fin 2) p) (FockConfig (Fin 2) p) ℂ :=
    spinTwoSiteLift 0 1 h01 σ
  have hρsub : ρ = σ.submatrix e e := by
    ext x y
    have hr : (fun k : {k : Fin 2 // k ≠ 0 ∧ k ≠ 1} ↦ x k.1) = (fun k ↦ y k.1) := by
      ext ⟨k, hk⟩; exfalso; fin_cases k <;> simp_all
    simp [ρ, spinTwoSiteLift_apply, hr, e]
  have hρdm : ρ.IsDensityMatrix := by
    rw [hρsub]
    exact (Matrix.isDensityMatrix_submatrix_equiv e).mpr hσ.isBipartiteSeparable.isDensityMatrix
  have hρeven : parityChannel ρ = ρ := by
    rw [← spinTwoSiteLift_fin2_twoSiteParityChannel, hσ.twoSiteParityChannel_eq]
  have hρferm : IsFermionicState ρ := by
    rw [← hρeven]; exact parityChannel_isFermionicState hρdm
  have hrdm : fermionicTwoSiteRdm ρ 0 1 h01 = σ :=
    (fermionicTwoSiteRdm_eq_spinTwoSiteRdm_of_isTotallyEven hρeven 0 1 h01).trans
      (spinTwoSiteRdm_fin2_spinTwoSiteLift σ)
  rw [← hrdm]
  exact fermionicTwoSiteRdm_isFermionicState hρferm 0 1 h01

/-- A two-site operator `σ` is bipartite fermionic separable if and only if it is bipartite
separable and totally even (`twoSiteParityChannel σ = σ`). -/
theorem isFermionicBipartiteSeparable_iff {p : ℕ}
    (σ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    IsFermionicBipartiteSeparable σ ↔ IsBipartiteSeparable σ ∧ twoSiteParityChannel σ = σ :=
  ⟨fun h ↦ ⟨h.isBipartiteSeparable, h.twoSiteParityChannel_eq⟩,
   fun ⟨hsep, heq⟩ ↦ heq ▸ hsep.twoSiteParityChannel_isFermionicBipartiteSeparable⟩

/-! ### 3. Fermionic `(n, k)`-Extendibility -/

/-- A two-site fermionic state `ω` on `SiteConfig p × SiteConfig p` is `(n, k)`-extendible if
there exists a physical fermionic state `ρ` on `Fin (n + k)` whose fermionic two-site reduced
density matrix between every left site `Fin.castAdd k i` and right site `Fin.natAdd n j` equals
`ω`. -/
def IsFermionicExtendible {p : ℕ} (n k : ℕ)
    (ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) : Prop :=
  ∃ ρ : Matrix (FockConfig (Fin (n + k)) p) (FockConfig (Fin (n + k)) p) ℂ,
    IsFermionicState ρ ∧ ∀ (i : Fin n) (j : Fin k),
      fermionicTwoSiteRdm ρ (Fin.castAdd k i) (Fin.natAdd n j)
        (by simp [Fin.ext_iff]; omega) = ω

/-- Characterization of `IsFermionicExtendible`. -/
theorem isFermionicExtendible_iff {p : ℕ} (n k : ℕ)
    (ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    IsFermionicExtendible n k ω ↔
      ∃ ρ : Matrix (FockConfig (Fin (n + k)) p) (FockConfig (Fin (n + k)) p) ℂ,
        IsFermionicState ρ ∧ ∀ (i : Fin n) (j : Fin k),
          fermionicTwoSiteRdm ρ (Fin.castAdd k i) (Fin.natAdd n j)
            (by simp [Fin.ext_iff]; omega) = ω :=
  Iff.rfl

private lemma twoSiteStarAlgHom_ext_local {p : ℕ} {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {f g : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ →⋆ₐ[ℂ] R}
    (h0 : ∀ γ, f (twoSiteMajorana0 γ) = g (twoSiteMajorana0 γ))
    (h1 : ∀ γ, f (twoSiteMajorana1 γ) = g (twoSiteMajorana1 γ)) : f = g := by
  let h01 := fin_two_zero_ne_one_local
  let L₂ := fermionicTwoSiteLift (V := Fin 2) (p := p) 0 1 h01
  have hinj : Function.Injective L₂ := fun X Y hXY ↦ by
    let D := X - Y
    have hLD : L₂ D = 0 := by simp [D, map_sub, hXY]
    have htr0 : (Dᴴ * D).trace = 0 := by
      rw [← trace_fermionicTwoSiteLift_fin2,
        show L₂ (Dᴴ * D) = (L₂ D)ᴴ * L₂ D by
          rw [map_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, map_star],
        hLD, Matrix.mul_zero, Matrix.trace_zero]
    have hre0 : ∑ a, ∑ b, ‖D b a‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re htr0
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.zero_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simpa [RCLike.star_def, Complex.normSq_eq_norm_sq, sq] using
        (congrArg Complex.re (Complex.conj_mul' (D b a))).symm
    have hD0 : D = 0 := by
      ext b a
      have ha0 : ∑ b', ‖D b' a‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hre0 a (Finset.mem_univ a)
      have hb0 : ‖D b a‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ha0 b (Finset.mem_univ b)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb0)
    exact sub_eq_zero.mp hD0
  have hprod : ∀ l : List (Fin 2 × Fin (2 * p)),
      ∃ A, L₂ A = majoranaProd l ∧ f A = g A := fun l ↦ by
    induction l with
    | nil => exact ⟨1, by simp [majoranaProd_nil], by simp⟩
    | cons a l ih =>
      obtain ⟨B, hLB, hfgB⟩ := ih
      rcases a with ⟨t, γ⟩
      fin_cases t
      · refine ⟨twoSiteMajorana0 γ * B, ?_, ?_⟩
        · rw [map_mul, hLB, majoranaProd_cons]
          exact congrArg (· * _) (fermionicTwoSiteLift_twoSiteMajorana0 0 1 h01 γ)
        · rw [map_mul, map_mul, h0 γ, hfgB]
      · refine ⟨twoSiteMajorana1 γ * B, ?_, ?_⟩
        · rw [map_mul, hLB, majoranaProd_cons]
          exact congrArg (· * _) (fermionicTwoSiteLift_twoSiteMajorana1 0 1 h01 γ)
        · rw [map_mul, map_mul, h1 γ, hfgB]
  have hmon : ∀ I : Finset (Fin 2 × Fin (2 * p)),
      ∃ A, L₂ A = majoranaMonomial I ∧ f A = g A := fun I ↦ by
    rw [majoranaMonomial_eq]; exact hprod (lexList I)
  choose B hLB hfgB using hmon
  ext X
  have hX : X = ∑ I : Finset (Fin 2 × Fin (2 * p)), majoranaCoeff (L₂ X) I • B I :=
    hinj <| by
      rw [map_sum]
      conv_lhs => rw [eq_sum_majoranaCoeff_smul_majoranaMonomial (L₂ X)]
      exact Finset.sum_congr rfl fun I _ ↦ by rw [map_smul, hLB]
  rw [hX, map_sum, map_sum]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [map_smul, map_smul, hfgB]

private def unitConjHom {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) : Matrix n n ℂ →⋆ₐ[ℂ] Matrix n n ℂ where
  toFun A := U * A * Uᴴ
  map_one' := by rw [Matrix.mul_one, h1]
  map_mul' A B := by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, h2, Matrix.one_mul]
  map_zero' := by simp
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
  map_star' A := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma exists_even_unitary_of_perm {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    (π : Equiv.Perm V) :
    ∃ U : Matrix (FockConfig V p) (FockConfig V p) ℂ,
      (U * Uᴴ = 1 ∧ Uᴴ * U = 1) ∧ Commute U totalParity ∧
        ∀ (l : V) (γ : Fin (2 * p)), U * majoranaOp l γ * Uᴴ = majoranaOp (π l) γ := by
  refine Equiv.Perm.swap_induction_on π ?_ ?_
  · exact ⟨1, ⟨by simp, by simp⟩, Commute.one_left _, fun l γ ↦ by simp⟩
  · intro τ a b hab ⟨U, ⟨hU1, hU2⟩, hUcomm, hUmaj⟩
    let S := fermionicSiteSwap (V := V) (p := p) a b
    have hS := fermionicSiteSwap_unitary (V := V) (p := p) a b
    refine ⟨S * U, ⟨?_, ?_⟩, (commute_fermionicSiteSwap_totalParity a b).mul_left hUcomm,
      fun l γ ↦ ?_⟩
    · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU1, Matrix.one_mul, hS.1]
    · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Sᴴ S, hS.2, Matrix.one_mul, hU2]
    · rw [Matrix.conjTranspose_mul, show S * U * majoranaOp l γ * (Uᴴ * Sᴴ) =
        S * (U * majoranaOp l γ * Uᴴ) * Sᴴ by simp only [Matrix.mul_assoc],
        hUmaj, fermionicSiteSwap_conj_majoranaOp, Equiv.Perm.mul_apply]

private lemma conj_isFermionicState_and_rdm {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ)
    (π : Equiv.Perm V) :
    ∃ ρ₁ : Matrix (FockConfig V p) (FockConfig V p) ℂ,
      IsFermionicState ρ₁ ∧ ∀ (a b : V) (hab : a ≠ b),
        fermionicTwoSiteRdm ρ₁ a b hab =
          fermionicTwoSiteRdm ρ (π a) (π b) (π.injective.ne hab) := by
  obtain ⟨U, ⟨hU1, hU2⟩, hUcomm, hUmaj⟩ := exists_even_unitary_of_perm (p := p) π
  let ρ₁ := Uᴴ * ρ * U
  have hUadjComm : Commute Uᴴ (totalParity (V := V) (p := p)) := by
    change Uᴴ * totalParity = totalParity * Uᴴ
    have h := congrArg Matrix.conjTranspose hUcomm.eq
    simpa only [Matrix.conjTranspose_mul, totalParity_isHermitian.eq] using h.symm
  have hdm : ρ₁.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
    · simpa [ρ₁] using hρ.1.posSemidef.mul_mul_conjTranspose_same Uᴴ
    · dsimp only [ρ₁]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, hρ.1.trace]
  refine ⟨ρ₁, ⟨hdm, (hUadjComm.mul_left hρ.2).mul_left hUcomm⟩, fun a b hab ↦ ?_⟩
  have hlift : (unitConjHom U hU1 hU2).comp (fermionicTwoSiteLift a b hab) =
      fermionicTwoSiteLift (π a) (π b) (π.injective.ne hab) :=
    twoSiteStarAlgHom_ext_local
      (fun γ ↦ by
        change U * fermionicTwoSiteLift a b hab (twoSiteMajorana0 γ) * Uᴴ = _
        rw [fermionicTwoSiteLift_twoSiteMajorana0, fermionicTwoSiteLift_twoSiteMajorana0, hUmaj])
      (fun γ ↦ by
        change U * fermionicTwoSiteLift a b hab (twoSiteMajorana1 γ) * Uᴴ = _
        rw [fermionicTwoSiteLift_twoSiteMajorana1, fermionicTwoSiteLift_twoSiteMajorana1, hUmaj])
  refine eq_of_trace_mul_eq_local fun A ↦ ?_
  calc (fermionicTwoSiteRdm ρ₁ a b hab * A).trace
      = (Uᴴ * ρ * U * fermionicTwoSiteLift a b hab A).trace := trace_fermionicTwoSiteRdm_mul ..
    _ = (ρ * (U * fermionicTwoSiteLift a b hab A * Uᴴ)).trace := by
          simp only [Matrix.mul_assoc]
          rw [Matrix.trace_mul_comm Uᴴ]
          simp only [Matrix.mul_assoc]
    _ = (ρ * fermionicTwoSiteLift (π a) (π b) (π.injective.ne hab) A).trace := by
          congr 2; exact DFunLike.congr_fun hlift A
    _ = (fermionicTwoSiteRdm ρ (π a) (π b) (π.injective.ne hab) * A).trace :=
          (trace_fermionicTwoSiteRdm_mul ..).symm

private lemma restrict_initial_segment {V : Type*} [Fintype V] [LinearOrder V] {p m : ℕ}
    (emb : Fin m ↪o V) (hinit : ∀ (t : Fin m) (v : V), v < emb t → v ∈ Set.range emb)
    {ρ₁ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ₁ : IsFermionicState ρ₁) :
    ∃ ρ₂ : Matrix (FockConfig (Fin m) p) (FockConfig (Fin m) p) ℂ,
      IsFermionicState ρ₂ ∧ ∀ (a b : Fin m) (hab : a ≠ b),
        fermionicTwoSiteRdm ρ₂ a b hab =
          fermionicTwoSiteRdm ρ₁ (emb a) (emb b) (emb.injective.ne hab) := by
  let S₀ : Finset V := Finset.univ.map emb.toEmbedding
  have hmemS₀ : ∀ v : V, v ∈ S₀ ↔ v ∈ Set.range emb := fun v ↦ by simp [S₀]
  let embSub : Fin m ≃ S₀ :=
    Equiv.ofBijective
      (fun t ↦ ⟨emb t, Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩)
      ⟨fun _ _ h ↦ emb.injective (Subtype.mk.inj h),
       fun ⟨_, hv⟩ ↦ by obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hv; exact ⟨t, rfl⟩⟩
  let eCfg : FockConfig (Fin m) p ≃ (S₀ → SiteConfig p) :=
    Equiv.arrowCongr embSub (Equiv.refl (SiteConfig p))
  let ρ₂ : Matrix (FockConfig (Fin m) p) (FockConfig (Fin m) p) ℂ :=
    (subsetRdm S₀ ρ₁).submatrix eCfg eCfg
  have hρ₂_apply : ∀ x y : FockConfig (Fin m) p,
      ρ₂ x y = ∑ ζ : {v : V // v ∉ S₀} → SiteConfig p,
        ρ₁ (fun v ↦ if hv : v ∈ S₀ then x (embSub.symm ⟨v, hv⟩) else ζ ⟨v, hv⟩)
          (fun v ↦ if hv : v ∈ S₀ then y (embSub.symm ⟨v, hv⟩) else ζ ⟨v, hv⟩) := fun x y ↦ by
    simp only [ρ₂, Matrix.submatrix_apply, subsetRdm_apply, eCfg, Equiv.arrowCongr_apply,
      Equiv.refl_apply, Function.comp_apply]
  have hρ₂_dm : ρ₂.IsDensityMatrix :=
    (Matrix.isDensityMatrix_submatrix_equiv eCfg).mpr (subsetRdm_isDensityMatrix hρ₁.1)
  have hρ₂_comm : Commute ρ₂ totalParity := by
    ext x y
    simp only [totalParity_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, hρ₂_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    let x' : FockConfig V p :=
      fun v ↦ if hv : v ∈ S₀ then x (embSub.symm ⟨v, hv⟩) else ζ ⟨v, hv⟩
    let y' : FockConfig V p :=
      fun v ↦ if hv : v ∈ S₀ then y (embSub.symm ⟨v, hv⟩) else ζ ⟨v, hv⟩
    have hc := congrFun (congrFun hρ₁.2.eq x') y'
    simp only [totalParity_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
    let c₀ := ∏ v : {v : V // v ∉ S₀}, siteParitySign (ζ v)
    have hf : ∀ w : FockConfig (Fin m) p,
        (∏ v ∈ S₀ᶜ, siteParitySign
          ((fun v ↦ if hv : v ∈ S₀ then w (embSub.symm ⟨v, hv⟩) else ζ ⟨v, hv⟩) v)) = c₀ :=
      fun w ↦ by
        dsimp only [c₀]
        let ec : {v : V // v ∈ S₀ᶜ} ≃ {v : V // v ∉ S₀} :=
          ⟨fun v ↦ ⟨v.1, Finset.mem_compl.mp v.2⟩,
           fun v ↦ ⟨v.1, Finset.mem_compl.mpr v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [← Finset.prod_coe_sort S₀ᶜ]
        refine Fintype.prod_equiv ec _ _ fun v ↦ ?_
        have hnv : v.1 ∉ S₀ := Finset.mem_compl.mp v.2
        simp [ec, hnv]
    have hS0 : ∀ w : FockConfig (Fin m) p,
        (∏ v ∈ S₀, siteParitySign
          ((fun v ↦ if hv : v ∈ S₀ then w (embSub.symm ⟨v, hv⟩) else ζ ⟨v, hv⟩) v)) =
          ∏ t : Fin m, siteParitySign (w t) := fun w ↦ by
      rw [← Finset.prod_coe_sort S₀]
      refine Fintype.prod_equiv embSub.symm _ _ fun v ↦ ?_
      simp [v.2]
    have hc0_ne : c₀ ≠ 0 := by
      have hsq : c₀ * c₀ = 1 := by
        dsimp only [c₀]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun _ _ ↦ siteParitySign_mul_self _
      intro h0; rw [h0, mul_zero] at hsq; exact zero_ne_one hsq
    rw [← Finset.prod_mul_prod_compl S₀, ← Finset.prod_mul_prod_compl S₀] at hc
    dsimp only [x', y'] at hc
    rw [hS0 x, hS0 y, hf x, hf y] at hc
    exact mul_right_cancel₀ hc0_ne (by linear_combination hc)
  let splitInit : FockConfig V p ≃
      FockConfig (Fin m) p × ({v : V // v ∉ S₀} → SiteConfig p) :=
    { toFun := fun z ↦ (fun t ↦ z (emb t), fun v ↦ z v.1)
      invFun := fun q v ↦ if hv : v ∈ S₀ then q.1 (embSub.symm ⟨v, hv⟩) else q.2 ⟨v, hv⟩
      left_inv := fun z ↦ by
        ext v α; by_cases hv : v ∈ S₀
        · have heq : emb (embSub.symm ⟨v, hv⟩) = v :=
            congrArg Subtype.val (embSub.apply_symm_apply ⟨v, hv⟩)
          simp [hv, heq]
        · simp [hv]
      right_inv := fun ⟨x, ζ⟩ ↦ by
        refine Prod.ext ?_ ?_
        · ext t α
          have hmem : emb t ∈ S₀ := Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩
          have hsub : embSub.symm ⟨emb t, hmem⟩ = t := embSub.symm_apply_apply t
          simp [hmem, hsub]
        · ext v α; simp [v.2] }
  let Ic : Matrix ({v : V // v ∉ S₀} → SiteConfig p)
      ({v : V // v ∉ S₀} → SiteConfig p) ℂ := 1
  let initLift : Matrix (FockConfig (Fin m) p) (FockConfig (Fin m) p) ℂ →⋆ₐ[ℂ]
      Matrix (FockConfig V p) (FockConfig V p) ℂ :=
    { toFun := fun M ↦ (M ⊗ₖ Ic).submatrix splitInit splitInit
      map_one' := by
        ext x y
        simp only [Ic, Matrix.submatrix_apply, Matrix.one_kronecker_one, Matrix.one_apply,
          splitInit.injective.eq_iff]
      map_mul' := fun A B ↦ by
        have h : (A * B) ⊗ₖ Ic = (A ⊗ₖ Ic) * (B ⊗ₖ Ic) := by
          dsimp only [Ic]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rw [h, Matrix.submatrix_mul_equiv _ _ _ splitInit splitInit]
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [add_mul]
      commutes' := fun c ↦ by
        simp only [Ic, Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker,
          Matrix.one_kronecker_one]
        ext x y
        simp [Matrix.submatrix_apply, Matrix.one_apply, splitInit.injective.eq_iff]
      map_star' := fun _ ↦ by
        ext x y
        simp only [Ic, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        split_ifs <;> simp_all }
  have htr_init : ∀ M : Matrix (FockConfig (Fin m) p) (FockConfig (Fin m) p) ℂ,
      (ρ₂ * M).trace = (ρ₁ * initLift M).trace := fun M ↦ by
    have hρ₂_pt : ρ₂ = Matrix.partialTraceRight (ρ₁.submatrix splitInit.symm splitInit.symm) := by
      ext x y; rw [hρ₂_apply, Matrix.partialTraceRight_apply]; rfl
    rw [hρ₂_pt, ← Matrix.partialTraceRight_mul_kronecker_one, Matrix.trace_partialTraceRight]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [← splitInit.symm.sum_comp]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← splitInit.symm.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [initLift, Ic]
  have hmaj_init : ∀ (t : Fin m) (γ : Fin (2 * p)),
      initLift (majoranaOp t γ) = majoranaOp (emb t) γ := fun t γ ↦ by
    rw [majoranaOp_eq_piKronecker, majoranaOp_eq_piKronecker]
    ext x y
    simp only [initLift, Ic, StarAlgHom.coe_mk', AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.piKronecker_apply,
      Matrix.one_apply, splitInit, Equiv.coe_fn_mk]
    rw [← Finset.prod_mul_prod_compl S₀]
    have hS0 : (∏ v ∈ S₀, (if v < emb t then Matrix.diagonal siteParitySign
          else if v = emb t then singleSiteMajorana γ else 1) (x v) (y v)) =
        ∏ s : Fin m, (if s < t then Matrix.diagonal siteParitySign
          else if s = t then singleSiteMajorana γ else 1) (x (emb s)) (y (emb s)) := by
      rw [show S₀ = Finset.univ.map emb.toEmbedding from rfl, Finset.prod_map]
      exact Finset.prod_congr rfl fun s _ ↦ by simp [emb.lt_iff_lt, emb.injective.eq_iff]
    rw [hS0]
    by_cases hrest : (fun v : {v : V // v ∉ S₀} ↦ x v.1) = (fun v ↦ y v.1)
    · simp only [hrest, ite_true, mul_one]
      have hc1 : (∏ v ∈ S₀ᶜ, (if v < emb t then Matrix.diagonal siteParitySign
            else if v = emb t then singleSiteMajorana γ else 1) (x v) (y v)) = 1 :=
        Finset.prod_eq_one fun v hv ↦ by
          have hnv : v ∉ S₀ := Finset.mem_compl.mp hv
          have hnlt : ¬(v < emb t) := fun hlt ↦ hnv ((hmemS₀ v).mpr (hinit t v hlt))
          have hne : v ≠ emb t := fun heq ↦ hnv ((hmemS₀ v).mpr ⟨t, heq.symm⟩)
          have hxy : x v = y v := congrFun hrest ⟨v, hnv⟩
          simp only [hnlt, hne, ite_false]
          rw [hxy, Matrix.one_apply_eq]
      rw [hc1, mul_one]
    · simp only [hrest, ite_false, mul_zero]
      have hex : ∃ v : {v : V // v ∉ S₀}, x v.1 ≠ y v.1 := by
        by_contra hall; push Not at hall; exact hrest (funext hall)
      obtain ⟨⟨v₀, hv₀⟩, hxy₀⟩ := hex
      have hc0 : (∏ v ∈ S₀ᶜ, (if v < emb t then Matrix.diagonal siteParitySign
            else if v = emb t then singleSiteMajorana γ else 1) (x v) (y v)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_compl.mpr hv₀) <| by
          have hnlt : ¬(v₀ < emb t) := fun hlt ↦ hv₀ ((hmemS₀ v₀).mpr (hinit t v₀ hlt))
          have hne : v₀ ≠ emb t := fun heq ↦ hv₀ ((hmemS₀ v₀).mpr ⟨t, heq.symm⟩)
          simp only [hnlt, hne, ite_false]
          exact Matrix.one_apply_ne hxy₀
      rw [hc0, mul_zero]
  refine ⟨ρ₂, ⟨hρ₂_dm, hρ₂_comm⟩, fun a b hab ↦ ?_⟩
  have hlift : initLift.comp (fermionicTwoSiteLift a b hab) =
      fermionicTwoSiteLift (emb a) (emb b) (emb.injective.ne hab) :=
    twoSiteStarAlgHom_ext_local
      (fun γ ↦ by
        rw [StarAlgHom.comp_apply, fermionicTwoSiteLift_twoSiteMajorana0,
          fermionicTwoSiteLift_twoSiteMajorana0, hmaj_init])
      (fun γ ↦ by
        rw [StarAlgHom.comp_apply, fermionicTwoSiteLift_twoSiteMajorana1,
          fermionicTwoSiteLift_twoSiteMajorana1, hmaj_init])
  refine eq_of_trace_mul_eq_local fun A ↦ ?_
  rw [trace_fermionicTwoSiteRdm_mul, htr_init, ← StarAlgHom.comp_apply, hlift,
    ← trace_fermionicTwoSiteRdm_mul]

/-- Any two-site state `ω` realized as the uniform fermionic two-site marginal across a complete
bipartite graph `(V₁, V₂)` with `|V₁| = n` and `|V₂| = k` on an arbitrary finite ordered site set
`V` is `(n, k)`-extendible. -/
theorem isFermionicExtendible_of_completeBipartite {V : Type*} [Fintype V] [LinearOrder V]
    {p n k : ℕ} {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hn : V₁.card = n) (hk : V₂.card = k)
    {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hρ : IsFermionicState ρ)
    {ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hω : ∀ i ∈ V₁, ∀ j ∈ V₂, ∀ (hij : i ≠ j), fermionicTwoSiteRdm ρ i j hij = ω) :
    IsFermionicExtendible n k ω := by
  have hcard_union : (V₁ ∪ V₂).card = n + k := by
    rw [Finset.card_union_of_disjoint hdisj, hn, hk]
  have hle : n + k ≤ Fintype.card V := hcard_union ▸ Finset.card_le_univ (V₁ ∪ V₂)
  let eord : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  let emb : Fin (n + k) ↪o V := (Fin.castLEOrderEmb hle).trans eord.toOrderEmbedding
  have hinit : ∀ (t : Fin (n + k)) (v : V), v < emb t → v ∈ Set.range emb := fun t v hlt ↦ by
    let s := eord.symm v
    have hs : eord s < eord (Fin.castLE hle t) := by simpa [s, emb] using hlt
    have hslt : s < Fin.castLE hle t := eord.lt_iff_lt.mp hs
    exact ⟨⟨s.val, lt_trans hslt t.isLt⟩, by simp [emb, s, Fin.castLE]⟩
  let S₁₂ : Finset V := Finset.univ.map emb.toEmbedding
  have hcardS₁₂ : S₁₂.card = n + k := by simp [S₁₂]
  let e₁ : Fin n ≃ V₁ := (Fintype.equivFinOfCardEq (by simp [hn])).symm
  let e₂ : Fin k ≃ V₂ := (Fintype.equivFinOfCardEq (by simp [hk])).symm
  let eSumU : Fin n ⊕ Fin k ≃ ↥(V₁ ∪ V₂) :=
    Equiv.ofBijective
      (fun x ↦ match x with
        | Sum.inl i => ⟨(e₁ i).1, Finset.mem_union_left V₂ (e₁ i).2⟩
        | Sum.inr j => ⟨(e₂ j).1, Finset.mem_union_right V₁ (e₂ j).2⟩)
      ⟨fun a b hab ↦ by
        cases a with
        | inl i₁ =>
          cases b with
          | inl i₂ =>
            dsimp only at hab
            exact congrArg Sum.inl (e₁.injective (Subtype.ext (Subtype.mk.inj hab)))
          | inr j₂ =>
            dsimp only at hab
            exfalso
            exact Finset.disjoint_left.mp hdisj (e₁ i₁).2
              (Subtype.mk.inj hab ▸ (e₂ j₂).2)
        | inr j₁ =>
          cases b with
          | inl i₂ =>
            dsimp only at hab
            exfalso
            exact Finset.disjoint_left.mp hdisj (e₁ i₂).2
              ((Subtype.mk.inj hab).symm ▸ (e₂ j₁).2)
          | inr j₂ =>
            dsimp only at hab
            exact congrArg Sum.inr (e₂.injective (Subtype.ext (Subtype.mk.inj hab))),
       fun ⟨v, hv⟩ ↦ by
        rcases Finset.mem_union.mp hv with hv₁ | hv₂
        · exact ⟨Sum.inl (e₁.symm ⟨v, hv₁⟩), by simp⟩
        · exact ⟨Sum.inr (e₂.symm ⟨v, hv₂⟩), by simp⟩⟩
  let embSub : Fin (n + k) ≃ S₁₂ :=
    Equiv.ofBijective
      (fun t ↦ ⟨emb t, Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩)
      ⟨fun _ _ h ↦ emb.injective (Subtype.mk.inj h),
       fun ⟨_, hv⟩ ↦ by obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hv; exact ⟨t, rfl⟩⟩
  let f₀ : S₁₂ ≃ ↥(V₁ ∪ V₂) := embSub.symm.trans (finSumFinEquiv.symm.trans eSumU)
  have hcompl_card : Fintype.card {v : V // v ∉ S₁₂} = Fintype.card {v : V // v ∉ V₁ ∪ V₂} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcardS₁₂, hcard_union]
  let f₁ : {v : V // v ∉ S₁₂} ≃ {v : V // v ∉ V₁ ∪ V₂} := Fintype.equivOfCardEq hcompl_card
  let π : Equiv.Perm V :=
    (Equiv.sumCompl (· ∈ S₁₂)).symm.trans
      ((Equiv.sumCongr f₀ f₁).trans (Equiv.sumCompl (· ∈ V₁ ∪ V₂)))
  have hπ_inl : ∀ i : Fin n, π (emb (Fin.castAdd k i)) = (e₁ i).1 := fun i ↦ by
    have hmem : emb (Fin.castAdd k i) ∈ S₁₂ :=
      Finset.mem_map.mpr ⟨Fin.castAdd k i, Finset.mem_univ _, rfl⟩
    have hsub : embSub.symm ⟨emb (Fin.castAdd k i), hmem⟩ = Fin.castAdd k i :=
      embSub.symm_apply_apply _
    have hfs : finSumFinEquiv.symm (Fin.castAdd k i) = Sum.inl i :=
      finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_left i).symm
    simp only [π, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl, f₀, hsub, hfs]
    rfl
  have hπ_inr : ∀ j : Fin k, π (emb (Fin.natAdd n j)) = (e₂ j).1 := fun j ↦ by
    have hmem : emb (Fin.natAdd n j) ∈ S₁₂ :=
      Finset.mem_map.mpr ⟨Fin.natAdd n j, Finset.mem_univ _, rfl⟩
    have hsub : embSub.symm ⟨emb (Fin.natAdd n j), hmem⟩ = Fin.natAdd n j :=
      embSub.symm_apply_apply _
    have hfs : finSumFinEquiv.symm (Fin.natAdd n j) = Sum.inr j :=
      finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_right j).symm
    simp only [π, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl, f₀, hsub, hfs]
    rfl
  obtain ⟨ρ₁, hρ₁, hrdm₁⟩ := conj_isFermionicState_and_rdm hρ π
  obtain ⟨ρ₂, hρ₂, hrdm₂⟩ := restrict_initial_segment emb hinit hρ₁
  refine ⟨ρ₂, hρ₂, fun i j ↦ ?_⟩
  have hij : Fin.castAdd k i ≠ Fin.natAdd n j := by simp [Fin.ext_iff]; omega
  rw [hrdm₂ (Fin.castAdd k i) (Fin.natAdd n j) hij,
    hrdm₁ (emb (Fin.castAdd k i)) (emb (Fin.natAdd n j)) (emb.injective.ne hij)]
  have hne : π (emb (Fin.castAdd k i)) ≠ π (emb (Fin.natAdd n j)) :=
    π.injective.ne (emb.injective.ne hij)
  have heq_rdm : fermionicTwoSiteRdm ρ (π (emb (Fin.castAdd k i))) (π (emb (Fin.natAdd n j))) hne =
      fermionicTwoSiteRdm ρ (e₁ i).1 (e₂ j).1
        (fun h ↦ Finset.disjoint_left.mp hdisj (e₁ i).2 (h ▸ (e₂ j).2)) := by
    congr 1 <;> [exact hπ_inl i; exact hπ_inr j]
  exact heq_rdm.trans (hω (e₁ i).1 (e₁ i).2 (e₂ j).1 (e₂ j).2 _)

private lemma twoSiteRdm_submatrix_arrowCongr_local {V V' S : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] [Fintype S] (e : V' ≃ V)
    (ρ : Matrix (V → S) (V → S) ℂ) (i j : V') (hij : i ≠ j) :
    twoSiteRdm (ρ.submatrix (Equiv.arrowCongr e (Equiv.refl S))
        (Equiv.arrowCongr e (Equiv.refl S))) i j hij =
      twoSiteRdm ρ (e i) (e j) (e.injective.ne hij) := by
  ext p q; rw [twoSiteRdm_apply, twoSiteRdm_apply]
  let ec : {v : V' // v ∉ ({i, j} : Finset V')} ≃ {v : V // v ∉ ({e i, e j} : Finset V)} :=
    ⟨fun v ↦ ⟨e v.1, by simpa [e.injective.eq_iff] using v.2⟩,
     fun v ↦ ⟨e.symm v.1, fun hv ↦ v.2 <| by
       simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
       rcases hv with h | h <;> [left; right] <;> simpa using congrArg e h⟩,
     fun v ↦ Subtype.ext (e.symm_apply_apply v.1), fun v ↦ Subtype.ext (e.apply_symm_apply v.1)⟩
  refine Fintype.sum_equiv (Equiv.arrowCongr ec (Equiv.refl S)) _ _ fun ζ ↦ ?_
  have hcfg (r : S × S) :
      Equiv.arrowCongr e (Equiv.refl S) (fun v ↦ if h₁ : v = i then r.1
        else if h₂ : v = j then r.2 else ζ ⟨v, by simp [h₁, h₂]⟩) =
      fun v ↦ if h₁ : v = e i then r.1 else if h₂ : v = e j then r.2
        else Equiv.arrowCongr ec (Equiv.refl S) ζ ⟨v, by simp [h₁, h₂]⟩ := by
    funext v; simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
    by_cases h₁ : v = e i
    · subst h₁; simp
    · have h₁' : e.symm v ≠ i := fun h ↦ h₁ (by simpa using congrArg e h)
      by_cases h₂ : v = e j
      · subst h₂; simp [h₁, hij.symm]
      · have h₂' : e.symm v ≠ j := fun h ↦ h₂ (by simpa using congrArg e h)
        simp only [h₁, h₂, h₁', h₂', ↓reduceDIte]; rfl
  simp only [Matrix.submatrix_apply, hcfg]

/-- Applying `twoSiteParityChannel` to an `(n, k)`-extendible fermionic bipartite state yields an
`(n, k)`-extendible distinguishable bipartite state on `SiteConfig p × SiteConfig p`. -/
theorem IsFermionicExtendible.twoSiteParityChannel_isDistinguishableExtendible {p n k : ℕ}
    {ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hω : IsFermionicExtendible n k ω) :
    IsDistinguishableExtendible n k (twoSiteParityChannel ω) := by
  obtain ⟨ρ, hρ, hmarg⟩ := hω
  let σ := parityChannel ρ
  have hσ_dm : σ.IsDensityMatrix := (parityChannel_isFermionicState hρ.1).1
  have hσ_even : IsTotallyEven σ := parityChannel_idem ρ
  let eSum : Fin n ⊕ Fin k ≃ Fin (n + k) := finSumFinEquiv
  let e := Equiv.arrowCongr eSum (Equiv.refl (SiteConfig p))
  refine ⟨σ.submatrix e e, (Matrix.isDensityMatrix_submatrix_equiv e).mpr hσ_dm, fun i j ↦ ?_⟩
  rw [twoSiteRdm_submatrix_arrowCongr_local eSum σ (Sum.inl i) (Sum.inr j) (by simp)]
  have hij : Fin.castAdd k i ≠ Fin.natAdd n j := by simp [Fin.ext_iff]; omega
  have heq : twoSiteRdm σ (eSum (Sum.inl i)) (eSum (Sum.inr j))
      (eSum.injective.ne (by simp)) =
      twoSiteRdm σ (Fin.castAdd k i) (Fin.natAdd n j) hij := rfl
  rw [heq, ← fermionicTwoSiteRdm_eq_twoSiteRdm_of_isTotallyEven hσ_even,
    fermionicTwoSiteRdm_parityChannel, hmarg i j]

/-! ### 4. Fermionic Symmetric Extendibility Bounds -/

/-- Tightened Parseval + Chiribella two-sided symmetric extendibility bound for fermions: every
`(n, k)`-extendible fermionic bipartite state (`n, k ≥ 1`) is within Schatten `1`-norm distance
`2^{2p} / (2 √(nk)) + 2 · 2^{2p} / max n k` of a bipartite fermionic separable state. -/
theorem fermionic_extendibility_two_sided_parseval {p n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hω : IsFermionicExtendible n k ω) :
    ∃ σ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ,
      IsFermionicBipartiteSeparable σ ∧
        Matrix.schattenNorm 1 (ω - σ) ≤
          (2 : ℝ) ^ (2 * p) / (2 * Real.sqrt ((n : ℝ) * (k : ℝ))) +
            (2 * (2 : ℝ) ^ (2 * p)) / (max n k : ℝ) := by
  obtain ⟨ρ, hρ, hmarg⟩ := hω
  let emb₁ : Fin n ↪ Fin (n + k) := ⟨Fin.castAdd k, Fin.castAdd_injective n k⟩
  let emb₂ : Fin k ↪ Fin (n + k) := ⟨Fin.natAdd n, Fin.natAdd_injective k n⟩
  let V₁ : Finset (Fin (n + k)) := Finset.univ.map emb₁
  let V₂ : Finset (Fin (n + k)) := Finset.univ.map emb₂
  have hdisj : Disjoint V₁ V₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨j, _, hxj⟩ := Finset.mem_map.mp hx₂
    simp only [emb₁, emb₂, Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castAdd,
      Fin.val_natAdd] at hxj
    omega
  have hV₁_card : V₁.card = n := by simp [V₁]
  have hV₂_card : V₂.card = k := by simp [V₂]
  have hV₁_ne : V₁.Nonempty := Finset.card_pos.mp (by omega)
  have hV₂_ne : V₂.Nonempty := Finset.card_pos.mp (by omega)
  have hω_bip : ∀ i ∈ V₁, ∀ j ∈ V₂, ∀ (hij : i ≠ j), fermionicTwoSiteRdm ρ i j hij = ω := by
    intro a ha b hb _
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
    exact hmarg i j
  have hodd_le : Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) ≤
      (2 : ℝ) ^ (2 * p) / (2 * Real.sqrt ((n : ℝ) * (k : ℝ))) := by
    simpa [hV₁_card, hV₂_card] using
      fermionic_complete_bipartite_suppression_parseval hdisj hV₁_ne hV₂_ne hρ hω_bip
  have hext_even : IsDistinguishableExtendible n k (twoSiteParityChannel ω) :=
    IsFermionicExtendible.twoSiteParityChannel_isDistinguishableExtendible ⟨ρ, hρ, hmarg⟩
  obtain ⟨τ, hτ_sep, hτ_bd⟩ := finite_quantum_deFinetti_two_sided hn hk hext_even
  have hcard : (Fintype.card (SiteConfig p) : ℝ) ^ 2 = (2 : ℝ) ^ (2 * p) := by
    have hc : Fintype.card (SiteConfig p) = 2 ^ p := by
      change Fintype.card (Fin p → Bool) = 2 ^ p; simp
    rw [hc, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
  rw [hcard] at hτ_bd
  let σ := twoSiteParityChannel τ
  refine ⟨σ, hτ_sep.twoSiteParityChannel_isFermionicBipartiteSeparable, ?_⟩
  have hdiff_even : twoSiteParityChannel ω - σ =
      twoSiteParityChannel (twoSiteParityChannel ω - τ) := by
    have hidem := twoSiteParityChannel_idem ω
    ext a b
    have hab := congrFun (congrFun hidem a) b
    simp only [σ, Matrix.sub_apply, twoSiteParityChannel_apply] at hab ⊢
    linear_combination -hab
  have heven_le : Matrix.schattenNorm 1 (twoSiteParityChannel ω - σ) ≤
      (2 * (2 : ℝ) ^ (2 * p)) / (max n k : ℝ) := by
    rw [hdiff_even]
    exact (schattenNorm_one_twoSiteParityChannel_le _).trans hτ_bd
  have htri : Matrix.schattenNorm 1 (ω - σ) ≤
      Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) +
        Matrix.schattenNorm 1 (twoSiteParityChannel ω - σ) := by
    rw [show ω - σ = (ω - twoSiteParityChannel ω) + (twoSiteParityChannel ω - σ) by abel]
    exact Matrix.schattenNorm_add_le le_rfl _ _
  exact htri.trans (add_le_add hodd_le heven_le)

/-- Two-sided symmetric extendibility bound for fermions: every `(n, k)`-extendible fermionic
bipartite state (`n, k ≥ 1`) is within Schatten `1`-norm distance
`2^{4p} / (4 √(nk)) + 8 / k` of a bipartite fermionic separable state. -/
theorem fermionic_extendibility_two_sided {p n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hω : IsFermionicExtendible n k ω) :
    ∃ σ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ,
      IsFermionicBipartiteSeparable σ ∧
        Matrix.schattenNorm 1 (ω - σ) ≤
          (2 : ℝ) ^ (4 * p) / (4 * Real.sqrt ((n : ℝ) * (k : ℝ))) + 8 / (k : ℝ) := by
  rcases p with _ | _ | p'
  · obtain ⟨ρ, hρ, hmarg⟩ := hω
    have hω_dm : ω.IsDensityMatrix := by
      rw [← hmarg ⟨0, hn⟩ ⟨0, hk⟩]
      exact (fermionicTwoSiteRdm_isFermionicState hρ _ _ _).1
    let z₀ : SiteConfig 0 := Fin.elim0
    let p₀ : SiteConfig 0 × SiteConfig 0 := (z₀, z₀)
    have hsub1 : ∀ a b : SiteConfig 0, a = b := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
    have hsub2 : ∀ x y : SiteConfig 0 × SiteConfig 0, x = y :=
      fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ Prod.ext (hsub1 a₁ b₁) (hsub1 a₂ b₂)
    have huniv2 : (Finset.univ : Finset (SiteConfig 0 × SiteConfig 0)) = {p₀} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact hsub2 x p₀
    have huniv1 : (Finset.univ : Finset (SiteConfig 0)) = {z₀} := by
      ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact hsub1 a z₀
    have hω_eq_one : ω = 1 := by
      ext a b
      rw [hsub2 a p₀, hsub2 b p₀, Matrix.one_apply_eq]
      have htr := hω_dm.trace
      rwa [Matrix.trace, huniv2, Finset.sum_singleton, Matrix.diag_apply] at htr
    have hone_ferm : IsSingleSiteFermionicState (1 : Matrix (SiteConfig 0) (SiteConfig 0) ℂ) := by
      refine ⟨Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.one, ?_⟩, ?_⟩
      · rw [Matrix.trace_one, Fintype.card, huniv1, Finset.card_singleton, Nat.cast_one]
      · ext a b
        rw [hsub1 a z₀, hsub1 b z₀, parityChannelSiteSingle_apply, siteParitySign_mul_self]
        norm_num
    have hω_sep : IsFermionicBipartiteSeparable ω := by
      rw [hω_eq_one]
      refine subset_convexHull ℝ _ ⟨1, 1, hone_ferm, hone_ferm, ?_⟩
      ext a b; rw [hsub2 a p₀, hsub2 b p₀]; simp [p₀]
    refine ⟨ω, hω_sep, ?_⟩
    rw [sub_self, Matrix.schattenNorm_zero zero_lt_one]
    positivity
  · obtain ⟨σ, hσ, hbd⟩ := fermionic_extendibility_two_sided_parseval hn hk hω
    refine ⟨σ, hσ, hbd.trans ?_⟩
    have h1 : (2 : ℝ) ^ (2 * 1) / (2 * Real.sqrt ((n : ℝ) * (k : ℝ))) ≤
        (2 : ℝ) ^ (4 * 1) / (4 * Real.sqrt ((n : ℝ) * (k : ℝ))) := by
      rw [show (2 : ℝ) ^ (2 * 1) / (2 * Real.sqrt ((n : ℝ) * (k : ℝ))) =
          8 / (4 * Real.sqrt ((n : ℝ) * (k : ℝ))) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h2 : (2 * (2 : ℝ) ^ (2 * 1)) / (max n k : ℝ) ≤ 8 / (k : ℝ) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (2 * 1) = 8 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hk)
        (by exact_mod_cast le_max_right n k)
    exact add_le_add h1 h2
  · set p := p' + 2
    obtain ⟨σ, hσ, hbd⟩ := fermionic_extendibility_two_sided_parseval hn hk hω
    refine ⟨σ, hσ, hbd.trans ?_⟩
    let x : ℝ := (2 : ℝ) ^ (2 * p)
    have hx16 : 16 ≤ x := by
      dsimp only [x]
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * p) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hx_sq : (2 : ℝ) ^ (4 * p) = x ^ 2 := by
      dsimp only [x]; rw [← pow_mul]; ring_nf
    have hnk_pos : 0 < (n : ℝ) * (k : ℝ) :=
      mul_pos (by exact_mod_cast hn) (by exact_mod_cast hk)
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * (k : ℝ)) := Real.sqrt_pos.mpr hnk_pos
    have hsqrt_le_max : Real.sqrt ((n : ℝ) * (k : ℝ)) ≤ (max n k : ℝ) := by
      have hm_nonneg : 0 ≤ (max n k : ℝ) := by positivity
      rw [← Real.sqrt_sq hm_nonneg]
      refine Real.sqrt_le_sqrt ?_
      rw [sq]
      exact mul_le_mul (by exact_mod_cast le_max_left n k) (by exact_mod_cast le_max_right n k)
        (Nat.cast_nonneg k) hm_nonneg
    have hmax_div : (2 * x) / (max n k : ℝ) ≤ (2 * x) / Real.sqrt ((n : ℝ) * (k : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le_max
    calc x / (2 * Real.sqrt ((n : ℝ) * (k : ℝ))) + (2 * x) / (max n k : ℝ)
        ≤ x / (2 * Real.sqrt ((n : ℝ) * (k : ℝ))) +
            (2 * x) / Real.sqrt ((n : ℝ) * (k : ℝ)) := add_le_add_right hmax_div _
      _ = (10 * x) / (4 * Real.sqrt ((n : ℝ) * (k : ℝ))) := by ring
      _ ≤ (x ^ 2) / (4 * Real.sqrt ((n : ℝ) * (k : ℝ))) :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ = (2 : ℝ) ^ (4 * p) / (4 * Real.sqrt ((n : ℝ) * (k : ℝ))) := by rw [hx_sq]
      _ ≤ (2 : ℝ) ^ (4 * p) / (4 * Real.sqrt ((n : ℝ) * (k : ℝ))) + 8 / (k : ℝ) :=
          le_add_of_nonneg_right (by positivity)

/-- Equal-side `(k, k)` symmetric extendibility bound for fermions (`k ≥ 1`): every
`(k, k)`-extendible fermionic bipartite state is within Schatten `1`-norm distance
`(2^{4p} + 32) / (4 k)` of a bipartite fermionic separable state. -/
theorem fermionic_extendibility_equal_sides {p k : ℕ} (hk : 1 ≤ k)
    {ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hω : IsFermionicExtendible k k ω) :
    ∃ σ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ,
      IsFermionicBipartiteSeparable σ ∧
        Matrix.schattenNorm 1 (ω - σ) ≤ ((2 : ℝ) ^ (4 * p) + 32) / (4 * (k : ℝ)) := by
  obtain ⟨σ, hσ, hbd⟩ := fermionic_extendibility_two_sided hk hk hω
  refine ⟨σ, hσ, hbd.trans_eq ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [Real.sqrt_mul_self hk_pos.le]
  field_simp [hk_pos.ne']
  ring

/-- Tightened Parseval + Chiribella one-sided `(1, k)` symmetric extendibility bound for fermions
(`k ≥ 1`). -/
theorem fermionic_extendibility_one_sided_parseval {p k : ℕ} (hk : 1 ≤ k)
    {ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hω : IsFermionicExtendible 1 k ω) :
    ∃ σ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ,
      IsFermionicBipartiteSeparable σ ∧
        Matrix.schattenNorm 1 (ω - σ) ≤
          (2 : ℝ) ^ (2 * p) / (2 * Real.sqrt (k : ℝ)) +
            (2 * (2 : ℝ) ^ (2 * p)) / (k : ℝ) := by
  obtain ⟨σ, hσ, hbd⟩ := fermionic_extendibility_two_sided_parseval le_rfl hk hω
  refine ⟨σ, hσ, hbd.trans_eq ?_⟩
  rw [Nat.cast_one, one_mul, show (max 1 k : ℝ) = (k : ℝ) by exact_mod_cast max_eq_right hk]

/-- One-sided `(1, k)` symmetric extendibility bound for fermions (`k ≥ 1`): every
`(1, k)`-extendible fermionic bipartite state is within Schatten `1`-norm distance
`2^{4p} / (4 √k) + 8 / k` of a bipartite fermionic separable state. -/
theorem fermionic_extendibility_one_sided {p k : ℕ} (hk : 1 ≤ k)
    {ω : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hω : IsFermionicExtendible 1 k ω) :
    ∃ σ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ,
      IsFermionicBipartiteSeparable σ ∧
        Matrix.schattenNorm 1 (ω - σ) ≤
          (2 : ℝ) ^ (4 * p) / (4 * Real.sqrt (k : ℝ)) + 8 / (k : ℝ) := by
  obtain ⟨σ, hσ, hbd⟩ := fermionic_extendibility_two_sided le_rfl hk hω
  refine ⟨σ, hσ, hbd.trans_eq ?_⟩
  rw [Nat.cast_one, one_mul]

/-- Unconditional non-degenerate witness for `IsFermionicExtendible`: for all `n, k : ℕ` with
`1 ≤ n` and `1 ≤ k`, the two-site RDM `ω` of `optimalityState` across a partition of `Fin (n + k)`
into parts of sizes `n` and `k` is a non-totally-even `(n, k)`-extendible fermionic density matrix
with strictly positive odd-sector trace norm `‖ω - twoSiteParityChannel ω‖₁ > 0`. -/
theorem exists_isFermionicExtendible_nondegenerate {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ ω : Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ,
      ω.IsDensityMatrix ∧ IsFermionicExtendible n k ω ∧ ω ≠ twoSiteParityChannel ω ∧
        0 < Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) := by
  let emb₁ : Fin n ↪ Fin (n + k) := ⟨Fin.castAdd k, Fin.castAdd_injective n k⟩
  let emb₂ : Fin k ↪ Fin (n + k) := ⟨Fin.natAdd n, Fin.natAdd_injective k n⟩
  let V₁ : Finset (Fin (n + k)) := Finset.univ.map emb₁
  let V₂ : Finset (Fin (n + k)) := Finset.univ.map emb₂
  have hdisj : Disjoint V₁ V₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨j, _, hxj⟩ := Finset.mem_map.mp hx₂
    simp only [emb₁, emb₂, Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castAdd,
      Fin.val_natAdd] at hxj
    omega
  have hV₁_card : V₁.card = n := by simp [V₁]
  have hV₂_card : V₂.card = k := by simp [V₂]
  let ρ := optimalityState V₁ V₂
  have hρ : IsFermionicState ρ := optimalityState_isFermionicState hdisj
  let ω : Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ :=
    (1 / 4 : ℂ) • ((((Real.sqrt ((n : ℝ) * (k : ℝ)))⁻¹ : ℝ) : ℂ) • Complex.I •
      (twoSiteMajorana0 (p := 1) 0 * twoSiteMajorana1 (p := 1) 1) + 1)
  have hmarg : ∀ i ∈ V₁, ∀ j ∈ V₂, ∀ (hij : i ≠ j), fermionicTwoSiteRdm ρ i j hij = ω := by
    intro i hi j hj _
    simpa [ρ, ω, hV₁_card, hV₂_card] using fermionicTwoSiteRdm_optimalityState hdisj hi hj
  let i₀ : Fin (n + k) := emb₁ ⟨0, hn⟩
  let j₀ : Fin (n + k) := emb₂ ⟨0, hk⟩
  have hi₀ : i₀ ∈ V₁ := Finset.mem_map.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩
  have hj₀ : j₀ ∈ V₂ := Finset.mem_map.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩
  have hij₀ : i₀ ≠ j₀ := fun h ↦ Finset.disjoint_left.mp hdisj hi₀ (h ▸ hj₀)
  have hω_dm : ω.IsDensityMatrix := by
    rw [← hmarg i₀ hi₀ j₀ hj₀ hij₀]
    exact (fermionicTwoSiteRdm_isFermionicState hρ i₀ j₀ hij₀).1
  have hω_ext : IsFermionicExtendible n k ω :=
    isFermionicExtendible_of_completeBipartite hdisj hV₁_card hV₂_card hρ hmarg
  have hnorm_pos : 0 < Matrix.schattenNorm 1 (ω - twoSiteParityChannel ω) := by
    have hdist : Matrix.schattenNorm 1
        (fermionicTwoSiteRdm ρ i₀ j₀ hij₀ -
          fermionicTwoSiteRdm (parityChannel ρ) i₀ j₀ hij₀) =
        1 / Real.sqrt ((V₁.card : ℝ) * (V₂.card : ℝ)) :=
      optimalityState_twoSite_dist hdisj hi₀ hj₀
    rw [fermionicTwoSiteRdm_parityChannel, hmarg i₀ hi₀ j₀ hj₀ hij₀, hV₁_card, hV₂_card] at hdist
    rw [hdist]
    have hnk_pos : (0 : ℝ) < (n : ℝ) * (k : ℝ) :=
      mul_pos (by exact_mod_cast hn) (by exact_mod_cast hk)
    positivity
  have hω_ne : ω ≠ twoSiteParityChannel ω := by
    intro heq
    rw [← heq, sub_self, Matrix.schattenNorm_zero zero_lt_one] at hnorm_pos
    exact lt_irrefl 0 hnorm_pos
  exact ⟨ω, hω_dm, hω_ext, hω_ne, hnorm_pos⟩

end Papers.arxiv_2410_08322
