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

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2410_08322.FermionicAlgebra
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Prod.Lex.Basic

/-!
# Fermionic Two-Site Lifts, Reduced Density Matrices, and Jordan–Wigner Bridge

Formalizes the single-site Kronecker factorization of Jordan–Wigner Majorana operators,
distinguishable spin vs. fermionic two-site operator lifts and reduced density matrices, the
Jordan–Wigner bridge for totally even operators, and `p = 1` two-site separability from
Sections 2–3 of Krumnow–Zimborás–Eisert, `arXiv:2410.08322v1`:
- Single-site Majorana operators `singleSiteMajorana` and Kronecker product identities
  `majoranaOp_eq_piKronecker`/`majoranaOp_pair_piKronecker`;
- Two-site algebra isomorphism `twoSiteEquiv`, Majorana operators `twoSiteMajorana0`/`1`,
  total parity `twoSiteTotalParity`, parity channel `twoSiteParityChannel`, and fermionic swap
  `twoSiteFermionicSwap`;
- Spin and fermionic two-site lifts/RDMs `spinTwoSiteLift`/`spinTwoSiteRdm` and
  `fermionicTwoSiteLift`/`fermionicTwoSiteRdm`, equivalence with `TauCeti.QuantumSpin.partialTrace`,
  and parity/swap invariance;
- Jordan–Wigner bridge `fermionicTwoSiteRdm_eq_spinTwoSiteRdm_of_isTotallyEven` and `p = 1`
  separability `isTwoSiteTotallyEven_eq_sum_single_kronecker_of_one`.
All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2410_08322

/-! ### Section 1: Single-Site Majorana Factorization -/

section SingleSiteMajorana
variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- Local single-site Majorana operator acting on `SiteConfig p`. -/
def singleSiteMajorana {p : ℕ} (γ : Fin (2 * p)) :
    Matrix (SiteConfig p) (SiteConfig p) ℂ :=
  Matrix.of fun s t ↦
    if t = Function.update s (majoranaMode γ) !(s (majoranaMode γ)) then
      (∏ β : Fin p, if β < majoranaMode γ ∧ s β = true then (-1 : ℂ) else 1) *
        majoranaPhase (decide (γ.val % 2 = 1)) (s (majoranaMode γ))
    else 0

theorem majoranaOp_eq_piKronecker (k : V) (γ : Fin (2 * p)) :
    majoranaOp (V := V) (p := p) k γ = Matrix.piKronecker fun l ↦
      if l < k then Matrix.diagonal (siteParitySign (p := p))
      else if l = k then singleSiteMajorana γ else 1 := by
  classical
  ext x y
  rw [majoranaOp_apply, Matrix.piKronecker_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  by_cases hrest : ∀ l : V, l ≠ k → x l = y l
  · have hprod : ∏ l ∈ Finset.univ.erase k,
        (if l < k then Matrix.diagonal (siteParitySign (p := p))
          else if l = k then singleSiteMajorana γ else 1) (x l) (y l) =
        ∏ l ∈ Finset.univ.erase k, if l < k then siteParitySign (x l) else 1 :=
      Finset.prod_congr rfl fun l hl ↦ by
        have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
        rw [hrest l hlk]; by_cases hlt : l < k <;> simp [hlk, hlt]
    have hflip : (y = flipMode k (majoranaMode γ) x) ↔
        y k = Function.update (x k) (majoranaMode γ) !(x k (majoranaMode γ)) :=
      ⟨by rintro rfl; exact flipMode_apply_site_self k (majoranaMode γ) x, fun hk ↦ by
        ext l β; by_cases hlk : l = k
        · subst hlk; rw [flipMode_apply_site_self]; exact congrFun hk β
        · rw [← hrest l hlk, flipMode_apply_of_ne (Or.inl hlk)]⟩
    rw [hprod]
    simp only [lt_self_iff_false, ite_false, ite_true, singleSiteMajorana, Matrix.of_apply, hflip]
    split_ifs with h
    · rw [jwSign_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have he : ∏ l ∈ Finset.univ.erase k, ∏ β : Fin p,
          (if (l < k ∨ l = k ∧ β < majoranaMode γ) ∧ x l β = true then (-1 : ℂ) else 1) =
          ∏ l ∈ Finset.univ.erase k, if l < k then siteParitySign (x l) else 1 :=
        Finset.prod_congr rfl fun l hl ↦ by
          have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
          by_cases hlt : l < k <;> simp [hlk, hlt, siteParitySign_eq]
      rw [he]; simp only [lt_self_iff_false, false_or, true_and]; ring
    · ring
  · push Not at hrest; obtain ⟨l₀, hl₀k, hl₀xy⟩ := hrest
    have hny : y ≠ flipMode k (majoranaMode γ) x := fun hy ↦ hl₀xy (funext fun β ↦ by
      have h := congrFun (congrFun hy l₀) β; rw [flipMode_apply_of_ne (Or.inl hl₀k)] at h
      exact h.symm)
    have h0 : ∏ l ∈ Finset.univ.erase k,
        (if l < k then Matrix.diagonal (siteParitySign (p := p))
          else if l = k then singleSiteMajorana γ else 1) (x l) (y l) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hl₀k, Finset.mem_univ l₀⟩)
        (by by_cases hlt : l₀ < k <;> simp [hl₀k, hlt, hl₀xy])
    simp [hny, h0]

theorem majoranaOp_pair_piKronecker (k : V) (γ₁ γ₂ : Fin (2 * p)) :
    majoranaOp (V := V) (p := p) k γ₁ * majoranaOp k γ₂ = Matrix.piKronecker fun l ↦
      if l = k then singleSiteMajorana γ₁ * singleSiteMajorana γ₂ else 1 := by
  rw [majoranaOp_eq_piKronecker, majoranaOp_eq_piKronecker, Matrix.piKronecker_mul]
  congr 1; funext l; by_cases hlt : l < k
  · simp only [hlt, ite_true, hlt.ne, ite_false, Matrix.diagonal_mul_diagonal]
    ext s t; simp [Matrix.diagonal_apply, Matrix.one_apply]
  · by_cases hlk : l = k <;> simp [hlt, hlk]

end SingleSiteMajorana

/-! ### Section 2: Two-Site Algebra, Lifts, Reduced Density Matrices, and Jordan–Wigner Bridge -/

section TwoSiteFermionic

private lemma fin_two_eq_zero_or_one (t : Fin 2) : t = 0 ∨ t = 1 := by
  fin_cases t <;> simp

private lemma mul_unitary {n : Type*} [Fintype n] [DecidableEq n] {U W : Matrix n n ℂ}
    (hU : U * Uᴴ = 1 ∧ Uᴴ * U = 1) (hW : W * Wᴴ = 1 ∧ Wᴴ * W = 1) :
    (U * W) * (U * W)ᴴ = 1 ∧ (U * W)ᴴ * (U * W) = 1 := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  exact ⟨by rw [← Matrix.mul_assoc W Wᴴ, hW.1, Matrix.one_mul, hU.1],
         by rw [← Matrix.mul_assoc Uᴴ U, hU.2, Matrix.one_mul, hW.2]⟩

/-- Equivalence between `FockConfig (Fin 2) p` and `SiteConfig p × SiteConfig p`. -/
def finTwoConfigEquiv (p : ℕ) : FockConfig (Fin 2) p ≃ SiteConfig p × SiteConfig p where
  toFun x := (x 0, x 1)
  invFun ab i := if i = 0 then ab.1 else ab.2
  left_inv x := by ext i α; fin_cases i <;> rfl
  right_inv ab := by cases ab; rfl

/-- `⋆`-algebra isomorphism on two-site matrices induced by `finTwoConfigEquiv p`. -/
def twoSiteEquiv (p : ℕ) :
    Matrix (FockConfig (Fin 2) p) (FockConfig (Fin 2) p) ℂ ≃⋆ₐ[ℂ]
      Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ where
  toFun M := M.submatrix (finTwoConfigEquiv p).symm (finTwoConfigEquiv p).symm
  invFun A := A.submatrix (finTwoConfigEquiv p) (finTwoConfigEquiv p)
  left_inv M := by ext x y; simp
  right_inv A := by ext a b; simp
  map_mul' M N := by
    ext a b; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact ((finTwoConfigEquiv p).symm.sum_comp _).symm
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

/-- First-site Majorana operator on `SiteConfig p × SiteConfig p`. -/
def twoSiteMajorana0 {p : ℕ} (γ : Fin (2 * p)) :
    Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ :=
  twoSiteEquiv p (majoranaOp (V := Fin 2) 0 γ)
/-- Second-site Majorana operator on `SiteConfig p × SiteConfig p`. -/
def twoSiteMajorana1 {p : ℕ} (γ : Fin (2 * p)) :
    Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ :=
  twoSiteEquiv p (majoranaOp (V := Fin 2) 1 γ)
/-- Total parity operator on `SiteConfig p × SiteConfig p`. -/
def twoSiteTotalParity {p : ℕ} :
    Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ :=
  twoSiteEquiv p (totalParity (V := Fin 2) (p := p))
/-- Parity-dephasing channel on `SiteConfig p × SiteConfig p`. -/
def twoSiteParityChannel {p : ℕ}
    (X : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ :=
  Matrix.of fun a b ↦ ((1 + siteParitySign a.1 * siteParitySign b.1) / 2) *
    ((1 + siteParitySign a.2 * siteParitySign b.2) / 2) * X a b
/-- A two-site physical fermionic state commutes with `twoSiteTotalParity`. -/
@[expose] def IsTwoSiteFermionicState {p : ℕ}
    (ρ : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ Commute ρ twoSiteTotalParity
/-- A two-site operator is totally even iff it is fixed by `twoSiteParityChannel`. -/
@[expose] def IsTwoSiteTotallyEven {p : ℕ}
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) : Prop :=
  twoSiteParityChannel A = A
/-- Two-site fermionic swap unitary on `SiteConfig p × SiteConfig p`. -/
def twoSiteFermionicSwap (p : ℕ) :
    Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ :=
  twoSiteEquiv p (fermionicSiteSwap (V := Fin 2) (p := p) 0 1)

theorem twoSiteParityChannel_eq_equiv {p : ℕ}
    (X : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    twoSiteParityChannel X = twoSiteEquiv p (parityChannel ((twoSiteEquiv p).symm X)) := by
  ext a b; change _ = parityChannel ((twoSiteEquiv p).symm X) _ _
  rw [parityChannel_apply, Fin.prod_univ_two]
  change _ = _ * X (finTwoConfigEquiv p ((finTwoConfigEquiv p).symm a))
    (finTwoConfigEquiv p ((finTwoConfigEquiv p).symm b))
  simp [twoSiteParityChannel, finTwoConfigEquiv]

/-- Applying `twoSiteParityChannel` to any two-site operator yields a totally even operator. -/
theorem isTwoSiteTotallyEven_twoSiteParityChannel {p : ℕ}
    (X : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    IsTwoSiteTotallyEven (twoSiteParityChannel X) := by
  rw [IsTwoSiteTotallyEven, twoSiteParityChannel_eq_equiv, twoSiteParityChannel_eq_equiv,
    StarAlgEquiv.symm_apply_apply, parityChannel_idem]

theorem trace_twoSiteParityChannel_mul {p : ℕ}
    (X A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    (twoSiteParityChannel X * A).trace = (X * twoSiteParityChannel A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, twoSiteParityChannel,
    Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma twoSiteParityChannel_sum {p : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    twoSiteParityChannel (∑ i ∈ S, f i) = ∑ i ∈ S, twoSiteParityChannel (f i) := by
  ext a b; simp only [twoSiteParityChannel, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]

private lemma twoSiteParityChannel_smul {p : ℕ} (c : ℂ)
    (M : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    twoSiteParityChannel (c • M) = c • twoSiteParityChannel M := by
  ext a b; simp only [twoSiteParityChannel, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma twoSite_eq_sum_majorana {p : ℕ}
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    A = ∑ I : Finset (Fin 2 × Fin (2 * p)),
      majoranaCoeff ((twoSiteEquiv p).symm A) I • twoSiteEquiv p (majoranaMonomial I) := by
  simpa only [StarAlgEquiv.apply_symm_apply, map_sum, map_smul] using
    congrArg (twoSiteEquiv p)
      (eq_sum_majoranaCoeff_smul_majoranaMonomial ((twoSiteEquiv p).symm A))

private lemma twoSiteStarAlgHom_ext {p : ℕ} {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {f g : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ →⋆ₐ[ℂ] R}
    (h0 : ∀ γ, f (twoSiteMajorana0 γ) = g (twoSiteMajorana0 γ))
    (h1 : ∀ γ, f (twoSiteMajorana1 γ) = g (twoSiteMajorana1 γ)) : f = g := by
  have hprod : ∀ l : List (Fin 2 × Fin (2 * p)),
      f (twoSiteEquiv p (majoranaProd l)) = g (twoSiteEquiv p (majoranaProd l)) := fun l ↦ by
    induction l with
    | nil => simp [majoranaProd_nil]
    | cons a l ih =>
      rw [majoranaProd_cons, map_mul, map_mul, map_mul, ih]
      congr 1; rcases a with ⟨t, γ⟩
      rcases fin_two_eq_zero_or_one t with rfl | rfl <;> [exact h0 γ; exact h1 γ]
  ext A; rw [twoSite_eq_sum_majorana A, map_sum, map_sum]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [map_smul, map_smul, majoranaMonomial_eq, hprod]

private lemma eq_of_trace_mul_eq {n : Type*} [Fintype n] {X Y : Matrix n n ℂ}
    (h : ∀ A : Matrix n n ℂ, (X * A).trace = (Y * A).trace) : X = Y := by
  classical
  ext a b
  have htr : ∀ M : Matrix n n ℂ, (M * Matrix.single b a (1 : ℂ)).trace = M a b := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  simpa [htr] using h (Matrix.single b a (1 : ℂ))

private def unitConjStarAlgHom {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) : Matrix n n ℂ →⋆ₐ[ℂ] Matrix n n ℂ where
  toFun A := U * A * Uᴴ
  map_one' := by rw [Matrix.mul_one, h1]
  map_mul' A B := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, h2, Matrix.one_mul]
  map_zero' := by simp
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
  map_star' A := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma unitConjStarAlgHom_apply {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) (A : Matrix n n ℂ) :
    unitConjStarAlgHom U h1 h2 A = U * A * Uᴴ := rfl

section WithSites
variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- Splitting `FockConfig V p` into the pair `(x u, x v)` and the remaining sites. -/
def splitTwoSites (u v : V) (huv : u ≠ v) (p : ℕ) :
    FockConfig V p ≃
      (SiteConfig p × SiteConfig p) × ({k : V // k ≠ u ∧ k ≠ v} → SiteConfig p) where
  toFun x := ((x u, x v), fun k ↦ x k.1)
  invFun q k := if h1 : k = u then q.1.1 else if h2 : k = v then q.1.2 else q.2 ⟨k, h1, h2⟩
  left_inv x := by
    ext k α; by_cases h1 : k = u <;> by_cases h2 : k = v <;> simp [h1, h2, huv.symm]
  right_inv q := by
    rcases q with ⟨⟨a, b⟩, ζ⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp [huv.symm]
    · ext k α; simp [k.2.1, k.2.2]

/-- Spin (tensor-product) lift of a two-site operator to sites `u ≠ v` in `V`. -/
def spinTwoSiteLift (u v : V) (huv : u ≠ v) :
    Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ →⋆ₐ[ℂ]
      Matrix (FockConfig V p) (FockConfig V p) ℂ where
  toFun A :=
    (A ⊗ₖ (1 : Matrix ({k : V // k ≠ u ∧ k ≠ v} → SiteConfig p) _ ℂ)).submatrix
      (splitTwoSites u v huv p) (splitTwoSites u v huv p)
  map_one' := by
    ext x y; simp only [Matrix.submatrix_apply, Matrix.one_kronecker_one, Matrix.one_apply,
      (splitTwoSites u v huv p).injective.eq_iff]
  map_mul' A B := by
    have h : (A * B) ⊗ₖ (1 : Matrix ({k : V // k ≠ u ∧ k ≠ v} → SiteConfig p)
        ({k : V // k ≠ u ∧ k ≠ v} → SiteConfig p) ℂ) = (A ⊗ₖ 1) * (B ⊗ₖ 1) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [h, Matrix.submatrix_mul_equiv _ _ _ (splitTwoSites u v huv p) (splitTwoSites u v huv p)]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]
    ext x y
    simp [Matrix.submatrix_apply, Matrix.one_apply, (splitTwoSites u v huv p).injective.eq_iff]
  map_star' _ := by
    ext x y; simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> simp_all

theorem spinTwoSiteLift_apply (u v : V) (huv : u ≠ v)
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ)
    (x y : FockConfig V p) :
    spinTwoSiteLift u v huv A x y =
      if (fun k : {k : V // k ≠ u ∧ k ≠ v} ↦ x k.1) = (fun k ↦ y k.1) then
        A (x u, x v) (y u, y v) else 0 := by
  simp only [spinTwoSiteLift, StarAlgHom.coe_mk', AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    splitTwoSites, Equiv.coe_fn_mk]
  split_ifs <;> simp

/-- Spin (distinguishable) two-site reduced density matrix on sites `i ≠ j`. -/
def spinTwoSiteRdm (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) (hij : i ≠ j) :
    Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ :=
  Matrix.partialTraceRight
    (ρ.submatrix (splitTwoSites i j hij p).symm (splitTwoSites i j hij p).symm)

theorem trace_spinTwoSiteRdm_mul (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V)
    (hij : i ≠ j) (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    (spinTwoSiteRdm ρ i j hij * A).trace = (ρ * spinTwoSiteLift i j hij A).trace := by
  rw [spinTwoSiteRdm, ← Matrix.partialTraceRight_mul_kronecker_one,
    Matrix.trace_partialTraceRight]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [← (splitTwoSites i j hij p).symm.sum_comp]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← (splitTwoSites i j hij p).symm.sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [spinTwoSiteLift]

/-- Equivalence `SiteConfig p × SiteConfig p ≃ ({i, j} : Finset V) → SiteConfig p`. -/
def pairSubEquiv (i j : V) (hij : i ≠ j) (p : ℕ) :
    SiteConfig p × SiteConfig p ≃ (({i, j} : Finset V) → SiteConfig p) where
  toFun ab k := if k.1 = i then ab.1 else ab.2
  invFun f := (f ⟨i, by simp⟩, f ⟨j, by simp⟩)
  left_inv ab := by cases ab; simp [hij.symm]
  right_inv f := by
    ext k α; rcases Finset.mem_insert.mp k.2 with h | h
    · simp only [h, ite_true]; congr 1; exact Subtype.ext h.symm
    · have hk : k.1 = j := Finset.mem_singleton.mp h
      simp only [hk, hij.symm, ite_false]; congr 1; exact Subtype.ext hk.symm

/-- `spinTwoSiteRdm` coincides with `TauCeti.QuantumSpin.partialTrace` on `{i, j} ⊆ univ`. -/
theorem spinTwoSiteRdm_eq_quantumSpinPartialTrace
    (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) (hij : i ≠ j) :
    spinTwoSiteRdm ρ i j hij =
      (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ ({i, j} : Finset V))
        (ρ.submatrix (fun (σ : ↑(Finset.univ : Finset V) → SiteConfig p) k ↦
            σ ⟨k, Finset.mem_univ k⟩)
          (fun (σ : ↑(Finset.univ : Finset V) → SiteConfig p) k ↦
            σ ⟨k, Finset.mem_univ k⟩))).submatrix
        (pairSubEquiv i j hij p) (pairSubEquiv i j hij p) := by
  let eRest : ({k : ↑(Finset.univ : Finset V) // (k : V) ∉ ({i, j} : Finset V)} → SiteConfig p) ≃
      ({k : V // k ≠ i ∧ k ≠ j} → SiteConfig p) :=
    { toFun := fun ζ k ↦ ζ ⟨⟨k.1, Finset.mem_univ _⟩, by simp [k.2.1, k.2.2]⟩,
      invFun := fun ζ k ↦ ζ ⟨k.1.1, by simpa [Finset.mem_insert, Finset.mem_singleton] using k.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcfg : ∀ (c : SiteConfig p × SiteConfig p)
      (ζ : {k : ↑(Finset.univ : Finset V) // (k : V) ∉ ({i, j} : Finset V)} → SiteConfig p),
      (splitTwoSites i j hij p).symm (c, eRest ζ) =
        fun k ↦ (TauCeti.QuantumSpin.configurationEquiv
          (Finset.subset_univ ({i, j} : Finset V))).symm
          (pairSubEquiv i j hij p c, ζ) ⟨k, Finset.mem_univ k⟩ := fun c ζ ↦ by
    ext k α; by_cases h1 : k = i
    · subst h1
      simp [splitTwoSites, TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _
        (show (⟨k, Finset.mem_univ k⟩ : ↑(Finset.univ : Finset V)).1 ∈ ({k, j} : Finset V) by
          simp), pairSubEquiv]
    · by_cases h2 : k = j
      · subst h2
        simp [splitTwoSites, h1, TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _
          (show (⟨k, Finset.mem_univ k⟩ : ↑(Finset.univ : Finset V)).1 ∈ ({i, k} : Finset V) by
            simp), pairSubEquiv]
      · simp [splitTwoSites, h1, h2, TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _
          (show (⟨k, Finset.mem_univ k⟩ : ↑(Finset.univ : Finset V)).1 ∉ ({i, j} : Finset V) by
            simp [h1, h2]), eRest]
  ext a b; simp only [spinTwoSiteRdm, Matrix.partialTraceRight_apply, Matrix.submatrix_apply,
    TauCeti.QuantumSpin.partialTrace_apply]
  rw [← eRest.sum_comp]; exact Finset.sum_congr rfl fun ζ _ ↦ by rw [hcfg a ζ, hcfg b ζ]

private lemma spinTwoSiteLift_twoSiteEquiv_piKronecker (u v : V) (huv : u ≠ v)
    (f : Fin 2 → Matrix (SiteConfig p) (SiteConfig p) ℂ) :
    spinTwoSiteLift u v huv (twoSiteEquiv p (Matrix.piKronecker f)) =
      Matrix.piKronecker fun l ↦ if l = u then f 0 else if l = v then f 1 else 1 := by
  ext x y; rw [spinTwoSiteLift_apply, Matrix.piKronecker_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
  simp only [ite_true, huv.symm, ite_false]
  by_cases hr : (fun k : {k : V // k ≠ u ∧ k ≠ v} ↦ x k.1) = (fun k ↦ y k.1)
  · simp only [hr, ite_true]
    change (Matrix.piKronecker f) ((finTwoConfigEquiv p).symm (x u, x v))
      ((finTwoConfigEquiv p).symm (y u, y v)) = _
    rw [Matrix.piKronecker_apply, Fin.prod_univ_two, Finset.prod_eq_one fun l hl ↦ by
      have hv : l ≠ v := (Finset.mem_erase.mp hl).1
      have hu : l ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp only [hu, hv, ite_false]
      rw [congrFun hr ⟨l, hu, hv⟩, Matrix.one_apply_eq], mul_one]
    rfl
  · have hne : ∃ l, l ≠ u ∧ l ≠ v ∧ x l ≠ y l := by
      by_contra hall; push Not at hall; exact hr (funext fun k ↦ hall k.1 k.2.1 k.2.2)
    obtain ⟨l₀, hu, hv, hxy⟩ := hne
    have h0 : ∏ l ∈ (Finset.univ.erase u).erase v,
        (if l = u then f 0 else if l = v then f 1 else 1) (x l) (y l) = 0 :=
      Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨hv, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩⟩)
        (by simp [hu, hv, hxy])
    simp [hr, h0]

private def minSite0 {i j : V} (_hij : i ≠ j) : V := Finset.univ.min' ⟨i, Finset.mem_univ i⟩
private def minSite1 {i j : V} (hij : i ≠ j) : V :=
  (Finset.univ.erase (minSite0 hij)).min' (by
    by_cases h : i = minSite0 hij
    · exact ⟨j, Finset.mem_erase.mpr ⟨h ▸ hij.symm, Finset.mem_univ j⟩⟩
    · exact ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩⟩)
private lemma minSite0_ne_minSite1 {i j : V} (hij : i ≠ j) : minSite0 hij ≠ minSite1 hij :=
  (Finset.mem_erase.mp (Finset.min'_mem _ _)).1.symm

private lemma spinTwoSiteLift_minSites_majorana {i j : V} (hij : i ≠ j) (t : Fin 2)
    (γ : Fin (2 * p)) :
    spinTwoSiteLift (minSite0 hij) (minSite1 hij) (minSite0_ne_minSite1 hij)
        (twoSiteEquiv p (majoranaOp (V := Fin 2) t γ)) =
      majoranaOp (if t = 0 then minSite0 hij else minSite1 hij) γ := by
  rw [majoranaOp_eq_piKronecker, spinTwoSiteLift_twoSiteEquiv_piKronecker,
    majoranaOp_eq_piKronecker]
  congr 1; funext l
  have hlt0 : ¬(l < minSite0 hij) := not_lt.mpr (Finset.min'_le _ l (Finset.mem_univ l))
  have h01 : minSite0 hij < minSite1 hij :=
    lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_univ _)) (minSite0_ne_minSite1 hij)
  have hlt1 : l < minSite1 hij ↔ l = minSite0 hij :=
    ⟨fun hk ↦ by_contra fun hne ↦ not_lt.mpr
      (Finset.min'_le _ l (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ l⟩)) hk,
     fun hk ↦ hk ▸ h01⟩
  rcases fin_two_eq_zero_or_one t with rfl | rfl
  · by_cases h0 : l = minSite0 hij <;> by_cases h1 : l = minSite1 hij <;>
      simp [h0, h1, hlt0, h01.asymm]
  · by_cases h0 : l = minSite0 hij <;> by_cases h1 : l = minSite1 hij <;>
      simp [h0, h1, hlt1, h01.not_ge, h01.ne', show (0 : Fin 2) < 1 by decide]

private def moveFrontUnitary (i j : V) (hij : i ≠ j) :
    Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  fermionicSiteSwap (Equiv.swap (minSite0 hij) i (minSite1 hij)) j *
    fermionicSiteSwap (minSite0 hij) i

private lemma moveFrontUnitary_unitary (i j : V) (hij : i ≠ j) :
    moveFrontUnitary (p := p) i j hij * (moveFrontUnitary (p := p) i j hij)ᴴ = 1 ∧
      (moveFrontUnitary (p := p) i j hij)ᴴ * moveFrontUnitary (p := p) i j hij = 1 :=
  mul_unitary (fermionicSiteSwap_unitary _ _) (fermionicSiteSwap_unitary _ _)

/-- Fermionic two-site operator lift `A ↦ U (A ⊗ 1) U†`, mapping `twoSiteMajorana0 ↦ m_i`
and `twoSiteMajorana1 ↦ m_j`. -/
def fermionicTwoSiteLift (i j : V) (hij : i ≠ j) :
    Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ →⋆ₐ[ℂ]
      Matrix (FockConfig V p) (FockConfig V p) ℂ :=
  (unitConjStarAlgHom (moveFrontUnitary i j hij) (moveFrontUnitary_unitary i j hij).1
      (moveFrontUnitary_unitary i j hij).2).comp
    (spinTwoSiteLift (minSite0 hij) (minSite1 hij) (minSite0_ne_minSite1 hij))

private lemma fermionicTwoSiteLift_apply (i j : V) (hij : i ≠ j)
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    fermionicTwoSiteLift i j hij A =
      moveFrontUnitary i j hij *
        spinTwoSiteLift (minSite0 hij) (minSite1 hij) (minSite0_ne_minSite1 hij) A *
        (moveFrontUnitary i j hij)ᴴ := rfl

private lemma moveFrontUnitary_conj_majoranaOp (i j : V) (hij : i ≠ j) (l : V) (γ : Fin (2 * p)) :
    moveFrontUnitary i j hij * majoranaOp l γ * (moveFrontUnitary i j hij)ᴴ =
      majoranaOp (Equiv.swap (Equiv.swap (minSite0 hij) i (minSite1 hij)) j
        (Equiv.swap (minSite0 hij) i l)) γ := by
  simp only [moveFrontUnitary, Matrix.conjTranspose_mul]
  rw [show fermionicSiteSwap (Equiv.swap (minSite0 hij) i (minSite1 hij)) j *
      fermionicSiteSwap (minSite0 hij) i * majoranaOp l γ *
      ((fermionicSiteSwap (minSite0 hij) i)ᴴ *
        (fermionicSiteSwap (Equiv.swap (minSite0 hij) i (minSite1 hij)) j)ᴴ) =
      fermionicSiteSwap (Equiv.swap (minSite0 hij) i (minSite1 hij)) j *
        (fermionicSiteSwap (minSite0 hij) i * majoranaOp l γ *
          (fermionicSiteSwap (minSite0 hij) i)ᴴ) *
        (fermionicSiteSwap (Equiv.swap (minSite0 hij) i (minSite1 hij)) j)ᴴ by
      simp only [Matrix.mul_assoc],
    fermionicSiteSwap_conj_majoranaOp, fermionicSiteSwap_conj_majoranaOp]

theorem fermionicTwoSiteLift_twoSiteMajorana0 (i j : V) (hij : i ≠ j) (γ : Fin (2 * p)) :
    fermionicTwoSiteLift i j hij (twoSiteMajorana0 γ) = majoranaOp i γ := by
  have hwne : Equiv.swap (minSite0 hij) i (minSite1 hij) ≠ i := fun h ↦
    (minSite0_ne_minSite1 hij).symm ((Equiv.swap (minSite0 hij) i).injective
      (h.trans (Equiv.swap_apply_left (minSite0 hij) i).symm))
  rw [fermionicTwoSiteLift_apply, twoSiteMajorana0, spinTwoSiteLift_minSites_majorana hij 0 γ,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), moveFrontUnitary_conj_majoranaOp,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwne.symm hij]

theorem fermionicTwoSiteLift_twoSiteMajorana1 (i j : V) (hij : i ≠ j) (γ : Fin (2 * p)) :
    fermionicTwoSiteLift i j hij (twoSiteMajorana1 γ) = majoranaOp j γ := by
  rw [fermionicTwoSiteLift_apply, twoSiteMajorana1, spinTwoSiteLift_minSites_majorana hij 1 γ,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), moveFrontUnitary_conj_majoranaOp,
    Equiv.swap_apply_left]

/-- Fermionic two-site reduced density matrix `ρ^{i,j}` on `SiteConfig p × SiteConfig p`. -/
def fermionicTwoSiteRdm (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V)
    (hij : i ≠ j) : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ :=
  spinTwoSiteRdm ((moveFrontUnitary i j hij)ᴴ * ρ * moveFrontUnitary i j hij)
    (minSite0 hij) (minSite1 hij) (minSite0_ne_minSite1 hij)

theorem fermionicTwoSiteRdm_isHermitian {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ}
    (hρ : ρ.IsHermitian) (i j : V) (hij : i ≠ j) :
    (fermionicTwoSiteRdm ρ i j hij).IsHermitian := by
  rw [fermionicTwoSiteRdm, spinTwoSiteRdm, Matrix.IsHermitian,
    ← Matrix.partialTraceRight_conjTranspose]
  congr 1; ext a b
  simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using congrFun (congrFun
    (by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ.eq,
      Matrix.mul_assoc] : ((moveFrontUnitary i j hij)ᴴ * ρ * moveFrontUnitary i j hij)ᴴ = _) _) _

theorem fermionicTwoSiteRdm_posSemidef {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ}
    (hρ : ρ.PosSemidef) (i j : V) (hij : i ≠ j) :
    (fermionicTwoSiteRdm ρ i j hij).PosSemidef :=
  ((hρ.conjTranspose_mul_mul_same (moveFrontUnitary i j hij)).submatrix
    (splitTwoSites (minSite0 hij) (minSite1 hij) (minSite0_ne_minSite1 hij) p).symm
    ).partialTraceRight

theorem trace_fermionicTwoSiteRdm (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V)
    (hij : i ≠ j) : (fermionicTwoSiteRdm ρ i j hij).trace = ρ.trace := by
  rw [fermionicTwoSiteRdm, spinTwoSiteRdm, Matrix.trace_partialTraceRight]
  have hsub : ∀ M : Matrix (FockConfig V p) (FockConfig V p) ℂ,
      (M.submatrix (splitTwoSites (minSite0 hij) (minSite1 hij) (minSite0_ne_minSite1 hij) p).symm
        (splitTwoSites (minSite0 hij) (minSite1 hij) (minSite0_ne_minSite1 hij) p).symm).trace =
        M.trace := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp _ (fun x ↦ M x x)
  rw [hsub, Matrix.trace_mul_cycle, (moveFrontUnitary_unitary i j hij).1, Matrix.one_mul]

/-- Fundamental duality between `fermionicTwoSiteRdm` and `fermionicTwoSiteLift`. -/
theorem trace_fermionicTwoSiteRdm_mul (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V)
    (hij : i ≠ j) (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    (fermionicTwoSiteRdm ρ i j hij * A).trace = (ρ * fermionicTwoSiteLift i j hij A).trace := by
  rw [fermionicTwoSiteRdm, trace_spinTwoSiteRdm_mul, fermionicTwoSiteLift_apply,
    Matrix.mul_assoc ((moveFrontUnitary i j hij)ᴴ * ρ),
    Matrix.mul_assoc (moveFrontUnitary i j hij)ᴴ,
    Matrix.trace_mul_comm (moveFrontUnitary i j hij)ᴴ]
  simp only [Matrix.mul_assoc]

/-- Conjugation by `twoSiteTotalParity` lifts under `fermionicTwoSiteLift` to conjugation by
`totalParity`. -/
theorem fermionicTwoSiteLift_conj_totalParity (i j : V) (hij : i ≠ j)
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    fermionicTwoSiteLift i j hij (twoSiteTotalParity * A * twoSiteTotalParity) =
      totalParity * fermionicTwoSiteLift i j hij A * totalParity := by
  have hP2sq : twoSiteTotalParity (p := p) * twoSiteTotalParity = 1 := by
    rw [twoSiteTotalParity, ← map_mul, totalParity_mul_self, map_one]
  have hP2H : (twoSiteTotalParity (p := p)).IsHermitian := by
    rw [Matrix.IsHermitian, twoSiteTotalParity, ← Matrix.star_eq_conjTranspose, ← map_star,
      Matrix.star_eq_conjTranspose, totalParity_isHermitian.eq]
  have hP2u : twoSiteTotalParity (p := p) * (twoSiteTotalParity (p := p))ᴴ = 1 ∧
      (twoSiteTotalParity (p := p))ᴴ * twoSiteTotalParity = 1 := by
    rw [hP2H.eq]; exact ⟨hP2sq, hP2sq⟩
  have hPu : totalParity (V := V) (p := p) * (totalParity (V := V) (p := p))ᴴ = 1 ∧
      (totalParity (V := V) (p := p))ᴴ * totalParity = 1 := by
    rw [totalParity_isHermitian.eq]; exact ⟨totalParity_mul_self, totalParity_mul_self⟩
  have hliftP : (fermionicTwoSiteLift i j hij).comp
      (unitConjStarAlgHom twoSiteTotalParity hP2u.1 hP2u.2) =
      (unitConjStarAlgHom totalParity hPu.1 hPu.2).comp (fermionicTwoSiteLift i j hij) := by
    refine twoSiteStarAlgHom_ext (fun γ ↦ ?_) (fun γ ↦ ?_)
    · rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, unitConjStarAlgHom_apply,
        unitConjStarAlgHom_apply, hP2H.eq, totalParity_isHermitian.eq,
        fermionicTwoSiteLift_twoSiteMajorana0, twoSiteTotalParity, twoSiteMajorana0, ← map_mul,
        ← map_mul, totalParity_conj_majoranaOp, map_neg, map_neg, ← twoSiteMajorana0,
        fermionicTwoSiteLift_twoSiteMajorana0, totalParity_conj_majoranaOp]
    · rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, unitConjStarAlgHom_apply,
        unitConjStarAlgHom_apply, hP2H.eq, totalParity_isHermitian.eq,
        fermionicTwoSiteLift_twoSiteMajorana1, twoSiteTotalParity, twoSiteMajorana1, ← map_mul,
        ← map_mul, totalParity_conj_majoranaOp, map_neg, map_neg, ← twoSiteMajorana1,
        fermionicTwoSiteLift_twoSiteMajorana1, totalParity_conj_majoranaOp]
  have hA := DFunLike.congr_fun hliftP A
  rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, unitConjStarAlgHom_apply,
    unitConjStarAlgHom_apply, hP2H.eq, totalParity_isHermitian.eq] at hA
  exact hA

/-- Lifting a two-site operator commuting with `twoSiteTotalParity` yields a global operator
commuting with `totalParity`. -/
theorem fermionicTwoSiteLift_commute_totalParity (i j : V) (hij : i ≠ j)
    {A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ}
    (hA : Commute A twoSiteTotalParity) :
    Commute (fermionicTwoSiteLift i j hij A) totalParity := by
  have hP2sq : twoSiteTotalParity (p := p) * twoSiteTotalParity = 1 := by
    rw [twoSiteTotalParity, ← map_mul, totalParity_mul_self, map_one]
  have hconj : totalParity * fermionicTwoSiteLift i j hij A * totalParity =
      fermionicTwoSiteLift i j hij A := by
    rw [← fermionicTwoSiteLift_conj_totalParity i j hij A, ← hA.eq, Matrix.mul_assoc, hP2sq,
      Matrix.mul_one]
  change fermionicTwoSiteLift i j hij A * totalParity =
    totalParity * fermionicTwoSiteLift i j hij A
  conv_lhs => rw [← hconj]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, totalParity_mul_self, Matrix.mul_one]

theorem fermionicTwoSiteRdm_isFermionicState {ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ}
    (hρ : IsFermionicState ρ) (i j : V) (hij : i ≠ j) :
    IsTwoSiteFermionicState (fermionicTwoSiteRdm ρ i j hij) := by
  refine ⟨Matrix.isDensityMatrix_iff.mpr
    ⟨fermionicTwoSiteRdm_posSemidef hρ.1.posSemidef i j hij,
      by rw [trace_fermionicTwoSiteRdm, hρ.1.trace]⟩, ?_⟩
  have hP2sq : twoSiteTotalParity (p := p) * twoSiteTotalParity = 1 := by
    rw [twoSiteTotalParity, ← map_mul, totalParity_mul_self, map_one]
  have hconj : twoSiteTotalParity * fermionicTwoSiteRdm ρ i j hij * twoSiteTotalParity =
      fermionicTwoSiteRdm ρ i j hij := eq_of_trace_mul_eq fun A ↦ by
    calc (twoSiteTotalParity * fermionicTwoSiteRdm ρ i j hij * twoSiteTotalParity * A).trace
        = (fermionicTwoSiteRdm ρ i j hij *
            (twoSiteTotalParity * A * twoSiteTotalParity)).trace := by
            simp only [Matrix.mul_assoc]
            rw [Matrix.trace_mul_comm twoSiteTotalParity]; simp only [Matrix.mul_assoc]
      _ = (ρ * (totalParity * fermionicTwoSiteLift i j hij A * totalParity)).trace := by
            rw [trace_fermionicTwoSiteRdm_mul, fermionicTwoSiteLift_conj_totalParity]
      _ = (totalParity * ρ * totalParity * fermionicTwoSiteLift i j hij A).trace := by
            rw [← Matrix.mul_assoc ρ, Matrix.trace_mul_comm _ totalParity]
            simp only [Matrix.mul_assoc]
      _ = (fermionicTwoSiteRdm ρ i j hij * A).trace := by
            rw [← hρ.2.eq, Matrix.mul_assoc ρ totalParity totalParity, totalParity_mul_self,
              Matrix.mul_one, ← trace_fermionicTwoSiteRdm_mul]
  change fermionicTwoSiteRdm ρ i j hij * twoSiteTotalParity =
    twoSiteTotalParity * fermionicTwoSiteRdm ρ i j hij
  conv_rhs => rw [← hconj]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP2sq, Matrix.one_mul]

private lemma parityChannel_spinTwoSiteLift (u v : V) (huv : u ≠ v)
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    parityChannel (spinTwoSiteLift u v huv A) =
      spinTwoSiteLift u v huv (twoSiteParityChannel A) := by
  ext x y; rw [parityChannel_apply, spinTwoSiteLift_apply, spinTwoSiteLift_apply]
  by_cases hr : (fun k : {k : V // k ≠ u ∧ k ≠ v} ↦ x k.1) = (fun k ↦ y k.1)
  · simp only [hr, ite_true, twoSiteParityChannel, Matrix.of_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.prod_eq_one fun k hk ↦ by
        have hk2 : k ≠ v := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [congrFun hr ⟨k, hk1, hk2⟩, siteParitySign_mul_self]; norm_num, mul_one, mul_assoc]
  · simp [hr]

theorem parityChannel_fermionicTwoSiteLift (i j : V) (hij : i ≠ j)
    (A : Matrix (SiteConfig p × SiteConfig p) (SiteConfig p × SiteConfig p) ℂ) :
    parityChannel (fermionicTwoSiteLift i j hij A) =
      fermionicTwoSiteLift i j hij (twoSiteParityChannel A) := by
  let f : Fin 2 × Fin (2 * p) → V × Fin (2 * p) := fun a ↦ (if a.1 = 0 then i else j, a.2)
  have hlift_prod : ∀ L : List (Fin 2 × Fin (2 * p)),
      fermionicTwoSiteLift i j hij (twoSiteEquiv p (majoranaProd L)) =
        majoranaProd (L.map f) := fun L ↦ by
    induction L with
    | nil => simp [majoranaProd_nil]
    | cons a L ih =>
      rw [majoranaProd_cons, List.map_cons, majoranaProd_cons, map_mul, map_mul, ih]
      congr 1; rcases a with ⟨t, γ⟩; rcases fin_two_eq_zero_or_one t with rfl | rfl
      · exact fermionicTwoSiteLift_twoSiteMajorana0 i j hij γ
      · exact fermionicTwoSiteLift_twoSiteMajorana1 i j hij γ
  rw [twoSite_eq_sum_majorana A, map_sum, parityChannel_sum, twoSiteParityChannel_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [map_smul, parityChannel_smul, twoSiteParityChannel_smul, map_smul]; congr 1
  rw [twoSiteParityChannel_eq_equiv, StarAlgEquiv.symm_apply_apply, majoranaMonomial_eq,
    hlift_prod, parityChannel_majoranaProd, parityChannel_majoranaProd]
  have hiff : (∀ k : V, Even (((lexList I).map f).filter fun a ↦ decide (a.1 = k)).length) ↔
      (∀ t : Fin 2, Even ((lexList I).filter fun a ↦ decide (a.1 = t)).length) := by
    have hi : (((lexList I).map f).filter fun a ↦ decide (a.1 = i)).length =
        ((lexList I).filter fun a ↦ decide (a.1 = 0)).length := by
      rw [List.filter_map, List.length_map]; congr 1
      exact List.filter_congr fun ⟨t, _⟩ _ ↦ by fin_cases t <;> simp [f, hij.symm]
    have hj : (((lexList I).map f).filter fun a ↦ decide (a.1 = j)).length =
        ((lexList I).filter fun a ↦ decide (a.1 = 1)).length := by
      rw [List.filter_map, List.length_map]; congr 1
      exact List.filter_congr fun ⟨t, _⟩ _ ↦ by fin_cases t <;> simp [f, hij]
    refine ⟨fun h t ↦ by fin_cases t <;> [exact hi ▸ h i; exact hj ▸ h j], fun h k ↦ ?_⟩
    by_cases hki : k = i
    · exact hki ▸ hi.symm ▸ h 0
    · by_cases hkj : k = j
      · exact hkj ▸ hj.symm ▸ h 1
      · have hem : ((lexList I).map f).filter (fun a ↦ decide (a.1 = k)) = [] :=
          List.filter_eq_nil_iff.mpr fun b hb ↦ by
            rcases List.mem_map.mp hb with ⟨⟨t, _⟩, _, rfl⟩
            fin_cases t <;> simp [f, Ne.symm hki, Ne.symm hkj]
        simp [hem]
  by_cases h1 : ∀ k : V, Even (((lexList I).map f).filter fun a ↦ decide (a.1 = k)).length
  · simp [h1, hiff.mp h1, hlift_prod]
  · simp [h1, mt hiff.mpr h1]

theorem fermionicTwoSiteRdm_parityChannel (ρ : Matrix (FockConfig V p) (FockConfig V p) ℂ)
    (i j : V) (hij : i ≠ j) :
    fermionicTwoSiteRdm (parityChannel ρ) i j hij =
      twoSiteParityChannel (fermionicTwoSiteRdm ρ i j hij) := eq_of_trace_mul_eq fun A ↦ by
  rw [trace_fermionicTwoSiteRdm_mul, trace_parityChannel_mul, parityChannel_fermionicTwoSiteLift,
    ← trace_fermionicTwoSiteRdm_mul, trace_twoSiteParityChannel_mul]

theorem fermionicTwoSiteRdm_swap (X : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V)
    (hij : i ≠ j) :
    fermionicTwoSiteRdm X j i hij.symm =
      (twoSiteFermionicSwap p)ᴴ * fermionicTwoSiteRdm X i j hij * twoSiteFermionicSwap p := by
  have hS := fermionicSiteSwap_unitary (V := Fin 2) (p := p) 0 1
  have hS1 : twoSiteFermionicSwap p * (twoSiteFermionicSwap p)ᴴ = 1 := by
    rw [twoSiteFermionicSwap, ← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul,
      Matrix.star_eq_conjTranspose, hS.1, map_one]
  have hS2 : (twoSiteFermionicSwap p)ᴴ * twoSiteFermionicSwap p = 1 := by
    rw [twoSiteFermionicSwap, ← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul,
      Matrix.star_eq_conjTranspose, hS.2, map_one]
  have hlift : fermionicTwoSiteLift j i hij.symm =
      (fermionicTwoSiteLift i j hij).comp
        (unitConjStarAlgHom (twoSiteFermionicSwap p) hS1 hS2) := by
    refine twoSiteStarAlgHom_ext (fun γ ↦ ?_) (fun γ ↦ ?_)
    · rw [StarAlgHom.comp_apply, unitConjStarAlgHom_apply, fermionicTwoSiteLift_twoSiteMajorana0,
        twoSiteFermionicSwap, twoSiteMajorana0, ← Matrix.star_eq_conjTranspose, ← map_star,
        ← map_mul, ← map_mul, Matrix.star_eq_conjTranspose, fermionicSiteSwap_conj_majoranaOp,
        Equiv.swap_apply_left, ← twoSiteMajorana1, fermionicTwoSiteLift_twoSiteMajorana1]
    · rw [StarAlgHom.comp_apply, unitConjStarAlgHom_apply, fermionicTwoSiteLift_twoSiteMajorana1,
        twoSiteFermionicSwap, twoSiteMajorana1, ← Matrix.star_eq_conjTranspose, ← map_star,
        ← map_mul, ← map_mul, Matrix.star_eq_conjTranspose, fermionicSiteSwap_conj_majoranaOp,
        Equiv.swap_apply_right, ← twoSiteMajorana0, fermionicTwoSiteLift_twoSiteMajorana0]
  refine eq_of_trace_mul_eq fun A ↦ ?_
  rw [trace_fermionicTwoSiteRdm_mul, hlift, StarAlgHom.comp_apply, unitConjStarAlgHom_apply,
    ← trace_fermionicTwoSiteRdm_mul, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ (twoSiteFermionicSwap p)ᴴ]
  simp only [Matrix.mul_assoc]

theorem fermionicTwoSiteRdm_swap_schattenNorm_one
    (X : Matrix (FockConfig V p) (FockConfig V p) ℂ) (i j : V) (hij : i ≠ j) :
    Matrix.schattenNorm 1 (fermionicTwoSiteRdm X j i hij.symm) =
      Matrix.schattenNorm 1 (fermionicTwoSiteRdm X i j hij) := by
  have hS := fermionicSiteSwap_unitary (V := Fin 2) (p := p) 0 1
  let U : Matrix.unitaryGroup (SiteConfig p × SiteConfig p) ℂ :=
    ⟨twoSiteFermionicSwap p, by
      rw [Matrix.mem_unitaryGroup_iff, twoSiteFermionicSwap, ← map_star, ← map_mul,
        Matrix.star_eq_conjTranspose, hS.1, map_one]⟩
  rw [fermionicTwoSiteRdm_swap X i j hij]
  exact (Matrix.schattenNorm_mul_unitary 1 _ U).trans
    (Matrix.schattenNorm_unitary_mul 1 (star U) _)

private lemma spinTwoSiteLift_twoSiteMajorana_pair (i j : V) (hij : i ≠ j) (t : Fin 2)
    (γ₁ γ₂ : Fin (2 * p)) :
    spinTwoSiteLift i j hij (twoSiteEquiv p (majoranaOp (V := Fin 2) t γ₁ * majoranaOp t γ₂)) =
      majoranaOp (if t = 0 then i else j) γ₁ * majoranaOp (if t = 0 then i else j) γ₂ := by
  rw [majoranaOp_pair_piKronecker, spinTwoSiteLift_twoSiteEquiv_piKronecker,
    majoranaOp_pair_piKronecker]
  congr 1; funext l
  rcases fin_two_eq_zero_or_one t with rfl | rfl
  · by_cases hi : l = i <;> by_cases hj : l = j <;> simp [hi, hj]
  · by_cases hi : l = i <;> by_cases hj : l = j <;> simp [hi, hj, hij, hij.symm]

private lemma spinTwoSiteLift_even_site_prod (i j : V) (hij : i ≠ j) (t : Fin 2) :
    ∀ L : List (Fin (2 * p)), Even L.length →
      spinTwoSiteLift i j hij (twoSiteEquiv p (majoranaProd (L.map (t, ·)))) =
        fermionicTwoSiteLift i j hij (twoSiteEquiv p (majoranaProd (L.map (t, ·))))
  | [], _ => by simp [majoranaProd_nil]
  | [_], hev => by simp at hev
  | γ₁ :: γ₂ :: L, hev => by
    have hev' : Even L.length := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by simp at hm; omega⟩
    rw [List.map_cons, List.map_cons, majoranaProd_cons, majoranaProd_cons, ← Matrix.mul_assoc,
      map_mul (twoSiteEquiv p), map_mul (spinTwoSiteLift i j hij),
      map_mul (fermionicTwoSiteLift i j hij), spinTwoSiteLift_even_site_prod i j hij t L hev',
      spinTwoSiteLift_twoSiteMajorana_pair i j hij t γ₁ γ₂, map_mul (twoSiteEquiv p),
      map_mul (fermionicTwoSiteLift i j hij)]
    rcases fin_two_eq_zero_or_one t with rfl | rfl
    · simp only [ite_true]; rw [← twoSiteMajorana0, ← twoSiteMajorana0,
        fermionicTwoSiteLift_twoSiteMajorana0, fermionicTwoSiteLift_twoSiteMajorana0]
    · simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false]; rw [← twoSiteMajorana1,
        ← twoSiteMajorana1, fermionicTwoSiteLift_twoSiteMajorana1,
        fermionicTwoSiteLift_twoSiteMajorana1]

/-- Jordan–Wigner bridge: on any totally even global operator `σ`, the fermionic two-site RDM
equals the distinguishable spin partial trace `spinTwoSiteRdm σ i j hij`. -/
theorem fermionicTwoSiteRdm_eq_spinTwoSiteRdm_of_isTotallyEven
    {σ : Matrix (FockConfig V p) (FockConfig V p) ℂ} (hσ : IsTotallyEven σ) (i j : V)
    (hij : i ≠ j) :
    fermionicTwoSiteRdm σ i j hij = spinTwoSiteRdm σ i j hij := by
  have heven_lift : ∀ A : Matrix (SiteConfig p × SiteConfig p) _ ℂ,
      fermionicTwoSiteLift i j hij (twoSiteParityChannel A) =
        spinTwoSiteLift i j hij (twoSiteParityChannel A) := fun A ↦ by
    rw [twoSite_eq_sum_majorana A, twoSiteParityChannel_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [twoSiteParityChannel_smul, map_smul, map_smul]; congr 1
    rw [twoSiteParityChannel_eq_equiv, StarAlgEquiv.symm_apply_apply,
      parityChannel_majoranaMonomial]
    split_ifs with hev
    · have hsplit : ∀ L : List (Fin 2 × Fin (2 * p)),
          L.Pairwise (fun a b ↦ toLex a ≤ toLex b) →
          L = ((L.filter fun a ↦ decide (a.1 = 0)).map Prod.snd).map (0, ·) ++
              ((L.filter fun a ↦ decide (a.1 = 1)).map Prod.snd).map (1, ·) := fun L ↦ by
        induction L with
        | nil => intro _; rfl
        | cons a L ih =>
          intro hpw; rcases List.pairwise_cons.mp hpw with ⟨ha, hL⟩
          rcases a with ⟨t, γ⟩; rcases fin_two_eq_zero_or_one t with rfl | rfl
          · simp only [List.filter_cons]; dsimp; congr 1; exact ih hL
          · have hall1 : ∀ b ∈ L, b.1 = 1 := fun b hb ↦ by
              have hle := ha b hb; rcases b with ⟨s, _⟩
              rcases fin_two_eq_zero_or_one s with rfl | rfl
              · simp [Prod.Lex.le_iff] at hle
              · rfl
            have h0 : L.filter (fun a ↦ decide (a.1 = 0)) = [] :=
              List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [hall1 b hb]
            have h1 : L.filter (fun a ↦ decide (a.1 = 1)) = L :=
              List.filter_eq_self.mpr fun b hb ↦ by simp [hall1 b hb]
            have hmap : (L.map Prod.snd).map (1, ·) = L := by
              rw [List.map_map]
              exact (show List.map ((1, ·) ∘ Prod.snd) L = List.map id L from
                List.map_congr_left fun b hb ↦ Prod.ext (hall1 b hb).symm rfl).trans
                (List.map_id L)
            simp [h0, h1, hmap]
      have hlen : ∀ t : Fin 2,
          (((lexList I).filter fun a ↦ decide (a.1 = t)).map Prod.snd).length =
            (I.filter (·.1 = t)).card := fun t ↦ by
        rw [List.length_map, ← List.toFinset_card_of_nodup ((nodup_lexList I).filter _)]
        congr 1; ext a; simp [mem_lexList]
      rw [majoranaMonomial_eq, hsplit (lexList I) (pairwise_lexList I), majoranaProd_append,
        map_mul, map_mul, map_mul,
        spinTwoSiteLift_even_site_prod i j hij 0 _ (hlen 0 ▸ hev 0),
        spinTwoSiteLift_even_site_prod i j hij 1 _ (hlen 1 ▸ hev 1)]
    · simp
  refine eq_of_trace_mul_eq fun A ↦ ?_
  calc (fermionicTwoSiteRdm σ i j hij * A).trace
      = (parityChannel σ * fermionicTwoSiteLift i j hij A).trace := by
          rw [trace_fermionicTwoSiteRdm_mul, hσ]
    _ = (σ * fermionicTwoSiteLift i j hij (twoSiteParityChannel A)).trace := by
          rw [trace_parityChannel_mul, parityChannel_fermionicTwoSiteLift]
    _ = (σ * parityChannel (spinTwoSiteLift i j hij A)).trace := by
          rw [heven_lift, ← parityChannel_spinTwoSiteLift]
    _ = (spinTwoSiteRdm σ i j hij * A).trace := by
          rw [← trace_parityChannel_mul, hσ, trace_spinTwoSiteRdm_mul]

end WithSites

/-! ### Section 3: Separability for `p = 1` Mode per Site -/

/-- For `p = 1` mode per site, every totally even two-site operator is diagonal. -/
theorem isTwoSiteTotallyEven_diag_of_one
    {σ : Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ}
    (hσ : IsTwoSiteTotallyEven σ) {x y : SiteConfig 1 × SiteConfig 1} (hxy : x ≠ y) :
    σ x y = 0 := by
  have h1 : ∀ a b : SiteConfig 1, a ≠ b → siteParitySign a * siteParitySign b = -1 := by
    intro a b hab
    have h0 : a 0 ≠ b 0 := fun h ↦ hab (funext fun i ↦ by fin_cases i; exact h)
    simp only [siteParitySign_eq, Fin.prod_univ_one]
    cases ha : a 0 <;> cases hb : b 0 <;> simp_all
  have heq := congrFun (congrFun hσ.symm x) y
  simp only [twoSiteParityChannel, Matrix.of_apply] at heq; rw [heq]
  by_cases hfst : x.1 = y.1
  · rw [h1 x.2 y.2 (fun h ↦ hxy (Prod.ext hfst h))]; norm_num
  · rw [h1 x.1 y.1 hfst]; norm_num

/-- For `p = 1` mode per site, every totally even two-site density matrix is a convex combination
of computational-basis product states `|a⟩⟨a| ⊗ |b⟩⟨b|`. -/
theorem isTwoSiteTotallyEven_eq_sum_single_kronecker_of_one
    {σ : Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ}
    (hρ : σ.IsDensityMatrix) (hσ : IsTwoSiteTotallyEven σ) :
    σ = ∑ a : SiteConfig 1, ∑ b : SiteConfig 1,
        ((σ (a, b) (a, b)).re : ℂ) •
          (Matrix.single a a (1 : ℂ) ⊗ₖ Matrix.single b b (1 : ℂ)) ∧
      (∀ a b : SiteConfig 1, 0 ≤ (σ (a, b) (a, b)).re) ∧
      (∑ a : SiteConfig 1, ∑ b : SiteConfig 1, (σ (a, b) (a, b)).re = 1) ∧
      (∀ a : SiteConfig 1, (Matrix.single a a (1 : ℂ)).IsDensityMatrix) := by
  have hreal : ∀ q : SiteConfig 1 × SiteConfig 1, ((σ q q).re : ℂ) = σ q q := fun q ↦ by
    have hH := congrFun (congrFun hρ.isHermitian.eq q) q
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hH
    exact Complex.conj_eq_iff_re.mp hH
  refine ⟨?_, fun _ _ ↦ (Complex.le_def.mp hρ.posSemidef.diag_nonneg).1, ?_, fun a ↦ ?_⟩
  · ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
      smul_eq_mul]
    by_cases h : (a₁, b₁) = (a₂, b₂)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single a₁, Finset.sum_eq_single b₁]
      · simp [hreal]
      · intro b _ hb; simp [hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro a _ ha; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [isTwoSiteTotallyEven_diag_of_one hσ h]
      exact (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        split_ifs with h1 h2
        · exfalso; exact h (Prod.ext (h1.1.symm.trans h1.2) (h2.1.symm.trans h2.2))
        · simp
        · simp
        · simp).symm
  · simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Fintype.sum_prod_type] using
      congrArg Complex.re hρ.trace
  · refine Matrix.isDensityMatrix_iff.mpr ⟨?_, by simp [Matrix.trace]⟩
    have hsingle : Matrix.single a a (1 : ℂ) =
        Matrix.vecMulVec (Pi.single a (1 : ℂ)) (star (Pi.single a (1 : ℂ))) := by
      ext x y; simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Pi.single_apply]; split_ifs <;> simp_all
    rw [hsingle]; exact Matrix.posSemidef_vecMulVec_self_star _

/-- Every diagonal computational-basis matrix unit `Matrix.single q q 1` is a density matrix. -/
theorem isDensityMatrix_single_diag {p : ℕ} (q : SiteConfig p × SiteConfig p) :
    (Matrix.single q q (1 : ℂ)).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, by simp [Matrix.trace]⟩
  have hsingle : Matrix.single q q (1 : ℂ) =
      Matrix.vecMulVec (Pi.single q (1 : ℂ)) (star (Pi.single q (1 : ℂ))) := by
    ext x y; simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.single_apply]; split_ifs <;> simp_all
  rw [hsingle]; exact Matrix.posSemidef_vecMulVec_self_star _

/-- Every diagonal computational-basis matrix unit `Matrix.single q q 1` is totally even. -/
theorem isTwoSiteTotallyEven_single_diag {p : ℕ} (q : SiteConfig p × SiteConfig p) :
    IsTwoSiteTotallyEven (Matrix.single q q (1 : ℂ)) := by
  ext a b; simp only [twoSiteParityChannel, Matrix.of_apply, Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp [siteParitySign_mul_self]
  · simp

/-- Unconditional non-degenerate witness of a `p = 1` totally even two-site density matrix
distinct from the maximally mixed state. -/
theorem exists_isDensityMatrix_isTwoSiteTotallyEven_ne_maxMixed :
    ∃ σ : Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ,
      σ.IsDensityMatrix ∧ IsTwoSiteTotallyEven σ ∧ σ ≠ ((1 : ℂ) / 4) • 1 := by
  let a₀ : SiteConfig 1 := fun _ ↦ false
  let σ : Matrix (SiteConfig 1 × SiteConfig 1) (SiteConfig 1 × SiteConfig 1) ℂ :=
    Matrix.single (a₀, a₀) (a₀, a₀) (1 : ℂ)
  refine ⟨σ, isDensityMatrix_single_diag (a₀, a₀),
    isTwoSiteTotallyEven_single_diag (a₀, a₀), fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h (a₀, a₀)) (a₀, a₀)
  simp [σ] at h00

end TwoSiteFermionic

end Papers.arxiv_2410_08322
