module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13699.Defs
import Papers.arxiv_2404_13699.CommitmentsEFI
import Papers.arxiv_2404_13699.GoodKeys
import Papers.arxiv_2404_13699.IVOWSGCommit
import Papers.arxiv_2404_13699.IVOWSGBinding
import Papers.arxiv_2404_13699.ShadowTomography
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.Naimark
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponentially-Secure IV-OWSGs Imply EFI Pairs

This module completes Section 5 (`sec:exp_IVOWSG_EFI`, `main.tex:1396–1623`) of Malavolta, Morimae,
Walter, and Yamakawa, *"Exponential Quantum One-Wayness and EFI Pairs"* (`arXiv:2404.13699`):

1. **Statistical hiding** (`ivCommit_isStatHiding`, `main.tex:1527–1619`): combines Aaronson's
   shadow tomography theorem (`shadow_tomography`), Lemma 4 (`goodKeys_card_bound`), pairwise
   independent affine hashing (`flatAffineHash_unique_prob_ge`), Naimark dilation
   (`Cslib.Quantum.POVM.naimarkUnitary`), and Uhlmann's inequality (`bindingNorm_le_rootFidelity`)
   to show that `ivCommit` is statistically `(1 - 1/16)`-hiding.
2. **Theorem 3** (`thm:EFI_from_IV-OWSG`, `exists_efiPair_of_expSecure_ivOWSG`, `main.tex:1396`):
   combines `ivCommit_isCompBinding`, `ivCommit_isStatHiding`, and Corollary 1
   (`exists_efiPair_of_statHiding_compBinding`) to deduce the existence of EFI pairs from any
   `δ`-exponentially-secure IV-OWSG with `δ(λ) ≥ (1/2 + D) · λ` (`D > 0`).

## Main results

* `Papers.arxiv_2404_13699.exists_efiPair_of_expSecure_ivOWSG`: Theorem 3 (`thm:EFI_from_IV-OWSG`,
  `main.tex:1396`).
-/

public section

namespace Papers.arxiv_2404_13699

open Matrix Cslib Cslib.Crypto Cslib.Quantum Finset Filter Turing.MultiTapeTM
open scoped BigOperators NNReal ComplexOrder MatrixOrder Kronecker

/-! ### Part 1: Statistical Hiding of `ivCommit` (`main.tex:1527–1619`) -/

section StatHiding

/-- Canonical bijection between `n`-bit keys and `Fin (2 ^ n)`. -/
private noncomputable def keyFinEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Block-diagonal POVM acting on `ι₁ × ι₂` by applying `M i₁` on `ι₂` conditioned on `i₁`. -/
private noncomputable def blockDiagPOVM {A ι₁ ι₂ : Type*} [Fintype A] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (M : ι₁ → POVM A ι₂) : POVM A (ι₁ × ι₂) where
  effect a := Matrix.of fun p q => if p.1 = q.1 then (M p.1).effect a p.2 q.2 else 0
  posSemidef a := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext p q
      simp only [conjTranspose_apply, of_apply]
      by_cases h : q.1 = p.1
      · rw [ite_eq_left h, ite_eq_left h.symm, h]
        exact congrFun (congrFun ((M p.1).posSemidef a).isHermitian.eq p.2) q.2
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
    · have hsum : star x ⬝ᵥ ((Matrix.of fun p q : ι₁ × ι₂ =>
            if p.1 = q.1 then (M p.1).effect a p.2 q.2 else 0) *ᵥ x) =
          ∑ i : ι₁, star (fun j => x (i, j)) ⬝ᵥ ((M i).effect a *ᵥ (fun j => x (i, j))) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, of_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [Finset.sum_eq_single i
          (fun i' _ hi' => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hi'])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      rw [hsum]
      exact Finset.sum_nonneg fun i _ =>
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp ((M i).posSemidef a)).2 _)
  sum_effect := by
    ext p q
    simp only [Matrix.sum_apply, of_apply, Matrix.one_apply]
    by_cases h : p.1 = q.1
    · rw [← h]
      simp only [↓reduceIte, ← Matrix.sum_apply, (M p.1).sum_effect, Matrix.one_apply]
      by_cases h2 : p.2 = q.2
      · have hpq : p = q := Prod.ext h h2
        simp [hpq]
      · have hpq : p ≠ q := fun hp => h2 (congrArg Prod.snd hp)
        simp [h2, hpq]
    · have hpq : p ≠ q := fun hp => h (congrArg Prod.fst hp)
      simp [h, hpq]

/-- Step 2 of `ivCommit_isStatHiding`: Naimark dilation unitary `U = Vliftᴴ * U_CNOT * Vlift`
implementing coherent key decoding on `(h, y, R_2, R_3, Z)` (`main.tex:1586–1603`). -/
private lemma ivCommit_statHiding_naimark (n ml t s : ℕ)
    (M_hy : (Fin (ml * n + ml) → Bool) → (Fin ml → Bool) →
      POVM (Fin n → Bool) (Fin t → Fin s → Bool)) :
    let hl := ml * n + ml
    let rW := hl + ml + t * s + n
    let Z := Fin n → Bool
    let z0 : Z := fun _ => false
    let eR := ivCommitREquiv n ml t s
    let eRZ : ((Fin hl → Bool) × (Fin ml → Bool) × (Fin t → Fin s → Bool) × Z) × Z ≃
        (Fin (rW + n) → Bool) :=
      (Equiv.prodCongr eR.symm (Equiv.refl _)).trans (splitBitsEquiv rW n).symm
    ∃ U : Matrix (Fin (rW + n) → Bool) (Fin (rW + n) → Bool) ℂ,
      U ∈ unitaryGroup (Fin (rW + n) → Bool) ℂ ∧
      ∀ (h : Fin hl → Bool) (y : Fin ml → Bool)
          (r2₁ r2₂ : Fin t → Fin s → Bool) (k : Z),
        U (eRZ ((h, y, r2₁, k), z0)) (eRZ ((h, y, r2₂, z0), z0)) =
          (M_hy h y).effect k r2₁ r2₂ := by
  intro hl rW Z z0 eR eRZ
  let R12 := ((Fin hl → Bool) × (Fin ml → Bool)) × (Fin t → Fin s → Bool)
  let _ : DecidableEq R12 :=
    inferInstanceAs (DecidableEq (((Fin hl → Bool) × (Fin ml → Bool)) × (Fin t → Fin s → Bool)))
  let _ : DecidableEq Z := inferInstanceAs (DecidableEq (Fin n → Bool))
  let Q : POVM Z R12 := blockDiagPOVM (fun hy => M_hy hy.1 hy.2)
  let V : Matrix (R12 × Z) (R12 × Z) ℂ := Q.naimarkUnitary z0
  have hV_mem : V ∈ unitaryGroup (R12 × Z) ℂ := Q.naimarkUnitary_mem z0
  let eDom : (Fin (rW + n) → Bool) ≃ (R12 × Z) × Z :=
    eRZ.symm.trans
      { toFun := fun p => ((((p.1.1, p.1.2.1), p.1.2.2.1), p.2), p.1.2.2.2)
        invFun := fun q => ((q.1.1.1.1, q.1.1.1.2, q.1.1.2, q.2), q.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let Vlift : Matrix (Fin (rW + n) → Bool) (Fin (rW + n) → Bool) ℂ :=
    Matrix.reindex eDom.symm eDom.symm (V ⊗ₖ (1 : Matrix Z Z ℂ))
  have hVlift_mem : Vlift ∈ unitaryGroup (Fin (rW + n) → Bool) ℂ := by
    have hVV : V * Vᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV_mem
    have hV1_eq : (V ⊗ₖ (1 : Matrix Z Z ℂ)) * (V ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ = 1 := by
      rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, hVV,
        Matrix.mul_one, one_kronecker_one]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext a b
    rw [Matrix.mul_apply, ← eDom.symm.sum_comp]
    have hmul_ab :
        (∑ x : (R12 × Z) × Z, Vlift a (eDom.symm x) * Vliftᴴ (eDom.symm x) b) =
        ((V ⊗ₖ (1 : Matrix Z Z ℂ)) * (V ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ) (eDom a) (eDom b) := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ => by
        simp [Vlift, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    rw [hmul_ab, hV1_eq, Matrix.one_apply, Matrix.one_apply]
    simp only [eDom.injective.eq_iff]
  let eCNOT_dom : (R12 × Z) × Z ≃ (R12 × Z) × Z :=
    { toFun := fun q => (q.1, fun i => q.2 i ^^ q.1.2 i)
      invFun := fun q => (q.1, fun i => q.2 i ^^ q.1.2 i)
      left_inv := fun q =>
        Prod.ext rfl (funext fun i => by dsimp only; cases q.2 i <;> cases q.1.2 i <;> rfl)
      right_inv := fun q =>
        Prod.ext rfl (funext fun i => by dsimp only; cases q.2 i <;> cases q.1.2 i <;> rfl) }
  let eCNOT : (Fin (rW + n) → Bool) ≃ (Fin (rW + n) → Bool) :=
    (eDom.trans eCNOT_dom).trans eDom.symm
  let U_CNOT : Matrix (Fin (rW + n) → Bool) (Fin (rW + n) → Bool) ℂ := reindexMatrix eCNOT
  have hCNOT_mem : U_CNOT ∈ unitaryGroup (Fin (rW + n) → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    exact reindexMatrix_mul_conjTranspose eCNOT
  let U : Matrix (Fin (rW + n) → Bool) (Fin (rW + n) → Bool) ℂ := Vliftᴴ * U_CNOT * Vlift
  have hU_mem : U ∈ unitaryGroup (Fin (rW + n) → Bool) ℂ := by
    have hVliftH : Vliftᴴ ∈ unitaryGroup (Fin (rW + n) → Bool) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hVlift_mem
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hVliftH hCNOT_mem) hVlift_mem
  refine ⟨U, hU_mem, fun h y r2₁ r2₂ k => ?_⟩
  let p₁ : R12 := ((h, y), r2₁)
  let p₂ : R12 := ((h, y), r2₂)
  have hdom1 : eDom (eRZ ((h, y, r2₁, k), z0)) = ((p₁, z0), k) := by
    simp [eDom, p₁]
  have hdom2 : eDom (eRZ ((h, y, r2₂, z0), z0)) = ((p₂, z0), z0) := by
    simp [eDom, p₂]
  have hU_mul :
      U (eRZ ((h, y, r2₁, k), z0)) (eRZ ((h, y, r2₂, z0), z0)) =
        ∑ x : (R12 × Z) × Z,
          Vliftᴴ (eRZ ((h, y, r2₁, k), z0)) (eDom.symm (eCNOT_dom x)) *
            Vlift (eDom.symm x) (eRZ ((h, y, r2₂, z0), z0)) := by
    dsimp only [U]
    rw [Matrix.mul_apply, ← eDom.symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_apply, ← eDom.symm.sum_comp]
    rw [Finset.sum_eq_single (eCNOT_dom x)
      (fun w _ hw => by
        have hne : eDom.symm w ≠ eCNOT (eDom.symm x) := fun heq => by
          apply hw
          have := congrArg eDom heq
          simpa [eCNOT] using this
        simp [U_CNOT, reindexMatrix_apply, hne])
      (fun h => (h (Finset.mem_univ _)).elim)]
    have heq : eDom.symm (eCNOT_dom x) = eCNOT (eDom.symm x) := by simp [eCNOT]
    simp [U_CNOT, reindexMatrix_apply, heq]
  rw [hU_mul, Fintype.sum_prod_type]
  have hV_at (a b : Fin (rW + n) → Bool) :
      Vlift a b = V (eDom a).1 (eDom b).1 * (if (eDom a).2 = (eDom b).2 then 1 else 0) := by
    simp [Vlift, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
  have hVH_at (a b : Fin (rW + n) → Bool) :
      Vliftᴴ a b = Vᴴ (eDom a).1 (eDom b).1 * (if (eDom a).2 = (eDom b).2 then 1 else 0) := by
    rw [conjTranspose_apply, hV_at, star_mul']
    by_cases h : (eDom b).2 = (eDom a).2
    · rw [ite_eq_left h, ite_eq_left h.symm, star_one, mul_one, mul_one]; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero, mul_zero, mul_zero]
  simp_rw [hVH_at, hV_at, Equiv.apply_symm_apply, hdom1, hdom2]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single z0
    (fun r3 _ hr3 => Finset.sum_eq_zero fun _ _ => by simp [hr3])
    (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Fintype.sum_prod_type]
  simp only [↓reduceIte, mul_one, eCNOT_dom, Equiv.coe_fn_mk, z0, Bool.false_xor]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single k
    (fun z' _ hz' => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz'])
    (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte, mul_one]
  have hdil :
      (∑ r12'' : R12, Vᴴ (p₁, z0) (r12'', k) * V (r12'', k) (p₂, z0)) =
        ((Q.dilate z0).effect k) (p₁, z0) (p₂, z0) := by
    symm
    rw [POVM.dilate_effect, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single k
      (fun z' _ hz' => Finset.sum_eq_zero fun r12'' _ => by
        have hzero : (Vᴴ * ancillaProj (ι := R12) k) (p₁, z0) (r12'', z') = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          simp [ancillaProj, Matrix.kroneckerMap_apply, hz'.symm]
        exact (congrArg (· * V (r12'', z') (p₂, z0)) hzero).trans (zero_mul _))
      (fun h => (h (Finset.mem_univ _)).elim)]
    refine Finset.sum_congr rfl fun r12'' _ => ?_
    congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r12''
      (fun r _ hr => Finset.sum_eq_zero fun _ _ => by
        simp [ancillaProj, Matrix.kroneckerMap_apply, hr])
      (fun h => (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single k
      (fun z' _ hz' => by
        simp [ancillaProj, Matrix.kroneckerMap_apply, hz'.symm])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp [ancillaProj, Matrix.kroneckerMap_apply, V]
  have hcomp := congrFun (congrFun ((compress_ancillaEmbed z0 ((Q.dilate z0).effect k)).symm.trans
    (Q.compress_dilate z0 k)) p₁) p₂
  rw [hdil]
  change (((Q.dilate z0).effect k).submatrix (ancillaBasis z0) (ancillaBasis z0)) p₁ p₂ = _
  rw [hcomp]
  simp [Q, blockDiagPOVM, p₁, p₂]

/-- Step 3 of `ivCommit_isStatHiding`: exact real part of the `(z0, z0)` entry of `bindingMatrix`
for the Naimark dilation unitary `U` (`main.tex:1604–1615`). -/
private lemma ivCommit_statHiding_bm_re (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) (n : ℕ)
    (M_hy : (Fin (m n * n + m n) → Bool) → (Fin (m n) → Bool) →
      POVM (Fin n → Bool) (Fin (t n) → Fin (G.stateWires n) → Bool))
    (U : Matrix (Fin ((ivCommit G m t hm ht).rWires n + n) → Bool)
      (Fin ((ivCommit G m t hm ht).rWires n + n) → Bool) ℂ)
    (hU_entry :
      let hl := m n * n + m n
      let s := G.stateWires n
      let rW := (ivCommit G m t hm ht).rWires n
      let z0 : Fin n → Bool := fun _ => false
      let eR := ivCommitREquiv n (m n) (t n) s
      let eRZ := (Equiv.prodCongr eR.symm (Equiv.refl (Fin n → Bool))).trans
        (splitBitsEquiv rW n).symm
      ∀ (h : Fin hl → Bool) (y : Fin (m n) → Bool)
          (r2₁ r2₂ : Fin (t n) → Fin s → Bool) (k : Fin n → Bool),
        U (eRZ ((h, y, r2₁, k), z0)) (eRZ ((h, y, r2₂, z0), z0)) =
          (M_hy h y).effect k r2₁ r2₂) :
    let Com := ivCommit G m t hm ht
    let hl := m n * n + m n
    let z0 : Fin n → Bool := fun _ => false
    (bindingMatrix (Com.commitPure false n) (Com.commitPure true n) U z0 z0).re =
      ∑ k : Fin n → Bool, ∑ h : Fin hl → Bool,
        G.keyProb n k * (1 / 2 : ℝ) ^ hl *
          (M_hy h (flatAffineHash n (m n) h k)).densityProb
            (tensorPowerMatrix (t n) (G.state n k)) k := by
  intro Com hl z0
  let s := G.stateWires n
  let sa := G.stateAnc n
  let b := n + sa
  let ml := m n
  let rW := Com.rWires n
  let eR := ivCommitREquiv n ml (t n) s
  let Uf : (Fin (rW + n) → Bool) → (Fin (rW + n) → Bool) → ℂ := fun a c => U a c
  have hcoeff_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ hl *
      star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ hl) = (((1 / 2 : ℝ) ^ hl : ℝ) : ℂ) := by
    rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_pow]
    congr 2; rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hbm_val :
      bindingMatrix (Com.commitPure false n) (Com.commitPure true n) U z0 z0 =
        ∑ k : Fin n → Bool, ∑ h : Fin hl → Bool,
          (((G.keyProb n k * (1 / 2 : ℝ) ^ hl : ℝ) : ℂ)) *
            ((M_hy h (flatAffineHash n ml h k)).effect k *
              tensorPowerMatrix (t n) (G.state n k)).trace := by
    rw [bindingMatrix_apply]
    rw [← (ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hterm (junk : Fin (G.keyAnc n) → Bool) :
        (∑ c2 : Fin (t n) → Fin b → Bool,
          ∑ xR1 : Fin (Com.rWires n) → Bool, ∑ xR2 : Fin (Com.rWires n) → Bool,
            star ((Com.commitPure true n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR1))) *
            Uf ((splitBitsEquiv _ _).symm (xR1, z0)) ((splitBitsEquiv _ _).symm (xR2, z0)) *
            (Com.commitPure false n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR2))) =
        (((‖(G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k,
          junk))‖ ^ 2 : ℝ) : ℂ) *
          (((1 / 2 : ℝ) ^ hl : ℝ) : ℂ)) *
          ((M_hy h (flatAffineHash n ml h k)).effect k *
            tensorPowerMatrix (t n) (G.state n k)).trace := by
      have hnorm_sq :
          star ((G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k, junk))) *
            (G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k, junk)) =
          ((‖(G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k,
            junk))‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      have hinner (c2 : Fin (t n) → Fin b → Bool) :
          (∑ xR1 : Fin (Com.rWires n) → Bool, ∑ xR2 : Fin (Com.rWires n) → Bool,
            star ((Com.commitPure true n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR1))) *
            Uf ((splitBitsEquiv _ _).symm (xR1, z0)) ((splitBitsEquiv _ _).symm (xR2, z0)) *
            (Com.commitPure false n).ofLp ((splitBitsEquiv _ _).symm
              ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR2))) =
          (((‖(G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k,
            junk))‖ ^ 2 : ℝ) : ℂ) *
            (((1 / 2 : ℝ) ^ hl : ℝ) : ℂ)) *
            ∑ r2₁ : Fin (t n) → Fin s → Bool, ∑ r2₂ : Fin (t n) → Fin s → Bool,
              (M_hy h (flatAffineHash n ml h k)).effect k r2₁ r2₂ *
                ((∏ j : Fin (t n), (G.stateGenPure n k).ofLp
                    ((splitBitsEquiv s b).symm (r2₂ j, c2 j))) *
                  star (∏ j : Fin (t n), (G.stateGenPure n k).ofLp
                    ((splitBitsEquiv s b).symm (r2₁ j, c2 j)))) := by
        have hreR :
            (∑ xR1 : Fin (Com.rWires n) → Bool, ∑ xR2 : Fin (Com.rWires n) → Bool,
              star ((Com.commitPure true n).ofLp ((splitBitsEquiv _ _).symm
                ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR1))) *
              Uf ((splitBitsEquiv _ _).symm (xR1, z0)) ((splitBitsEquiv _ _).symm (xR2, z0)) *
              (Com.commitPure false n).ofLp ((splitBitsEquiv _ _).symm
                ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2), xR2))) =
            ∑ p1, ∑ p2,
              star ((Com.commitPure true n).ofLp ((splitBitsEquiv _ _).symm
                ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2),
                  eR.symm p1))) *
              Uf ((splitBitsEquiv _ _).symm (eR.symm p1, z0))
                ((splitBitsEquiv _ _).symm (eR.symm p2, z0)) *
              (Com.commitPure false n).ofLp ((splitBitsEquiv _ _).symm
                ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2),
                  eR.symm p2)) := by
          rw [← eR.symm.sum_comp]
          exact Finset.sum_congr rfl fun _ _ => (eR.symm.sum_comp _).symm
        have hamp (bit : Bool) (hR : Fin hl → Bool) (y : Fin ml → Bool)
            (r2 : Fin (t n) → Fin s → Bool) (r3 : Fin n → Bool) :
            (Com.commitPure bit n).ofLp
              ((splitBitsEquiv (Com.cWires n) (Com.rWires n)).symm
                ((ivCommitCEquiv n (G.keyAnc n) ml (t n) sa).symm ((k, junk), h, c2),
                  eR.symm (hR, y, r2, r3))) =
              if hR = h ∧ y = flatAffineHash n ml h k ∧
                  r3 = (if bit then k else fun _ => false) then
                (G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k, junk)) *
                  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ hl *
                  ∏ j : Fin (t n),
                    (G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (r2 j, c2 j))
              else 0 :=
          ivCommit_commitPure_apply G m t hm ht bit n k junk h c2 hR y r2 r3
        rw [hreR]
        conv_lhs => simp only [Fintype.sum_prod_type, hamp]
        rw [Finset.sum_eq_single h
          (fun h1 _ hh1 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [hh1])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        rw [Finset.sum_eq_single (flatAffineHash n ml h k)
          (fun y1 _ hy1 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hy1])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r2₁ _ => ?_
        rw [Finset.sum_eq_single k
          (fun r31 _ hr31 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hr31])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        rw [Finset.sum_eq_single h
          (fun h2 _ hh2 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [hh2])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        rw [Finset.sum_eq_single (flatAffineHash n ml h k)
          (fun y2 _ hy2 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            by simp [hy2])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r2₂ _ => ?_
        rw [Finset.sum_eq_single z0
          (fun r32 _ hr32 => by simp [z0] at hr32; simp [hr32])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        simp only [↓reduceIte, Bool.false_eq_true, and_self, star_mul', z0]
        have hU_eq : Uf ((splitBitsEquiv (Com.rWires n) n).symm
              (eR.symm (h, flatAffineHash n ml h k, r2₁, k), z0))
            ((splitBitsEquiv (Com.rWires n) n).symm
              (eR.symm (h, flatAffineHash n ml h k, r2₂, z0), z0)) =
            (M_hy h (flatAffineHash n ml h k)).effect k r2₁ r2₂ :=
          hU_entry h (flatAffineHash n ml h k) r2₁ r2₂ k
        rw [hU_eq, ← hnorm_sq, ← hcoeff_sq]
        ring
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      rw [Matrix.trace]
      simp_rw [Matrix.diag_apply, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r2₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r2₂ _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [tensorPowerMatrix_apply]
      simp_rw [star_prod, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun j x =>
        (G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (r2₂ j, x)) *
          star ((G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (r2₁ j, x))))]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [StateGeneratorCore.state_eq, partialTraceSuffix_apply]
      simp only [pureState_apply]; rfl
    refine (Finset.sum_congr rfl fun junk _ => hterm junk).trans ?_
    simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← keyProb_eq_sum_junk,
      Complex.ofReal_mul]
  rw [hbm_val, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- Statistical `(1 - 1/16)`-hiding of `ivCommit` (`main.tex:1527–1619`). -/
private lemma ivCommit_isStatHiding (G : IVOWSG) {δ r : ℕ → ℝ} (hExp : G.ExpSecure δ)
    (m t : ℕ → ℕ) (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    {C_exp : ℝ} (hC : 1 < C_exp) (hCr : ∀ᶠ (n : ℕ) in atTop, C_exp * (n : ℝ) ≤ δ n + r n)
    (hm_ge : ∀ᶠ (n : ℕ) in atTop, 2 * (2 : ℝ) ^ (r n) ≤ (2 : ℝ) ^ (m n))
    (hST : ∀ n, ShadowTomographySolvable (Fin (G.stateWires n) → Bool) (2 ^ n) (t n) (1 / 8)
      ((1 / 2 : ℝ) ^ n) (fun j => (G.ver n ((keyFinEquiv n).symm j)).effect true)) :
    (ivCommit G m t hm ht).IsStatHidingEps (fun _ => 1 - 1 / (16 : ℝ)) := by
  let Com := ivCommit G m t hm ht
  rw [CanonicalBitCommitment.isStatHidingEps_iff_traceDistance]
  obtain ⟨ε_g, hε_g_neg, hgood_ev⟩ := goodKeys_card_bound G hExp (PolynomiallyBounded.const 2)
    (Filter.Eventually.of_forall fun _ => le_rfl) hC hCr
  obtain ⟨ε_c, hε_c_neg, hcorr_ev⟩ := G.correctness
  let ε_tot : ℕ → ℝ≥0 := fun n => ε_g n + 8 * ε_c n + (1 / 2 : ℝ≥0) ^ n
  have hε_tot_neg : Negligible ε_tot :=
    (hε_g_neg.add_fun (hε_c_neg.polynomiallyBounded_mul (PolynomiallyBounded.const 8))).add_fun
      (negligible_geometric (by norm_num))
  have hε_small : ∀ᶠ n in atTop, (ε_tot n : ℝ) ≤ 1 / 8 := by
    have h1 := (negligible_iff_eventually_le_inv_pow.mp hε_tot_neg) 1
    filter_upwards [h1, Filter.eventually_ge_atTop 9] with n hn h9
    have hcast : (ε_tot n : ℝ) ≤ 1 / (n : ℝ) ^ 1 := by
      simpa [NNReal.coe_div, NNReal.coe_pow] using (show ((ε_tot n : ℝ≥0) : ℝ) ≤ _ from hn)
    have hn_ge : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h9
    have hinv : 1 / (n : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [pow_one] at hcast
    exact hcast.trans hinv
  filter_upwards [hgood_ev, hcorr_ev, hm_ge, hε_small] with n hgood_n hcorr_n hm_n hε_n
  -- Setup at security parameter `n`
  let s := G.stateWires n
  let hl := m n * n + m n
  let ml := m n
  obtain ⟨P, hP_acc⟩ := hST n
  -- Decoding algorithm (`main.tex:1530–1542`): list `L(w)` + unique hash match in `L(w)`
  let Lset (w : P.Outcome) : Finset (Fin n → Bool) :=
    Finset.univ.filter fun k' => (3 / 4 : ℝ) ≤ P.est w (keyFinEquiv n k')
  let cand (h : Fin hl → Bool) (y : Fin ml → Bool) (w : P.Outcome) : Finset (Fin n → Bool) :=
    (Lset w).filter fun k' => flatAffineHash n ml h k' = y
  let decodeKey (h : Fin hl → Bool) (y : Fin ml → Bool) (w : P.Outcome) : Fin n → Bool :=
    if hu : (cand h y w).card = 1 then (Finset.card_eq_one.mp hu).choose else fun _ => false
  let M_hy (h : Fin hl → Bool) (y : Fin ml → Bool) :
      POVM (Fin n → Bool) (Fin (t n) → Fin s → Bool) :=
    P.povm.map (decodeKey h y)
  -- Step 1: Recovery probability lower bound `≥ 3 / 8` (`eq:hiding summary`, `main.tex:1544–1585`)
  have hrec_ge :
      (3 / 8 : ℝ) ≤
        ∑ k : Fin n → Bool, ∑ h : Fin hl → Bool,
          G.keyProb n k * (1 / 2 : ℝ) ^ hl *
            (M_hy h (flatAffineHash n ml h k)).densityProb
              (tensorPowerMatrix (t n) (G.state n k)) k := by
    let Gk (k : Fin n → Bool) : Finset (Fin n → Bool) := G.goodKeys (fun _ => 2) n k
    let GoodK : Finset (Fin n → Bool) :=
      Finset.univ.filter fun k =>
        (7 / 8 : ℝ) ≤ G.verProb n k k ∧ k ∈ Gk k ∧ ((Gk k).card : ℝ) ≤ (2 : ℝ) ^ (r n)
    -- Bound probability mass of `GoodK` from below: `∑_{k ∈ GoodK} Pr[k] ≥ 1 - (ε_g n + 8 * ε_c n)`
    have hGoodK_mass :
        1 - ((ε_g n : ℝ) + 8 * (ε_c n : ℝ)) ≤ ∑ k ∈ GoodK, G.keyProb n k := by
      have hbad_ver :
          (∑ k : Fin n → Bool, if G.verProb n k k < 7 / 8 then G.keyProb n k else 0) ≤
            8 * (ε_c n : ℝ) := by
        have hstep : (1 / 8 : ℝ) *
            (∑ k : Fin n → Bool, if G.verProb n k k < 7 / 8 then G.keyProb n k else 0) ≤
            (ε_c n : ℝ) := by
          rw [Finset.mul_sum]
          calc ∑ k : Fin n → Bool,
                  (1 / 8 : ℝ) * (if G.verProb n k k < 7 / 8 then G.keyProb n k else 0)
              ≤ ∑ k : Fin n → Bool, G.keyProb n k * (1 - G.verProb n k k) := by
                refine Finset.sum_le_sum fun k _ => ?_
                by_cases hlt : G.verProb n k k < 7 / 8
                · rw [ite_eq_left hlt]; have := G.keyProb_nonneg n k; nlinarith
                · rw [ite_eq_right hlt, mul_zero]
                  exact mul_nonneg (G.keyProb_nonneg n k) (sub_nonneg.mpr (G.verProb_le_one n k k))
            _ = 1 - ∑ k : Fin n → Bool, G.keyProb n k * G.verProb n k k := by
                simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, G.sum_keyProb]
            _ ≤ (ε_c n : ℝ) := by
                have hce : ∑ k : Fin n → Bool, G.keyProb n k * G.verProb n k k =
                    ∑ k : Fin n → Bool, G.toStateGeneratorCore.keyProb n k *
                      (G.ver n k).densityProb (G.toStateGeneratorCore.state n k) true :=
                  Finset.sum_congr rfl fun k _ => by rw [IVOWSG.verProb_eq]
                linarith
        linarith
      have hbad_g :
          (∑ k : Fin n → Bool,
            if ¬(k ∈ Gk k ∧ ((Gk k).card : ℝ) ≤ (2 : ℝ) ^ (r n)) then G.keyProb n k else 0) ≤
            (ε_g n : ℝ) := by
        have hsum1 :
            (∑ k : Fin n → Bool,
              if k ∈ Gk k ∧ ((Gk k).card : ℝ) ≤ (2 : ℝ) ^ (r n) then G.keyProb n k else 0) +
            (∑ k : Fin n → Bool,
              if ¬(k ∈ Gk k ∧ ((Gk k).card : ℝ) ≤ (2 : ℝ) ^ (r n)) then G.keyProb n k else 0) =
            1 := by
          rw [← Finset.sum_add_distrib]
          calc ∑ k : Fin n → Bool, _ = ∑ k : Fin n → Bool, G.keyProb n k :=
                Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
            _ = 1 := G.sum_keyProb n
        linarith [hgood_n.1]
      have hunion :
          1 ≤ (∑ k ∈ GoodK, G.keyProb n k) +
            (∑ k : Fin n → Bool, if G.verProb n k k < 7 / 8 then G.keyProb n k else 0) +
            (∑ k : Fin n → Bool,
              if ¬(k ∈ Gk k ∧ ((Gk k).card : ℝ) ≤ (2 : ℝ) ^ (r n)) then G.keyProb n k else 0) := by
        rw [← G.sum_keyProb n, Finset.sum_filter, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hkp := G.keyProb_nonneg n k
        by_cases h1 : (7 / 8 : ℝ) ≤ G.verProb n k k
        · by_cases h2 : k ∈ Gk k ∧ ((Gk k).card : ℝ) ≤ (2 : ℝ) ^ (r n)
          · have h12 : (7 / 8 : ℝ) ≤ G.verProb n k k ∧ k ∈ Gk k ∧
                ((Gk k).card : ℝ) ≤ (2 : ℝ) ^ (r n) := ⟨h1, h2⟩
            rw [ite_eq_left h12, ite_eq_right (not_lt.mpr h1), ite_eq_right (not_not.mpr h2)]
            linarith
          · have hn12 : ¬((7 / 8 : ℝ) ≤ G.verProb n k k ∧ k ∈ Gk k ∧
                ((Gk k).card : ℝ) ≤ (2 : ℝ) ^ (r n)) := fun h => h2 h.2
            rw [ite_eq_right hn12, ite_eq_right (not_lt.mpr h1), ite_eq_left h2]
            linarith
        · have hlt : G.verProb n k k < 7 / 8 := lt_of_not_ge h1
          have hn12 : ¬((7 / 8 : ℝ) ≤ G.verProb n k k ∧ k ∈ Gk k ∧
              ((Gk k).card : ℝ) ≤ (2 : ℝ) ^ (r n)) := fun h => h1 h.1
          rw [ite_eq_right hn12, ite_eq_left hlt]
          split_ifs <;> linarith
      linarith
    -- Per good key `k ∈ GoodK`, average over `h` recovers `k` with prob `≥ 1/2 - (1/2)^n`
    have hperK (k : Fin n → Bool) (hk : k ∈ GoodK) :
        (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ n ≤
          ∑ h : Fin hl → Bool, (1 / 2 : ℝ) ^ hl *
            (M_hy h (flatAffineHash n ml h k)).densityProb
              (tensorPowerMatrix (t n) (G.state n k)) k := by
      have ⟨hver_k, hk_in, hcard_le⟩ := (Finset.mem_filter.mp hk).2
      let GoodH : Finset (Fin hl → Bool) := Finset.univ.filter fun h =>
        ∀ k' ∈ Gk k, k' ≠ k → flatAffineHash n ml h k' ≠ flatAffineHash n ml h k
      let GoodW : Finset P.Outcome := Finset.univ.filter fun w =>
        ∀ j : Fin (2 ^ n), |P.est w j - ((G.ver n ((keyFinEquiv n).symm j)).effect true *
          G.state n k).trace.re| ≤ 1 / 8
      have hGoodW_ge : 1 - (1 / 2 : ℝ) ^ n ≤
          ∑ w ∈ GoodW, P.povm.densityProb (tensorPowerMatrix (t n) (G.state n k)) w := by
        rw [Finset.sum_filter]
        exact hP_acc (G.state n k) (G.isDensityMatrix_state n k)
      have hperH (h : Fin hl → Bool) (hh : h ∈ GoodH) :
          1 - (1 / 2 : ℝ) ^ n ≤
            (M_hy h (flatAffineHash n ml h k)).densityProb
              (tensorPowerMatrix (t n) (G.state n k)) k := by
        have hisol := (Finset.mem_filter.mp hh).2
        have hsub : GoodW ⊆ Finset.univ.filter (fun w =>
            decodeKey h (flatAffineHash n ml h k) w = k) := by
          intro w hw
          have hacc := (Finset.mem_filter.mp hw).2
          have hcand_eq : cand h (flatAffineHash n ml h k) w = {k} := by
            ext k'
            simp only [cand, Lset, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hest, hhash⟩
              have hacc' := hacc (keyFinEquiv n k')
              rw [Equiv.symm_apply_apply] at hacc'
              have hvp' : G.verProb n k' k = ((G.ver n k').effect true * G.state n k).trace.re := by
                rw [IVOWSG.verProb_eq]; rfl
              rw [← hvp'] at hacc'
              have hge_half : 1 - 1 / ((2 : ℕ) : ℝ) ≤ G.verProb n k' k := by
                have := (abs_sub_le_iff.mp hacc').1
                norm_num at this ⊢; linarith
              have hk'_in : k' ∈ Gk k := (IVOWSG.mem_goodKeys_iff ..).mpr hge_half
              by_contra hne
              exact hisol k' hk'_in hne hhash
            · intro hk'
              subst hk'
              refine ⟨?_, rfl⟩
              have hacc_k := hacc (keyFinEquiv n k')
              rw [Equiv.symm_apply_apply] at hacc_k
              have hvp : G.verProb n k' k' =
                  ((G.ver n k').effect true * G.state n k').trace.re := by
                rw [IVOWSG.verProb_eq]; rfl
              rw [← hvp] at hacc_k
              have := (abs_sub_le_iff.mp hacc_k).2
              linarith
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ w, ?_⟩
          dsimp only [decodeKey]
          have hcard1 : (cand h (flatAffineHash n ml h k) w).card = 1 := by
            rw [hcand_eq, Finset.card_singleton]
          rw [dite_eq_left hcard1]
          have hspec := (Finset.card_eq_one.mp hcard1).choose_spec
          exact Finset.singleton_injective (hcand_eq.symm.trans hspec).symm
        have hmap_prob :
            (M_hy h (flatAffineHash n ml h k)).densityProb
                (tensorPowerMatrix (t n) (G.state n k)) k =
              ∑ w ∈ Finset.univ.filter (fun w => decodeKey h (flatAffineHash n ml h k) w = k),
                P.povm.densityProb (tensorPowerMatrix (t n) (G.state n k)) w := by
          simp only [M_hy, POVM.densityProb, POVM.map_effect, Finset.sum_mul, trace_sum,
            Complex.re_sum]
        rw [hmap_prob]
        have hdm_t : IsDensityMatrix (tensorPowerMatrix (t n) (G.state n k)) :=
          isDensityMatrix_tensorPower (t n) (G.isDensityMatrix_state n k)
        exact hGoodW_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ =>
          P.povm.densityProb_nonneg hdm_t.posSemidef w)
      have hGoodH_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ hl * (GoodH.card : ℝ) := by
        have hpi := flatAffineHash_unique_prob_ge n ml (Gk k) hk_in
        have hsub_le : (((Gk k).card - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r n) := by
          have hle_nat : (Gk k).card - 1 ≤ (Gk k).card := Nat.sub_le _ _
          exact (Nat.cast_le.mpr hle_nat).trans hcard_le
        have hdiv_le : (((Gk k).card - 1 : ℕ) : ℝ) / (2 : ℝ) ^ ml ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
      have hdm_t : IsDensityMatrix (tensorPowerMatrix (t n) (G.state n k)) :=
        isDensityMatrix_tensorPower (t n) (G.isDensityMatrix_state n k)
      have h1sub_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ n := by
        have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      calc (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ n
          ≤ (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) := by
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
            linarith
        _ ≤ ((1 / 2 : ℝ) ^ hl * (GoodH.card : ℝ)) * (1 - (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right hGoodH_ge h1sub_nn
        _ = ∑ _h ∈ GoodH, (1 / 2 : ℝ) ^ hl * (1 - (1 / 2 : ℝ) ^ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ h ∈ GoodH, (1 / 2 : ℝ) ^ hl *
              (M_hy h (flatAffineHash n ml h k)).densityProb
                (tensorPowerMatrix (t n) (G.state n k)) k :=
            Finset.sum_le_sum fun h hh =>
              mul_le_mul_of_nonneg_left (hperH h hh) (by positivity)
        _ ≤ ∑ h : Fin hl → Bool, (1 / 2 : ℝ) ^ hl *
              (M_hy h (flatAffineHash n ml h k)).densityProb
                (tensorPowerMatrix (t n) (G.state n k)) k :=
            Finset.sum_le_univ_sum_of_nonneg fun h =>
              mul_nonneg (by positivity)
                ((M_hy h (flatAffineHash n ml h k)).densityProb_nonneg hdm_t.posSemidef k)
    -- Combine `hGoodK_mass` and `hperK`
    have hε_cast : (ε_tot n : ℝ) = (ε_g n : ℝ) + 8 * (ε_c n : ℝ) + (1 / 2 : ℝ) ^ n := by
      dsimp only [ε_tot]; push_cast; ring
    have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ n := by
      have h1 : (1 / 2 : ℝ) ^ n ≤ 1 / 8 := by
        have : 0 ≤ (ε_g n : ℝ) + 8 * (ε_c n : ℝ) := by positivity
        linarith
      linarith
    have hmass_ge : 0 ≤ 1 - ((ε_g n : ℝ) + 8 * (ε_c n : ℝ)) := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    calc (3 / 8 : ℝ)
        ≤ (1 / 2 : ℝ) - (ε_tot n : ℝ) := by linarith
      _ ≤ (1 - ((ε_g n : ℝ) + 8 * (ε_c n : ℝ))) * ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ n) := by
          have hnn1 : 0 ≤ (ε_g n : ℝ) + 8 * (ε_c n : ℝ) := by positivity
          have hnn2 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
          nlinarith
      _ ≤ (∑ k ∈ GoodK, G.keyProb n k) * ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right hGoodK_mass hcoeff_nn
      _ = ∑ k ∈ GoodK, G.keyProb n k * ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ n) := Finset.sum_mul ..
      _ ≤ ∑ k ∈ GoodK, G.keyProb n k *
            ∑ h : Fin hl → Bool, (1 / 2 : ℝ) ^ hl *
              (M_hy h (flatAffineHash n ml h k)).densityProb
                (tensorPowerMatrix (t n) (G.state n k)) k :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (hperK k hk) (G.keyProb_nonneg n k)
      _ ≤ ∑ k : Fin n → Bool, G.keyProb n k *
            ∑ h : Fin hl → Bool, (1 / 2 : ℝ) ^ hl *
              (M_hy h (flatAffineHash n ml h k)).densityProb
                (tensorPowerMatrix (t n) (G.state n k)) k :=
          Finset.sum_le_univ_sum_of_nonneg fun k =>
            mul_nonneg (G.keyProb_nonneg n k)
              (Finset.sum_nonneg fun h _ => mul_nonneg (by positivity)
                ((M_hy h (flatAffineHash n ml h k)).densityProb_nonneg
                  (isDensityMatrix_tensorPower (t n)
                    (G.isDensityMatrix_state n k)).posSemidef k))
      _ = ∑ k : Fin n → Bool, ∑ h : Fin hl → Bool,
            G.keyProb n k * (1 / 2 : ℝ) ^ hl *
              (M_hy h (flatAffineHash n ml h k)).densityProb
                (tensorPowerMatrix (t n) (G.state n k)) k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  -- Steps 2–3: Naimark dilation unitary `U` and exact `(z0, z0)` entry of `bindingMatrix`
  let z0 : Fin n → Bool := fun _ => false
  obtain ⟨U, hU_mem, hU_entry⟩ := ivCommit_statHiding_naimark n ml (t n) s M_hy
  have hbm_re := ivCommit_statHiding_bm_re G m t hm ht n M_hy U hU_entry
  -- Step 4: Uhlmann (`bindingNorm_le_rootFidelity`) + Fuchs–van de Graaf (`traceDistance_le_sqrt`)
  have hrf_ge : (3 / 8 : ℝ) ≤ rootFidelity (Com.commitState false n) (Com.commitState true n) := by
    let BM := bindingMatrix (Com.commitPure false n) (Com.commitPure true n) U
    have h1 : (BM z0 z0).re ≤ ‖BM z0 z0‖ := Complex.re_le_norm _
    have h2 : ‖BM z0 z0‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) BM (ket z0)‖ := by
      have hval : (Matrix.toEuclideanCLM (𝕜 := ℂ) BM (ket z0)).ofLp z0 = BM z0 z0 := by
        rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single z0
          (fun z' _ hz' => by rw [ket_apply, ite_eq_right hz', mul_zero])
          (fun habs => (habs (Finset.mem_univ _)).elim)]
        rw [ket_apply, ite_eq_left rfl, mul_one]
      rw [← hval, EuclideanSpace.norm_eq]
      exact Real.le_sqrt_of_sq_le
        (Finset.single_le_sum
          (f := fun z' => ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) BM (ket z0)).ofLp z'‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ z0))
    have h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) BM (ket z0)‖ ≤
        bindingNorm (Com.commitPure false n) (Com.commitPure true n) U := by
      rw [bindingNorm_eq]
      have := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) BM) (ket z0)
      rwa [norm_ket, mul_one] at this
    have h4 : bindingNorm (Com.commitPure false n) (Com.commitPure true n) U ≤
        rootFidelity (Com.commitState false n) (Com.commitState true n) := by
      rw [Com.commitState_eq, Com.commitState_eq]
      exact bindingNorm_le_rootFidelity (Com.commitPure false n) (Com.commitPure true n) hU_mem
    linarith [hrec_ge, hbm_re]
  calc traceDistance (Com.commitState false n) (Com.commitState true n)
      ≤ Real.sqrt (1 - rootFidelity (Com.commitState false n) (Com.commitState true n) ^ 2) :=
        traceDistance_le_sqrt_one_sub_rootFidelity_sq
          (Com.isDensityMatrix_commitState false n) (Com.isDensityMatrix_commitState true n)
    _ ≤ Real.sqrt ((1 - 1 / (16 : ℝ)) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have hsq : (3 / 8 : ℝ) ^ 2 ≤
            rootFidelity (Com.commitState false n) (Com.commitState true n) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hrf_ge 2
        norm_num at hsq ⊢; linarith
    _ = 1 - 1 / (16 : ℝ) := Real.sqrt_sq (by norm_num)

end StatHiding

/-! ### Part 2: Theorem 3 (`thm:EFI_from_IV-OWSG`, `main.tex:1396`) -/

/-- Theorem 3 (`thm:EFI_from_IV-OWSG`, `main.tex:1396`): for any constant `D > 0`, if a
`δ`-exponentially-secure IV-OWSG exists with `δ(λ) ≥ (1/2 + D) · λ` eventually, then EFI pairs
exist. -/
theorem exists_efiPair_of_expSecure_ivOWSG {D : ℝ} (hD : 0 < D)
    {δ : ℕ → ℝ} (hδ : ∀ᶠ (n : ℕ) in atTop, (1 / 2 + D) * (n : ℝ) ≤ δ n)
    (hG : ∃ G : IVOWSG, G.ExpSecure δ) :
    Nonempty EFIPair := by
  obtain ⟨G, hExp⟩ := hG
  -- Choose integer `K` so that `1 / (2 * K) ≤ D / 4`, then set:
  -- `r(n) = (1/2 + 1 / (2 * K)) * n`, `m(n) = n / 2 + n / (2 * K) + 3`.
  let K : ℕ := Nat.ceil (2 / D) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_real : (2 / D) ≤ (K : ℝ) :=
    (Nat.le_ceil (2 / D)).trans (by exact_mod_cast Nat.le_succ _)
  have hinvK : 1 / (2 * (K : ℝ)) ≤ D / 4 := by
    have hKD : 2 ≤ D * (K : ℝ) := by
      have := (div_le_iff₀ hD).mp hK_real
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let r : ℕ → ℝ := fun n => (1 / 2 + 1 / (2 * (K : ℝ))) * (n : ℝ)
  let m : ℕ → ℕ := fun n => n / 2 + n / (2 * K) + 3
  have hm_poly : ComputableInPolyTime m encUnary encUnary := by
    have h1 : ComputableInPolyTime (fun n => n / 2) encUnary encUnary :=
      computableInPolyTime_divConst (d := 2) (by omega)
    have h2 : ComputableInPolyTime (fun n => n / (2 * K)) encUnary encUnary :=
      computableInPolyTime_divConst (d := 2 * K) (by omega)
    exact (h1.unary_add' h2).unary_add' (ComputableInPolyTime.const 3)
  -- Choose polynomial `t(n) = C_t * (n + 1) ^ d_t` sufficient for shadow tomography at every `n`
  obtain ⟨C_st, hC_st_pos, hST_thm⟩ := shadow_tomography
  obtain ⟨Cs, ds, hCs⟩ := polynomiallyBounded_iff_le.mp G.stateWires_poly.polynomiallyBounded
  let Cs' : ℕ := max Cs 1
  have hsw_le (n : ℕ) : G.stateWires n ≤ Cs' * (n + 1) ^ ds :=
    (hCs n).trans (Nat.mul_le_mul_right _ (le_max_left Cs 1))
  let C_t : ℕ := (Nat.ceil C_st + 1) * 4096 * (3 * (Cs' + 16)) * (Cs' + 1)
  let d_t : ℕ := 2 * ds + 5
  let t : ℕ → ℕ := fun n => C_t * (n + 1) ^ d_t
  have ht_poly : ComputableInPolyTime t encUnary encUnary := by
    have hid : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := by fun_prop
    exact (ComputableInPolyTime.const C_t).unary_mul'
      ((ComputableInPolyTime.unary_pow d_t).comp (hid.unary_add' (ComputableInPolyTime.const 1)))
  have hST_all (n : ℕ) :
      ShadowTomographySolvable (Fin (G.stateWires n) → Bool) (2 ^ n) (t n) (1 / 8)
        ((1 / 2 : ℝ) ^ n) (fun j => (G.ver n ((keyFinEquiv n).symm j)).effect true) := by
    have hE_valid (j : Fin (2 ^ n)) :
        ((G.ver n ((keyFinEquiv n).symm j)).effect true).PosSemidef ∧
          (G.ver n ((keyFinEquiv n).symm j)).effect true ≤ 1 := by
      refine ⟨(G.ver n _).posSemidef true, ?_⟩
      have hsum : (G.ver n ((keyFinEquiv n).symm j)).effect true +
          (G.ver n ((keyFinEquiv n).symm j)).effect false = 1 := by
        have h1 := (G.ver n ((keyFinEquiv n).symm j)).sum_effect
        simpa [Fintype.sum_bool, add_comm] using h1
      rw [Matrix.le_iff, ← hsum, add_sub_cancel_left]
      exact (G.ver n _).posSemidef false
    have hω_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have hω_le : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨t₀, ht₀_solv, ht₀_le⟩ :=
      hST_thm (2 ^ n) (fun j => (G.ver n ((keyFinEquiv n).symm j)).effect true)
        hE_valid (ε := 1 / 8) (ω := (1 / 2 : ℝ) ^ n) (by norm_num) (by norm_num) hω_pos hω_le
    refine shadowTomographySolvable_mono_copies ht₀_solv ?_
    -- Show `(t₀ : ℝ) ≤ (t n : ℝ)` using `Real.log x ≤ x`
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hlog_card_le :
        Real.log (max 2 (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ)) ≤
          (G.stateWires n : ℝ) + 1 := by
      have hcard : (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ) = (2 : ℝ) ^ G.stateWires n := by
        simp
      rw [hcard]
      have hmax : max (2 : ℝ) ((2 : ℝ) ^ G.stateWires n) ≤ (2 : ℝ) ^ (G.stateWires n + 1) := by
        refine max_le ?_ ?_
        · calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (G.stateWires n + 1) :=
              pow_le_pow_right₀ (by norm_num) (Nat.succ_pos _)
        · exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
      calc Real.log (max 2 ((2 : ℝ) ^ G.stateWires n))
          ≤ Real.log ((2 : ℝ) ^ (G.stateWires n + 1)) :=
            Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 2 _)) hmax
        _ = ((G.stateWires n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
        _ ≤ ((G.stateWires n + 1 : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _)
        _ = (G.stateWires n : ℝ) + 1 := by push_cast; ring
    have hlog_M_le : Real.log (max 2 ((2 ^ n : ℕ) : ℝ)) ≤ (n : ℝ) + 1 := by
      have hmax : max (2 : ℝ) ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        push_cast
        refine max_le ?_ ?_
        · calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos _)
        · exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
      calc Real.log (max 2 ((2 ^ n : ℕ) : ℝ))
          ≤ Real.log ((2 : ℝ) ^ (n + 1)) :=
            Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 2 _)) hmax
        _ = ((n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
        _ ≤ ((n + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _)
        _ = (n : ℝ) + 1 := by push_cast; ring
    have hlog_card_nn : 0 ≤ Real.log (max 2 (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ)) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 _))
    have hlog_M_nn : 0 ≤ Real.log (max 2 ((2 ^ n : ℕ) : ℝ)) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_left 2 _))
    have hlog_ω : Real.log (1 / (1 / 2 : ℝ) ^ n) ≤ (n : ℝ) + 1 := by
      have h1 : (1 : ℝ) / (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ n := by
        rw [one_div, ← inv_pow, one_div, inv_inv]
      rw [h1, Real.log_pow]
      have := mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg n)
      linarith
    have hlog_ε : Real.log (1 / (1 / 8 : ℝ)) ≤ 8 := by
      have h1 : (1 : ℝ) / (1 / 8 : ℝ) = 8 := by norm_num
      rw [h1]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
      linarith
    have hll_card :
        Real.log (Real.log (max 2 (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ)) + 2) ≤
          (G.stateWires n : ℝ) + 3 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) <
        Real.log (max 2 (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ)) + 2 by linarith)
      linarith
    have hll_M :
        Real.log (Real.log (max 2 ((2 ^ n : ℕ) : ℝ)) + 2) ≤ (n : ℝ) + 3 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) <
        Real.log (max 2 ((2 ^ n : ℕ) : ℝ)) + 2 by linarith)
      linarith
    have hsw_real : (G.stateWires n : ℝ) ≤ (Cs' : ℝ) * ((n : ℝ) + 1) ^ ds := by
      have := Nat.cast_le (α := ℝ).mpr (hsw_le n)
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using this
    have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow_ds_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ds := one_le_pow₀ hn1_ge1
    have hpow_ds1_ge : ((n : ℝ) + 1) ^ ds ≤ ((n : ℝ) + 1) ^ (ds + 1) :=
      pow_le_pow_right₀ hn1_ge1 (Nat.le_succ ds)
    have hn1_le_ds1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ (ds + 1) := by
      calc (n : ℝ) + 1 = ((n : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((n : ℝ) + 1) ^ (ds + 1) := pow_le_pow_right₀ hn1_ge1 (Nat.succ_pos ds)
    have hnum_le :
        Real.log (1 / (1 / 2 : ℝ) ^ n) +
          Real.log (Real.log (max 2 (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ)) + 2) +
          Real.log (Real.log (max 2 ((2 ^ n : ℕ) : ℝ)) + 2) +
          Real.log (1 / (1 / 8 : ℝ)) + 1 ≤
        (3 * (Cs' + 16 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (ds + 1) := by
      have hCs_nn : (0 : ℝ) ≤ (Cs' : ℝ) := Nat.cast_nonneg _
      have h1 : (Cs' : ℝ) * ((n : ℝ) + 1) ^ ds ≤ (Cs' : ℝ) * ((n : ℝ) + 1) ^ (ds + 1) :=
        mul_le_mul_of_nonneg_left hpow_ds1_ge hCs_nn
      have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (ds + 1) := one_le_pow₀ hn1_ge1
      have hcast_rhs : (3 * (Cs' + 16 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (ds + 1) =
          (3 * (Cs' : ℝ) + 48) * ((n : ℝ) + 1) ^ (ds + 1) := by push_cast; ring
      rw [hcast_rhs]
      nlinarith
    have hcard_fac :
        Real.log (max 2 (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ)) ≤
          ((Cs' + 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ ds := by
      push_cast; linarith
    have hC_st_le : C_st ≤ ((Nat.ceil C_st + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil C_st]
    have hbound : (t₀ : ℝ) ≤ (t n : ℝ) := by
      have hpow4 : (Real.log (max 2 ((2 ^ n : ℕ) : ℝ))) ^ 4 ≤ ((n : ℝ) + 1) ^ 4 :=
        pow_le_pow_left₀ hlog_M_nn hlog_M_le 4
      have hdiv_eq :
          (Real.log (1 / (1 / 2 : ℝ) ^ n) +
            Real.log (Real.log (max 2 (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ)) + 2) +
            Real.log (Real.log (max 2 ((2 ^ n : ℕ) : ℝ)) + 2) +
            Real.log (1 / (1 / 8 : ℝ)) + 1) / ((1 / 8 : ℝ) ^ 4) ≤
          4096 * ((3 * (Cs' + 16 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (ds + 1)) := by
        have h4096 : (1 / 8 : ℝ) ^ 4 = (4096 : ℝ)⁻¹ := by norm_num
        rw [h4096, div_inv_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left hnum_le (by norm_num)
      have hnum_nn :
          0 ≤ (Real.log (1 / (1 / 2 : ℝ) ^ n) +
            Real.log (Real.log (max 2 (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ)) + 2) +
            Real.log (Real.log (max 2 ((2 ^ n : ℕ) : ℝ)) + 2) +
            Real.log (1 / (1 / 8 : ℝ)) + 1) / ((1 / 8 : ℝ) ^ 4) := by
        have h1 : 0 ≤ Real.log (1 / (1 / 2 : ℝ) ^ n) :=
          Real.log_nonneg (by rw [le_div_iff₀ hω_pos, one_mul]; exact hω_le)
        have h2 : 0 ≤ Real.log (Real.log (max 2
            (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ)) + 2) :=
          Real.log_nonneg (by linarith)
        have h3 : 0 ≤ Real.log (Real.log (max 2 ((2 ^ n : ℕ) : ℝ)) + 2) :=
          Real.log_nonneg (by linarith)
        have h4 : 0 ≤ Real.log (1 / (1 / 8 : ℝ)) := Real.log_nonneg (by norm_num)
        positivity
      calc (t₀ : ℝ)
          ≤ C_st *
              ((Real.log (1 / (1 / 2 : ℝ) ^ n) +
                Real.log (Real.log (max 2 (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ)) + 2) +
                Real.log (Real.log (max 2 ((2 ^ n : ℕ) : ℝ)) + 2) +
                Real.log (1 / (1 / 8 : ℝ)) + 1) / ((1 / 8 : ℝ) ^ 4)) *
              (Real.log (max 2 ((2 ^ n : ℕ) : ℝ))) ^ 4 *
              Real.log (max 2 (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ)) := ht₀_le
        _ ≤ ((Nat.ceil C_st + 1 : ℕ) : ℝ) *
              (4096 * ((3 * (Cs' + 16 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (ds + 1))) *
              ((n : ℝ) + 1) ^ 4 *
              (((Cs' + 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ ds) := by
            have h12 : C_st *
                ((Real.log (1 / (1 / 2 : ℝ) ^ n) +
                  Real.log (Real.log (max 2 (Fintype.card (Fin (G.stateWires n) → Bool) : ℝ)) + 2) +
                  Real.log (Real.log (max 2 ((2 ^ n : ℕ) : ℝ)) + 2) +
                  Real.log (1 / (1 / 8 : ℝ)) + 1) / ((1 / 8 : ℝ) ^ 4)) ≤
                ((Nat.ceil C_st + 1 : ℕ) : ℝ) *
                  (4096 * ((3 * (Cs' + 16 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (ds + 1))) :=
              mul_le_mul hC_st_le hdiv_eq hnum_nn (by positivity)
            have h123 := mul_le_mul h12 hpow4 (pow_nonneg hlog_M_nn 4) (by positivity)
            exact mul_le_mul h123 hcard_fac hlog_card_nn (by positivity)
        _ = (t n : ℝ) := by
            dsimp only [t, C_t, d_t]
            push_cast
            have hpow_comb :
                ((n : ℝ) + 1) ^ (ds + 1) * ((n : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) ^ ds =
                  ((n : ℝ) + 1) ^ (2 * ds + 5) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            linear_combination
              (((Nat.ceil C_st : ℝ) + 1) * 4096 * (3 * ((Cs' : ℝ) + 16)) * ((Cs' : ℝ) + 1)) *
                hpow_comb
    exact_mod_cast hbound
  -- Verify parameter inequalities for computational binding and statistical hiding
  have hgap : ∀ᶠ (n : ℕ) in atTop, (m n : ℝ) + (D / 2) * (n : ℝ) ≤ δ n := by
    have hN : ∀ᶠ (n : ℕ) in atTop, (3 : ℝ) ≤ (D / 4) * (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (12 / D))] with n hn
      have h1 : 12 / D ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have h2 := (div_le_iff₀ hD).mp h1
      linarith
    filter_upwards [hδ, hN] with n hδn h3n
    have hdiv2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : (n / 2) * 2 ≤ n := Nat.div_mul_le_self n 2
      have : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hdiv2K : ((n / (2 * K) : ℕ) : ℝ) ≤ (n : ℝ) / (2 * (K : ℝ)) := by
      have : (n / (2 * K)) * (2 * K) ≤ n := Nat.div_mul_le_self n (2 * K)
      have h2 : ((n / (2 * K) : ℕ) : ℝ) * (2 * (K : ℝ)) ≤ (n : ℝ) := by exact_mod_cast this
      exact (le_div_iff₀ (by positivity)).mpr h2
    have hm_cast : (m n : ℝ) = ((n / 2 : ℕ) : ℝ) + ((n / (2 * K) : ℕ) : ℝ) + 3 := by
      dsimp only [m]; push_cast; ring
    have hdiv2K_le : (n : ℝ) / (2 * (K : ℝ)) ≤ (D / 4) * (n : ℝ) := by
      rw [div_eq_mul_inv, mul_comm (n : ℝ), ← one_div]
      exact mul_le_mul_of_nonneg_right hinvK (Nat.cast_nonneg n)
    linarith
  have hCr : ∀ᶠ (n : ℕ) in atTop, (1 + D) * (n : ℝ) ≤ δ n + r n := by
    filter_upwards [hδ] with n hδn
    have hr_ge : (1 / 2 : ℝ) * (n : ℝ) ≤ r n := by
      dsimp only [r]
      have : (0 : ℝ) ≤ 1 / (2 * (K : ℝ)) * (n : ℝ) := by positivity
      linarith
    linarith
  have hm_ge : ∀ᶠ (n : ℕ) in atTop, 2 * (2 : ℝ) ^ (r n) ≤ (2 : ℝ) ^ (m n) := by
    filter_upwards with n
    have hr_le : r n + 1 ≤ (m n : ℝ) := by
      have h1 : (n : ℝ) / 2 ≤ ((n / 2 : ℕ) : ℝ) + 1 := by
        have : n < (n / 2 + 1) * 2 := by omega
        have : (n : ℝ) < (((n / 2 : ℕ) : ℝ) + 1) * 2 := by exact_mod_cast this
        linarith
      have h2 : (n : ℝ) / (2 * (K : ℝ)) ≤ ((n / (2 * K) : ℕ) : ℝ) + 1 := by
        have hpos : 0 < 2 * K := by omega
        have hlt : n < (n / (2 * K) + 1) * (2 * K) := by
          have := Nat.div_add_mod n (2 * K)
          have := Nat.mod_lt n hpos
          nlinarith
        have hltR : (n : ℝ) < (((n / (2 * K) : ℕ) : ℝ) + 1) * (2 * (K : ℝ)) := by exact_mod_cast hlt
        exact ((div_le_iff₀ (by positivity)).mpr hltR.le)
      have hm_cast : (m n : ℝ) = ((n / 2 : ℕ) : ℝ) + ((n / (2 * K) : ℕ) : ℝ) + 3 := by
        dsimp only [m]; push_cast; ring
      have hr_eq : r n = (n : ℝ) / 2 + (n : ℝ) / (2 * (K : ℝ)) := by
        dsimp only [r]; ring
      linarith
    calc 2 * (2 : ℝ) ^ (r n)
        = (2 : ℝ) ^ (r n + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
      _ ≤ (2 : ℝ) ^ (m n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_le
      _ = (2 : ℝ) ^ (m n) := Real.rpow_natCast 2 (m n)
  -- Assemble binding + hiding + Corollary 1
  have hBind := ivCommit_isCompBinding G hExp m t hm_poly ht_poly (by linarith : 0 < D / 2) hgap
  have hHide := ivCommit_isStatHiding G hExp m t hm_poly ht_poly (by linarith : 1 < 1 + D)
    hCr hm_ge hST_all
  exact exists_efiPair_of_statHiding_compBinding (p := fun _ => 16)
    (PolynomiallyBounded.const 16) (fun _ => by omega) hHide hBind

end Papers.arxiv_2404_13699
