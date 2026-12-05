module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Dao, Aayush Jain, "Lossy Cryptography
   from Code-Based Assumptions", arXiv:2402.03633v1, https://arxiv.org/abs/2402.03633v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03633.CRHFDefs

import CslibFrontier.Computability.Circuit.FullArithmetic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 2): Theorem 5.2 — Collision-Resistant Hashing from Dense-Sparse LPN

Proves `crhfConstruction_isCRHF` (`thm:CRHF-secure`, `5-CRHF.tex:53-95`).
-/

public section

open PaperLib MeasureTheory Cslib.Probability
open scoped ENNReal NNReal BigOperators Matrix Cslib.Probability.PMF

namespace Papers.arxiv_2402_03633

/-- **Theorem 5.2 (`thm:CRHF-secure`, `5-CRHF.tex:53-95`)**: assuming the Dense-Sparse LPN
assumption (`IsDSLPNPolyHard P.rDim P.nDim P.m P.M P.ε P.hε0 P.hε1`), the hash family
`crhfConstruction P` (`fig:CRHF`) is a secure, compressing, polynomial-circuit CRHF family
(`IsCRHF`). -/
theorem crhfConstruction_isCRHF (P : CRHFParams)
    (hDSLPN : IsDSLPNPolyHard P.rDim P.nDim P.m P.M P.ε P.hε0 P.hε1) :
    IsCRHF (crhfConstruction P) := by
  have ht_poly : Cslib.PolynomiallyBounded P.t :=
    P.hm_poly.mono_of_le fun sec ↦
      (Nat.le_mul_of_pos_right (P.t sec) (pow_pos (by decide : 0 < 2) (P.sBlock sec))).trans
        (P.hw sec)
  have hout_poly : Cslib.PolynomiallyBounded P.outLen := by
    refine ((ht_poly.mul P.hs_poly).add (Cslib.PolynomiallyBounded.const (P.outLen 0))).mono_of_le
      fun sec ↦ ?_
    rcases Nat.eq_zero_or_pos sec with rfl | hsec
    · exact Nat.le_add_left _ _
    · exact (Nat.le_add_right _ _).trans ((P.hCompress sec hsec).le.trans (Nat.le_add_right _ _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Polynomial-size circuit key generation
    obtain ⟨_, _, _, _, ⟨rM, pM, hsampM⟩, _, _⟩ := P.hGood
    refine ⟨fun sec ↦ P.outLen sec * P.nDim sec + rM.eval sec,
      fun sec ↦ pM.eval sec + 25 * ((P.outLen sec * P.m sec) * (2 * P.nDim sec + 1)),
      (hout_poly.mul P.hn_poly).add (Cslib.PolynomiallyBounded.polynomial_eval rM),
      (Cslib.PolynomiallyBounded.polynomial_eval pM).add
        ((Cslib.PolynomiallyBounded.const 25).mul
          ((hout_poly.mul P.hm_poly).mul
            (((Cslib.PolynomiallyBounded.const 2).mul P.hn_poly).add
              (Cslib.PolynomiallyBounded.const 1)))),
      fun sec ↦ ?_⟩
    obtain ⟨fM, hfM_size, hfM_map⟩ := hsampM sec
    let step1 : (Fin (P.outLen sec * P.nDim sec + rM.eval sec) → Bool) →
        (Fin (P.outLen sec * P.nDim sec + P.nDim sec * P.m sec) → Bool) :=
      fun ω ↦
        let p := (appendBitsEquiv (P.outLen sec * P.nDim sec) (rM.eval sec)).symm ω
        appendBitsEquiv (P.outLen sec * P.nDim sec) (P.nDim sec * P.m sec) (p.1, fM p.2)
    let step2 : (Fin (P.outLen sec * P.nDim sec + P.nDim sec * P.m sec) → Bool) →
        (Fin (P.outLen sec * P.m sec) → Bool) :=
      fun hmBits ↦
        let p := (appendBitsEquiv (P.outLen sec * P.nDim sec) (P.nDim sec * P.m sec)).symm hmBits
        matBitsEquiv (P.outLen sec) (P.m sec)
          ((matBitsEquiv (P.outLen sec) (P.nDim sec)).symm p.1 *
            (matBitsEquiv (P.nDim sec) (P.m sec)).symm p.2)
    refine ⟨step2 ∘ step1, ?_, ?_⟩
    · have hstep1_le :
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation step1 ≤ pM.eval sec := by
        -- `step1` is `Fin.append` (up to output/input relabeling via `finSumFinEquiv`? Actually
        -- `appendBitsEquiv` IS `Fin.append`!! Let's check: `Sum.elim u v (finSumFinEquiv.symm idx)
        -- = Fin.append u v idx`!)
        have happ_eq : step1 = fun ω ↦
            Fin.append (fun i ↦ ω (finSumFinEquiv (Sum.inl i)))
              (fM (fun j ↦ ω (finSumFinEquiv (Sum.inr j)))) := by
          funext ω idx
          dsimp only [step1]
          rw [appendBitsEquiv_apply]
          rcases h : finSumFinEquiv.symm idx with i | j
          · obtain rfl : idx = finSumFinEquiv (Sum.inl i) :=
              ((Equiv.eq_symm_apply _).mp h.symm).symm
            simp [finSumFinEquiv_apply_left, Fin.append_left]
          · obtain rfl : idx = finSumFinEquiv (Sum.inr j) :=
              ((Equiv.eq_symm_apply _).mp h.symm).symm
            simp [finSumFinEquiv_apply_right, Fin.append_right]
        rw [happ_eq]
        have h1 := Cslib.Circuits.complexity_append_le
          (I := Cslib.Circuits.Boolean.interpretation)
          (fun ω : Fin (P.outLen sec * P.nDim sec + rM.eval sec) → Bool ↦
            ω ∘ fun i ↦ finSumFinEquiv (Sum.inl i))
          (fun ω ↦ fM (ω ∘ fun j ↦ finSumFinEquiv (Sum.inr j)))
        have hw1 :
            Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
              (fun ω : Fin (P.outLen sec * P.nDim sec + rM.eval sec) → Bool ↦
                ω ∘ fun i ↦ finSumFinEquiv (Sum.inl i)) = 0 :=
          Cslib.Circuits.complexity_wiring _
        have hw2 :
            Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
              (fun ω : Fin (P.outLen sec * P.nDim sec + rM.eval sec) → Bool ↦
                fM (ω ∘ fun j ↦ finSumFinEquiv (Sum.inr j))) ≤ pM.eval sec := by
          have hc := Cslib.Circuits.complexity_comp_le
            (I := Cslib.Circuits.Boolean.interpretation)
            (fun ω : Fin (P.outLen sec * P.nDim sec + rM.eval sec) → Bool ↦
              ω ∘ fun j ↦ finSumFinEquiv (Sum.inr j)) fM
          rw [Cslib.Circuits.complexity_wiring, zero_add] at hc
          exact hc.trans hfM_size
        exact h1.trans (by omega)
      exact (Cslib.Circuits.complexity_comp_le
        (I := Cslib.Circuits.Boolean.interpretation) step1 step2).trans
        (Nat.add_le_add hstep1_le (complexity_matMul_bits_le _ _ _))
    · -- Distribution equality: `uniform` on `a + b` bits splits into independent `uniform` parts
      change
        ((PMF.uniformOfFintype (Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2))).bind
          fun H ↦ (P.M sec).map fun M_mat ↦ matBitsEquiv (P.outLen sec) (P.m sec) (H * M_mat)) =
        (PMF.uniformOfFintype (Fin (P.outLen sec * P.nDim sec + rM.eval sec) → Bool)).map
          (step2 ∘ step1)
      rw [hfM_map]
      -- Push `uniformOfFintype (Fin (a + b) → Bool)` along `(appendBitsEquiv a b).symm`
      have hsplit_unif : ∀ a b : ℕ,
          (PMF.uniformOfFintype (Fin (a + b) → Bool)).map (appendBitsEquiv a b).symm =
            (PMF.uniformOfFintype (Fin a → Bool)).bind fun u ↦
              (PMF.uniformOfFintype (Fin b → Bool)).map fun v ↦ (u, v) := by
        intro a b
        ext ⟨u, v⟩
        rw [PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
        simp only [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype]
        rw [Finset.sum_eq_single (appendBitsEquiv a b (u, v))]
        · simp only [Equiv.symm_apply_apply, ↓reduceIte]
          rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single v]
            · simp only [↓reduceIte, ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr
                Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)), ← Nat.cast_mul,
                ← Fintype.card_prod, Fintype.card_congr (appendBitsEquiv a b)]
            · intro v' _ hne; simp [hne.symm]
            · simp
          · intro u' _ hne
            have hz :
                (∑ x : Fin b → Bool,
                  if (u, v) = (u', x) then (Fintype.card (Fin b → Bool) : ℝ≥0∞)⁻¹ else 0) = 0 :=
              Finset.sum_eq_zero fun x _ ↦ by simp [hne.symm]
            rw [hz, mul_zero]
          · simp
        · intro ω _ hne
          rw [ite_eq_right]
          intro heq
          exact hne ((Equiv.eq_symm_apply _).mp heq).symm
        · simp
      have hLHS :
          (PMF.uniformOfFintype (Fin (P.outLen sec * P.nDim sec + rM.eval sec) → Bool)).map
            (step2 ∘ step1) =
          (((PMF.uniformOfFintype (Fin (P.outLen sec * P.nDim sec + rM.eval sec) → Bool)).map
            (appendBitsEquiv (P.outLen sec * P.nDim sec) (rM.eval sec)).symm).map
              (fun p ↦ (step2 (appendBitsEquiv _ _ (p.1, fM p.2))))) := by
        simp only [PMF.map_comp, step1, Function.comp_def]
      rw [hLHS, hsplit_unif, PMF.map_bind]
      -- Push `uniformOfFintype (Fin (outLen * nDim) → Bool)` along `(matBitsEquiv _ _).symm`
      have hH_unif :
          (PMF.uniformOfFintype (Fin (P.outLen sec * P.nDim sec) → Bool)).map
            (matBitsEquiv (P.outLen sec) (P.nDim sec)).symm =
          PMF.uniformOfFintype (Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2)) := by
        ext H
        rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
        simp only [PMF.uniformOfFintype_apply]
        rw [Finset.sum_eq_single (matBitsEquiv _ _ H)]
        · simp [Fintype.card_congr (matBitsEquiv (P.outLen sec) (P.nDim sec))]
        · intro u _ hne
          rw [ite_eq_right]
          intro heq
          exact hne ((Equiv.eq_symm_apply _).mp heq).symm
        · simp
      rw [← hH_unif]
      simp only [PMF.bind_map, PMF.map_comp, step2, Function.comp_def, Equiv.symm_apply_apply]
      congr 1; funext x; congr 1; funext x_1; congr 2; ext i j; simp
  · -- (2) Polynomial-size De Morgan circuit hash evaluation
    have hbound :
        Cslib.PolynomiallyBounded (fun sec ↦
          P.m sec * (2 * P.sBlock sec + 2) +
            25 * (P.outLen sec * (2 * P.m sec + 1))) :=
      (P.hm_poly.mul (((Cslib.PolynomiallyBounded.const 2).mul P.hs_poly).add
        (Cslib.PolynomiallyBounded.const 2))).add
        ((Cslib.PolynomiallyBounded.const 25).mul
          (hout_poly.mul (((Cslib.PolynomiallyBounded.const 2).mul P.hm_poly).add
            (Cslib.PolynomiallyBounded.const 1))))
    refine hbound.mono_of_le fun sec ↦ ?_
    let s1 : (Fin (P.outLen sec * P.m sec + P.t sec * P.sBlock sec) → Bool) →
        (Fin (P.outLen sec * P.m sec + P.m sec) → Bool) :=
      fun kx ↦
        Fin.append (fun i ↦ kx (finSumFinEquiv (Sum.inl i)))
          (vecBitsEquiv (P.m sec) (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
            ((vecBitsEquiv (P.t sec * P.sBlock sec)).symm
              (fun j ↦ kx (finSumFinEquiv (Sum.inr j))))))
    let s2 : (Fin (P.outLen sec * P.m sec + P.m sec) → Bool) → (Fin (P.outLen sec) → Bool) :=
      fun axBits ↦
        let p := (appendBitsEquiv (P.outLen sec * P.m sec) (P.m sec)).symm axBits
        vecBitsEquiv (P.outLen sec)
          ((matBitsEquiv (P.outLen sec) (P.m sec)).symm p.1 *ᵥ
            (vecBitsEquiv (P.m sec)).symm p.2)
    have heq_fn :
        (fun (kx : Fin (P.outLen sec * P.m sec + P.t sec * P.sBlock sec) → Bool) ↦
          (vecBitsEquiv (P.outLen sec))
            ((matBitsEquiv (P.outLen sec) (P.m sec)).symm
              ((appendBitsEquiv (P.outLen sec * P.m sec) (P.t sec * P.sBlock sec)).symm kx).1 *ᵥ
              sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
                ((vecBitsEquiv (P.t sec * P.sBlock sec)).symm
                  ((appendBitsEquiv (P.outLen sec * P.m sec)
                    (P.t sec * P.sBlock sec)).symm kx).2))) =
        s2 ∘ s1 := by
      funext kx
      dsimp only [s2, Function.comp_apply]
      congr 1
      have hp :
          (appendBitsEquiv (P.outLen sec * P.m sec) (P.m sec)).symm (s1 kx) =
            ((fun i ↦ kx (finSumFinEquiv (Sum.inl i))),
              vecBitsEquiv (P.m sec)
                (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
                  ((vecBitsEquiv (P.t sec * P.sBlock sec)).symm
                    (fun j ↦ kx (finSumFinEquiv (Sum.inr j)))))) := by
        apply Prod.ext
        · ext i
          rw [appendBitsEquiv_symm_apply]
          dsimp only [s1]
          rw [finSumFinEquiv_apply_left, Fin.append_left]
        · ext i
          rw [appendBitsEquiv_symm_apply]
          dsimp only [s1]
          rw [finSumFinEquiv_apply_right, Fin.append_right]
      rw [hp]
      simp only [Equiv.symm_apply_apply, appendBitsEquiv_symm_apply]
    refine (le_of_eq (congrArg _ heq_fn)).trans ?_
    have hs1 : Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation s1 ≤
        P.m sec * (2 * P.sBlock sec + 2) := by
      have happ := Cslib.Circuits.complexity_append_le
        (I := Cslib.Circuits.Boolean.interpretation)
        (fun kx : Fin (P.outLen sec * P.m sec + P.t sec * P.sBlock sec) → Bool ↦
          kx ∘ fun i ↦ finSumFinEquiv (Sum.inl i))
        (fun kx ↦ vecBitsEquiv (P.m sec) (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec)
          (P.hw sec) ((vecBitsEquiv (P.t sec * P.sBlock sec)).symm
            (kx ∘ fun j ↦ finSumFinEquiv (Sum.inr j)))))
      have hw1 := Cslib.Circuits.complexity_wiring
        (I := Cslib.Circuits.Boolean.interpretation)
        (fun i : Fin (P.outLen sec * P.m sec) ↦
          (finSumFinEquiv (Sum.inl i) : Fin (P.outLen sec * P.m sec + P.t sec * P.sBlock sec)))
      have hc2 := Cslib.Circuits.complexity_comp_le
        (I := Cslib.Circuits.Boolean.interpretation)
        (fun kx : Fin (P.outLen sec * P.m sec + P.t sec * P.sBlock sec) → Bool ↦
          kx ∘ fun j ↦ finSumFinEquiv (Sum.inr j))
        (fun xBits ↦ vecBitsEquiv (P.m sec)
          (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
            ((vecBitsEquiv (P.t sec * P.sBlock sec)).symm xBits)))
      rw [Cslib.Circuits.complexity_wiring, zero_add] at hc2
      rw [hw1, zero_add] at happ
      exact happ.trans (hc2.trans (complexity_sparsifyInto_le (P.hw sec)))
    exact (Cslib.Circuits.complexity_comp_le
      (I := Cslib.Circuits.Boolean.interpretation) s1 s2).trans
      (Nat.add_le_add hs1 (complexity_matVec_bits_le _ _))
  · -- (3) Compression
    exact P.hCompress
  · -- (4) Collision resistance (`Hyb_0 → Hyb_1 → Hyb_2 → DSLPN`, `5-CRHF.tex:60-94`)
    simp_rw [crhfCollisionProb_eq]
    change
      ∀ (A : (sec : ℕ) → (Fin (P.outLen sec * P.m sec) → Bool) →
          (Fin (P.t sec * P.sBlock sec) → ZMod 2) × (Fin (P.t sec * P.sBlock sec) → ZMod 2)),
        Cslib.PolynomiallyBounded (fun sec ↦
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
            (fun k ↦ pairVecBitsEquiv (P.t sec * P.sBlock sec) (P.t sec * P.sBlock sec)
              (A sec k))) →
        Cslib.Crypto.Negligible (fun sec ↦
          Cslib.Crypto.Game.succProbability
            (((PMF.uniformOfFintype
              (Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2))).bind fun H ↦
                (P.M sec).map fun M_mat ↦
                  matBitsEquiv (P.outLen sec) (P.m sec) (H * M_mat)).map fun k ↦
              let p := A sec k
              decide (p.1 ≠ p.2 ∧
                (matBitsEquiv (P.outLen sec) (P.m sec)).symm k *ᵥ
                  sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) p.1 =
                (matBitsEquiv (P.outLen sec) (P.m sec)).symm k *ᵥ
                  sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) p.2)))
    intro A hA_poly
    obtain ⟨_, _, _, _, _, ⟨N_sp, hM_sparse⟩, _⟩ := P.hGood
    obtain ⟨loss, hloss_poly, hloss_ev⟩ := P.hBias_poly
    -- Define the DSLPN reduction circuit family `B sec` (with coin-fixed optimal `H'*`)!
    let diffSpfy (sec : ℕ) (hk : Fin (P.outLen sec * P.m sec) → Bool) : Fin (P.m sec) → ZMod 2 :=
      let p := A sec hk
      sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) p.1 -
        sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) p.2
    let isColl0 (sec : ℕ) (hk : Fin (P.outLen sec * P.m sec) → Bool) : Bool :=
      let p := A sec hk
      decide (p.1 ≠ p.2 ∧
        (matBitsEquiv (P.outLen sec) (P.m sec)).symm hk *ᵥ diffSpfy sec hk = 0)
    -- Given `H' : Matrix (Fin (P.outLen sec)) (Fin (P.rDim sec)) (ZMod 2)` and `(A_ds, b)`:
    let redWithH' (sec : ℕ)
        (H' : Matrix (Fin (P.outLen sec)) (Fin (P.rDim sec)) (ZMod 2))
        (ab : Fin (P.rDim sec * P.m sec + P.m sec) → Bool) : Bool :=
      let p := (lpnBitsEquiv (P.rDim sec) (P.m sec)).symm ab
      let hk := matBitsEquiv (P.outLen sec) (P.m sec) (H' * p.1)
      isColl0 sec hk && decide (dotProduct p.2 (diffSpfy sec hk) = 1)
    -- Gate complexity bound on `redWithH' sec H'` uniform in `H'`!
    have hred_size : ∀ (sec : ℕ)
        (H' : Matrix (Fin (P.outLen sec)) (Fin (P.rDim sec)) (ZMod 2)),
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single (redWithH' sec H')) ≤
          25 * ((P.outLen sec * P.m sec) * (2 * P.rDim sec + 2)) +
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
            (fun k ↦ pairVecBitsEquiv (P.t sec * P.sBlock sec) (P.t sec * P.sBlock sec)
              (A sec k)) +
          2 * (P.m sec * (2 * P.sBlock sec + 2)) +
          25 * (6 * P.m sec + P.outLen sec * (2 * P.m sec + 2) +
            2 * (P.t sec * P.sBlock sec) + 10) := by
      intro sec H'
      -- Decompose `redWithH' sec H'` into:
      -- `stageA`: `ab ↦ (ab, hk)` where `hk = matBitsEquiv (H' * A_ds)`
      -- `stageB`: `(ab, hk) ↦ (ab, hk, x₁, x₂)` using `A sec`
      -- `stageC`: `(ab, hk, x₁, x₂) ↦ (ab, hk, x₁, x₂, spfy x₁, spfy x₂)`
      -- `stageD`: algebraic check `(x₁ ≠ x₂ ∧ A' *ᵥ (spfy x₁ - spfy x₂) = 0 ∧ b ⬝ᵥ (spfy x₁ - spfy
      -- x₂) = 1)`
      -- over `fullInterpretation (k := 2)` on `ZMod 2`!
      set Lin := P.t sec * P.sBlock sec
      set Lhk := P.outLen sec * P.m sec
      set Lab := P.rDim sec * P.m sec + P.m sec
      let stageA : (Fin Lab → Bool) → (Fin (Lab + Lhk) → Bool) := fun ab ↦
        Fin.append ab (matBitsEquiv (P.outLen sec) (P.m sec)
          (H' * ((lpnBitsEquiv (P.rDim sec) (P.m sec)).symm ab).1))
      let stageB : (Fin (Lab + Lhk) → Bool) → (Fin ((Lab + Lhk) + (Lin + Lin)) → Bool) := fun u ↦
        Fin.append u (pairVecBitsEquiv Lin Lin (A sec (fun i ↦ u (Fin.natAdd Lab i))))
      set Ntot := ((Lab + Lhk) + (Lin + Lin)) + (P.m sec + P.m sec)
      let stageC : (Fin ((Lab + Lhk) + (Lin + Lin)) → Bool) → (Fin Ntot → Bool) := fun v ↦
        let x1b : Fin Lin → Bool := fun i ↦
          v (Fin.natAdd (Lab + Lhk) (finSumFinEquiv (Sum.inl i)))
        let x2b : Fin Lin → Bool := fun i ↦
          v (Fin.natAdd (Lab + Lhk) (finSumFinEquiv (Sum.inr i)))
        Fin.append v (Fin.append
          (vecBitsEquiv (P.m sec)
            (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
              ((vecBitsEquiv Lin).symm x1b)))
          (vecBitsEquiv (P.m sec)
            (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
              ((vecBitsEquiv Lin).symm x2b))))
      let F_final : Fin 1 → (Fin Ntot → ZMod 2) → ZMod 2 := fun _ w ↦
        let bVec : Fin (P.m sec) → ZMod 2 := fun j ↦
          w (Fin.castAdd (P.m sec + P.m sec) (Fin.castAdd (Lin + Lin)
            (Fin.castAdd Lhk (finSumFinEquiv (Sum.inr j)))))
        let hkMat : Matrix (Fin (P.outLen sec)) (Fin (P.m sec)) (ZMod 2) :=
          Matrix.of fun i j ↦
            w (Fin.castAdd (P.m sec + P.m sec) (Fin.castAdd (Lin + Lin)
              (Fin.natAdd Lab (finProdFinEquiv (i, j)))))
        let x1 : Fin Lin → ZMod 2 := fun i ↦
          w (Fin.castAdd (P.m sec + P.m sec) (Fin.natAdd (Lab + Lhk)
            (finSumFinEquiv (Sum.inl i))))
        let x2 : Fin Lin → ZMod 2 := fun i ↦
          w (Fin.castAdd (P.m sec + P.m sec) (Fin.natAdd (Lab + Lhk)
            (finSumFinEquiv (Sum.inr i))))
        let s1 : Fin (P.m sec) → ZMod 2 := fun j ↦
          w (Fin.natAdd ((Lab + Lhk) + (Lin + Lin)) (Fin.castAdd (P.m sec) j))
        let s2 : Fin (P.m sec) → ZMod 2 := fun j ↦
          w (Fin.natAdd ((Lab + Lhk) + (Lin + Lin)) (Fin.natAdd (P.m sec) j))
        let dVec : Fin (P.m sec) → ZMod 2 := s1 - s2
        if x1 ≠ x2 ∧ hkMat *ᵥ dVec = 0 ∧ dotProduct bVec dVec = 1 then 1 else 0
      -- Bound `stageA`: `H' * A_ds` takes `≤ 25 * (Lhk * (2 * rDim + 2))` gates
      have hstageA :
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation stageA ≤
            25 * (Lhk * (2 * P.rDim sec + 2)) := by
        let F_H : Fin Lhk → (Fin Lab → ZMod 2) → ZMod 2 := fun out inp ↦
          let ij := finProdFinEquiv.symm out
          ∑ r : Fin (P.rDim sec), H' ij.1 r *
            inp (finSumFinEquiv (Sum.inl (finProdFinEquiv (r, ij.2))))
        have hsH :
            Cslib.Circuits.Synthesis
              (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
              (Cslib.Circuits.inputs Lab) (Set.range F_H) (Lhk * (2 * P.rDim sec + 2)) := by
          refine (Cslib.Circuits.Synthesis.family F_H (fun _ ↦ 2 * P.rDim sec + 2) ?_).mono
            Set.Subset.rfl Set.Subset.rfl (by simp [Lhk])
          intro out
          let termFn (r : Fin (P.rDim sec)) (inp : Fin Lab → ZMod 2) : ZMod 2 :=
            H' (finProdFinEquiv.symm out).1 r *
              inp (finSumFinEquiv (Sum.inl (finProdFinEquiv (r, (finProdFinEquiv.symm out).2))))
          have hconst : ∀ r : Fin (P.rDim sec),
              Cslib.Circuits.Synthesis
                (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
                (Cslib.Circuits.inputs Lab)
                {termFn r} 1 := fun r ↦
            Cslib.Circuits.Synthesis.full_unary (s := Cslib.Circuits.inputs Lab)
              (H' (finProdFinEquiv.symm out).1 r * ·) ⟨_, rfl⟩
          have hfam := Cslib.Circuits.Synthesis.family termFn (fun _ ↦ 1) hconst
          have hsum := Cslib.Circuits.Synthesis.full_sum
            (s := Cslib.Circuits.inputs Lab ∪ Set.range termFn) Finset.univ termFn
            (fun r _ ↦ Set.mem_union_right _ ⟨r, rfl⟩)
          refine (hfam.trans hsum).mono Set.Subset.rfl Set.Subset.rfl ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega
        have hbH := complexity_boolean_of_fullTwo_zmod2 hsH
        have happ := Cslib.Circuits.complexity_append_le
          (I := Cslib.Circuits.Boolean.interpretation)
          (fun ab : Fin Lab → Bool ↦ ab ∘ id)
          (fun ab ↦ matBitsEquiv (P.outLen sec) (P.m sec)
            (H' * ((lpnBitsEquiv (P.rDim sec) (P.m sec)).symm ab).1))
        rw [Cslib.Circuits.complexity_wiring, zero_add] at happ
        refine happ.trans ((le_of_eq ?_).trans hbH)
        congr 1; funext ab out
        rcases hout : finProdFinEquiv.symm out with ⟨i, j⟩
        have hout' : out = finProdFinEquiv (i, j) := ((Equiv.eq_symm_apply _).mp hout.symm).symm
        subst hout'
        dsimp +zetaDelta only [F_H]
        rw [Equiv.symm_apply_apply]
        simp [Matrix.mul_apply]
      -- Bound `stageB`
      have hstageB :
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation stageB ≤
            Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
              (fun k ↦ pairVecBitsEquiv Lin Lin (A sec k)) := by
        have happ := Cslib.Circuits.complexity_append_le
          (I := Cslib.Circuits.Boolean.interpretation)
          (fun u : Fin (Lab + Lhk) → Bool ↦ u ∘ id)
          (fun u ↦ pairVecBitsEquiv Lin Lin (A sec (u ∘ Fin.natAdd Lab)))
        rw [Cslib.Circuits.complexity_wiring, zero_add] at happ
        have hc := Cslib.Circuits.complexity_comp_le
          (I := Cslib.Circuits.Boolean.interpretation)
          (fun u : Fin (Lab + Lhk) → Bool ↦ u ∘ Fin.natAdd Lab)
          (fun k ↦ pairVecBitsEquiv Lin Lin (A sec k))
        rw [Cslib.Circuits.complexity_wiring, zero_add] at hc
        exact happ.trans hc
      -- Bound `stageC`
      have hstageC :
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation stageC ≤
            2 * (P.m sec * (2 * P.sBlock sec + 2)) := by
        have happ1 := Cslib.Circuits.complexity_append_le
          (I := Cslib.Circuits.Boolean.interpretation)
          (fun v : Fin ((Lab + Lhk) + (Lin + Lin)) → Bool ↦ v ∘ id)
          (fun v ↦ Fin.append
            (vecBitsEquiv (P.m sec) (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
              ((vecBitsEquiv Lin).symm (v ∘ fun i ↦ Fin.natAdd (Lab + Lhk)
                (finSumFinEquiv (Sum.inl i))))))
            (vecBitsEquiv (P.m sec) (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
              ((vecBitsEquiv Lin).symm (v ∘ fun i ↦ Fin.natAdd (Lab + Lhk)
                (finSumFinEquiv (Sum.inr i)))))))
        rw [Cslib.Circuits.complexity_wiring, zero_add] at happ1
        have happ2 := Cslib.Circuits.complexity_append_le
          (I := Cslib.Circuits.Boolean.interpretation)
          (fun v : Fin ((Lab + Lhk) + (Lin + Lin)) → Bool ↦
            vecBitsEquiv (P.m sec) (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
              ((vecBitsEquiv Lin).symm (v ∘ fun i ↦ Fin.natAdd (Lab + Lhk)
                (finSumFinEquiv (Sum.inl i))))))
          (fun v ↦
            vecBitsEquiv (P.m sec) (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
              ((vecBitsEquiv Lin).symm (v ∘ fun i ↦ Fin.natAdd (Lab + Lhk)
                (finSumFinEquiv (Sum.inr i))))))
        have hcL := Cslib.Circuits.complexity_comp_le
          (I := Cslib.Circuits.Boolean.interpretation)
          (fun v : Fin ((Lab + Lhk) + (Lin + Lin)) → Bool ↦
            v ∘ fun i ↦ Fin.natAdd (Lab + Lhk) (finSumFinEquiv (Sum.inl i)))
          (fun xb ↦ vecBitsEquiv (P.m sec)
            (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
              ((vecBitsEquiv Lin).symm xb)))
        have hcR := Cslib.Circuits.complexity_comp_le
          (I := Cslib.Circuits.Boolean.interpretation)
          (fun v : Fin ((Lab + Lhk) + (Lin + Lin)) → Bool ↦
            v ∘ fun i ↦ Fin.natAdd (Lab + Lhk) (finSumFinEquiv (Sum.inr i)))
          (fun xb ↦ vecBitsEquiv (P.m sec)
            (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
              ((vecBitsEquiv Lin).symm xb)))
        rw [Cslib.Circuits.complexity_wiring, zero_add] at hcL hcR
        have hsp := complexity_sparsifyInto_le (P.hw sec)
        have hstageC_eq : stageC =
            (fun (x : Fin ((Lab + Lhk) + (Lin + Lin)) → Bool) ↦ Fin.append (x ∘ id)
              (Fin.append
                (vecBitsEquiv (P.m sec) (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
                  ((vecBitsEquiv Lin).symm (x ∘ fun i ↦ Fin.natAdd (Lab + Lhk)
                    (finSumFinEquiv (Sum.inl i))))))
                (vecBitsEquiv (P.m sec) (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
                  ((vecBitsEquiv Lin).symm (x ∘ fun i ↦ Fin.natAdd (Lab + Lhk)
                    (finSumFinEquiv (Sum.inr i)))))))) := by
          funext x idx; rfl
        refine (le_of_eq (congrArg _ hstageC_eq)).trans ?_
        exact (happ1.trans (happ2.trans (Nat.add_le_add (hcL.trans hsp) (hcR.trans hsp)))).trans_eq
          (Nat.two_mul _).symm
      -- Bound `stageD` (`F_final`) over `fullInterpretation (k := 2)` on `ZMod 2`!
      let stageD : (Fin Ntot → Bool) → Fin 1 → Bool :=
        fun wBits o ↦ Cslib.BitString.bitEquiv (F_final o (Cslib.BitString.bitEquiv.symm ∘ wBits))
      have hstageD :
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation stageD ≤
            25 * (6 * P.m sec + P.outLen sec * (2 * P.m sec + 2) + 2 * Lin + 10) := by
        let dFn (j : Fin (P.m sec)) (w : Fin Ntot → ZMod 2) : ZMod 2 :=
          w (Fin.natAdd ((Lab + Lhk) + (Lin + Lin)) (Fin.castAdd (P.m sec) j)) -
            w (Fin.natAdd ((Lab + Lhk) + (Lin + Lin)) (Fin.natAdd (P.m sec) j))
        have hd_syn :
            Cslib.Circuits.Synthesis
              (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
              (Cslib.Circuits.inputs Ntot) (Set.range dFn) (P.m sec) := by
          simpa using Cslib.Circuits.Synthesis.family dFn (fun _ ↦ 1) fun j ↦
            Cslib.Circuits.Synthesis.full_binary_mem (s := Cslib.Circuits.inputs Ntot)
              (· - ·) ⟨_, rfl⟩ ⟨_, rfl⟩
        set S1 := Cslib.Circuits.inputs Ntot ∪ Set.range dFn
        -- `xDiff i = x1 i - x2 i` (`Lin` gates)
        let xDiff (i : Fin Lin) (w : Fin Ntot → ZMod 2) : ZMod 2 :=
          w (Fin.castAdd (P.m sec + P.m sec) (Fin.natAdd (Lab + Lhk)
            (finSumFinEquiv (Sum.inl i)))) -
          w (Fin.castAdd (P.m sec + P.m sec) (Fin.natAdd (Lab + Lhk)
            (finSumFinEquiv (Sum.inr i))))
        have hxD_syn :
            Cslib.Circuits.Synthesis
              (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
              S1 (Set.range xDiff) Lin := by
          simpa using Cslib.Circuits.Synthesis.family xDiff (fun _ ↦ 1) fun i ↦
            Cslib.Circuits.Synthesis.full_binary_mem (s := S1) (· - ·)
              (Set.mem_union_left _ ⟨_, rfl⟩) (Set.mem_union_left _ ⟨_, rfl⟩)
        set S2 := S1 ∪ Set.range xDiff
        -- `xNe`: `chainValue 0 (fun _ acc vi ↦ if vi = 0 then acc else 1)`
        let gx (k : ℕ) : (Fin Ntot → ZMod 2) → ZMod 2 :=
          if hk : k < Lin then xDiff ⟨k, hk⟩ else fun _ ↦ 0
        let opx (_ : ℕ) (acc vi : ZMod 2) : ZMod 2 := if vi = 0 then acc else 1
        have hxNe_chain := Cslib.Circuits.Synthesis.full_chain (s := S2) (0 : ZMod 2) opx gx Lin
          (fun k hk ↦ by
            simp only [gx, hk, ↓reduceDIte]
            exact Set.mem_union_right _ ⟨⟨k, hk⟩, rfl⟩)
        set S3 := S2 ∪ Set.range fun i : Fin (Lin + 1) ↦
          Cslib.Circuits.Synthesis.chainValue (0 : ZMod 2) opx gx i
        -- `yVec r = ∑ j, hkMat r j * dFn j` (`outLen * (2 * m + 1)` gates)
        let yFn (r : Fin (P.outLen sec)) (w : Fin Ntot → ZMod 2) : ZMod 2 :=
          ∑ j : Fin (P.m sec),
            w (Fin.castAdd (P.m sec + P.m sec) (Fin.castAdd (Lin + Lin)
              (Fin.natAdd Lab (finProdFinEquiv (r, j))))) * dFn j w
        have hy_syn :
            Cslib.Circuits.Synthesis
              (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
              S3 (Set.range yFn) (P.outLen sec * (2 * P.m sec + 1)) := by
          simpa using Cslib.Circuits.Synthesis.family yFn (fun _ ↦ 2 * P.m sec + 1) fun r ↦ by
            simpa using Cslib.Circuits.Synthesis.full_dot (s := S3) Finset.univ
              (fun j (w : Fin Ntot → ZMod 2) ↦
                w (Fin.castAdd (P.m sec + P.m sec) (Fin.castAdd (Lin + Lin)
                  (Fin.natAdd Lab (finProdFinEquiv (r, j))))))
              dFn
              (fun j _ ↦ Set.mem_union_left _ (Set.mem_union_left _
                (Set.mem_union_left _ ⟨_, rfl⟩)))
              (fun j _ ↦ Set.mem_union_left _ (Set.mem_union_left _
                (Set.mem_union_right _ ⟨j, rfl⟩)))
        set S4 := S3 ∪ Set.range yFn
        -- `yZero`: `chainValue 1 (fun _ acc vi ↦ if vi = 0 then acc else 0)`
        let gy (k : ℕ) : (Fin Ntot → ZMod 2) → ZMod 2 :=
          if hk : k < P.outLen sec then yFn ⟨k, hk⟩ else fun _ ↦ 0
        let opy (_ : ℕ) (acc vi : ZMod 2) : ZMod 2 := if vi = 0 then acc else 0
        have hyZ_chain := Cslib.Circuits.Synthesis.full_chain (s := S4) (1 : ZMod 2) opy gy
          (P.outLen sec)
          (fun k hk ↦ by
            simp only [gy, hk, ↓reduceDIte]
            exact Set.mem_union_right _ ⟨⟨k, hk⟩, rfl⟩)
        set S5 := S4 ∪ Set.range fun i : Fin (P.outLen sec + 1) ↦
          Cslib.Circuits.Synthesis.chainValue (1 : ZMod 2) opy gy i
        -- `bDot = ∑ j, bVec j * dFn j` (`2 * m + 1` gates)
        let bDot (w : Fin Ntot → ZMod 2) : ZMod 2 :=
          ∑ j : Fin (P.m sec),
            w (Fin.castAdd (P.m sec + P.m sec) (Fin.castAdd (Lin + Lin)
              (Fin.castAdd Lhk (finSumFinEquiv (Sum.inr j))))) * dFn j w
        have hbDot_syn :
            Cslib.Circuits.Synthesis
              (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
              S5 {bDot} (2 * P.m sec + 1) := by
          simpa [bDot] using Cslib.Circuits.Synthesis.full_dot (s := S5) Finset.univ
            (fun j (w : Fin Ntot → ZMod 2) ↦
              w (Fin.castAdd (P.m sec + P.m sec) (Fin.castAdd (Lin + Lin)
                (Fin.castAdd Lhk (finSumFinEquiv (Sum.inr j))))))
            dFn
            (fun j _ ↦ Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
              (Set.mem_union_left _ (Set.mem_union_left _ ⟨_, rfl⟩)))))
            (fun j _ ↦ Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
              (Set.mem_union_left _ (Set.mem_union_right _ ⟨j, rfl⟩)))))
        set S6 := S5 ∪ {bDot}
        -- Multiply `(xNe * yZero) * bDot` (2 binary gates!)
        let xNeVal := Cslib.Circuits.Synthesis.chainValue (0 : ZMod 2) opx gx (Fin.last Lin)
        let yZVal :=
          Cslib.Circuits.Synthesis.chainValue (1 : ZMod 2) opy gy (Fin.last (P.outLen sec))
        have hmul1 :
            Cslib.Circuits.Synthesis
              (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
              S6 {fun w ↦ xNeVal w * yZVal w} 1 :=
          Cslib.Circuits.Synthesis.full_binary_mem (· * ·)
            (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
              (Set.mem_union_right _ ⟨Fin.last Lin, rfl⟩))))
            (Set.mem_union_left _ (Set.mem_union_right _ ⟨Fin.last (P.outLen sec), rfl⟩))
        have hmul2 := hmul1.trans (Cslib.Circuits.Synthesis.full_binary_mem (· * ·)
          (Set.mem_union_right _ rfl)
          (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
        have htot := hd_syn.comp (hxD_syn.comp (hxNe_chain.comp (hy_syn.comp
          (hyZ_chain.comp (hbDot_syn.comp hmul2)))))
        -- Verify `(xNeVal w * yZVal w) * bDot w = F_final 0 w`!
        have hxNe_spec : ∀ (k : ℕ) (hk : k ≤ Lin) (w : Fin Ntot → ZMod 2),
            Cslib.Circuits.Synthesis.chainValue (0 : ZMod 2) opx gx k w =
              if ∀ i : Fin Lin, i.1 < k → xDiff i w = 0 then 0 else 1 := by
          intro k hk w
          induction k with
          | zero => simp [Cslib.Circuits.Synthesis.chainValue]
          | succ k ih =>
            have hk' : k < Lin := hk
            change opx k _ (gx k w) = _
            rw [ih (Nat.le_of_succ_le hk)]
            simp only [opx, gx, hk', ↓reduceDIte]
            by_cases h0 : xDiff ⟨k, hk'⟩ w = 0
            · rw [ite_eq_left h0]
              congr 1
              exact propext ⟨fun h i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h i)
                (fun heq ↦ (Fin.ext heq : i = ⟨k, hk'⟩) ▸ h0),
                fun h i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩
            · rw [ite_eq_right h0, ite_eq_right fun h ↦ h0 (h ⟨k, hk'⟩ (Nat.lt_succ_self k))]
        have hyZ_spec : ∀ (k : ℕ) (hk : k ≤ P.outLen sec) (w : Fin Ntot → ZMod 2),
            Cslib.Circuits.Synthesis.chainValue (1 : ZMod 2) opy gy k w =
              if ∀ r : Fin (P.outLen sec), r.1 < k → yFn r w = 0 then 1 else 0 := by
          intro k hk w
          induction k with
          | zero => simp [Cslib.Circuits.Synthesis.chainValue]
          | succ k ih =>
            have hk' : k < P.outLen sec := hk
            change opy k _ (gy k w) = _
            rw [ih (Nat.le_of_succ_le hk)]
            simp only [opy, gy, hk', ↓reduceDIte]
            by_cases h0 : yFn ⟨k, hk'⟩ w = 0
            · rw [ite_eq_left h0]
              congr 1
              exact propext ⟨fun h r hr ↦ (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (h r)
                (fun heq ↦ (Fin.ext heq : r = ⟨k, hk'⟩) ▸ h0),
                fun h r hr ↦ h r (Nat.lt_succ_of_lt hr)⟩
            · rw [ite_eq_right h0, ite_eq_right fun h ↦ h0 (h ⟨k, hk'⟩ (Nat.lt_succ_self k))]
        have hmul_out :
            P.outLen sec * (2 * P.m sec + 1) + P.outLen sec =
              P.outLen sec * (2 * P.m sec + 2) := by ring
        refine complexity_boolean_of_fullTwo_zmod2 (htot.mono Set.Subset.rfl ?_ (by omega))
        rintro _ ⟨o, rfl⟩
        refine Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_union_right _
          (Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_union_right _ ?_)))))
        rw [Set.mem_singleton_iff]
        funext w
        dsimp only [F_final, xNeVal, yZVal]
        rw [Fin.val_last, hxNe_spec Lin le_rfl w, Fin.val_last, hyZ_spec (P.outLen sec) le_rfl w]
        have hx_iff : (∀ i : Fin Lin, i.1 < Lin → xDiff i w = 0) ↔
            (fun i : Fin Lin ↦ w (Fin.castAdd _ (Fin.natAdd _ (finSumFinEquiv (Sum.inl i))))) =
            (fun i : Fin Lin ↦ w (Fin.castAdd _ (Fin.natAdd _ (finSumFinEquiv (Sum.inr i)))))
              := by
          refine ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (h i i.2), fun h i _ ↦ ?_⟩
          dsimp only [xDiff]
          exact sub_eq_zero.mpr (congrFun h i)
        have hy_iff : (∀ r : Fin (P.outLen sec), r.1 < P.outLen sec → yFn r w = 0) ↔
            (Matrix.of fun i j ↦ w (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd Lab
              (finProdFinEquiv (i, j)))))) *ᵥ (fun j ↦ dFn j w) = 0 := by
          refine ⟨fun h ↦ funext fun r ↦ h r r.2, fun h r _ ↦ congrFun h r⟩
        have hite1 :
            (if ∀ i : Fin Lin, i.1 < Lin → xDiff i w = 0 then (0 : ZMod 2) else 1) =
              if (fun i : Fin Lin ↦ w (Fin.castAdd _ (Fin.natAdd _ (finSumFinEquiv (Sum.inl i))))) =
                (fun i : Fin Lin ↦ w (Fin.castAdd _ (Fin.natAdd _ (finSumFinEquiv (Sum.inr i)))))
              then 0 else 1 :=
          if_congr hx_iff rfl rfl
        have hite2 :
            (if ∀ r : Fin (P.outLen sec), r.1 < P.outLen sec → yFn r w = 0 then (1 : ZMod 2)
              else 0) =
              if (Matrix.of fun i j ↦ w (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd Lab
                (finProdFinEquiv (i, j)))))) *ᵥ (fun j ↦ dFn j w) = 0
              then 1 else 0 :=
          if_congr hy_iff rfl rfl
        rw [hite1, hite2]
        have hcomb : ∀ (Q1 Q2 : Prop) [Decidable Q1] [Decidable Q2] (z : ZMod 2)
            [Decidable (¬ Q1 ∧ Q2 ∧ z = 1)],
            (if ¬ Q1 ∧ Q2 ∧ z = 1 then (1 : ZMod 2) else 0) =
              ((if Q1 then 0 else 1) * (if Q2 then 1 else 0)) * z := by
          intro Q1 Q2 _ _ z instD
          rw [Subsingleton.elim instD inferInstance]
          by_cases hq1 : Q1 <;> by_cases hq2 : Q2 <;>
            simp only [hq1, hq2, ↓reduceIte, not_true_eq_false, not_false_eq_true,
              false_and, true_and, zero_mul, one_mul, mul_zero]
          exact (by decide : ∀ u : ZMod 2, (if u = 1 then (1 : ZMod 2) else 0) = u) z
        exact hcomb _ _ (bDot w)
      -- Compose `stageD ∘ stageC ∘ stageB ∘ stageA`!
      have heq_comp :
          Cslib.Circuits.single (redWithH' sec H') =
            stageD ∘ stageC ∘ stageB ∘ stageA := by
        funext ab o
        fin_cases o
        dsimp +zetaDelta only [Cslib.Circuits.single, Function.comp_apply]
        simp only [Fin.append_left, Fin.append_right]
        set hk := matBitsEquiv (P.outLen sec) (P.m sec)
          (H' * ((lpnBitsEquiv (P.rDim sec) (P.m sec)).symm ab).1)
        have hx1 :
            (fun i : Fin Lin ↦
              Cslib.BitString.bitEquiv.symm
                ((pairVecBitsEquiv Lin Lin (A sec hk)) (finSumFinEquiv (Sum.inl i)))) =
            (A sec hk).1 := by
          ext i
          rw [pairVecBitsEquiv_apply, Equiv.symm_apply_apply]
          simp
        have hx2 :
            (fun i : Fin Lin ↦
              Cslib.BitString.bitEquiv.symm
                ((pairVecBitsEquiv Lin Lin (A sec hk)) (finSumFinEquiv (Sum.inr i)))) =
            (A sec hk).2 := by
          ext i
          rw [pairVecBitsEquiv_apply, Equiv.symm_apply_apply]
          simp
        have hx1b :
            (vecBitsEquiv Lin).symm (fun i : Fin Lin ↦
              (pairVecBitsEquiv Lin Lin (A sec hk)) (finSumFinEquiv (Sum.inl i))) =
            (A sec hk).1 := by
          ext i
          rw [vecBitsEquiv_symm_apply, pairVecBitsEquiv_apply, Equiv.symm_apply_apply]
          simp
        have hx2b :
            (vecBitsEquiv Lin).symm (fun i : Fin Lin ↦
              (pairVecBitsEquiv Lin Lin (A sec hk)) (finSumFinEquiv (Sum.inr i))) =
            (A sec hk).2 := by
          ext i
          rw [vecBitsEquiv_symm_apply, pairVecBitsEquiv_apply, Equiv.symm_apply_apply]
          simp
        have hhkMat :
            (Matrix.of fun i j ↦ Cslib.BitString.bitEquiv.symm (hk (finProdFinEquiv (i, j)))) =
              (matBitsEquiv (P.outLen sec) (P.m sec)).symm hk := by
          ext i j; simp
        have hbVec :
            (fun j : Fin (P.m sec) ↦
              Cslib.BitString.bitEquiv.symm (ab (finSumFinEquiv (Sum.inr j)))) =
            ((lpnBitsEquiv (P.rDim sec) (P.m sec)).symm ab).2 := by
          ext j; simp
        have hs1 :
            (fun j : Fin (P.m sec) ↦
              Cslib.BitString.bitEquiv.symm
                (vecBitsEquiv (P.m sec)
                  (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).1) j)) =
            sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).1 := by
          ext j; simp
        have hs2 :
            (fun j : Fin (P.m sec) ↦
              Cslib.BitString.bitEquiv.symm
                (vecBitsEquiv (P.m sec)
                  (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).2) j)) =
            sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).2 := by
          ext j; simp
        rw [hx1b, hx2b]
        rw [hx1, hx2, hs1, hs2, hhkMat, hbVec]
        have hbit : ∀ (b1 b2 b3 : Bool),
            ((b1 && b2) && b3) =
              Cslib.BitString.bitEquiv
                (if b1 = true ∧ b2 = true ∧ b3 = true then (1 : ZMod 2) else 0) := by decide
        rw [Bool.decide_and,
          if_congr (Iff.symm (and_congr decide_eq_true_iff
            (and_congr decide_eq_true_iff decide_eq_true_iff))) rfl rfl]
        exact hbit _ _ _
      rw [heq_comp]
      have hc1 := Cslib.Circuits.complexity_comp_le
        (I := Cslib.Circuits.Boolean.interpretation) (stageC ∘ stageB ∘ stageA) stageD
      have hc2 := Cslib.Circuits.complexity_comp_le
        (I := Cslib.Circuits.Boolean.interpretation) (stageB ∘ stageA) stageC
      have hc3 := Cslib.Circuits.complexity_comp_le
        (I := Cslib.Circuits.Boolean.interpretation) stageA stageB
      exact (hc1.trans (Nat.add_le_add (hc2.trans (Nat.add_le_add hc3 hstageC)) hstageD)).trans
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hstageA hstageB) le_rfl) le_rfl)
    -- Coin-fix `H'*` maximizing DSLPN advantage at each `sec`!
    let advH' (sec : ℕ)
        (H' : Matrix (Fin (P.outLen sec)) (Fin (P.rDim sec)) (ZMod 2)) : ℝ≥0 :=
      Cslib.Crypto.Game.advantage
        (((lpnSamplePMF (denseSparseMatrixDist (r := P.rDim sec) (P.M sec))
          (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
            (lpnBitsEquiv (P.rDim sec) (P.m sec))).map (redWithH' sec H'))
        (((lpnUniformPMF (denseSparseMatrixDist (r := P.rDim sec) (P.M sec))).map
          (lpnBitsEquiv (P.rDim sec) (P.m sec))).map (redWithH' sec H'))
    have hex_H' : ∀ sec, ∃ HStar : Matrix (Fin (P.outLen sec)) (Fin (P.rDim sec)) (ZMod 2),
        ∀ H', advH' sec H' ≤ advH' sec HStar := by
      intro sec
      obtain ⟨HStar, -, hmax⟩ := Finset.exists_max_image Finset.univ (advH' sec)
        Finset.univ_nonempty
      exact ⟨HStar, fun H' ↦ hmax H' (Finset.mem_univ _)⟩
    choose HStar hHStar using hex_H'
    let B_ds : (sec : ℕ) → (Fin (P.rDim sec * P.m sec + P.m sec) → Bool) → Bool :=
      fun sec ↦ redWithH' sec (HStar sec)
    have hB_adm :
        Cslib.PolynomiallyBounded (fun sec ↦
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
            (Cslib.Circuits.single (B_ds sec))) := by
      have hbound :
          Cslib.PolynomiallyBounded (fun sec ↦
            25 * ((P.outLen sec * P.m sec) * (2 * P.rDim sec + 2)) +
              Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
                (fun k ↦ pairVecBitsEquiv (P.t sec * P.sBlock sec) (P.t sec * P.sBlock sec)
                  (A sec k)) +
              2 * (P.m sec * (2 * P.sBlock sec + 2)) +
              25 * (6 * P.m sec + P.outLen sec * (2 * P.m sec + 2) +
                2 * (P.t sec * P.sBlock sec) + 10)) := by
        have h1 := (Cslib.PolynomiallyBounded.const 25).mul
          ((hout_poly.mul P.hm_poly).mul
            (((Cslib.PolynomiallyBounded.const 2).mul P.hr_poly).add
              (Cslib.PolynomiallyBounded.const 2)))
        have h3 := (Cslib.PolynomiallyBounded.const 2).mul
          (P.hm_poly.mul
            (((Cslib.PolynomiallyBounded.const 2).mul P.hs_poly).add
              (Cslib.PolynomiallyBounded.const 2)))
        have h4 := (Cslib.PolynomiallyBounded.const 25).mul
          (((((Cslib.PolynomiallyBounded.const 6).mul P.hm_poly).add
            (hout_poly.mul
              (((Cslib.PolynomiallyBounded.const 2).mul P.hm_poly).add
                (Cslib.PolynomiallyBounded.const 2)))).add
            ((Cslib.PolynomiallyBounded.const 2).mul (ht_poly.mul P.hs_poly))).add
            (Cslib.PolynomiallyBounded.const 10))
        exact ((h1.add hA_poly).add h3).add h4
      exact hbound.mono_of_le fun sec ↦ hred_size sec (HStar sec)
    have hneg_ds := hDSLPN B_ds hB_adm
    -- Now combine the three hybrid error bounds:
    -- Let `errGeom sec := (1 / 4 : ℝ≥0) ^ sec` (`Negligible` by `negligible_geometric`)!
    have herr_geom : Cslib.Crypto.Negligible (fun sec ↦ ((1 / 4 : ℝ≥0) ^ sec)) :=
      Cslib.Crypto.negligible_geometric (by norm_num)
    -- Total bound on `crhfCollisionProb`:
    -- `crhfCollisionProb ≤ 2 * errGeom + loss * (adv_ds + 2 * errGeom)` eventually!
    let boundNN (sec : ℕ) : ℝ≥0 :=
      2 * ((1 / 4 : ℝ≥0) ^ sec) +
        (loss sec : ℝ≥0) * (advH' sec (HStar sec) + 2 * ((1 / 4 : ℝ≥0) ^ sec))
    have hbound_neg : Cslib.Crypto.Negligible boundNN := by
      dsimp only [boundNN]
      exact (herr_geom.const_mul 2).add
        ((hneg_ds.add (herr_geom.const_mul 2)).polynomiallyBounded_mul hloss_poly)
    refine Cslib.Crypto.negligible_of_eventually_le hbound_neg ?_
    filter_upwards [Filter.eventually_ge_atTop N_sp, P.hε_pos, hloss_ev, P.hRank_gap, P.hGV_gap]
      with sec hsec_sp ⟨hε_pos, hε_lt4⟩ ⟨hloss1, hloss_bias⟩ hrank_gap hgv_gap
    rw [← NNReal.coe_le_coe]
    dsimp only [boundNN]
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow]
    -- Let `P_unifH := PMF.uniformOfFintype (Matrix (Fin outLen) (Fin nDim) (ZMod 2))`,
    -- `P_prodH := H' ← Unif; T ← Unif; return H' * T`.
    let P_unifH := PMF.uniformOfFintype (Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2))
    let P_H' := PMF.uniformOfFintype (Matrix (Fin (P.outLen sec)) (Fin (P.rDim sec)) (ZMod 2))
    let P_T := PMF.uniformOfFintype (Matrix (Fin (P.rDim sec)) (Fin (P.nDim sec)) (ZMod 2))
    let P_prodH := P_H'.bind fun H' ↦ P_T.map fun T ↦ H' * T
    have hdist_H : dist P_prodH P_unifH ≤ ((1 / 4 : ℝ≥0) ^ sec : ℝ) := by
      have hd := dist_uniform_matrix_mul_le (P.outLen sec) (P.rDim sec) (P.nDim sec)
      have hexp_le : (P.outLen sec : ℝ) - (P.rDim sec : ℝ) ≤ -2 * (sec : ℝ) := by
        have hcast : (P.outLen sec : ℝ) + 2 * (sec : ℝ) ≤ (P.rDim sec : ℝ) := by
          exact_mod_cast hrank_gap
        linarith
      have hrpow_eq : (2 : ℝ) ^ (-2 * (sec : ℝ)) = ((1 / 4 : ℝ≥0) ^ sec : ℝ) := by
        rw [show -2 * (sec : ℝ) = (-2 : ℝ) * (sec : ℕ) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        norm_num
      exact hd.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans_eq hrpow_eq)
    -- Define the 3 win events on `(H, M_mat)`:
    -- `win0 H M_mat := isColl0 sec (matBitsEquiv _ _ (H * M_mat))`
    -- `win1 H M_mat := decide ((A sec hk).1 ≠ (A sec hk).2 ∧ M_mat *ᵥ diffSpfy sec hk = 0)`
    let win0 (H : Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2))
        (M_mat : Matrix (Fin (P.nDim sec)) (Fin (P.m sec)) (ZMod 2)) : Bool :=
      isColl0 sec (matBitsEquiv (P.outLen sec) (P.m sec) (H * M_mat))
    let win1 (H : Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2))
        (M_mat : Matrix (Fin (P.nDim sec)) (Fin (P.m sec)) (ZMod 2)) : Bool :=
      let hk := matBitsEquiv (P.outLen sec) (P.m sec) (H * M_mat)
      decide ((A sec hk).1 ≠ (A sec hk).2 ∧ M_mat *ᵥ diffSpfy sec hk = 0)
    -- Note `win1 H M_mat = true → win0 H M_mat = true` (`H * M_mat *ᵥ d = H *ᵥ (M_mat *ᵥ d) = 0`)!
    have hwin1_imp_win0 : ∀ H M_mat, win1 H M_mat = true → win0 H M_mat = true := by
      intro H M_mat hw1
      simp only [win1, decide_eq_true_eq] at hw1
      simp only [win0, isColl0, Equiv.symm_apply_apply, decide_eq_true_eq]
      exact ⟨hw1.1, by rw [← Matrix.mulVec_mulVec, hw1.2, Matrix.mulVec_zero]⟩
    -- Step A (`Hyb_0 ↔ Hyb_1` under `P_unifH`):
    -- If `win0 H M_mat = true` and `win1 H M_mat = false` with `M_mat ∈ (P.M sec).support`,
    -- then `y := M_mat *ᵥ diffSpfy ≠ 0`, `hammingNorm y ≤ 2 * k * t`, and `H *ᵥ y = 0`!
    let badGV (H : Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2)) : Prop :=
      ∃ y ∈ (hammingBallLe (P.nDim sec) (2 * P.k * P.t sec)).erase 0, H *ᵥ y = 0
    have hbadGV_prob : (P_unifH.toOuterMeasure {H | badGV H}).toReal ≤
        ((1 / 4 : ℝ≥0) ^ sec : ℝ) := by
      let B_set := (hammingBallLe (P.nDim sec) (2 * P.k * P.t sec)).erase 0
      have hsub : {H | badGV H} ⊆ ⋃ y ∈ B_set, {H | H *ᵥ y = 0} := by
        rintro H ⟨y, hy, hHy⟩
        exact Set.mem_iUnion₂.mpr ⟨y, hy, hHy⟩
      have hunion := (measure_mono (μ := P_unifH.toOuterMeasure) hsub).trans
        (measure_biUnion_finset_le B_set _)
      have hfin : (∑ y ∈ B_set, P_unifH.toOuterMeasure {H | H *ᵥ y = 0}) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ ↦
          ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)
      have htoR :
          (P_unifH.toOuterMeasure {H | badGV H}).toReal ≤
            ∑ y ∈ B_set, (P_unifH.toOuterMeasure {H | H *ᵥ y = 0}).toReal :=
        (ENNReal.toReal_mono hfin hunion).trans_eq
          (ENNReal.toReal_sum fun _ _ ↦
            ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))
      -- Each `y ≠ 0` has `(P_unifH.toOuterMeasure {H | H *ᵥ y = 0}).toReal = 2 ^ (-outLen)`!
      have heach : ∀ y ∈ B_set,
          (P_unifH.toOuterMeasure {H | H *ᵥ y = 0}).toReal =
            (2 : ℝ) ^ (-(P.outLen sec : ℝ)) := by
        intro y hy
        classical
        have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (P.nDim sec), y j₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hy0 (funext hall)
        let L : Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2) →ₗ[ZMod 2]
            (Fin (P.outLen sec) → ZMod 2) :=
          { toFun := fun H ↦ H *ᵥ y
            map_add' := fun H₁ H₂ ↦ Matrix.add_mulVec H₁ H₂ y
            map_smul' := fun c H ↦ by
              ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
        let _ := Fintype.ofFinite (LinearMap.ker L)
        have hsurj : Function.Surjective L := by
          intro v
          refine ⟨Matrix.of fun i j ↦ if j = j₀ then v i / y j₀ else 0, ?_⟩
          ext i
          simp [L, Matrix.mulVec, dotProduct, div_mul_cancel₀ _ hj₀]
        have htot :
            Fintype.card (Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2)) =
              2 ^ (P.outLen sec) * Fintype.card (LinearMap.ker L) := by
          have hdim := LinearMap.finrank_range_add_finrank_ker L
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at hdim
          rw [Module.card_eq_pow_finrank (K := ZMod 2)
              (V := Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2)),
            Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L), ZMod.card,
            ← pow_add, hdim]
        have hfib :
            (Finset.univ.filter
              fun H : Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2) ↦
                H *ᵥ y = 0).card = Fintype.card (LinearMap.ker L) := by
          let eKer : {H // H ∈ Finset.univ.filter fun H ↦ H *ᵥ y = 0} ≃ LinearMap.ker L :=
            { toFun := fun ⟨H, hH⟩ ↦ ⟨H, LinearMap.mem_ker.mpr (Finset.mem_filter.mp hH).2⟩
              invFun := fun ⟨H, hH⟩ ↦ ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          exact (Fintype.card_coe _).symm.trans (Fintype.card_congr eKer)
        rw [PMF.toOuterMeasure_apply_fintype]
        simp only [P_unifH, PMF.uniformOfFintype_apply, Set.indicator_apply, Set.mem_ofPred,
          ← Finset.sum_filter]
        rw [Finset.sum_const, hfib, nsmul_eq_mul, htot,
          ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker L) : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        field_simp [hker_pos.ne']
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul] at htoR
      have hB_le :
          (B_set.card : ℝ) ≤ (hammingBallLe (P.nDim sec) (2 * P.k * P.t sec)).card := by
        exact_mod_cast Finset.card_erase_le
      have hrpow_eq : (2 : ℝ) ^ (-2 * (sec : ℝ)) = ((1 / 4 : ℝ≥0) ^ sec : ℝ) := by
        rw [show -2 * (sec : ℝ) = (-2 : ℝ) * (sec : ℕ) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        norm_num
      calc
        (P_unifH.toOuterMeasure {H | badGV H}).toReal
            ≤ (B_set.card : ℝ) * (2 : ℝ) ^ (-(P.outLen sec : ℝ)) := htoR
        _ ≤ ((hammingBallLe (P.nDim sec) (2 * P.k * P.t sec)).card : ℝ) *
              (2 : ℝ) ^ (-(P.outLen sec : ℝ)) :=
            mul_le_mul_of_nonneg_right hB_le (by positivity)
        _ ≤ (2 : ℝ) ^ (-2 * (sec : ℝ)) := hgv_gap
        _ = ((1 / 4 : ℝ≥0) ^ sec : ℝ) := hrpow_eq
    -- Bound probabilities of `win0` and `win1` across `P_unifH` and `P_prodH`!
    let p0_unif : ℝ :=
      (((P_unifH.bind fun H ↦ (P.M sec).map fun M_mat ↦ win0 H M_mat)) true).toReal
    let p1_unif : ℝ :=
      (((P_unifH.bind fun H ↦ (P.M sec).map fun M_mat ↦ win1 H M_mat)) true).toReal
    let p0_prod : ℝ :=
      (((P_prodH.bind fun H ↦ (P.M sec).map fun M_mat ↦ win0 H M_mat)) true).toReal
    let p1_prod : ℝ :=
      (((P_prodH.bind fun H ↦ (P.M sec).map fun M_mat ↦ win1 H M_mat)) true).toReal
    -- Notice the collision probability equals `p0_unif`!
    have hcrhf_eq :
        ((Cslib.Crypto.Game.succProbability
          (((PMF.uniformOfFintype (Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2))).bind
            fun H ↦ (P.M sec).map fun M_mat ↦ matBitsEquiv (P.outLen sec) (P.m sec) (H * M_mat)).map
              fun k ↦
                let p := A sec k
                decide (p.1 ≠ p.2 ∧
                  (matBitsEquiv (P.outLen sec) (P.m sec)).symm k *ᵥ
                    sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) p.1 =
                  (matBitsEquiv (P.outLen sec) (P.m sec)).symm k *ᵥ
                    sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) p.2)) : ℝ≥0) : ℝ) =
        p0_unif := by
      rw [Cslib.Crypto.Game.coe_succProbability]
      dsimp +zetaDelta only []
      congr 2
      rw [PMF.map_bind]
      congr 1; funext H
      rw [PMF.map_comp]
      congr 1; funext M_mat
      simp only [Function.comp_apply, Matrix.mulVec_sub, sub_eq_zero]
    -- `p0_unif - p1_unif ≤ (P_unifH.toOuterMeasure {H | badGV H}).toReal ≤ (1 / 4) ^ sec`!
    have hp01_unif : p0_unif - p1_unif ≤ ((1 / 4 : ℝ≥0) ^ sec : ℝ) := by
      -- Swap `P_unifH` and `P.M sec`: for every `M_mat ∈ (P.M sec).support` and every `H`,
      -- `win0 H M_mat = true ∧ win1 H M_mat = false → badGV H`!
      have himp_bad : ∀ M_mat ∈ (P.M sec).support, ∀ H,
          win0 H M_mat = true → win1 H M_mat = false → badGV H := by
        intro M_mat hM_supp H hw0 hw1
        have hsp := hM_sparse sec hsec_sp M_mat hM_supp
        set hk := matBitsEquiv (P.outLen sec) (P.m sec) (H * M_mat)
        simp only [win0, isColl0, Equiv.symm_apply_apply, decide_eq_true_eq] at hw0
        simp only [win1, decide_eq_false_iff_not, not_and] at hw1
        have hy_ne : M_mat *ᵥ diffSpfy sec hk ≠ 0 := hw1 hw0.1
        have hHy : H *ᵥ (M_mat *ᵥ diffSpfy sec hk) = 0 := by
          rw [Matrix.mulVec_mulVec]
          exact hw0.2
        have hnorm_d : hammingNorm (diffSpfy sec hk) ≤ 2 * P.t sec := by
          dsimp only [diffSpfy]
          have htri := hammingDist_triangle
            (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).1) 0
            (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).2)
          rw [hammingDist_zero_right, hammingDist_zero_left,
            hammingNorm_sparsifyInto (P.hw sec) (A sec hk).1,
            hammingNorm_sparsifyInto (P.hw sec) (A sec hk).2,
            hammingDist_eq_hammingNorm] at htri
          have hchar_z2 : ∀ x y : ZMod 2, -x + y = x - y := by decide
          have hchar :
              -sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).1 +
                sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).2 =
              sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).1 -
                sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).2 :=
            funext fun idx ↦ hchar_z2 _ _
          rw [hchar] at htri
          omega
        have hnorm_y : hammingNorm (M_mat *ᵥ diffSpfy sec hk) ≤ 2 * P.k * P.t sec := by
          calc
            hammingNorm (M_mat *ᵥ diffSpfy sec hk)
                ≤ P.k * hammingNorm (diffSpfy sec hk) := hsp.hammingNorm_mulVec_le _
            _ ≤ P.k * (2 * P.t sec) := Nat.mul_le_mul_left _ hnorm_d
            _ = 2 * P.k * P.t sec := by ring
        exact ⟨M_mat *ᵥ diffSpfy sec hk,
          Finset.mem_erase.mpr ⟨hy_ne, mem_hammingBallLe.mpr hnorm_y⟩, hHy⟩
      -- Bound `p0_unif ≤ p1_unif + (P_unifH.toOuterMeasure {H | badGV H}).toReal`
      have hle_enn :
          (P_unifH.bind fun H ↦ (P.M sec).map fun M_mat ↦ win0 H M_mat) true ≤
            (P_unifH.bind fun H ↦ (P.M sec).map fun M_mat ↦ win1 H M_mat) true +
              P_unifH.toOuterMeasure {H | badGV H} := by
        classical
        have hbad_pmf :
            P_unifH.toOuterMeasure {H | badGV H} =
              (P_unifH.bind fun H ↦ (P.M sec).map fun _ ↦ decide (badGV H)) true := by
          simp_rw [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const]
          rw [PMF.bind_apply, PMF.toOuterMeasure_apply_fintype, tsum_fintype]
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          by_cases hH : badGV H <;> simp [hH]
        rw [hbad_pmf, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply,
          tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun H _ ↦ ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, tsum_fintype,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun M_mat _ ↦ ?_
        by_cases hsupp : M_mat ∈ (P.M sec).support
        · by_cases hw0 : win0 H M_mat = true
          · by_cases hw1 : win1 H M_mat = true
            · simp [hw0, hw1]
            · have hw1f : win1 H M_mat = false := Bool.eq_false_iff.mpr hw1
              have hbad := himp_bad M_mat hsupp H hw0 hw1f
              classical
              simp [hw0, hw1f, hbad]
          · simp [hw0]
        · have hz : P.M sec M_mat = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsupp
          simp [hz]
      have htoR := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
          ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)⟩) hle_enn
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))] at htoR
      linarith
    -- Step B (`P_unifH ↔ P_prodH` for both `win0` and `win1`):
    -- For ANY `f : Matrix → PMF Bool`, `|((P_prodH.bind f) true).toReal - ((P_unifH.bind f)
    -- true).toReal| ≤ dist P_prodH P_unifH`!
    have hbind_dist : ∀ f : Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2) → PMF Bool,
        |((P_prodH.bind f) true).toReal - ((P_unifH.bind f) true).toReal| ≤
          ((1 / 4 : ℝ≥0) ^ sec : ℝ) := by
      intro f
      have hd1 : dist (P_prodH.bind f) (P_unifH.bind f) ≤ dist P_prodH P_unifH := by
        -- `P.bind f = ((P.bind fun H ↦ (f H).map (H, ·))).map Prod.snd`!
        have hrew : ∀ Q : PMF (Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2)),
            Q.bind f = (Q.bind fun H ↦ (f H).map (H, ·)).map Prod.snd := by
          intro Q
          rw [PMF.map_bind]
          congr 1; funext H
          rw [PMF.map_comp]
          exact (PMF.map_id (f H)).symm
        rw [hrew P_prodH, hrew P_unifH]
        refine (Cslib.Probability.PMF.dist_map_le _ _ Prod.snd).trans ?_
        -- `dist` of `(Q.bind fun H ↦ (f H).map (H, ·))` for two `Q`s with the SAME `f` equals `dist
        -- P_prodH P_unifH`!
        rw [Cslib.Probability.PMF.dist_eq, Cslib.Probability.PMF.dist_eq, Fintype.sum_prod_type]
        have hpair : ∀ (Q : PMF (Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2))) H b,
            ((Q.bind fun H' ↦ (f H').map (H', ·)) (H, b)).toReal =
              (Q H).toReal * (f H b).toReal := by
          intro Q H b
          rw [Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
        simp_rw [hpair, ← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
          ← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal, mul_one]
        exact le_rfl
      let p := P_prodH.bind f
      let q := P_unifH.bind f
      have hp : (p true).toReal + (p false).toReal = 1 := by
        have h1 := congrArg ENNReal.toReal p.tsum_coe
        rwa [tsum_fintype, Fintype.sum_bool,
          ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at h1
      have hq : (q true).toReal + (q false).toReal = 1 := by
        have h1 := congrArg ENNReal.toReal q.tsum_coe
        rwa [tsum_fintype, Fintype.sum_bool,
          ENNReal.toReal_add (q.apply_ne_top _) (q.apply_ne_top _), ENNReal.toReal_one] at h1
      have hbool : |(p true).toReal - (q true).toReal| ≤ dist p q := by
        rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_bool]
        have heq : |(p false).toReal - (q false).toReal| = |(p true).toReal - (q true).toReal| := by
          rw [show (p false).toReal - (q false).toReal = -((p true).toReal - (q true).toReal) by
            linarith, abs_neg]
        linarith
      exact (hbool.trans hd1).trans hdist_H
    have hp0_diff := abs_le.mp (hbind_dist (fun H ↦ (P.M sec).map fun M_mat ↦ win0 H M_mat))
    have hp1_diff := abs_le.mp (hbind_dist (fun H ↦ (P.M sec).map fun M_mat ↦ win1 H M_mat))
    have hp01_prod : p0_prod - p1_prod ≤ 3 * ((1 / 4 : ℝ≥0) ^ sec : ℝ) := by
      dsimp only [p0_prod, p1_prod, p0_unif, p1_unif] at hp0_diff hp1_diff hp01_unif ⊢
      linarith
    -- Let's prove the two formulas for `acc_unif` and `acc_real`!
    let acc_real : ℝ :=
      (((P_H'.bind fun H' ↦
        ((lpnSamplePMF (denseSparseMatrixDist (r := P.rDim sec) (P.M sec))
          (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
            (lpnBitsEquiv (P.rDim sec) (P.m sec))).map (redWithH' sec H'))) true).toReal
    let acc_unif : ℝ :=
      (((P_H'.bind fun H' ↦
        ((lpnUniformPMF (denseSparseMatrixDist (r := P.rDim sec) (P.M sec))).map
          (lpnBitsEquiv (P.rDim sec) (P.m sec))).map (redWithH' sec H'))) true).toReal
    have hadv_ge : |acc_real - acc_unif| ≤ (advH' sec (HStar sec) : ℝ) := by
      have hle_nn := Cslib.Crypto.Game.advantage_bind_le_nnreal P_H'
        (fun H' ↦ ((lpnSamplePMF (denseSparseMatrixDist (r := P.rDim sec) (P.M sec))
          (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
            (lpnBitsEquiv (P.rDim sec) (P.m sec))).map (redWithH' sec H'))
        (fun H' ↦ ((lpnUniformPMF (denseSparseMatrixDist (r := P.rDim sec) (P.M sec))).map
          (lpnBitsEquiv (P.rDim sec) (P.m sec))).map (redWithH' sec H'))
        (hHStar sec)
      have hcoe := NNReal.coe_le_coe.mpr hle_nn
      rwa [Cslib.Crypto.Game.coe_advantage, Cslib.Crypto.Game.coe_succProbability,
        Cslib.Crypto.Game.coe_succProbability] at hcoe
    -- Helper: for any `d : Fin m → ZMod 2` with `d ≠ 0`, `Pr_{u ← Unif}[dotProduct u d = 1] = 1 /
    -- 2`!
    have hunif_dot_half : ∀ d : Fin (P.m sec) → ZMod 2, d ≠ 0 →
        (((PMF.uniformOfFintype (Fin (P.m sec) → ZMod 2)).map
          fun u ↦ decide (dotProduct u d = 1)) true).toReal = 1 / 2 := by
      intro d hd0
      -- `Ber(1/2)` IS `uniformOfFintype (Fin m → ZMod 2)`!
      have hunif_eq_ber :
          PMF.uniformOfFintype (Fin (P.m sec) → ZMod 2) =
            vecBernoulliPMF (ZMod 2) (Fin (P.m sec)) (1 / 2) (by norm_num) (by norm_num) := by
        ext u
        rw [PMF.uniformOfFintype_apply, vecBernoulliPMF_apply]
        have heach : ∀ x : ZMod 2,
            fieldBernoulliPMF (ZMod 2) (1 / 2) (by norm_num) (by norm_num) x = (2 : ℝ≥0∞)⁻¹ := by
          intro x
          rw [fieldBernoulliPMF_apply]
          rcases zmod2_eq_zero_or_one x with rfl | rfl
          · rw [fieldBernoulliWeight_zero, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
              ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
          · have h1 : (1 : ZMod 2) ≠ 0 := by decide
            rw [fieldBernoulliWeight_of_ne_zero _ _ h1]
            have hc : (Fintype.card (ZMod 2) : ℝ) = 2 := by norm_num
            rw [hc, show (1 / 2 : ℝ) / (2 - 1) = 2⁻¹ by norm_num,
              ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
          ENNReal.inv_pow]
      have hcomm : ∀ u : Fin (P.m sec) → ZMod 2, dotProduct u d = dotProduct d u :=
        fun u ↦ dotProduct_comm u d
      simp_rw [hunif_eq_ber, hcomm]
      rw [pilingUp_dotProduct_eq_one d (by norm_num) (by norm_num)]
      have hnorm_pos : 1 ≤ hammingNorm d := by
        by_contra h0
        have hz : hammingNorm d = 0 := by omega
        exact hd0 (hammingNorm_eq_zero.mp hz)
      have hzero_pow : (1 - 2 * (1 / 2 : ℝ)) ^ hammingNorm d = 0 := by
        rw [show (1 - 2 * (1 / 2 : ℝ)) = 0 by ring, zero_pow (by omega)]
      rw [hzero_pow]
      norm_num
    -- Evaluate `acc_unif = (1 / 2) * p0_prod`!
    have hacc_unif : acc_unif = (1 / 2 : ℝ) * p0_prod := by
      -- Unfold both `acc_unif` and `p0_prod` as finite expectations over `(H', T, M_mat)`!
      have hrew_game :
          (P_H'.bind fun H' ↦
            ((lpnUniformPMF (denseSparseMatrixDist (r := P.rDim sec) (P.M sec))).map
              (lpnBitsEquiv (P.rDim sec) (P.m sec))).map (redWithH' sec H')) =
          P_prodH.bind fun H ↦ (P.M sec).bind fun M_mat ↦
            (PMF.uniformOfFintype (Fin (P.m sec) → ZMod 2)).map fun u ↦
              let hk := matBitsEquiv (P.outLen sec) (P.m sec) (H * M_mat)
              win0 H M_mat && decide (dotProduct u (diffSpfy sec hk) = 1) := by
        dsimp +zetaDelta only []
        simp only [lpnUniformPMF_eq, denseSparseMatrixDist_eq, PMF.bind_bind, PMF.map_bind,
          PMF.bind_map, PMF.map_comp, Function.comp_def, Equiv.symm_apply_apply, Matrix.mul_assoc]
      dsimp only [acc_unif, p0_prod]
      rw [hrew_game]
      -- Compute `true` probability of each `(H, M_mat)` inner `PMF.map`!
      have hinner : ∀ H M_mat,
          ((((PMF.uniformOfFintype (Fin (P.m sec) → ZMod 2)).map fun u ↦
            let hk := matBitsEquiv (P.outLen sec) (P.m sec) (H * M_mat)
            win0 H M_mat && decide (dotProduct u (diffSpfy sec hk) = 1)) true).toReal) =
          (1 / 2 : ℝ) * (if win0 H M_mat = true then 1 else 0) := by
        intro H M_mat
        set hk := matBitsEquiv (P.outLen sec) (P.m sec) (H * M_mat)
        by_cases hw0 : win0 H M_mat = true
        · simp only [hw0, Bool.true_and, ↓reduceIte, mul_one]
          have hne_pair : (A sec hk).1 ≠ (A sec hk).2 := by
            simp only [win0, isColl0, decide_eq_true_eq] at hw0
            exact hw0.1
          have hd_ne : diffSpfy sec hk ≠ 0 := by
            intro h0
            exact hne_pair (sparsifyInto_injective (P.hw sec) (sub_eq_zero.mp h0))
          exact hunif_dot_half (diffSpfy sec hk) hd_ne
        · have hw0f : win0 H M_mat = false := Bool.eq_false_iff.mpr hw0
          simp [hw0f]
      rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)),
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_assoc,
        mul_comm (1 / 2 : ℝ) (P_prodH H).toReal, mul_assoc]
      congr 1
      rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _)),
        ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun M_mat _ ↦ ?_
      rw [ENNReal.toReal_mul, hinner H M_mat]
      cases win0 H M_mat <;> simp [mul_comm]
    -- Upper-bound `acc_real ≤ (1 / 2 - 2^{-8 ε t - 1}) * p1_prod + (p0_prod - p1_prod)`!
    set biasGap : ℝ := (2 : ℝ) ^ (-8 * P.ε sec * (P.t sec : ℝ) - 1)
    have hbiasGap_pos : 0 < biasGap := by positivity
    have hacc_real : acc_real ≤ (1 / 2 - biasGap) * p1_prod + (p0_prod - p1_prod) := by
      have hgame_eq :
          (P_H'.bind fun H' ↦
            ((lpnSamplePMF (denseSparseMatrixDist (r := P.rDim sec) (P.M sec))
              (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
                (lpnBitsEquiv (P.rDim sec) (P.m sec))).map (redWithH' sec H')) =
          P_H'.bind fun H' ↦ P_T.bind fun T ↦ (P.M sec).bind fun M_mat ↦
            (PMF.uniformOfFintype (Fin (P.rDim sec) → ZMod 2)).bind fun s ↦
              (vecBernoulliPMF (ZMod 2) (Fin (P.m sec)) (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
                fun e ↦
                  let hk := matBitsEquiv (P.outLen sec) (P.m sec) (H' * (T * M_mat))
                  win0 (H' * T) M_mat &&
                    decide (dotProduct (s ᵥ* (T * M_mat) + e) (diffSpfy sec hk) = 1) := by
        dsimp +zetaDelta only []
        simp only [lpnSamplePMF_eq, denseSparseMatrixDist_eq, PMF.bind_bind, PMF.map_bind,
          PMF.bind_map, PMF.map_comp, Function.comp_def, Equiv.symm_apply_apply, Matrix.mul_assoc]
      -- Pointwise bound for each `(H', T, M_mat)`:
      have hinner_real : ∀ H' T M_mat,
          ((((PMF.uniformOfFintype (Fin (P.rDim sec) → ZMod 2)).bind fun s ↦
            (vecBernoulliPMF (ZMod 2) (Fin (P.m sec)) (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
              fun e ↦
                let hk := matBitsEquiv (P.outLen sec) (P.m sec) (H' * (T * M_mat))
                win0 (H' * T) M_mat &&
                  decide (dotProduct (s ᵥ* (T * M_mat) + e) (diffSpfy sec hk) = 1)) true).toReal) ≤
          (1 / 2 - biasGap) * (if win1 (H' * T) M_mat = true then 1 else 0) +
            ((if win0 (H' * T) M_mat = true then 1 else 0) -
              (if win1 (H' * T) M_mat = true then 1 else 0)) := by
        intro H' T M_mat
        set H := H' * T
        have hmul_assoc : H' * (T * M_mat) = H * M_mat := (Matrix.mul_assoc H' T M_mat).symm
        rw [hmul_assoc]
        set hk := matBitsEquiv (P.outLen sec) (P.m sec) (H * M_mat)
        by_cases hw1 : win1 H M_mat = true
        · have hw0 : win0 H M_mat = true := hwin1_imp_win0 H M_mat hw1
          simp only [hw0, hw1, Bool.true_and, ↓reduceIte, mul_one, sub_self, add_zero]
          -- On `win1`, `M_mat *ᵥ diffSpfy = 0`, so `(s ᵥ* (T * M_mat)) ⬝ᵥ diffSpfy = 0`!
          have hMd0 : M_mat *ᵥ diffSpfy sec hk = 0 := by
            simp only [win1, decide_eq_true_eq] at hw1
            exact hw1.2
          have hs_cancel : ∀ (s : Fin (P.rDim sec) → ZMod 2) (e : Fin (P.m sec) → ZMod 2),
              dotProduct (s ᵥ* (T * M_mat) + e) (diffSpfy sec hk) =
                dotProduct (diffSpfy sec hk) e := by
            intro s e
            rw [add_dotProduct, vecMul_dotProduct_eq, ← Matrix.mulVec_mulVec, hMd0,
              Matrix.mulVec_zero, dotProduct_zero, zero_add, dotProduct_comm]
          simp_rw [hs_cancel, PMF.bind_const]
          rw [pilingUp_dotProduct_eq_one (diffSpfy sec hk) (P.hε0 sec) (P.hε1 sec)]
          -- Bound `(1 - (1 - 2ε)^w) / 2 ≤ (1 - (1 - 2ε)^{2t}) / 2 ≤ 1 / 2 - biasGap`!
          have hw_le_2t : hammingNorm (diffSpfy sec hk) ≤ 2 * P.t sec := by
            dsimp only [diffSpfy]
            have htri := hammingDist_triangle
              (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).1) 0
              (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).2)
            rw [hammingDist_zero_right, hammingDist_zero_left,
              hammingNorm_sparsifyInto (P.hw sec) (A sec hk).1,
              hammingNorm_sparsifyInto (P.hw sec) (A sec hk).2,
              hammingDist_eq_hammingNorm] at htri
            have hchar_z2 : ∀ x y : ZMod 2, -x + y = x - y := by decide
            have hchar :
                -sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).1 +
                  sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).2 =
                sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).1 -
                  sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) (A sec hk).2 :=
              funext fun idx ↦ hchar_z2 _ _
            rw [hchar] at htri
            omega
          have hw_ge1 : 1 ≤ hammingNorm (diffSpfy sec hk) := by
            have hne_pair : (A sec hk).1 ≠ (A sec hk).2 := by
              simp only [win1, decide_eq_true_eq] at hw1
              exact hw1.1
            have hd_ne : diffSpfy sec hk ≠ 0 :=
              fun h0 ↦ hne_pair (sparsifyInto_injective (P.hw sec) (sub_eq_zero.mp h0))
            by_contra h0
            exact hd_ne (hammingNorm_eq_zero.mp (by omega))
          have h2t_ge1 : 1 ≤ 2 * P.t sec := hw_ge1.trans hw_le_2t
          have hbase0 : 0 ≤ 1 - 2 * P.ε sec := by linarith
          have hbase1 : 1 - 2 * P.ε sec ≤ 1 := by linarith
          have hpow_ge : (1 - 2 * P.ε sec) ^ (2 * P.t sec) ≤
              (1 - 2 * P.ε sec) ^ hammingNorm (diffSpfy sec hk) :=
            pow_le_pow_of_le_one hbase0 hbase1 hw_le_2t
          have hpile_2t := pilingUp_lt_half_sub_rpow h2t_ge1 hε_pos hε_lt4
          have hexp_eq :
              -4 * P.ε sec * ((2 * P.t sec : ℕ) : ℝ) - 1 =
                -8 * P.ε sec * (P.t sec : ℝ) - 1 := by
            push_cast; ring
          rw [hexp_eq] at hpile_2t
          dsimp only [biasGap]
          linarith
        · have hw1f : win1 H M_mat = false := Bool.eq_false_iff.mpr hw1
          by_cases hw0 : win0 H M_mat = true
          · simp only [hw0, hw1f, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero, zero_add]
            exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _) |>.trans_eq
              ENNReal.toReal_one
          · have hw0f : win0 H M_mat = false := Bool.eq_false_iff.mpr hw0
            simp [hw0f, hw1f, PMF.bind_const]
      -- Average `hinner_real` over `(H', T, M_mat)`!
      dsimp only [acc_real]
      rw [hgame_eq]
      -- Helper for expectation of indicator `win` under `P_H' → P_T → P.M`:
      have hexp_ind : ∀ win : Matrix (Fin (P.outLen sec)) (Fin (P.nDim sec)) (ZMod 2) →
          Matrix (Fin (P.nDim sec)) (Fin (P.m sec)) (ZMod 2) → Bool,
          (((P_prodH.bind fun H ↦ (P.M sec).map fun M_mat ↦ win H M_mat) true).toReal) =
            ∑ H', (P_H' H').toReal * ∑ T, (P_T T).toReal * ∑ M_mat, (P.M sec M_mat).toReal *
              (if win (H' * T) M_mat = true then 1 else 0) := by
        intro win
        have hprod_bind :
            (P_prodH.bind fun H ↦ (P.M sec).map fun M_mat ↦ win H M_mat) =
              P_H'.bind fun H' ↦ P_T.bind fun T ↦ (P.M sec).map fun M_mat ↦ win (H' * T) M_mat := by
          dsimp only [P_prodH]
          simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
        rw [hprod_bind, PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        refine Finset.sum_congr rfl fun H' _ ↦ ?_
        rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        congr 1
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
        congr 1
        refine Finset.sum_congr rfl fun M_mat _ ↦ ?_
        cases win (H' * T) M_mat <;> simp
      have hlhs_exp :
          (((P_H'.bind fun H' ↦ P_T.bind fun T ↦ (P.M sec).bind fun M_mat ↦
            (PMF.uniformOfFintype (Fin (P.rDim sec) → ZMod 2)).bind fun s ↦
              (vecBernoulliPMF (ZMod 2) (Fin (P.m sec)) (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
                fun e ↦
                  let hk := matBitsEquiv (P.outLen sec) (P.m sec) (H' * (T * M_mat))
                  win0 (H' * T) M_mat &&
                    decide (dotProduct (s ᵥ* (T * M_mat) + e) (diffSpfy sec hk) =
                      1)) true).toReal) =
          ∑ H', (P_H' H').toReal * ∑ T, (P_T T).toReal * ∑ M_mat, (P.M sec M_mat).toReal *
            ((((PMF.uniformOfFintype (Fin (P.rDim sec) → ZMod 2)).bind fun s ↦
              (vecBernoulliPMF (ZMod 2) (Fin (P.m sec)) (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
                fun e ↦
                  let hk := matBitsEquiv (P.outLen sec) (P.m sec) (H' * (T * M_mat))
                  win0 (H' * T) M_mat &&
                    decide (dotProduct (s ᵥ* (T * M_mat) + e) (diffSpfy sec hk) =
                      1)) true).toReal) := by
        rw [PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        refine Finset.sum_congr rfl fun H' _ ↦ ?_
        rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        congr 1
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        congr 1
        refine Finset.sum_congr rfl fun M_mat _ ↦ ?_
        rw [ENNReal.toReal_mul]
      rw [hlhs_exp]
      have hsum_le :
          (∑ H', (P_H' H').toReal * ∑ T, (P_T T).toReal * ∑ M_mat, (P.M sec M_mat).toReal *
            ((((PMF.uniformOfFintype (Fin (P.rDim sec) → ZMod 2)).bind fun s ↦
              (vecBernoulliPMF (ZMod 2) (Fin (P.m sec)) (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
                fun e ↦
                  let hk := matBitsEquiv (P.outLen sec) (P.m sec) (H' * (T * M_mat))
                  win0 (H' * T) M_mat &&
                    decide (dotProduct (s ᵥ* (T * M_mat) + e) (diffSpfy sec hk) =
                      1)) true).toReal)) ≤
          ∑ H', (P_H' H').toReal * ∑ T, (P_T T).toReal * ∑ M_mat, (P.M sec M_mat).toReal *
            ((1 / 2 - biasGap) * (if win1 (H' * T) M_mat = true then 1 else 0) +
              ((if win0 (H' * T) M_mat = true then 1 else 0) -
                (if win1 (H' * T) M_mat = true then 1 else 0))) := by
        refine Finset.sum_le_sum fun H' _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun M_mat _ ↦ mul_le_mul_of_nonneg_left
              (hinner_real H' T M_mat) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
      refine hsum_le.trans_eq ?_
      dsimp only [p0_prod, p1_prod]
      rw [hexp_ind win0, hexp_ind win1]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, mul_left_comm _ (1 / 2 - biasGap)]
    -- Final linear arithmetic combining `hadv_ge`, `hacc_unif`, `hacc_real`, `hp01_prod`,
    -- `hloss_bias`!
    have hgap_ineq :
        biasGap * p1_prod ≤ (advH' sec (HStar sec) : ℝ) + (1 / 2 : ℝ) * (p0_prod - p1_prod) := by
      have h1 : acc_unif - acc_real ≤ |acc_real - acc_unif| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
    have hp1_nonneg : 0 ≤ p1_prod := ENNReal.toReal_nonneg
    have hp1_le :
        p1_prod ≤ (loss sec : ℝ) * ((advH' sec (HStar sec) : ℝ) +
          2 * ((1 / 4 : ℝ≥0) ^ sec : ℝ)) := by
      calc
        p1_prod
            ≤ ((loss sec : ℝ) * biasGap) * p1_prod := by nlinarith
        _ = (loss sec : ℝ) * (biasGap * p1_prod) := by ring
        _ ≤ (loss sec : ℝ) *
              ((advH' sec (HStar sec) : ℝ) + (1 / 2 : ℝ) * (p0_prod - p1_prod)) :=
            mul_le_mul_of_nonneg_left hgap_ineq (Nat.cast_nonneg _)
        _ ≤ (loss sec : ℝ) *
              ((advH' sec (HStar sec) : ℝ) + 2 * ((1 / 4 : ℝ≥0) ^ sec : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            linarith [show (0 : ℝ) ≤ ((1 / 4 : ℝ≥0) ^ sec : ℝ) by positivity]
    rw [hcrhf_eq]
    dsimp +zetaDelta only [] at hp01_unif hp1_diff hp1_le ⊢
    linarith

end Papers.arxiv_2402_03633

end
