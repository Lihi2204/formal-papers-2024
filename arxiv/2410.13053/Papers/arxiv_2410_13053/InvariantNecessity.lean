module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.Defs

import Papers.arxiv_2410_13053.ExpDefinableHelpers
import Papers.arxiv_2410_13053.ScalingParamMat

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-!
# General `(C, D)` Necessity for Proposition 15(3) (`thm:last-sec-invariants`)

This module proves the general mixed-`(C, D)` eventual-disjointness half of the repaired necessity
direction for Proposition 15(3) (`thm:last-sec-invariants`) of Karimov (`arXiv:2410.13053`):

Given any commuting decomposition `(C, D)` of `M ∈ (ℝ ∩ ℚ̄)^{d × d}`, bounded semialgebraic `S`,
semialgebraic `T`, and an `ℝ_exp`-definable `M`-invariant `ℐ` separating `S` from `T`, the orbit
closure `𝒟 · S` is eventually disjoint from `C^{-n} · T`.

## Main results

* `Papers.arxiv_2410_13053.not_eventual_inter_of_isExpDefinable_invariant`: contradiction from
  eventual intersection `(𝒟 · S) ∩ (C^{-n} · T) ≠ ∅` and an `ℝ_exp`-definable separating
  invariant (given o-minimality of `ℝ_exp`).
-/

namespace Papers.arxiv_2410_13053

open Filter FirstOrder FirstOrder.Language Set
open scoped Topology Matrix

public section

/-- **General mixed-`(C, D)` eventual-disjointness contradiction**: assuming o-minimality of
`ℝ_exp`, if `ℐ` is an `ℝ_exp`-definable `M`-invariant separating `S` from `T`, then
`𝒟 · S` cannot intersect `C^{-n} · T` for all sufficiently large `n`. -/
theorem not_eventual_inter_of_isExpDefinable_invariant
    (homin : @IsOMinimalExpansion langExp realExpStructure LHom.sumInl)
    {d : ℕ} {M C D : Matrix (Fin d) (Fin d) ℝ}
    (hCD : IsDecomposition M C D) (_hC_alg : IsRealAlgMatrix C) (hD_alg : IsRealAlgMatrix D)
    {S T ℐ : Set (EuclideanSpace ℝ (Fin d))}
    (_hS_bdd : Bornology.IsBounded S)
    (hS_semi : IsSemialgebraicZero S) (hT_semi : IsSemialgebraicZero T)
    (hℐ_exp : IsExpDefinable ℐ) (hsep : SeparatesInvariant M S T ℐ)
    (hi : ∃ N₀ : ℕ, ∀ n ≥ N₀, (matSetImage (rotClosure D) S ∩ matPreimage (C ^ n) T).Nonempty) :
    False := by
  let _ : langExp.Structure ℝ := realExpStructure
  obtain ⟨N₀, hN₀⟩ := hi
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy1, _⟩ := hN₀ N₀ le_rfl
    rw [mem_matSetImage] at hy1
    obtain ⟨_, _, x, hx, _⟩ := hy1
    exact ⟨x, hx⟩
  obtain ⟨φD, hφD⟩ := exists_representsMatrix_of_isRealAlgMatrix hD_alg
  have h𝒟 := computeRotationClosure_spec hφD hCD.2.1
  let K : Set (Fin (d * d) → ℝ) := flattenMatrix '' rotClosure D
  have hflat_cont : Continuous (flattenMatrix (d := d)) :=
    continuous_pi fun k ↦ (continuous_apply _).comp (continuous_apply _)
  have hK_comp : IsCompact K := (rotClosure_isCompact hCD.2.1).image hflat_cont
  have hK_semi : TauCeti.IsSemialgebraic K := by
    have hK_eq : K = { v : Fin (d * d) → ℝ | RealizeOR (computeRotationClosure φD) v } := by
      ext v
      simp only [K, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨A, hA, rfl⟩; exact (h𝒟 A).mpr hA
      · intro hv
        refine ⟨unflattenMatrix v, (h𝒟 _).mp ?_, flattenMatrix_unflattenMatrix v⟩
        simpa [flattenMatrix_unflattenMatrix] using hv
    rw [hK_eq]
    exact isSemialgebraic_setOf_realizeOR _
  have hK_exp : (Set.univ : Set ℝ).Definable langExp K := isSemialgebraic_definable_langExp hK_semi
  have hS_exp : (Set.univ : Set ℝ).Definable langExp (WithLp.toLp 2 ⁻¹' S) :=
    IsSemialgebraicZero.isExpDefinable hS_semi
  have hT_exp : (Set.univ : Set ℝ).Definable langExp (WithLp.toLp 2 ⁻¹' T) :=
    IsSemialgebraicZero.isExpDefinable hT_semi
  obtain ⟨m, ρ, E, _, hρ_st, hρ_pos, _, hE_sum, hE_idem, hE_orth, hE_comm, hE_nilp0,
    hE_nilp⟩ := exists_scaling_primary_decomposition hCD.1
  let Ct : ℝ → Matrix (Fin d) (Fin d) ℝ := contScalingMat C ρ E
  let matActionSet (Z : Set (EuclideanSpace ℝ (Fin d))) :
      Set ((Fin 1 ⊕ Fin (d * d)) ⊕ Fin d → ℝ) :=
    { w | Matrix.toEuclideanLin (Ct (w (Sum.inl (Sum.inl 0))) *
        unflattenMatrix (fun k ↦ w (Sum.inl (Sum.inr k))))
          (WithLp.toLp 2 (fun i ↦ w (Sum.inr i))) ∈ Z }
  have hmatAction_def : ∀ (Z : Set (EuclideanSpace ℝ (Fin d))),
      (Set.univ : Set ℝ).Definable langExp (WithLp.toLp 2 ⁻¹' Z) →
      (Set.univ : Set ℝ).Definable langExp (matActionSet Z) := by
    intro Z hZ
    let W : Set (((Fin 1 ⊕ Fin (d * d)) ⊕ Fin d) ⊕ Fin d → ℝ) :=
      { z | (fun i ↦ z (Sum.inr i)) ∈ WithLp.toLp 2 ⁻¹' Z ∧
          ∀ i : Fin d, z (Sum.inr i) =
            ∑ l : Fin d, (∑ j : Fin d,
              Ct (z (Sum.inl (Sum.inl (Sum.inl 0)))) i j *
                unflattenMatrix (fun k ↦ z (Sum.inl (Sum.inl (Sum.inr k)))) j l) *
              z (Sum.inl (Sum.inr l)) }
    have hW1 : (Set.univ : Set ℝ).Definable langExp
        { z : ((Fin 1 ⊕ Fin (d * d)) ⊕ Fin d) ⊕ Fin d → ℝ |
          (fun i ↦ z (Sum.inr i)) ∈ WithLp.toLp 2 ⁻¹' Z } :=
      hZ.preimage_comp Sum.inr
    have hW2 : (Set.univ : Set ℝ).Definable langExp
        { z : ((Fin 1 ⊕ Fin (d * d)) ⊕ Fin d) ⊕ Fin d → ℝ |
          ∀ i : Fin d, z (Sum.inr i) =
            ∑ l : Fin d, (∑ j : Fin d,
              Ct (z (Sum.inl (Sum.inl (Sum.inl 0)))) i j *
                unflattenMatrix (fun k ↦ z (Sum.inl (Sum.inl (Sum.inr k)))) j l) *
              z (Sum.inl (Sum.inr l)) } := by
      have hset : { z : ((Fin 1 ⊕ Fin (d * d)) ⊕ Fin d) ⊕ Fin d → ℝ |
            ∀ i : Fin d, z (Sum.inr i) =
              ∑ l : Fin d, (∑ j : Fin d,
                Ct (z (Sum.inl (Sum.inl (Sum.inl 0)))) i j *
                  unflattenMatrix (fun k ↦ z (Sum.inl (Sum.inl (Sum.inr k)))) j l) *
                z (Sum.inl (Sum.inr l)) } =
          ⋂ i : Fin d, { z : ((Fin 1 ⊕ Fin (d * d)) ⊕ Fin d) ⊕ Fin d → ℝ |
            z (Sum.inr i) = ∑ l : Fin d, (∑ j : Fin d,
              Ct (z (Sum.inl (Sum.inl (Sum.inl 0)))) i j *
                unflattenMatrix (fun k ↦ z (Sum.inl (Sum.inl (Sum.inr k)))) j l) *
              z (Sum.inl (Sum.inr l)) } := by
        ext z; simp
      rw [hset]
      refine Set.definable_iInter_of_finite fun i ↦ ?_
      let tVar : langExp.Term
          (((Set.univ : Set ℝ) ⊕ (((Fin 1 ⊕ Fin (d * d)) ⊕ Fin d) ⊕ Fin d)) ⊕ Fin 0) :=
        expVarTerm (Sum.inl (Sum.inl (Sum.inl 0)))
      let lhs : langExp.Term
          (((Set.univ : Set ℝ) ⊕ (((Fin 1 ⊕ Fin (d * d)) ⊕ Fin d) ⊕ Fin d)) ⊕ Fin 0) :=
        expVarTerm (Sum.inr i)
      let rhs : langExp.Term
          (((Set.univ : Set ℝ) ⊕ (((Fin 1 ⊕ Fin (d * d)) ⊕ Fin d) ⊕ Fin d)) ⊕ Fin 0) :=
        expFinSumTerm d fun l ↦
          expMulTerm
            (expFinSumTerm d fun j ↦
              expMulTerm (contScalingEntryTerm C ρ E tVar i j)
                (expVarTerm (Sum.inl (Sum.inl (Sum.inr (finProdFinEquiv (j, l)))))))
            (expVarTerm (Sum.inl (Sum.inr l)))
      have hslice_eq : { z : ((Fin 1 ⊕ Fin (d * d)) ⊕ Fin d) ⊕ Fin d → ℝ |
            z (Sum.inr i) = ∑ l : Fin d, (∑ j : Fin d,
              Ct (z (Sum.inl (Sum.inl (Sum.inl 0)))) i j *
                unflattenMatrix (fun k ↦ z (Sum.inl (Sum.inl (Sum.inr k)))) j l) *
              z (Sum.inl (Sum.inr l)) } =
          { z | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) z) default) lhs =
            @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) z) default) rhs } := by
        ext z
        simp only [Set.mem_ofPred_eq, lhs, rhs, tVar, realize_expVarTerm, realize_expFinSumTerm,
          realize_expMulTerm, realize_contScalingEntryTerm]
        rfl
      rw [hslice_eq]
      exact definable_langExp_termEq lhs rhs
    have hW_def : (Set.univ : Set ℝ).Definable langExp W := hW1.inter hW2
    have hex := definable_exists_elim langExp W hW_def
    have hmat_eq : matActionSet Z =
        { w : (Fin 1 ⊕ Fin (d * d)) ⊕ Fin d → ℝ | ∃ u : Fin d → ℝ, Sum.elim w u ∈ W } := by
      ext w
      simp only [matActionSet, W, Set.mem_ofPred_eq, Set.mem_preimage, Sum.elim_inl, Sum.elim_inr]
      constructor
      · intro hw
        refine ⟨fun i ↦ (Matrix.toEuclideanLin (Ct (w (Sum.inl (Sum.inl 0))) *
          unflattenMatrix (fun k ↦ w (Sum.inl (Sum.inr k))))
            (WithLp.toLp 2 (fun l ↦ w (Sum.inr l)))).ofLp i, hw, fun i ↦ ?_⟩
        simp only [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      · rintro ⟨u, huZ, hu_eq⟩
        have heq : Matrix.toEuclideanLin (Ct (w (Sum.inl (Sum.inl 0))) *
            unflattenMatrix (fun k ↦ w (Sum.inl (Sum.inr k))))
              (WithLp.toLp 2 (fun i ↦ w (Sum.inr i))) = WithLp.toLp 2 u := by
          ext i
          simp only [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, Matrix.mul_apply]
          exact (hu_eq i).symm
        rwa [heq]
    rw [hmat_eq]
    exact hex
  -- Define `B ⊆ Fin (1 + d * d) → ℝ` (`d ≤ t ∧ v ∈ K ∧ ∃ x ∈ S, Ct t * unflattenMatrix v * x ∈ T`).
  let B : Set (Fin (1 + d * d) → ℝ) :=
    { w | (d : ℝ) ≤ w 0 ∧ (fun k ↦ w (Fin.natAdd 1 k)) ∈ K ∧
        ∃ x ∈ S, Matrix.toEuclideanLin (Ct (w 0) *
          unflattenMatrix (fun k ↦ w (Fin.natAdd 1 k))) x ∈ T }
  have hB_def : (Set.univ : Set ℝ).Definable langExp B := by
    let e1dd : Fin 1 ⊕ Fin (d * d) ≃ Fin (1 + d * d) :=
      { toFun := Sum.elim (Fin.castAdd (d * d)) (Fin.natAdd 1)
        invFun := fun i ↦ if h : i.val < 1 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by omega⟩
        left_inv := fun x ↦ by
          rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
          · have : i = 0 := by omega
            subst this; rfl
          · simp
        right_inv := fun ⟨i, hi⟩ ↦ by
          dsimp only; split_ifs with h
          · apply Fin.ext; dsimp; omega
          · apply Fin.ext; dsimp; omega }
    let B' : Set (Fin 1 ⊕ Fin (d * d) → ℝ) :=
      { u | (d : ℝ) ≤ u (Sum.inl 0) ∧ (u ∘ Sum.inr) ∈ K ∧
          ∃ x : Fin d → ℝ, x ∈ WithLp.toLp 2 ⁻¹' S ∧
            Sum.elim u x ∈ matActionSet T }
    have hB'_def : (Set.univ : Set ℝ).Definable langExp B' := by
      have h1 : (Set.univ : Set ℝ).Definable langExp
          { u : Fin 1 ⊕ Fin (d * d) → ℝ | (d : ℝ) ≤ u (Sum.inl 0) } := by
        let td : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin 1 ⊕ Fin (d * d))) ⊕ Fin 0) :=
          expConstTerm (d : ℝ)
        let tu : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin 1 ⊕ Fin (d * d))) ⊕ Fin 0) :=
          expVarTerm (Sum.inl 0)
        rw [show { u : Fin 1 ⊕ Fin (d * d) → ℝ | (d : ℝ) ≤ u (Sum.inl 0) } =
            { u | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) u) default) td ≤
              @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) u) default) tu } from by
          ext u; simp [td, tu, realize_expConstTerm, realize_expVarTerm] ]
        exact definable_langExp_termLe td tu
      have h2 : (Set.univ : Set ℝ).Definable langExp
          { u : Fin 1 ⊕ Fin (d * d) → ℝ | (u ∘ Sum.inr) ∈ K } :=
        hK_exp.preimage_comp Sum.inr
      have h3 : (Set.univ : Set ℝ).Definable langExp
          { u : Fin 1 ⊕ Fin (d * d) → ℝ | ∃ x : Fin d → ℝ,
            Sum.elim u x ∈ ({ z : (Fin 1 ⊕ Fin (d * d)) ⊕ Fin d → ℝ |
              (z ∘ Sum.inr) ∈ WithLp.toLp 2 ⁻¹' S } ∩ matActionSet T) } :=
        definable_exists_elim langExp _
          ((hS_exp.preimage_comp Sum.inr).inter (hmatAction_def T hT_exp))
      have hB'_eq : B' = { u : Fin 1 ⊕ Fin (d * d) → ℝ | (d : ℝ) ≤ u (Sum.inl 0) } ∩
          ({ u | (u ∘ Sum.inr) ∈ K } ∩
            { u | ∃ x : Fin d → ℝ, Sum.elim u x ∈ ({ z | (z ∘ Sum.inr) ∈ WithLp.toLp 2 ⁻¹' S } ∩
              matActionSet T) }) := by
        ext u
        simp only [B', Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
          Sum.elim_comp_inr]
      rw [hB'_eq]
      exact h1.inter (h2.inter h3)
    have hcomp := definable_equiv_comp langExp e1dd.symm B' hB'_def
    have hB_eq : B = { w : Fin (1 + d * d) → ℝ | w ∘ e1dd ∈ B' } := by
      ext w
      simp only [B, B', Set.mem_ofPred_eq, Set.mem_preimage]
      have h0 : (w ∘ e1dd) (Sum.inl 0) = w 0 := rfl
      have hr : ((w ∘ e1dd) ∘ Sum.inr) = fun k ↦ w (Fin.natAdd 1 k) := rfl
      rw [h0, hr]
      constructor
      · rintro ⟨hd, hvK, x, hxS, hxT⟩
        refine ⟨hd, hvK, x.ofLp, by simpa using hxS, ?_⟩
        change Matrix.toEuclideanLin (Ct (w 0) *
          unflattenMatrix (fun k ↦ w (Fin.natAdd 1 k))) (WithLp.toLp 2 x.ofLp) ∈ T
        rwa [WithLp.toLp_ofLp]
      · rintro ⟨hd, hvK, x, hxS, hxT⟩
        refine ⟨hd, hvK, WithLp.toLp 2 x, hxS, ?_⟩
        change Matrix.toEuclideanLin (Ct (w 0) *
          unflattenMatrix (fun k ↦ w (Fin.natAdd 1 k))) (WithLp.toLp 2 x) ∈ T at hxT
        exact hxT
    rw [hB_eq]
    simpa [Equiv.symm_symm] using hcomp
  -- Projection `{ t | ∃ v ∈ K, (t, v) ∈ B }` contains all `n ≥ max N₀ d`, hence contains `[T₀, ∞)`.
  have hB_nonempty_at_nat : ∀ n : ℕ, max N₀ d ≤ n →
      ∃ v ∈ K, Fin.addCases (fun _ : Fin 1 ↦ (n : ℝ)) v ∈ B := by
    intro n hn
    obtain ⟨y, hy1, hy2⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
    rw [mem_matSetImage] at hy1
    obtain ⟨A, hAD, x, hxS, rfl⟩ := hy1
    rw [mem_matPreimage] at hy2
    refine ⟨flattenMatrix A, ⟨A, hAD, rfl⟩, Nat.cast_le.mpr (le_trans (le_max_right _ _) hn), ?_,
      x, hxS, ?_⟩
    · have htail : (fun k ↦ Fin.addCases (fun _ : Fin 1 ↦ (n : ℝ)) (flattenMatrix A)
          (Fin.natAdd 1 k)) = flattenMatrix A := by
        ext k; rw [Fin.addCases_right]
      dsimp only
      rw [htail]
      exact ⟨A, hAD, rfl⟩
    · have hCt : Ct (n : ℝ) = C ^ n :=
        contScalingMat_pow_eq hρ_pos hE_sum hE_idem hE_orth hE_comm hE_nilp0 hE_nilp
          (le_trans (le_max_right _ _) hn)
      have h0 : Fin.addCases (fun _ : Fin 1 ↦ (n : ℝ)) (flattenMatrix A) 0 = (n : ℝ) := by
        rw [show (0 : Fin (1 + d * d)) = Fin.castAdd (d * d) (0 : Fin 1) from rfl,
          Fin.addCases_left]
      have htail : (fun k ↦ Fin.addCases (fun _ : Fin 1 ↦ (n : ℝ)) (flattenMatrix A)
          (Fin.natAdd 1 k)) = flattenMatrix A := by
        ext k; rw [Fin.addCases_right]
      dsimp only
      rw [h0, htail, unflattenMatrix_flattenMatrix, hCt, toEuclideanLin_mul_apply]
      exact hy2
  let P₀ : Set ℝ := { t | ∃ v : Fin (d * d) → ℝ, v ∈ K ∧
    Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ B }
  let Pt : Set (Fin 1 → ℝ) := { t | t 0 ∈ P₀ }
  have hPt_def : (Set.univ : Set ℝ).Definable langExp Pt := by
    have hcomb : (Set.univ : Set ℝ).Definable langExp
        { z : Fin 1 ⊕ Fin (d * d) → ℝ | (z ∘ Sum.inr) ∈ K ∧
          Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inl 0)) (z ∘ Sum.inr) ∈ B } := by
      have h1 := hK_exp.preimage_comp (Sum.inr : Fin (d * d) → Fin 1 ⊕ Fin (d * d))
      let e1dd : Fin 1 ⊕ Fin (d * d) ≃ Fin (1 + d * d) :=
        { toFun := Sum.elim (Fin.castAdd (d * d)) (Fin.natAdd 1)
          invFun := fun i ↦ if h : i.val < 1 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by omega⟩
          left_inv := fun x ↦ by
            rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
            · have : i = 0 := by omega
              subst this; rfl
            · simp
          right_inv := fun ⟨i, hi⟩ ↦ by
            dsimp only; split_ifs with h
            · apply Fin.ext; dsimp; omega
            · apply Fin.ext; dsimp; omega }
      have h2 : (Set.univ : Set ℝ).Definable langExp
          { z : Fin 1 ⊕ Fin (d * d) → ℝ |
            Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inl 0)) (z ∘ Sum.inr) ∈ B } := by
        have hcmp := definable_equiv_comp langExp e1dd B hB_def
        have hset : { z : Fin 1 ⊕ Fin (d * d) → ℝ |
            Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inl 0)) (z ∘ Sum.inr) ∈ B } =
            { z : Fin 1 ⊕ Fin (d * d) → ℝ | z ∘ e1dd.symm ∈ B } := by
          ext z
          simp only [Set.mem_ofPred_eq]
          refine iff_of_eq (congrArg (· ∈ B) ?_)
          ext ⟨i, hi⟩
          by_cases h : i < 1
          · have hi0 : (⟨i, hi⟩ : Fin (1 + d * d)) = Fin.castAdd (d * d) (0 : Fin 1) := by
              apply Fin.ext; dsimp; omega
            rw [hi0, Fin.addCases_left]
            rfl
          · have hij : (⟨i, hi⟩ : Fin (1 + d * d)) = Fin.natAdd 1 ⟨i - 1, by omega⟩ := by
              apply Fin.ext; dsimp; omega
            rw [hij, Fin.addCases_right]
            change z (Sum.inr ⟨i - 1, by omega⟩) =
              z (e1dd.symm (e1dd (Sum.inr ⟨i - 1, by omega⟩)))
            rw [e1dd.symm_apply_apply]
        rw [hset]
        exact hcmp
      exact h1.inter h2
    have hex := definable_exists_elim langExp _ hcomb
    have hset : Pt = { t : Fin 1 → ℝ | ∃ v : Fin (d * d) → ℝ, Sum.elim t v ∈
        { z : Fin 1 ⊕ Fin (d * d) → ℝ | (z ∘ Sum.inr) ∈ K ∧
          Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inl 0)) (z ∘ Sum.inr) ∈ B } } := by
      ext t
      simp only [Pt, P₀, Set.mem_ofPred_eq, Sum.elim_comp_inr, Sum.elim_inl]
    rw [hset]
    exact hex
  obtain ⟨T₀, hT₀⟩ := exists_Ici_subset_of_unbounded_definable₁ langExp LHom.sumInl homin hPt_def
    (fun M ↦ ⟨(max (max N₀ d) (Nat.ceil (max 0 M)) : ℕ),
      hB_nonempty_at_nat _ (le_max_left _ _), by
        have h1 : max 0 M ≤ (Nat.ceil (max 0 M) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (max 0 M) : ℝ) ≤ (max (max N₀ d) (Nat.ceil (max 0 M)) : ℕ) :=
          Nat.cast_le.mpr (le_max_right _ _)
        linarith [le_max_right (0 : ℝ) M]⟩)
  -- Slicewise closure `B_cl`.
  let Bcl : Set (Fin (1 + d * d) → ℝ) :=
    { w | (fun k ↦ w (Fin.natAdd 1 k)) ∈ K ∧
        ∀ ε : ℝ, 0 < ε → ∃ v' : Fin (d * d) → ℝ, v' ∈ K ∧
          Fin.addCases (fun _ : Fin 1 ↦ w 0) v' ∈ B ∧
          ∀ k : Fin (d * d), (v' k - w (Fin.natAdd 1 k)) ^ 2 < ε ^ 2 }
  have hBcl_def : (Set.univ : Set ℝ).Definable langExp Bcl := by
    have hK_tail : (Set.univ : Set ℝ).Definable langExp
        { w : Fin (1 + d * d) → ℝ | (fun k ↦ w (Fin.natAdd 1 k)) ∈ K } :=
      hK_exp.preimage_comp (Fin.natAdd 1)
    let Inner : Set ((Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d) → ℝ) :=
      { z | (z ∘ Sum.inr) ∈ K ∧
          Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inl (Sum.inl 0))) (z ∘ Sum.inr) ∈ B ∧
          ∀ k : Fin (d * d),
            (z (Sum.inr k) - z (Sum.inl (Sum.inl (Fin.natAdd 1 k)))) ^ 2 <
              z (Sum.inl (Sum.inr 0)) ^ 2 }
    have hInner_def : (Set.univ : Set ℝ).Definable langExp Inner := by
      have hi1 := hK_exp.preimage_comp
        (Sum.inr : Fin (d * d) → (Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d))
      have hi2 : (Set.univ : Set ℝ).Definable langExp
          { z : (Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d) → ℝ |
            Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inl (Sum.inl 0))) (z ∘ Sum.inr) ∈ B } := by
        let g : Fin (1 + d * d) → (Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d) := fun idx ↦
          if h : idx.val < 1 then Sum.inl (Sum.inl 0)
          else Sum.inr ⟨idx.val - 1, by omega⟩
        have hcmp := hB_def.preimage_comp g
        have hset : { z : (Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d) → ℝ |
              Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inl (Sum.inl 0))) (z ∘ Sum.inr) ∈ B } =
            (fun z : (Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d) → ℝ ↦ z ∘ g) ⁻¹' B := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          refine iff_of_eq (congrArg (· ∈ B) ?_)
          ext ⟨i, hi⟩
          by_cases h : i < 1
          · have hi0_val : i = 0 := by omega
            subst hi0_val; rfl
          · have hij : (⟨i, hi⟩ : Fin (1 + d * d)) = Fin.natAdd 1 ⟨i - 1, by omega⟩ := by
              apply Fin.ext; dsimp; omega
            rw [hij, Fin.addCases_right]
            dsimp only [Function.comp_apply, g]
            split_ifs with hlt
            · exfalso; dsimp at hlt; omega
            · exact congrArg (z ∘ Sum.inr) (Fin.ext (by dsimp; omega))
        rw [hset]
        exact hcmp
      have hi3 : (Set.univ : Set ℝ).Definable langExp
          { z : (Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d) → ℝ |
            ∀ k : Fin (d * d),
              (z (Sum.inr k) - z (Sum.inl (Sum.inl (Fin.natAdd 1 k)))) ^ 2 <
                z (Sum.inl (Sum.inr 0)) ^ 2 } := by
        have hset : { z : (Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d) → ℝ |
              ∀ k : Fin (d * d),
                (z (Sum.inr k) - z (Sum.inl (Sum.inl (Fin.natAdd 1 k)))) ^ 2 <
                  z (Sum.inl (Sum.inr 0)) ^ 2 } =
            ⋂ k : Fin (d * d), { z : (Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d) → ℝ |
              (z (Sum.inr k) - z (Sum.inl (Sum.inl (Fin.natAdd 1 k)))) ^ 2 <
                z (Sum.inl (Sum.inr 0)) ^ 2 } := by
          ext z; simp
        rw [hset]
        refine Set.definable_iInter_of_finite fun k ↦ ?_
        let tv' : langExp.Term
            (((Set.univ : Set ℝ) ⊕ ((Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d))) ⊕ Fin 0) :=
          expVarTerm (Sum.inr k)
        let tv : langExp.Term
            (((Set.univ : Set ℝ) ⊕ ((Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d))) ⊕ Fin 0) :=
          expVarTerm (Sum.inl (Sum.inl (Fin.natAdd 1 k)))
        let tε : langExp.Term
            (((Set.univ : Set ℝ) ⊕ ((Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d))) ⊕ Fin 0) :=
          expVarTerm (Sum.inl (Sum.inr 0))
        let td : langExp.Term _ := expSubTerm tv' tv
        rw [show { z : (Fin (1 + d * d) ⊕ Fin 1) ⊕ Fin (d * d) → ℝ |
              (z (Sum.inr k) - z (Sum.inl (Sum.inl (Fin.natAdd 1 k)))) ^ 2 <
                z (Sum.inl (Sum.inr 0)) ^ 2 } =
            { z | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) (expMulTerm td td) <
              @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) (expMulTerm tε tε) } from by
          ext z
          simp [tv', tv, tε, td, realize_expMulTerm, realize_expSubTerm, realize_expVarTerm, sq] ]
        exact definable_langExp_termLt (expMulTerm td td) (expMulTerm tε tε)
      exact hi1.inter (hi2.inter hi3)
    have hEps_def : (Set.univ : Set ℝ).Definable langExp
        { u : Fin (1 + d * d) ⊕ Fin 1 → ℝ |
          0 < u (Sum.inr 0) → ∃ v' : Fin (d * d) → ℝ, Sum.elim u v' ∈ Inner } := by
      have hpos : (Set.univ : Set ℝ).Definable langExp
          { u : Fin (1 + d * d) ⊕ Fin 1 → ℝ | 0 < u (Sum.inr 0) } := by
        let t0 : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin (1 + d * d) ⊕ Fin 1)) ⊕ Fin 0) :=
          expConstTerm 0
        let tε : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin (1 + d * d) ⊕ Fin 1)) ⊕ Fin 0) :=
          expVarTerm (Sum.inr 0)
        rw [show { u : Fin (1 + d * d) ⊕ Fin 1 → ℝ | 0 < u (Sum.inr 0) } =
            { u | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) u) default) t0 <
              @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) u) default) tε } from by
          ext u; simp [t0, tε, realize_expConstTerm, realize_expVarTerm] ]
        exact definable_langExp_termLt t0 tε
      have hex := definable_exists_elim langExp Inner hInner_def
      have heq : { u : Fin (1 + d * d) ⊕ Fin 1 → ℝ |
          0 < u (Sum.inr 0) → ∃ v' : Fin (d * d) → ℝ, Sum.elim u v' ∈ Inner } =
          { u : Fin (1 + d * d) ⊕ Fin 1 → ℝ | 0 < u (Sum.inr 0) }ᶜ ∪
          { u : Fin (1 + d * d) ⊕ Fin 1 → ℝ | ∃ v' : Fin (d * d) → ℝ, Sum.elim u v' ∈ Inner } := by
        ext u; simp [imp_iff_not_or]
      rw [heq]
      exact hpos.compl.union hex
    have hfa := definable_forall_elim langExp _ hEps_def
    have hBcl_eq : Bcl = { w : Fin (1 + d * d) → ℝ | (fun k ↦ w (Fin.natAdd 1 k)) ∈ K } ∩
        { w | ∀ ε : Fin 1 → ℝ,
          Sum.elim w ε ∈ { u : Fin (1 + d * d) ⊕ Fin 1 → ℝ |
            0 < u (Sum.inr 0) → ∃ v' : Fin (d * d) → ℝ, Sum.elim u v' ∈ Inner } } := by
      ext w
      simp only [Bcl, Inner, Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inr]
      constructor
      · rintro ⟨hK, h⟩
        refine ⟨hK, fun ε hε ↦ h (ε 0) hε⟩
      · rintro ⟨hK, h⟩
        refine ⟨hK, fun ε hε ↦ h (fun _ ↦ ε) hε⟩
    rw [hBcl_eq]
    exact hK_tail.inter hfa
  -- Characterization of `Bcl` slice as closure in `K` (hence compact and nonempty for `t ≥ T₀`).
  have hBcl_slice_eq : ∀ t : ℝ,
      { v : Fin (d * d) → ℝ | Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ Bcl } =
        closure { v : Fin (d * d) → ℝ | v ∈ K ∧ Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ B } := by
    intro t
    let Bt := { v : Fin (d * d) → ℝ | v ∈ K ∧ Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ B }
    have hBt_sub : Bt ⊆ K := fun _ hv ↦ hv.1
    have hcl_sub : closure Bt ⊆ K := closure_minimal hBt_sub hK_comp.isClosed
    ext v
    simp only [Bcl, Set.mem_ofPred_eq]
    have h0 : Fin.addCases (fun _ : Fin 1 ↦ t) v 0 = t := by
      rw [show (0 : Fin (1 + d * d)) = Fin.castAdd (d * d) (0 : Fin 1) from rfl,
        Fin.addCases_left]
    have htail : (fun k ↦ Fin.addCases (fun _ : Fin 1 ↦ t) v (Fin.natAdd 1 k)) = v := by
      ext k; rw [Fin.addCases_right]
    rw [h0, htail, Metric.mem_closure_iff]
    constructor
    · rintro ⟨_, h⟩ ε hε
      obtain ⟨v', hv'K, hv'B, hv'sq⟩ := h ε hε
      refine ⟨v', ⟨hv'K, hv'B⟩, ?_⟩
      rw [dist_comm, dist_pi_lt_iff hε]
      intro k
      rw [Real.dist_eq]
      have hsq := hv'sq k
      rw [Fin.addCases_right, ← sq_abs (v' k - v k)] at hsq
      nlinarith [abs_nonneg (v' k - v k), hε]
    · intro h
      refine ⟨hcl_sub (Metric.mem_closure_iff.mpr h), fun ε hε ↦ ?_⟩
      obtain ⟨v', ⟨hv'K, hv'B⟩, hv'dist⟩ := h ε hε
      refine ⟨v', hv'K, hv'B, fun k ↦ ?_⟩
      have hk' := (dist_pi_lt_iff hε).mp (by rwa [dist_comm] at hv'dist) k
      rw [Real.dist_eq] at hk'
      rw [Fin.addCases_right, ← sq_abs (v' k - v k)]
      nlinarith [abs_nonneg (v' k - v k), hε]
  -- Iterated lexicographic minimizer `Blex : ℕ → Set (Fin (1 + d * d) → ℝ)`.
  let Blex : ℕ → Set (Fin (1 + d * d) → ℝ) := Nat.rec Bcl (fun k prev ↦
    { w | w ∈ prev ∧ ∀ v' : Fin (d * d) → ℝ,
        Fin.addCases (fun _ : Fin 1 ↦ w 0) v' ∈ prev →
        ∀ h : k < d * d, w (Fin.natAdd 1 ⟨k, h⟩) ≤ v' ⟨k, h⟩ })
  have hBlex_def : ∀ k : ℕ, (Set.univ : Set ℝ).Definable langExp (Blex k) := by
    intro k
    induction k with
    | zero => exact hBcl_def
    | succ k ih =>
      by_cases hk : k < d * d
      · let Check : Set (Fin (1 + d * d) ⊕ Fin (d * d) → ℝ) :=
          { u | Fin.addCases (fun _ : Fin 1 ↦ u (Sum.inl 0)) (u ∘ Sum.inr) ∈ Blex k →
              u (Sum.inl (Fin.natAdd 1 ⟨k, hk⟩)) ≤ u (Sum.inr ⟨k, hk⟩) }
        have hCheck_def : (Set.univ : Set ℝ).Definable langExp Check := by
          have hprem : (Set.univ : Set ℝ).Definable langExp
              { u : Fin (1 + d * d) ⊕ Fin (d * d) → ℝ |
                Fin.addCases (fun _ : Fin 1 ↦ u (Sum.inl 0)) (u ∘ Sum.inr) ∈ Blex k } := by
            let g : Fin (1 + d * d) → Fin (1 + d * d) ⊕ Fin (d * d) := fun idx ↦
              if h : idx.val < 1 then Sum.inl 0 else Sum.inr ⟨idx.val - 1, by omega⟩
            have hcmp := ih.preimage_comp g
            have hset : { u : Fin (1 + d * d) ⊕ Fin (d * d) → ℝ |
                  Fin.addCases (fun _ : Fin 1 ↦ u (Sum.inl 0)) (u ∘ Sum.inr) ∈ Blex k } =
                (fun u : Fin (1 + d * d) ⊕ Fin (d * d) → ℝ ↦ u ∘ g) ⁻¹' Blex k := by
              ext u
              simp only [Set.mem_ofPred_eq, Set.mem_preimage]
              refine iff_of_eq (congrArg (· ∈ Blex k) ?_)
              ext ⟨i, hi⟩
              by_cases h : i < 1
              · have hi0_val : i = 0 := by omega
                subst hi0_val; rfl
              · have hij : (⟨i, hi⟩ : Fin (1 + d * d)) = Fin.natAdd 1 ⟨i - 1, by omega⟩ := by
                  apply Fin.ext; dsimp; omega
                rw [hij, Fin.addCases_right]
                dsimp only [Function.comp_apply, g]
                split_ifs with hlt
                · exfalso; dsimp at hlt; omega
                · exact congrArg (u ∘ Sum.inr) (Fin.ext (by dsimp; omega))
            rw [hset]
            exact hcmp
          have hconc : (Set.univ : Set ℝ).Definable langExp
              { u : Fin (1 + d * d) ⊕ Fin (d * d) → ℝ |
                u (Sum.inl (Fin.natAdd 1 ⟨k, hk⟩)) ≤ u (Sum.inr ⟨k, hk⟩) } := by
            let t1 : langExp.Term
                (((Set.univ : Set ℝ) ⊕ (Fin (1 + d * d) ⊕ Fin (d * d))) ⊕ Fin 0) :=
              expVarTerm (Sum.inl (Fin.natAdd 1 ⟨k, hk⟩))
            let t2 : langExp.Term
                (((Set.univ : Set ℝ) ⊕ (Fin (1 + d * d) ⊕ Fin (d * d))) ⊕ Fin 0) :=
              expVarTerm (Sum.inr ⟨k, hk⟩)
            rw [show { u : Fin (1 + d * d) ⊕ Fin (d * d) → ℝ |
                  u (Sum.inl (Fin.natAdd 1 ⟨k, hk⟩)) ≤ u (Sum.inr ⟨k, hk⟩) } =
                { u | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                    (Sum.elim (Sum.elim (↑) u) default) t1 ≤
                  @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                    (Sum.elim (Sum.elim (↑) u) default) t2 } from by
              ext u; simp [t1, t2, realize_expVarTerm] ]
            exact definable_langExp_termLe t1 t2
          have heq : Check = { u : Fin (1 + d * d) ⊕ Fin (d * d) → ℝ |
              Fin.addCases (fun _ : Fin 1 ↦ u (Sum.inl 0)) (u ∘ Sum.inr) ∈ Blex k }ᶜ ∪
              { u | u (Sum.inl (Fin.natAdd 1 ⟨k, hk⟩)) ≤ u (Sum.inr ⟨k, hk⟩) } := by
            ext u; simp [Check, imp_iff_not_or]
          rw [heq]
          exact hprem.compl.union hconc
        have hfa := definable_forall_elim langExp Check hCheck_def
        have heq : Blex (k + 1) = Blex k ∩
            { w : Fin (1 + d * d) → ℝ | ∀ v' : Fin (d * d) → ℝ, Sum.elim w v' ∈ Check } := by
          ext w
          simp only [Blex, Check, Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.elim_inl,
            Sum.elim_comp_inr, Sum.elim_inr]
          exact ⟨fun ⟨hwk, hmin⟩ ↦ ⟨hwk, fun v' hv' ↦ hmin v' hv' hk⟩,
            fun ⟨hwk, hmin⟩ ↦ ⟨hwk, fun v' hv' _ ↦ hmin v' hv'⟩⟩
        rw [heq]
        exact ih.inter hfa
      · have heq : Blex (k + 1) = Blex k := by
          ext w
          simp only [Blex, Set.mem_ofPred_eq, and_iff_left_iff_imp]
          intro _ v' _ hlt
          exact absurd hlt hk
        rw [heq]; exact ih
  have hBlex_compact_ne : ∀ k : ℕ, ∀ t ≥ T₀,
      IsCompact { v : Fin (d * d) → ℝ | Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ Blex k } ∧
      { v : Fin (d * d) → ℝ | Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ Blex k }.Nonempty := by
    intro k t ht
    induction k with
    | zero =>
      change IsCompact { v : Fin (d * d) → ℝ | Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ Bcl } ∧
        { v : Fin (d * d) → ℝ | Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ Bcl }.Nonempty
      rw [hBcl_slice_eq t]
      have hne : ({ v : Fin (d * d) → ℝ |
          v ∈ K ∧ Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ B }).Nonempty :=
        hT₀ ht
      have hsub : closure { v : Fin (d * d) → ℝ |
          v ∈ K ∧ Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ B } ⊆ K :=
        closure_minimal (fun _ hv ↦ hv.1) hK_comp.isClosed
      exact ⟨hK_comp.of_isClosed_subset isClosed_closure hsub, hne.mono subset_closure⟩
    | succ k ih =>
      obtain ⟨hcomp, hne⟩ := ih
      by_cases hk : k < d * d
      · let Sprev := { v : Fin (d * d) → ℝ | Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ Blex k }
        obtain ⟨v₀, hv₀S, hv₀_min⟩ :=
          hcomp.exists_isMinOn hne (continuous_apply ⟨k, hk⟩).continuousOn
        have hslice_eq : { v : Fin (d * d) → ℝ |
            Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ Blex (k + 1) } =
            Sprev ∩ { v : Fin (d * d) → ℝ | v ⟨k, hk⟩ = v₀ ⟨k, hk⟩ } := by
          ext v
          have h0 : Fin.addCases (fun _ : Fin 1 ↦ t) v 0 = t := by
            rw [show (0 : Fin (1 + d * d)) = Fin.castAdd (d * d) (0 : Fin 1) from rfl,
              Fin.addCases_left]
          change (Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ Blex k ∧
              ∀ v' : Fin (d * d) → ℝ,
                Fin.addCases (fun _ : Fin 1 ↦ Fin.addCases (fun _ : Fin 1 ↦ t) v 0) v' ∈ Blex k →
                ∀ h : k < d * d,
                  Fin.addCases (fun _ : Fin 1 ↦ t) v (Fin.natAdd 1 ⟨k, h⟩) ≤ v' ⟨k, h⟩) ↔
              v ∈ Sprev ∧ v ⟨k, hk⟩ = v₀ ⟨k, hk⟩
          constructor
          · rintro ⟨hvS, hvmin⟩
            refine ⟨hvS, le_antisymm ?_ (hv₀_min hvS)⟩
            have hv₀S' : Fin.addCases (fun _ : Fin 1 ↦ t) v₀ ∈ Blex k := hv₀S
            have hlt := hvmin v₀ (by simpa only [h0] using hv₀S') hk
            simpa only [Fin.addCases_right] using hlt
          · rintro ⟨hvS, hveq⟩
            refine ⟨hvS, fun v' hv' hlt ↦ ?_⟩
            rw [h0] at hv'
            have hle : v₀ ⟨k, hk⟩ ≤ v' ⟨k, hk⟩ := hv₀_min hv'
            rw [Fin.addCases_right, hveq]
            exact hle
        rw [hslice_eq]
        exact ⟨hcomp.inter_right
            (isClosed_eq (continuous_apply (⟨k, hk⟩ : Fin (d * d))) continuous_const),
          ⟨v₀, hv₀S, rfl⟩⟩
      · have heq : Blex (k + 1) = Blex k := by
          ext w
          simp only [Blex, Set.mem_ofPred_eq, and_iff_left_iff_imp]
          intro _ v' _ hlt
          exact absurd hlt hk
        simpa [heq] using ⟨hcomp, hne⟩
  -- Uniqueness at `k = d * d`, defining `γ : ℝ → Fin (d * d) → ℝ`.
  have hBlex_sub_Bcl : ∀ k : ℕ, Blex k ⊆ Bcl := by
    intro k; induction k with
    | zero => exact Subset.rfl
    | succ k ih => intro w hw; exact ih hw.1
  have hBlex_unique : ∀ t : ℝ, ∀ v₁ v₂ : Fin (d * d) → ℝ,
      Fin.addCases (fun _ : Fin 1 ↦ t) v₁ ∈ Blex (d * d) →
      Fin.addCases (fun _ : Fin 1 ↦ t) v₂ ∈ Blex (d * d) →
      v₁ = v₂ := by
    have hmono : ∀ a b : ℕ, a ≤ b → Blex b ⊆ Blex a := by
      intro a b hab
      induction b with
      | zero => obtain rfl := Nat.le_zero.mp hab; exact Subset.rfl
      | succ b ih =>
        rcases Nat.le_succ_iff.mp hab with h | rfl
        · exact fun w hw ↦ ih h hw.1
        · exact Subset.rfl
    intro t v₁ v₂ hv₁ hv₂
    ext ⟨k, hk⟩
    have hv₁k : Fin.addCases (fun _ : Fin 1 ↦ t) v₁ ∈ Blex (k + 1) :=
      hmono (k + 1) (d * d) hk hv₁
    have hv₂k : Fin.addCases (fun _ : Fin 1 ↦ t) v₂ ∈ Blex (k + 1) :=
      hmono (k + 1) (d * d) hk hv₂
    have h0₁ : Fin.addCases (fun _ : Fin 1 ↦ t) v₁ 0 = t := by
      rw [show (0 : Fin (1 + d * d)) = Fin.castAdd (d * d) (0 : Fin 1) from rfl,
        Fin.addCases_left]
    have h0₂ : Fin.addCases (fun _ : Fin 1 ↦ t) v₂ 0 = t := by
      rw [show (0 : Fin (1 + d * d)) = Fin.castAdd (d * d) (0 : Fin 1) from rfl,
        Fin.addCases_left]
    have h12 : v₁ ⟨k, hk⟩ ≤ v₂ ⟨k, hk⟩ := by
      have h := hv₁k.2 v₂ (by simpa [h0₁] using hv₂k.1) hk
      simpa only [Fin.addCases_right] using h
    have h21 : v₂ ⟨k, hk⟩ ≤ v₁ ⟨k, hk⟩ := by
      have h := hv₂k.2 v₁ (by simpa [h0₂] using hv₁k.1) hk
      simpa only [Fin.addCases_right] using h
    exact le_antisymm h12 h21
  have hγ_exists : ∀ t : ℝ, ∃ v : Fin (d * d) → ℝ,
      T₀ ≤ t → Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ Blex (d * d) := by
    intro t
    by_cases ht : T₀ ≤ t
    · obtain ⟨v, hv⟩ := (hBlex_compact_ne (d * d) t ht).2
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose γ hγ using hγ_exists
  -- Limit `v₀ = lim_{t → ∞} γ t ∈ K`, so `A₀ = unflattenMatrix v₀ ∈ rotClosure D`.
  obtain ⟨R_K, hR_K⟩ := hK_comp.isBounded.subset_closedBall (0 : Fin (d * d) → ℝ)
  have hR_K_nn : 0 ≤ R_K :=
    dist_nonneg.trans (hR_K ⟨1, by simpa using pow_mem_rotClosure D 0, rfl⟩)
  have hv₀_exists :
      ∀ k : Fin (d * d), ∃ a : ℝ, Filter.Tendsto (fun t ↦ γ t k) Filter.atTop (𝓝 a) := by
    intro k
    let Gr : Set (Fin 2 → ℝ) :=
      { p | T₀ ≤ p 0 ∧ ∃ v : Fin (d * d) → ℝ,
          Fin.addCases (fun _ : Fin 1 ↦ p 0) v ∈ Blex (d * d) ∧ p 1 = v k }
    have hGr_def : (Set.univ : Set ℝ).Definable langExp Gr := by
      let Jg : Set (Fin 2 ⊕ Fin (d * d) → ℝ) :=
        { z | T₀ ≤ z (Sum.inl 0) ∧
            Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inl 0)) (z ∘ Sum.inr) ∈ Blex (d * d) ∧
            z (Sum.inl 1) = z (Sum.inr k) }
      have hJg_def : (Set.univ : Set ℝ).Definable langExp Jg := by
        have hc1 : (Set.univ : Set ℝ).Definable langExp
            { z : Fin 2 ⊕ Fin (d * d) → ℝ | T₀ ≤ z (Sum.inl 0) } := by
          let tT : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin 2 ⊕ Fin (d * d))) ⊕ Fin 0) :=
            expConstTerm T₀
          let t0 : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin 2 ⊕ Fin (d * d))) ⊕ Fin 0) :=
            expVarTerm (Sum.inl 0)
          rw [show { z : Fin 2 ⊕ Fin (d * d) → ℝ | T₀ ≤ z (Sum.inl 0) } =
              { z | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                  (Sum.elim (Sum.elim (↑) z) default) tT ≤
                @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                  (Sum.elim (Sum.elim (↑) z) default) t0 } from by
            ext z; simp [tT, t0, realize_expConstTerm, realize_expVarTerm] ]
          exact definable_langExp_termLe tT t0
        have hc2 : (Set.univ : Set ℝ).Definable langExp
            { z : Fin 2 ⊕ Fin (d * d) → ℝ |
              Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inl 0)) (z ∘ Sum.inr) ∈ Blex (d * d) } := by
          let g : Fin (1 + d * d) → Fin 2 ⊕ Fin (d * d) := fun idx ↦
            if h : idx.val < 1 then Sum.inl 0 else Sum.inr ⟨idx.val - 1, by omega⟩
          have hcmp := (hBlex_def (d * d)).preimage_comp g
          have hset : { z : Fin 2 ⊕ Fin (d * d) → ℝ |
                Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inl 0)) (z ∘ Sum.inr) ∈ Blex (d * d) } =
              (fun z : Fin 2 ⊕ Fin (d * d) → ℝ ↦ z ∘ g) ⁻¹' Blex (d * d) := by
            ext z
            simp only [Set.mem_ofPred_eq, Set.mem_preimage]
            refine iff_of_eq (congrArg (· ∈ Blex (d * d)) ?_)
            ext ⟨i, hi⟩
            by_cases h : i < 1
            · have hi0_val : i = 0 := by omega
              subst hi0_val; rfl
            · have hij : (⟨i, hi⟩ : Fin (1 + d * d)) = Fin.natAdd 1 ⟨i - 1, by omega⟩ := by
                apply Fin.ext; dsimp; omega
              rw [hij, Fin.addCases_right]
              dsimp only [Function.comp_apply, g]
              split_ifs with hlt
              · exfalso; dsimp at hlt; omega
              · exact congrArg (z ∘ Sum.inr) (Fin.ext (by dsimp; omega))
          rw [hset]
          exact hcmp
        have hc3 : (Set.univ : Set ℝ).Definable langExp
            { z : Fin 2 ⊕ Fin (d * d) → ℝ | z (Sum.inl 1) = z (Sum.inr k) } := by
          let t1 : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin 2 ⊕ Fin (d * d))) ⊕ Fin 0) :=
            expVarTerm (Sum.inl 1)
          let t2 : langExp.Term (((Set.univ : Set ℝ) ⊕ (Fin 2 ⊕ Fin (d * d))) ⊕ Fin 0) :=
            expVarTerm (Sum.inr k)
          rw [show { z : Fin 2 ⊕ Fin (d * d) → ℝ | z (Sum.inl 1) = z (Sum.inr k) } =
              { z | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                  (Sum.elim (Sum.elim (↑) z) default) t1 =
                @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                  (Sum.elim (Sum.elim (↑) z) default) t2 } from by
            ext z; simp [t1, t2, realize_expVarTerm] ]
          exact definable_langExp_termEq t1 t2
        exact hc1.inter (hc2.inter hc3)
      have hex := definable_exists_elim langExp Jg hJg_def
      have hset : Gr = { p : Fin 2 → ℝ | ∃ v : Fin (d * d) → ℝ, Sum.elim p v ∈ Jg } := by
        ext p
        simp only [Gr, Jg, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_comp_inr, Sum.elim_inr]
        exact exists_and_left.symm
      rw [hset]
      exact hex
    have hGr_eq : { v : Fin 2 → ℝ | T₀ ≤ v 0 ∧ v 1 = γ (v 0) k } = Gr := by
      ext p
      simp only [Gr, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hp0, hp1⟩
        exact ⟨hp0, γ (p 0), hγ (p 0) hp0, hp1⟩
      · rintro ⟨hp0, v, hvB, hp1⟩
        refine ⟨hp0, ?_⟩
        rw [hp1, hBlex_unique (p 0) v (γ (p 0)) hvB (hγ (p 0) hp0)]
    rw [← hGr_eq] at hGr_def
    refine tendsto_of_bounded_definable_graph langExp LHom.sumInl homin hGr_def (R := R_K) ?_
    intro t ht
    have hmemBcl := hBlex_sub_Bcl (d * d) (hγ t ht)
    have hmemK : γ t ∈ K := by
      have := hmemBcl.1
      simpa [Fin.addCases_right] using this
    have hdist : dist (γ t) 0 ≤ R_K := hR_K hmemK
    have hk_le := (dist_pi_le_iff hR_K_nn).mp hdist k
    simpa [Real.dist_eq] using hk_le
  choose v₀ hv₀ using hv₀_exists
  have hγ_tendsto : Filter.Tendsto γ Filter.atTop (𝓝 v₀) := tendsto_pi_nhds.mpr hv₀
  have hv₀K : v₀ ∈ K := by
    refine hK_comp.isClosed.mem_of_tendsto hγ_tendsto ?_
    filter_upwards [Filter.eventually_ge_atTop T₀] with t ht
    have hmemBcl := hBlex_sub_Bcl (d * d) (hγ t ht)
    simpa [Fin.addCases_right] using hmemBcl.1
  let A₀ : Matrix (Fin d) (Fin d) ℝ := unflattenMatrix v₀
  have hA₀D : A₀ ∈ rotClosure D := by
    obtain ⟨A, hAD, hAv⟩ := hv₀K
    have : unflattenMatrix (flattenMatrix A) = A := unflattenMatrix_flattenMatrix A
    change unflattenMatrix v₀ ∈ rotClosure D
    rwa [← hAv, this]
  -- Define `G ⊆ Fin (1 + d * d) → ℝ`
  -- (`T₀ ≤ t ∧ v ∈ K ∧ ∀ x ∈ S, Ct t * unflattenMatrix v * x ∈ ℐ`).
  let G : Set (Fin (1 + d * d) → ℝ) :=
    { w | T₀ ≤ w 0 ∧ (fun k ↦ w (Fin.natAdd 1 k)) ∈ K ∧
        ∀ x ∈ S, Matrix.toEuclideanLin (Ct (w 0) *
          unflattenMatrix (fun k ↦ w (Fin.natAdd 1 k))) x ∈ ℐ }
  have hG_def : (Set.univ : Set ℝ).Definable langExp G := by
    have hT0 : (Set.univ : Set ℝ).Definable langExp { w : Fin (1 + d * d) → ℝ | T₀ ≤ w 0 } := by
      let tT : langExp.Term (((Set.univ : Set ℝ) ⊕ Fin (1 + d * d)) ⊕ Fin 0) := expConstTerm T₀
      let t0 : langExp.Term (((Set.univ : Set ℝ) ⊕ Fin (1 + d * d)) ⊕ Fin 0) := expVarTerm 0
      rw [show { w : Fin (1 + d * d) → ℝ | T₀ ≤ w 0 } =
          { w | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) w) default) tT ≤
            @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
              (Sum.elim (Sum.elim (↑) w) default) t0 } from by
        ext w; simp [tT, t0, realize_expConstTerm, realize_expVarTerm] ]
      exact definable_langExp_termLe tT t0
    have hK_tail : (Set.univ : Set ℝ).Definable langExp
        { w : Fin (1 + d * d) → ℝ | (fun k ↦ w (Fin.natAdd 1 k)) ∈ K } :=
      hK_exp.preimage_comp (Fin.natAdd 1)
    let Imp : Set ((Fin 1 ⊕ Fin (d * d)) ⊕ Fin d → ℝ) :=
      { z | (z ∘ Sum.inr) ∈ WithLp.toLp 2 ⁻¹' S → z ∈ matActionSet ℐ }
    have hImp_def : (Set.univ : Set ℝ).Definable langExp Imp := by
      have heq : Imp = { z : (Fin 1 ⊕ Fin (d * d)) ⊕ Fin d → ℝ |
          (z ∘ Sum.inr) ∈ WithLp.toLp 2 ⁻¹' S }ᶜ ∪ matActionSet ℐ := by
        ext z; simp [Imp, imp_iff_not_or]
      rw [heq]
      exact (hS_exp.preimage_comp Sum.inr).compl.union (hmatAction_def ℐ hℐ_exp)
    have hfa := definable_forall_elim langExp Imp hImp_def
    let e1dd : Fin 1 ⊕ Fin (d * d) ≃ Fin (1 + d * d) :=
      { toFun := Sum.elim (Fin.castAdd (d * d)) (Fin.natAdd 1)
        invFun := fun i ↦ if h : i.val < 1 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by omega⟩
        left_inv := fun x ↦ by
          rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
          · have : i = 0 := by omega
            subst this; rfl
          · simp
        right_inv := fun ⟨i, hi⟩ ↦ by
          dsimp only; split_ifs with h
          · apply Fin.ext; dsimp; omega
          · apply Fin.ext; dsimp; omega }
    have hfa_w := definable_equiv_comp langExp e1dd.symm _ hfa
    have hfa_eq : { w : Fin (1 + d * d) → ℝ | ∀ x ∈ S,
        Matrix.toEuclideanLin (Ct (w 0) *
          unflattenMatrix (fun k ↦ w (Fin.natAdd 1 k))) x ∈ ℐ } =
        { w : Fin (1 + d * d) → ℝ | (w ∘ e1dd) ∈
          { u : Fin 1 ⊕ Fin (d * d) → ℝ | ∀ x : Fin d → ℝ, Sum.elim u x ∈ Imp } } := by
      ext w
      simp only [Imp, matActionSet, Set.mem_ofPred_eq, Sum.elim_comp_inr, Sum.elim_inl]
      have h0 : (w ∘ e1dd) (Sum.inl 0) = w 0 := rfl
      have hr : (fun k ↦ (w ∘ e1dd) (Sum.inr k)) = fun k ↦ w (Fin.natAdd 1 k) := rfl
      rw [h0, hr]
      constructor
      · intro h x hxS
        exact h (WithLp.toLp 2 x) hxS
      · intro h x hxS
        exact h x.ofLp hxS
    rw [show G = { w : Fin (1 + d * d) → ℝ | T₀ ≤ w 0 } ∩
        ({ w | (fun k ↦ w (Fin.natAdd 1 k)) ∈ K } ∩
          { w | ∀ x ∈ S, Matrix.toEuclideanLin (Ct (w 0) *
            unflattenMatrix (fun k ↦ w (Fin.natAdd 1 k))) x ∈ ℐ }) from by
      ext w; simp [G] ]
    refine hT0.inter (hK_tail.inter ?_)
    rw [hfa_eq]
    simpa [Equiv.symm_symm] using hfa_w
  -- Helper: `M^n = C^n * D^n`.
  have hM_pow : ∀ n : ℕ, M ^ n = C ^ n * D ^ n := fun n ↦ by
    rw [hCD.2.2.1]
    exact Commute.mul_pow hCD.2.2.2 n
  -- Helper: `ℐ` is `M^n`-invariant.
  have hℐ_pow : ∀ (n : ℕ) {z : EuclideanSpace ℝ (Fin d)}, z ∈ ℐ →
      Matrix.toEuclideanLin (M ^ n) z ∈ ℐ := fun n ↦ by
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih =>
      intro z hz
      rw [pow_succ', toEuclideanLin_mul_apply]
      exact hsep.1 (mem_matImage.mpr ⟨_, ih hz, rfl⟩)
  -- For every `t ≥ T₀`, `K \ G_t` is dense in `K`.
  obtain ⟨_, b, hb_pos, hb⟩ := rotation_matrix_closure_det_norm hCD.2.1
  have hKdiff_dense : ∀ t ≥ T₀, ∀ U : Set (Fin (d * d) → ℝ), IsOpen U → (U ∩ K).Nonempty →
      (U ∩ (K \ { v : Fin (d * d) → ℝ | Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ G })).Nonempty := by
    intro t ht U hUo ⟨v₁, hv₁U, hv₁K⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo v₁ hv₁U
    let A₁ : Matrix (Fin d) (Fin d) ℝ := unflattenMatrix v₁
    have hA₁D : A₁ ∈ rotClosure D := by
      obtain ⟨A, hAD, hAv⟩ := hv₁K
      have : unflattenMatrix (flattenMatrix A) = A := unflattenMatrix_flattenMatrix A
      change unflattenMatrix v₁ ∈ rotClosure D
      rwa [← hAv, this]
    let c_norm : ℝ := 4 * ((d : ℝ) + 1) * b
    have hc_pos : 0 < c_norm := by positivity
    obtain ⟨N_γ, hN_γ⟩ := Metric.tendsto_atTop.mp hγ_tendsto (δ / c_norm) (by positivity)
    let U' : Set (Matrix (Fin d) (Fin d) ℝ) :=
      flattenMatrix ⁻¹' Metric.ball v₁ (δ / 2)
    have hU'_open : IsOpen U' := (Metric.isOpen_ball).preimage hflat_cont
    have hU'_ne : (U' ∩ rotClosure D).Nonempty :=
      ⟨A₁, by simp [U', A₁, flattenMatrix_unflattenMatrix, half_pos hδ], hA₁D⟩
    let N_min : ℕ := Nat.ceil (max 0 (N_γ - t))
    obtain ⟨n, hnN, hnU'⟩ := exists_pow_inv_mul_mem_of_open_ge hCD.2.1 hA₀D hU'_open hU'_ne N_min
    have htn : N_γ ≤ t + (n : ℝ) := by
      have h1 : max 0 (N_γ - t) ≤ (N_min : ℝ) := Nat.le_ceil _
      have h2 : (N_min : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
      linarith [le_max_right (0 : ℝ) (N_γ - t)]
    have htnd : T₀ ≤ t + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hγ_close : dist (γ (t + (n : ℝ))) v₀ < δ / c_norm := hN_γ (t + (n : ℝ)) htn
    have hmem_cl := hBlex_sub_Bcl (d * d) (hγ (t + (n : ℝ)) htnd)
    have hγ_cl : γ (t + (n : ℝ)) ∈
        { v : Fin (d * d) → ℝ | Fin.addCases (fun _ : Fin 1 ↦ t + (n : ℝ)) v ∈ Bcl } := hmem_cl
    rw [hBcl_slice_eq (t + (n : ℝ))] at hγ_cl
    obtain ⟨v', ⟨hv'K, hv'B⟩, hv'_close⟩ :=
      Metric.mem_closure_iff.mp hγ_cl (δ / c_norm) (by positivity)
    rw [dist_comm] at hv'_close
    have hv'v₀ : dist v' v₀ < 2 * (δ / c_norm) := by
      calc dist v' v₀
          ≤ dist v' (γ (t + (n : ℝ))) + dist (γ (t + (n : ℝ))) v₀ := dist_triangle _ _ _
        _ < δ / c_norm + δ / c_norm := add_lt_add hv'_close hγ_close
        _ = 2 * (δ / c_norm) := by ring
    let A' : Matrix (Fin d) (Fin d) ℝ := unflattenMatrix v'
    have hA'D : A' ∈ rotClosure D := by
      obtain ⟨A, hAD, hAv⟩ := hv'K
      have : unflattenMatrix (flattenMatrix A) = A := unflattenMatrix_flattenMatrix A
      change unflattenMatrix v' ∈ rotClosure D
      rwa [← hAv, this]
    let B' : Matrix (Fin d) (Fin d) ℝ := (D ^ n)⁻¹ * A'
    have hB'D : B' ∈ rotClosure D :=
      rotClosure_inv_mul_mem hCD.2.1 (pow_mem_rotClosure D n) hA'D
    have hB'K : flattenMatrix B' ∈ K := ⟨B', hB'D, rfl⟩
    have hB'_dist : dist (flattenMatrix B') v₁ < δ := by
      have h1 : dist (flattenMatrix B') (flattenMatrix ((D ^ n)⁻¹ * A₀)) ≤
          (d : ℝ) * matOpNorm (D ^ n)⁻¹ * dist (flattenMatrix A') (flattenMatrix A₀) :=
        dist_flattenMatrix_mul_le (D ^ n)⁻¹ A' A₀
      have hnorm : matOpNorm (D ^ n)⁻¹ ≤ b := (hb (D ^ n) (pow_mem_rotClosure D n)).2
      have hflatA' : flattenMatrix A' = v' := flattenMatrix_unflattenMatrix v'
      have hflatA₀ : flattenMatrix A₀ = v₀ := flattenMatrix_unflattenMatrix v₀
      rw [hflatA', hflatA₀] at h1
      have h2 : (d : ℝ) * matOpNorm (D ^ n)⁻¹ * dist v' v₀ ≤
          (d : ℝ) * b * (2 * (δ / c_norm)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg d)) hv'v₀.le
          dist_nonneg (by positivity)
      have h3 : (d : ℝ) * b * (2 * (δ / c_norm)) < δ / 2 := by
        have hd_lt : (d : ℝ) < (d : ℝ) + 1 := by linarith
        have hbpos : 0 < 2 * (δ / c_norm) := by positivity
        calc (d : ℝ) * b * (2 * (δ / c_norm))
            < ((d : ℝ) + 1) * b * (2 * (δ / c_norm)) := by nlinarith
          _ = δ / 2 := by simp only [c_norm]; field_simp; ring
      have h4 : dist (flattenMatrix ((D ^ n)⁻¹ * A₀)) v₁ < δ / 2 := by
        simpa [U'] using hnU'
      calc dist (flattenMatrix B') v₁
          ≤ dist (flattenMatrix B') (flattenMatrix ((D ^ n)⁻¹ * A₀)) +
            dist (flattenMatrix ((D ^ n)⁻¹ * A₀)) v₁ := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add (lt_of_le_of_lt (h1.trans h2) h3) h4
        _ = δ := by ring
    refine ⟨flattenMatrix B', hball hB'_dist, hB'K, fun hBG ↦ ?_⟩
    have h0 : Fin.addCases (fun _ : Fin 1 ↦ t) (flattenMatrix B') 0 = t := by
      rw [show (0 : Fin (1 + d * d)) = Fin.castAdd (d * d) (0 : Fin 1) from rfl,
        Fin.addCases_left]
    have htail : (fun k ↦ Fin.addCases (fun _ : Fin 1 ↦ t) (flattenMatrix B') (Fin.natAdd 1 k)) =
        flattenMatrix B' := by ext k; rw [Fin.addCases_right]
    simp only [G, Set.mem_ofPred_eq, h0, htail, unflattenMatrix_flattenMatrix] at hBG
    have h0B : Fin.addCases (fun _ : Fin 1 ↦ t + (n : ℝ)) v' 0 = t + (n : ℝ) := by
      rw [show (0 : Fin (1 + d * d)) = Fin.castAdd (d * d) (0 : Fin 1) from rfl,
        Fin.addCases_left]
    have htailB :
        (fun k ↦ Fin.addCases (fun _ : Fin 1 ↦ t + (n : ℝ)) v' (Fin.natAdd 1 k)) = v' :=
      by ext k; rw [Fin.addCases_right]
    simp only [B, Set.mem_ofPred_eq, h0B, htailB] at hv'B
    obtain ⟨x, hxS, hxT⟩ := hv'B.2.2
    have hI : Matrix.toEuclideanLin (Ct t * B') x ∈ ℐ := hBG.2.2 x hxS
    have hMI : Matrix.toEuclideanLin (M ^ n) (Matrix.toEuclideanLin (Ct t * B') x) ∈ ℐ :=
      hℐ_pow n hI
    have hDn_det : IsUnit (D ^ n).det :=
      (Matrix.isUnit_iff_isUnit_det (D ^ n)).mp
        ((rotation_matrix_closure_det_norm hCD.2.1).1 (D ^ n) (pow_mem_rotClosure D n)).2
    have hmat_eq : M ^ n * (Ct t * B') = Ct (t + (n : ℝ)) * A' := by
      calc M ^ n * (Ct t * B')
          = (C ^ n * D ^ n) * (Ct t * ((D ^ n)⁻¹ * A')) := by rw [hM_pow]
        _ = C ^ n * ((D ^ n * Ct t) * ((D ^ n)⁻¹ * A')) := by simp only [Matrix.mul_assoc]
        _ = C ^ n * ((Ct t * D ^ n) * ((D ^ n)⁻¹ * A')) := by
            rw [contScalingMat_comm_pow hρ_st hρ_pos hE_sum hE_idem hE_comm hE_nilp0 hE_nilp
              hCD.2.2.2 t n]
        _ = (C ^ n * Ct t) * ((D ^ n * (D ^ n)⁻¹) * A') := by simp only [Matrix.mul_assoc]
        _ = Ct (t + (n : ℝ)) * A' := by
            rw [pow_mul_contScalingMat hρ_pos hE_idem hE_comm hE_nilp t n,
              Matrix.mul_nonsing_inv (D ^ n) hDn_det, Matrix.one_mul]
    rw [← toEuclideanLin_mul_apply, hmat_eq] at hMI
    exact Set.disjoint_left.mp hsep.2.2 hMI hxT
  -- CAD on compact semialgebraic `K`: extract a non-nowhere-dense cell `C₀ ⊆ K`.
  obtain ⟨xK₀, hxK₀⟩ : K.Nonempty :=
    ⟨flattenMatrix 1, ⟨1, by simpa using pow_mem_rotClosure D 0, rfl⟩⟩
  obtain ⟨𝒞, h𝒞, hsep𝒞⟩ := hK_semi.exists_isCAD_subset_or_disjoint
  let 𝒞sub : Set (Set (Fin (d * d) → ℝ)) := { C ∈ 𝒞 | C ⊆ K }
  have h𝒞sub_fin : 𝒞sub.Finite := h𝒞.finite.subset fun _ hC ↦ hC.1
  have hK_eq : ⋃₀ 𝒞sub = K := h𝒞.sUnion_sep_subset hsep𝒞
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : Nonempty K := ⟨⟨xK₀, hxK₀⟩⟩
  have : BaireSpace K := BaireSpace.of_t2Space_locallyCompactSpace
  have : Finite 𝒞sub := h𝒞sub_fin.to_subtype
  let C_K : 𝒞sub → Set K := fun C ↦ ((↑) : K → Fin (d * d) → ℝ) ⁻¹' C.1
  have huniv : interior (⋃ C : 𝒞sub, closure (C_K C)) ≠ ∅ := by
    have hcov : Set.univ = ⋃ C : 𝒞sub, C_K C := by
      ext ⟨x, hx⟩
      simp only [Set.mem_univ, Set.mem_iUnion, C_K, Set.mem_preimage, Subtype.exists, true_iff]
      obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp (hK_eq ▸ hx)
      exact ⟨C, hC, hxC⟩
    have hcl : (⋃ C : 𝒞sub, closure (C_K C)) = Set.univ :=
      Set.eq_univ_of_univ_subset (hcov ▸ Set.iUnion_mono fun _ ↦ subset_closure)
    rw [hcl, interior_univ]
    exact Set.univ_nonempty.ne_empty
  have hex_nnd : ∃ C : 𝒞sub, ¬ IsNowhereDense (closure (C_K C)) := by
    by_contra hall
    push Not at hall
    exact huniv (interior_iUnion_of_isClosed (fun _ ↦ isClosed_closure) hall)
  obtain ⟨C₀, hC₀_nnd⟩ := hex_nnd
  have hInt_ne : (interior (closure (C_K C₀))).Nonempty := by
    rw [IsNowhereDense, closure_closure, ← Set.not_nonempty_iff_eq_empty] at hC₀_nnd
    exact not_not.mp hC₀_nnd
  have hC₀_lc : IsLocallyClosed (C_K C₀) :=
    (h𝒞.isLocallyClosed C₀.2.1).preimage continuous_subtype_val
  obtain ⟨U₁, F₁, hU₁o, hF₁c, hEq⟩ := hC₀_lc
  have hsub_CK : U₁ ∩ interior (closure (C_K C₀)) ⊆ C_K C₀ := by
    have hcl_sub : closure (C_K C₀) ⊆ F₁ :=
      closure_minimal (hEq ▸ Set.inter_subset_right) hF₁c
    intro z ⟨hzU, hzInt⟩
    rw [hEq]
    exact ⟨hzU, hcl_sub (interior_subset hzInt)⟩
  have hO_ne : (U₁ ∩ interior (closure (C_K C₀))).Nonempty := by
    obtain ⟨z, hz⟩ := hInt_ne
    obtain ⟨w, hwInt, hwC⟩ := (mem_closure_iff_nhds.mp (interior_subset hz))
      (interior (closure (C_K C₀))) (isOpen_interior.mem_nhds hz)
    exact ⟨w, (hEq ▸ hwC).1, hwInt⟩
  obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp (hU₁o.inter isOpen_interior)
  have hWK_sub : W ∩ K ⊆ C₀.1 := by
    intro x ⟨hxW, hxK⟩
    have hx' : (⟨x, hxK⟩ : K) ∈ ((↑) : K → Fin (d * d) → ℝ) ⁻¹' W := hxW
    rw [hW_eq] at hx'
    exact hsub_CK hx'
  have hWK_ne : (W ∩ K).Nonempty := by
    obtain ⟨⟨x, hxK⟩, hxO⟩ := hO_ne
    rw [← hW_eq] at hxO
    exact ⟨x, hxO, hxK⟩
  obtain ⟨m₀, π, hinj, hφ⟩ := h𝒞.exists_injective_isOpenEmbedding_comp C₀.2.1
  let U_m : Set (Fin m₀ → ℝ) := (fun x : C₀.1 ↦ x.1 ∘ π) '' { x : C₀.1 | x.1 ∈ W }
  have hUm_o : IsOpen U_m := hφ.isOpenMap _ (hWo.preimage continuous_subtype_val)
  have hUm_ne : U_m.Nonempty := by
    obtain ⟨x, hxW, hxK⟩ := hWK_ne
    exact ⟨x ∘ π, ⟨⟨x, hWK_sub ⟨hxW, hxK⟩⟩, hxW, rfl⟩⟩
  -- Pull `G` back via `u = 1 / t` onto `(0, ε) × U_m` using `C₀.1`.
  let ε : ℝ := 1 / (max 1 (max T₀ (d : ℝ)))
  have hε : 0 < ε := by positivity
  let S₁ : Set (Fin (1 + m₀) → ℝ) :=
    { w | 0 < w 0 ∧ w 0 < ε ∧ ∃ v : Fin (d * d) → ℝ, v ∈ C₀.1 ∧
        v ∘ π = (fun i ↦ w (Fin.natAdd 1 i)) ∧
        ∃ t : ℝ, w 0 * t = 1 ∧ Fin.addCases (fun _ : Fin 1 ↦ t) v ∈ G }
  have hC₀_def : (Set.univ : Set ℝ).Definable langExp C₀.1 :=
    isSemialgebraic_definable_langExp (h𝒞.isSemialgebraic C₀.2.1)
  have hS₁_def : (Set.univ : Set ℝ).Definable langExp S₁ := by
    let Big : Set ((Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ) :=
      { z | 0 < z (Sum.inl (Sum.inl 0)) ∧ z (Sum.inl (Sum.inl 0)) < ε ∧
          (fun k ↦ z (Sum.inl (Sum.inr k))) ∈ C₀.1 ∧
          (∀ i : Fin m₀, z (Sum.inl (Sum.inr (π i))) =
            z (Sum.inl (Sum.inl (Fin.natAdd 1 i)))) ∧
          z (Sum.inl (Sum.inl 0)) * z (Sum.inr 0) = 1 ∧
          Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inr 0))
            (fun k ↦ z (Sum.inl (Sum.inr k))) ∈ G }
    have hBig_def : (Set.univ : Set ℝ).Definable langExp Big := by
      have hb1 : (Set.univ : Set ℝ).Definable langExp
          { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ |
          0 < z (Sum.inl (Sum.inl 0)) } := by
        let t0 : langExp.Term
            (((Set.univ : Set ℝ) ⊕ ((Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1)) ⊕ Fin 0) :=
          expConstTerm 0
        let tu : langExp.Term
            (((Set.univ : Set ℝ) ⊕ ((Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1)) ⊕ Fin 0) :=
          expVarTerm (Sum.inl (Sum.inl 0))
        rw [show { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ |
            0 < z (Sum.inl (Sum.inl 0)) } =
            { z | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) t0 <
              @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) tu } from by
          ext z; simp [t0, tu, realize_expConstTerm, realize_expVarTerm] ]
        exact definable_langExp_termLt t0 tu
      have hb2 : (Set.univ : Set ℝ).Definable langExp
          { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ | z (Sum.inl (Sum.inl 0)) < ε } := by
        let tu : langExp.Term
            (((Set.univ : Set ℝ) ⊕ ((Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1)) ⊕ Fin 0) :=
          expVarTerm (Sum.inl (Sum.inl 0))
        let tε : langExp.Term
            (((Set.univ : Set ℝ) ⊕ ((Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1)) ⊕ Fin 0) :=
          expConstTerm ε
        rw [show { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ |
            z (Sum.inl (Sum.inl 0)) < ε } =
            { z | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) tu <
              @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) tε } from by
          ext z; simp [tu, tε, realize_expConstTerm, realize_expVarTerm] ]
        exact definable_langExp_termLt tu tε
      have hb3 : (Set.univ : Set ℝ).Definable langExp
          { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ |
            (fun k ↦ z (Sum.inl (Sum.inr k))) ∈ C₀.1 } :=
        hC₀_def.preimage_comp (fun k ↦ Sum.inl (Sum.inr k))
      have hb4 : (Set.univ : Set ℝ).Definable langExp
          { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ |
            ∀ i : Fin m₀, z (Sum.inl (Sum.inr (π i))) =
              z (Sum.inl (Sum.inl (Fin.natAdd 1 i))) } := by
        have hset : { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ |
              ∀ i : Fin m₀, z (Sum.inl (Sum.inr (π i))) =
                z (Sum.inl (Sum.inl (Fin.natAdd 1 i))) } =
            ⋂ i : Fin m₀, { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ |
              z (Sum.inl (Sum.inr (π i))) = z (Sum.inl (Sum.inl (Fin.natAdd 1 i))) } := by
          ext z; simp
        rw [hset]
        refine Set.definable_iInter_of_finite fun i ↦ ?_
        let t1 : langExp.Term
            (((Set.univ : Set ℝ) ⊕ ((Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1)) ⊕ Fin 0) :=
          expVarTerm (Sum.inl (Sum.inr (π i)))
        let t2 : langExp.Term
            (((Set.univ : Set ℝ) ⊕ ((Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1)) ⊕ Fin 0) :=
          expVarTerm (Sum.inl (Sum.inl (Fin.natAdd 1 i)))
        rw [show { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ |
              z (Sum.inl (Sum.inr (π i))) = z (Sum.inl (Sum.inl (Fin.natAdd 1 i))) } =
            { z | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) t1 =
              @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) t2 } from by
          ext z; simp [t1, t2, realize_expVarTerm] ]
        exact definable_langExp_termEq t1 t2
      have hb5 : (Set.univ : Set ℝ).Definable langExp
          { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ |
            z (Sum.inl (Sum.inl 0)) * z (Sum.inr 0) = 1 } := by
        let tu : langExp.Term
            (((Set.univ : Set ℝ) ⊕ ((Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1)) ⊕ Fin 0) :=
          expVarTerm (Sum.inl (Sum.inl 0))
        let tt : langExp.Term
            (((Set.univ : Set ℝ) ⊕ ((Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1)) ⊕ Fin 0) :=
          expVarTerm (Sum.inr 0)
        let t1 : langExp.Term
            (((Set.univ : Set ℝ) ⊕ ((Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1)) ⊕ Fin 0) :=
          expConstTerm 1
        rw [show { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ |
              z (Sum.inl (Sum.inl 0)) * z (Sum.inr 0) = 1 } =
            { z | @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) (expMulTerm tu tt) =
              @FirstOrder.Language.Term.realize langExp ℝ realExpStructure _
                (Sum.elim (Sum.elim (↑) z) default) t1 } from by
          ext z; simp [tu, tt, t1, realize_expMulTerm, realize_expVarTerm, realize_expConstTerm] ]
        exact definable_langExp_termEq (expMulTerm tu tt) t1
      have hb6 : (Set.univ : Set ℝ).Definable langExp
          { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ |
            Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inr 0))
              (fun k ↦ z (Sum.inl (Sum.inr k))) ∈ G } := by
        let g : Fin (1 + d * d) → (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 := fun idx ↦
          if h : idx.val < 1 then Sum.inr 0 else Sum.inl (Sum.inr ⟨idx.val - 1, by omega⟩)
        have hcmp := hG_def.preimage_comp g
        have hset : { z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ |
              Fin.addCases (fun _ : Fin 1 ↦ z (Sum.inr 0))
                (fun k ↦ z (Sum.inl (Sum.inr k))) ∈ G } =
            (fun z : (Fin (1 + m₀) ⊕ Fin (d * d)) ⊕ Fin 1 → ℝ ↦ z ∘ g) ⁻¹' G := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          refine iff_of_eq (congrArg (· ∈ G) ?_)
          ext ⟨i, hi⟩
          by_cases h : i < 1
          · have hi0_val : i = 0 := by omega
            subst hi0_val; rfl
          · have hij : (⟨i, hi⟩ : Fin (1 + d * d)) = Fin.natAdd 1 ⟨i - 1, by omega⟩ := by
              apply Fin.ext; dsimp; omega
            rw [hij, Fin.addCases_right]
            dsimp only [Function.comp_apply, g]
            split_ifs with hlt
            · exfalso; dsimp at hlt; omega
            · exact congrArg (fun k ↦ z (Sum.inl (Sum.inr k))) (Fin.ext (by dsimp; omega))
        rw [hset]
        exact hcmp
      have heq : Big = { z | 0 < z (Sum.inl (Sum.inl 0)) } ∩
          ({ z | z (Sum.inl (Sum.inl 0)) < ε } ∩
            ({ z | (fun k ↦ z (Sum.inl (Sum.inr k))) ∈ C₀.1 } ∩
              ({ z | ∀ i, z (Sum.inl (Sum.inr (π i))) =
                  z (Sum.inl (Sum.inl (Fin.natAdd 1 i))) } ∩
                ({ z | z (Sum.inl (Sum.inl 0)) * z (Sum.inr 0) = 1 } ∩
                  { z | Fin.addCases (fun _ ↦ z (Sum.inr 0))
                    (fun k ↦ z (Sum.inl (Sum.inr k))) ∈ G })))) := by
        ext z; simp [Big]
      rw [heq]
      exact hb1.inter (hb2.inter (hb3.inter (hb4.inter (hb5.inter hb6))))
    have hex1 := definable_exists_elim langExp Big hBig_def
    have hex2 := definable_exists_elim langExp _ hex1
    have hset : S₁ = { w : Fin (1 + m₀) → ℝ | ∃ v : Fin (d * d) → ℝ, ∃ t : Fin 1 → ℝ,
        Sum.elim (Sum.elim w v) t ∈ Big } := by
      ext w
      simp only [S₁, Big, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨hw0, hwε, v, hvC, hvπ, t, hwt, hvG⟩
        refine ⟨v, fun _ ↦ t, hw0, hwε, hvC, fun i ↦ congrFun hvπ i, hwt, hvG⟩
      · rintro ⟨v, t, hw0, hwε, hvC, hvπ, hwt, hvG⟩
        exact ⟨hw0, hwε, v, hvC, funext hvπ, t 0, hwt, hvG⟩
    rw [hset]
    exact hex2
  -- Verify conditions (1) and (2) of `no_dense_compl_and_accumulate_zero`.
  have hno_open : ∀ u ∈ Set.Ioo 0 ε,
      ¬ ∃ V₂ ⊆ U_m, IsOpen V₂ ∧ V₂.Nonempty ∧ ∀ y ∈ V₂, Fin.addCases (fun _ ↦ u) y ∈ S₁ := by
    intro u ⟨hu0, huε⟩ ⟨V₂, hV₂U, hV₂o, hV₂ne, hV₂S⟩
    have hut : 1 / u ≥ T₀ := by
      have h1 : u < 1 / max 1 (max T₀ (d : ℝ)) := huε
      rw [ge_iff_le, le_div_iff₀ hu0, mul_comm]
      have h2 := mul_lt_mul_of_pos_right h1 (by positivity : 0 < max 1 (max T₀ (d : ℝ)))
      rw [one_div_mul_cancel (by positivity : max 1 (max T₀ (d : ℝ)) ≠ 0)] at h2
      have h3 : u * T₀ ≤ u * max 1 (max T₀ (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) hu0.le
      linarith
    let O_W : Set (Fin (d * d) → ℝ) := W ∩ (fun v : Fin (d * d) → ℝ ↦ v ∘ π) ⁻¹' V₂
    have hOW_o : IsOpen O_W :=
      hWo.inter (hV₂o.preimage (continuous_pi fun i ↦ continuous_apply (π i)))
    have hOW_ne : (O_W ∩ K).Nonempty := by
      obtain ⟨y, hyV₂⟩ := hV₂ne
      obtain ⟨⟨v, hvC⟩, hvW, hvy⟩ := hV₂U hyV₂
      exact ⟨v, ⟨hvW, by simpa [O_W, hvy] using hyV₂⟩, C₀.2.2 hvC⟩
    obtain ⟨v, ⟨hvW, hvV₂⟩, hvK, hv_nG⟩ := hKdiff_dense (1 / u) hut O_W hOW_o hOW_ne
    have hvC : v ∈ C₀.1 := hWK_sub ⟨hvW, hvK⟩
    have hmemS := hV₂S (v ∘ π) hvV₂
    simp only [S₁, Set.mem_ofPred_eq] at hmemS
    obtain ⟨_, _, v', hv'C, hv'π, t, hut_eq, hv'G⟩ := hmemS
    have hv'eq : v' = v := by
      have hsub : (⟨v', hv'C⟩ : C₀.1) = ⟨v, hvC⟩ := hφ.injective (by
        ext i
        have := congrFun hv'π i
        rw [Function.comp_apply, Fin.addCases_right] at this
        exact this)
      exact congrArg Subtype.val hsub
    have hteq : t = 1 / u := by
      have h1 : u * (1 / u) = 1 := mul_one_div_cancel hu0.ne'
      exact mul_left_cancel₀ hu0.ne' (hut_eq.trans h1.symm)
    have hG_eq : (Fin.addCases (fun _ : Fin 1 ↦ t) v' : Fin (1 + d * d) → ℝ) =
        Fin.addCases (fun _ : Fin 1 ↦ 1 / u) v := by
      ext ⟨i, hi⟩
      by_cases h : i < 1
      · have hi0 : (⟨i, hi⟩ : Fin (1 + d * d)) = Fin.castAdd (d * d) (0 : Fin 1) := by
          apply Fin.ext; dsimp; omega
        rw [hi0, Fin.addCases_left, Fin.addCases_left, hteq]
      · have hij : (⟨i, hi⟩ : Fin (1 + d * d)) = Fin.natAdd 1 ⟨i - 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hij, Fin.addCases_right, Fin.addCases_right, hv'eq]
    exact hv_nG (by change Fin.addCases (fun _ : Fin 1 ↦ 1 / u) v ∈ G; rwa [← hG_eq])
  have haccum : ∀ y ∈ U_m, ∀ δ > 0, ∀ η ∈ Set.Ioo 0 ε,
      ∃ u ∈ Set.Ioo 0 η, ∃ y' ∈ Metric.ball y δ ∩ U_m, Fin.addCases (fun _ ↦ u) y' ∈ S₁ := by
    intro y hyU δ hδ η ⟨hη0, hηε⟩
    obtain ⟨⟨v, hvC⟩, hvW, rfl⟩ := hyU
    let O_m : Set (Matrix (Fin d) (Fin d) ℝ) :=
      flattenMatrix ⁻¹' (W ∩ (fun w : Fin (d * d) → ℝ ↦ w ∘ π) ⁻¹'
        (Metric.ball (v ∘ π) δ ∩ U_m))
    have hOm_open : IsOpen O_m :=
      (hWo.inter ((Metric.isOpen_ball.inter hUm_o).preimage
        (continuous_pi fun i ↦ continuous_apply (π i)))).preimage hflat_cont
    have hvK : v ∈ K := C₀.2.2 hvC
    obtain ⟨A₀', hA₀'D, hA₀'v⟩ := hvK
    have hOm_ne : (O_m ∩ rotClosure D).Nonempty :=
      ⟨A₀', by
        simp only [O_m, Set.mem_preimage, hA₀'v, Set.mem_inter_iff]
        exact ⟨hvW, Metric.mem_ball_self hδ, ⟨⟨v, hvC⟩, hvW, rfl⟩⟩, hA₀'D⟩
    have hinf := rotation_matrix_closure_infinitely_often hCD.2.1 hOm_open hOm_ne
    let N_min : ℕ := Nat.ceil (max (1 / min η ε + 1) (max T₀ (d : ℝ)))
    obtain ⟨n, hnO, hnN⟩ := hinf.exists_gt N_min
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have h1 : 1 / min η ε + 1 ≤ (N_min : ℝ) :=
        le_trans (le_max_left _ _) (Nat.le_ceil _)
      have h2 : (N_min : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hnN
      linarith [show (0 : ℝ) < 1 / min η ε by positivity]
    have hu_lt_η : 1 / (n : ℝ) < η := by
      have h1 : 1 / min η ε < (n : ℝ) := by
        have := le_trans (le_max_left _ _)
          (Nat.le_ceil (max (1 / min η ε + 1) (max T₀ (d : ℝ))))
        have h2 : (N_min : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hnN
        linarith
      rw [one_div_lt (lt_min hη0 hε) hn_pos] at h1
      exact lt_of_lt_of_le h1 (min_le_left _ _)
    have hu_lt_ε : 1 / (n : ℝ) < ε := lt_trans hu_lt_η hηε
    have hn_T₀ : T₀ ≤ (n : ℝ) := by
      have h1 : T₀ ≤ (N_min : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_ceil _)
      exact le_trans h1 (Nat.cast_le.mpr hnN.le)
    have hn_d : d ≤ n := by
      have h1 : (d : ℝ) ≤ (N_min : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_ceil _)
      exact Nat.cast_le.mp (le_trans h1 (Nat.cast_le.mpr hnN.le))
    have hDn_mem : flattenMatrix (D ^ n) ∈ W ∩ K :=
      ⟨hnO.1, ⟨D ^ n, pow_mem_rotClosure D n, rfl⟩⟩
    have hDn_C₀ : flattenMatrix (D ^ n) ∈ C₀.1 := hWK_sub hDn_mem
    have hDn_G : Fin.addCases (fun _ : Fin 1 ↦ (n : ℝ)) (flattenMatrix (D ^ n)) ∈ G := by
      have h0 : Fin.addCases (fun _ : Fin 1 ↦ (n : ℝ)) (flattenMatrix (D ^ n)) 0 = (n : ℝ) := by
        rw [show (0 : Fin (1 + d * d)) = Fin.castAdd (d * d) (0 : Fin 1) from rfl,
          Fin.addCases_left]
      have htail : (fun k ↦ Fin.addCases (fun _ : Fin 1 ↦ (n : ℝ)) (flattenMatrix (D ^ n))
          (Fin.natAdd 1 k)) = flattenMatrix (D ^ n) := by ext k; rw [Fin.addCases_right]
      refine ⟨?_, ?_, fun x hxS ↦ ?_⟩
      · simpa only [h0] using hn_T₀
      · simpa only [htail] using hDn_mem.2
      · dsimp only
        rw [h0, htail, unflattenMatrix_flattenMatrix]
        dsimp only [Ct]
        rw [contScalingMat_pow_eq hρ_pos hE_sum hE_idem hE_orth hE_comm hE_nilp0 hE_nilp hn_d]
        rw [← hM_pow n]
        exact hℐ_pow n (hsep.2.1 hxS)
    have h0_u : Fin.addCases (fun _ : Fin 1 ↦ 1 / (n : ℝ)) (flattenMatrix (D ^ n) ∘ π) 0 =
        1 / (n : ℝ) := by
      rw [show (0 : Fin (1 + m₀)) = Fin.castAdd m₀ (0 : Fin 1) from rfl, Fin.addCases_left]
    refine ⟨1 / (n : ℝ), ⟨by positivity, hu_lt_η⟩, flattenMatrix (D ^ n) ∘ π, hnO.2, ?_⟩
    refine ⟨by simpa only [h0_u] using div_pos one_pos hn_pos,
      by simpa only [h0_u] using hu_lt_ε, flattenMatrix (D ^ n), hDn_C₀, ?_, (n : ℝ),
      by simpa only [h0_u] using one_div_mul_cancel hn_pos.ne', hDn_G⟩
    ext i; dsimp only; rw [Fin.addCases_right]
  exact no_dense_compl_and_accumulate_zero hε homin hUm_o hUm_ne
    hS₁_def hno_open haccum

end

end Papers.arxiv_2410_13053
