module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murali K. Srinivasan, "Eigenbasis for a
   weighted adjacency matrix associated with the projective geometry $B_q(n)$",
   arXiv:2407.17796, https://arxiv.org/abs/2407.17796. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17796.Diagonalizable

/-!
# Block-Tridiagonal Action of $A_n^*$ and the $Q$-Polynomial Property

Formalizes Section 4 and proves Theorem 1.2 of Srinivasan (`arXiv:2407.17796v1`):

- Inductive relations for the dual adjacency operator $\mathcal{A}_{n+1}^*$ on
  $\mathbb{C}[B_q(n)]$, $W(0)$, and $W(\chi)$ (`dualAdjOp_embedVecOp`, `dualAdjOp_thetaOp`,
  `dualAdjOp_charSubspaceMap_schubertVecEquiv`).
- Inductive verification that $\mathcal{A}_n^*(v_\beta) \in E_n(k - 1) \oplus E_n(k) \oplus
  E_n(k + 1)$ for every eigenbasis element $v_\beta \in \mathcal{B}_n$ with $N(\beta) = k$
  (`dualAdjOp_eigenVec_mem_tridiag`).
- Block-tridiagonal action $A_n^*(E_n(k)) \subseteq E_n(k - 1) \oplus E_n(k) \oplus E_n(k + 1)$
  for all $k \in \{0, \dots, n\}$ (`dualAdjOp_eigenspaceA_le`).

## Main declarations

- `dualAdjOp_embedVecOp`: $\mathcal{A}_{n+1}^*(\iota_n(v)) = \iota_n(\mathcal{A}_n^*(v))$.
- `dualAdjOp_thetaOp`: $\mathcal{A}_{n+1}^*(\theta_n(v)) = q^{-1}\,\theta_n(\mathcal{A}_n^*(v))$.
- `dualAdjOp_charSubspaceMap_schubertVecEquiv`: $\mathcal{A}_{n+2}^*(\lambda(\chi)(\mu(X)(v))) =
  q^{-1}\,\lambda(\chi)(\mu(X)(\mathcal{A}_n^*(v)))$.
- `dualAdjOp_eigenspaceA_le`: $A_n^*(E_n(k)) \subseteq E_n(k - 1) \oplus E_n(k) \oplus E_n(k + 1)$
  for $0 \le k \le n$.

## Source correspondence

Source: `main.tex` (`arXiv:2407.17796v1`), Sections 1 and 4:
- Eq. (`\label{dind1}`, lines 1162–1163): `dualAdjOp_embedVecOp`.
- Eq. (`\label{dind2}`, lines 1164–1166): `dualAdjOp_thetaOp`.
- Eq. (`\label{dind3}`, lines 1174–1177): `dualAdjOp_charSubspaceMap_schubertVecEquiv`.
- Theorem 1.2 (`\label{qp}`, lines 264–270, 1182–1296): `dualAdjOp_eigenspaceA_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17796

open scoped BigOperators Papers.arxiv_2407_17796

section DualAdjInductiveRelations

variable (F : Type*) [Field F] [Fintype F]

/-- Equation: $\mathcal{A}_{n+1}^*(\iota_n(v)) = \iota_n(\mathcal{A}_n^*(v))$
for $v \in \mathbb{C}[B_q(n)]$. -/
theorem dualAdjOp_embedVecOp (n : ℕ) (v : Submodule F (Fin n → F) → ℂ) :
    dualAdjOp F (n + 1) (embedVecOp F n v) = embedVecOp F n (dualAdjOp F n v) := by
  rw [vec_eq_sum_stdVec F v]
  simp only [map_sum, map_smul, embedVecOp_stdVec, dualAdjOp_stdVec, finrank_embedSubspace]

/-- Equation: $\mathcal{A}_{n+1}^*(\theta_n(v)) =
q^{-1}\,\theta_n(\mathcal{A}_n^*(v))$ for $v \in \mathbb{C}[B_q(n)]$. -/
theorem dualAdjOp_thetaOp (n : ℕ) (v : Submodule F (Fin n → F) → ℂ) :
    dualAdjOp F (n + 1) (thetaOp F n v) =
      (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) • thetaOp F n (dualAdjOp F n v) := by
  rw [vec_eq_sum_stdVec F v]
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  rw [smul_comm]
  congr 1
  rw [thetaOp_stdVec, map_sum (dualAdjOp F (n + 1)) (fun Y ↦ stdVec F Y),
    dualAdjOp_stdVec, map_smul, thetaOp_stdVec]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun Y hY ↦ ?_
  have hY' := (mem_geomFilter F).mp hY
  have h1 := (finrank_intersectHyperplane F ⟨Y, hY'.1⟩).1
  have h2 := finrank_partial_pos hY'.1
  change Module.finrank F (intersectHyperplane F n Y) = Module.finrank F Y - 1 at h1
  change 1 ≤ Module.finrank F Y at h2
  rw [hY'.2] at h1
  rw [dualAdjOp_stdVec, show Module.finrank F Y = Module.finrank F Z + 1 by omega, smul_smul]
  congr 1
  push_cast
  rw [pow_succ']

/-- Equation: for $\chi \in \mathcal{N}_q(n + 1)$ and $X = X(\chi)$,
$\mathcal{A}_{n+2}^*(\lambda(\chi)(\mu(X)(v))) =
q^{-1}\,\lambda(\chi)(\mu(X)(\mathcal{A}_n^*(v)))$. -/
theorem dualAdjOp_charSubspaceMap_schubertVecEquiv {n : ℕ} (χ : NontrivialChar F (n + 1))
    (hk : Module.finrank F (uniqueHyperplaneOfChar F χ) = n)
    (v : Submodule F (Fin n → F) → ℂ) :
    dualAdjOp F (n + 2)
        (charSubspaceMap F χ (schubertVecEquiv F (uniqueHyperplaneOfChar F χ) hk v)) =
      (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) •
        charSubspaceMap F χ
          (schubertVecEquiv F (uniqueHyperplaneOfChar F χ) hk (dualAdjOp F n v)) := by
  let Xχ := uniqueHyperplaneOfChar F χ
  rw [vec_eq_sum_stdVec F v]
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  rw [smul_comm]
  congr 1
  let Yt := (schubertSubmoduleMap Xχ hk Z).map Xχ.subtype
  have hYdim : Module.finrank F Yt = Module.finrank F Z :=
    ((schubertSubmoduleMap Xχ hk Z).equivMapOfInjective
      Xχ.subtype (Submodule.subtype_injective Xχ)).finrank_eq.symm.trans
      (finrank_schubertSubmoduleMap Xχ hk Z)
  change dualAdjOp F (n + 2) (charSubspaceMap F χ (schubertVecEquiv F Xχ hk (stdVec F Z))) =
    (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) •
      charSubspaceMap F χ (schubertVecEquiv F Xχ hk (dualAdjOp F n (stdVec F Z)))
  rw [schubertVecEquiv_stdVec, charSubspaceMap_stdVecSub, dualAdjOp_stdVec, map_smul, map_smul,
    schubertVecEquiv_stdVec, map_smul, charSubspaceMap_stdVecSub, smul_smul,
    ← liftHatPartial_coe F (n + 1) Yt, charProjOp_stdVec_partial,
    map_sum (dualAdjOp F (n + 2))
      (fun g : UnipotentGroup F (n + 1) ↦
        star (χ.1 ((unipotentIso F (n + 1)).symm g).toAdd) •
          stdVec F (g • liftHatPartial F (n + 1) Yt).1)]
  have hsum : (∑ g : UnipotentGroup F (n + 1),
      dualAdjOp F (n + 2)
        (star (χ.1 ((unipotentIso F (n + 1)).symm g).toAdd) •
          stdVec F (g • liftHatPartial F (n + 1) Yt).1)) =
      ((((Fintype.card F : ℝ)⁻¹) ^ (Module.finrank F Z + 1) : ℝ) : ℂ) •
        (∑ g : UnipotentGroup F (n + 1),
          star (χ.1 ((unipotentIso F (n + 1)).symm g).toAdd) •
            stdVec F (g • liftHatPartial F (n + 1) Yt).1) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_smul, dualAdjOp_stdVec, finrank_smul_partialSubspace, liftHatPartial_coe,
      finrank_liftHat, hYdim, smul_comm]
  rw [hsum, smul_smul, smul_smul]
  congr 1
  push_cast
  rw [pow_succ']
  ring

end DualAdjInductiveRelations

section QPolynomialProperty

variable (F : Type*) [Field F] [Fintype F]

private lemma mem_eigenspaceA_of_natCast {n k : ℕ} (φ : ℝ) (hk : k ≤ n)
    {v : Submodule F (Fin n → F) → ℂ}
    (hv : adjOp F n φ v = (eigenval F n φ k : ℂ) • v) :
    v ∈ eigenspaceA F n φ (k : ℤ) := by
  rw [eigenspaceA_natCast F n φ hk]
  exact Module.End.mem_eigenspace_iff.mpr hv

private lemma eigenspaceA_natCast_eq {n k : ℕ} (φ : ℝ) (hk : k ≤ n)
    {v : Submodule F (Fin n → F) → ℂ}
    (hv : v ∈ eigenspaceA F n φ (k : ℤ)) :
    adjOp F n φ v = (eigenval F n φ k : ℂ) • v := by
  rw [eigenspaceA_natCast F n φ hk] at hv
  exact Module.End.mem_eigenspace_iff.mp hv

private lemma twoByTwo_eigenspaceA_mem_sup {n r : ℕ} {φ : ℝ} (hφ : 0 < φ) (hr : r ≤ n)
    {u : Submodule F (Fin n → F) → ℂ} (hu : u ∈ eigenspaceA F n φ (r : ℤ)) (a b : ℂ) :
    a • embedVecOp F n u + b • thetaOp F n u ∈
      eigenspaceA F (n + 1) φ (r : ℤ) ⊔ eigenspaceA F (n + 1) φ ((r : ℤ) + 1) := by
  have hu_eig := eigenspaceA_natCast_eq F φ hr hu
  let w1 := (((Fintype.card F : ℝ) ^ r : ℝ) : ℂ) • embedVecOp F n u + thetaOp F n u
  let w2 := ((φ * (Fintype.card F : ℝ) ^ (n - r) : ℝ) : ℂ) • embedVecOp F n u - thetaOp F n u
  have hw1 : w1 ∈ eigenspaceA F (n + 1) φ (r : ℤ) :=
    mem_eigenspaceA_of_natCast F φ (Nat.le_succ_of_le hr)
      (adjOp_add_thetaOp_eigenvector F hr φ hu_eig)
  have hw2 : w2 ∈ eigenspaceA F (n + 1) φ ((r : ℤ) + 1) := by
    have h2 := mem_eigenspaceA_of_natCast F φ (Nat.succ_le_succ hr)
      (adjOp_sub_thetaOp_eigenvector F hr φ hu_eig)
    simpa [w2, Nat.cast_add] using h2
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < (Fintype.card F : ℝ) ^ r + φ * (Fintype.card F : ℝ) ^ (n - r) := by positivity
  let detC : ℂ := (((Fintype.card F : ℝ) ^ r : ℝ) : ℂ) * (-1 : ℂ) -
    (1 : ℂ) * ((φ * (Fintype.card F : ℝ) ^ (n - r) : ℝ) : ℂ)
  have hdet : detC ≠ 0 := by
    dsimp only [detC]
    intro h0
    have hreal :
        (Fintype.card F : ℝ) ^ r * (-1) - 1 * (φ * (Fintype.card F : ℝ) ^ (n - r)) = 0 := by
      exact_mod_cast h0
    linarith
  have hemb_eq : detC • embedVecOp F n u = (-1 : ℂ) • w1 - (1 : ℂ) • w2 := by
    dsimp [detC, w1, w2]
    module
  have hth_eq : detC • thetaOp F n u =
      (((Fintype.card F : ℝ) ^ r : ℝ) : ℂ) • w2 -
        ((φ * (Fintype.card F : ℝ) ^ (n - r) : ℝ) : ℂ) • w1 := by
    dsimp [detC, w1, w2]
    module
  let T := eigenspaceA F (n + 1) φ (r : ℤ) ⊔ eigenspaceA F (n + 1) φ ((r : ℤ) + 1)
  have hw1T : w1 ∈ T := Submodule.mem_sup_left hw1
  have hw2T : w2 ∈ T := Submodule.mem_sup_right hw2
  have hembT : embedVecOp F n u ∈ T := by
    have hm : detC • embedVecOp F n u ∈ T :=
      hemb_eq ▸ T.sub_mem (T.smul_mem _ hw1T) (T.smul_mem _ hw2T)
    simpa [smul_smul, inv_mul_cancel₀ hdet] using T.smul_mem detC⁻¹ hm
  have hthT : thetaOp F n u ∈ T := by
    have hm : detC • thetaOp F n u ∈ T :=
      hth_eq ▸ T.sub_mem (T.smul_mem _ hw2T) (T.smul_mem _ hw1T)
    simpa [smul_smul, inv_mul_cancel₀ hdet] using T.smul_mem detC⁻¹ hm
  exact T.add_mem (T.smul_mem a hembT) (T.smul_mem b hthT)

private lemma charSubspaceMap_schubertVecEquiv_mem_eigenspaceA {n : ℕ}
    (χ : NontrivialChar F (n + 1))
    (hk : Module.finrank F (uniqueHyperplaneOfChar F χ) = n) (φ : ℝ) (r : ℤ)
    {u : Submodule F (Fin n → F) → ℂ} (hu : u ∈ eigenspaceA F n φ r) :
    charSubspaceMap F χ (schubertVecEquiv F (uniqueHyperplaneOfChar F χ) hk u) ∈
      eigenspaceA F (n + 2) φ (r + 1) := by
  by_cases hr : 0 ≤ r ∧ r ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hr.1
    have hm : m ≤ n := Int.ofNat_le.mp hr.2
    have hu_eig := eigenspaceA_natCast_eq F φ hm hu
    have h1 := mem_eigenspaceA_of_natCast F φ (by omega : m + 1 ≤ n + 2) (v :=
      charSubspaceMap F χ (schubertVecEquiv F (uniqueHyperplaneOfChar F χ) hk u)) (by
        rw [charSubspaceMap_schubertVecEquiv_adjOp, hu_eig]
        simp only [map_smul, smul_smul]
        congr 1
        have hq : (Fintype.card F : ℝ) ≠ 1 :=
          ne_of_gt (Nat.one_lt_cast.mpr Fintype.one_lt_card)
        have hq1 : (Fintype.card F : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq
        have hpow : (Fintype.card F : ℝ) ^ (n + 2 - (m + 1)) =
            (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (n - m) := by
          rw [show n + 2 - (m + 1) = (n - m) + 1 by omega, pow_succ']
        have hreal : (Fintype.card F : ℝ) * eigenval F n φ m =
            eigenval F (n + 2) φ (m + 1) := by
          rw [eigenval_def, eigenval_def, hpow, pow_succ']
          field_simp
        exact_mod_cast hreal)
    simpa [Nat.cast_add] using h1
  · have hbot : eigenspaceA F n φ r = ⊥ := by
      simp only [eigenspaceA_def, hr, ↓reduceIte]
    rw [hbot, Submodule.mem_bot] at hu
    subst hu
    simp

private lemma dualAdjOp_eigenVec_mem_tridiag {φ : ℝ} (hφ : 0 < φ) :
    ∀ (n : ℕ) (α : EigenIndex F n),
      dualAdjOp F n (eigenVec F φ α) ∈
        eigenspaceA F n φ ((nonzeroCount α : ℤ) - 1) ⊔
          eigenspaceA F n φ (nonzeroCount α : ℤ) ⊔
          eigenspaceA F n φ ((nonzeroCount α : ℤ) + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro α
    cases α with
    | nil =>
      simp only [eigenVec_nil, dualAdjOp_stdVec, finrank_bot, pow_zero, Complex.ofReal_one,
        one_smul, nonzeroCount_nil, Nat.cast_zero]
      refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
      exact mem_eigenspaceA_of_natCast F φ le_rfl
        (by simpa [eigenVec_nil, nonzeroCount_nil] using adjOp_eigenVec F φ (.nil : EigenIndex F 0))
    | @zero m β =>
      set k := nonzeroCount β
      have hk : k ≤ m := nonzeroCount_le β
      have hih := ih m (Nat.lt_succ_self m) β
      obtain ⟨u12, hu12, u_p1, hu_p1, heq1⟩ := Submodule.mem_sup.mp hih
      obtain ⟨u_m1, hu_m1, u_0, hu_0, heq2⟩ := Submodule.mem_sup.mp hu12
      rw [← heq2] at heq1
      let T := eigenspaceA F (m + 1) φ ((k : ℤ) - 1) ⊔
        eigenspaceA F (m + 1) φ (k : ℤ) ⊔
        eigenspaceA F (m + 1) φ ((k : ℤ) + 1)
      have hexp : dualAdjOp F (m + 1) (eigenVec F φ (.zero β)) =
          ((((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) • embedVecOp F m u_m1 +
            (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) • thetaOp F m u_m1) +
          ((((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) • embedVecOp F m u_0 +
            (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) • thetaOp F m u_0) +
          ((((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) • embedVecOp F m u_p1 +
            (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) • thetaOp F m u_p1) := by
        rw [eigenVec_zero, map_add, map_smul, dualAdjOp_embedVecOp, dualAdjOp_thetaOp, ← heq1]
        simp only [map_add, smul_add]
        abel
      rw [nonzeroCount_zero, hexp]
      refine T.add_mem (T.add_mem ?_ ?_) ?_
      · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · have hbot : eigenspaceA F m φ ((k : ℤ) - 1) = ⊥ :=
            eigenspaceA_of_neg F φ (by omega)
          rw [hbot, Submodule.mem_bot] at hu_m1
          subst hu_m1
          simp
        · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
          have hr_le : r ≤ m := by omega
          have hu_r : u_m1 ∈ eigenspaceA F m φ (r : ℤ) := by
            have hcast : (k : ℤ) - 1 = (r : ℤ) := by omega
            rwa [hcast] at hu_m1
          have hmem := twoByTwo_eigenspaceA_mem_sup F hφ hr_le hu_r
            (((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ)
          have hcast1 : (r : ℤ) = (k : ℤ) - 1 := by omega
          rw [hcast1] at hmem
          simpa only [sub_add_cancel] using Submodule.mem_sup_left hmem
      · have hmem := twoByTwo_eigenspaceA_mem_sup F hφ hk hu_0
          (((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ)
        rcases Submodule.mem_sup.mp hmem with ⟨v1, hv1, v2, hv2, hv_eq⟩
        rw [← hv_eq]
        exact T.add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right hv1))
          (Submodule.mem_sup_right hv2)
      · by_cases hkp : k + 1 ≤ m
        · have hu_kp : u_p1 ∈ eigenspaceA F m φ ((k + 1 : ℕ) : ℤ) := by
            simpa [Nat.cast_add] using hu_p1
          have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hfactor :
              (((Fintype.card F : ℝ) ^ k : ℝ) : ℂ) • embedVecOp F m u_p1 +
                (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) • thetaOp F m u_p1 =
              (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) •
                ((((Fintype.card F : ℝ) ^ (k + 1) : ℝ) : ℂ) • embedVecOp F m u_p1 +
                  thetaOp F m u_p1) := by
            rw [smul_add, smul_smul]
            congr 2
            push_cast
            rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
          rw [hfactor]
          refine Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_)
          have h3 := mem_eigenspaceA_of_natCast F φ (by omega : k + 1 ≤ m + 1)
            (adjOp_add_thetaOp_eigenvector F hkp φ (eigenspaceA_natCast_eq F φ hkp hu_kp))
          simpa [Nat.cast_add] using h3
        · have hbot : eigenspaceA F m φ ((k : ℤ) + 1) = ⊥ :=
            eigenspaceA_of_gt F φ (by omega)
          rw [hbot, Submodule.mem_bot] at hu_p1
          subst hu_p1
          simp
    | @one m β =>
      set r := nonzeroCount β
      have hr : r ≤ m := nonzeroCount_le β
      have hih := ih m (Nat.lt_succ_self m) β
      obtain ⟨w12, hw12, w_p1, hw_p1, heq1⟩ := Submodule.mem_sup.mp hih
      obtain ⟨w_m1, hw_m1, w_0, hw_0, heq2⟩ := Submodule.mem_sup.mp hw12
      rw [← heq2] at heq1
      let T := eigenspaceA F (m + 1) φ (((r + 1 : ℕ) : ℤ) - 1) ⊔
        eigenspaceA F (m + 1) φ ((r + 1 : ℕ) : ℤ) ⊔
        eigenspaceA F (m + 1) φ (((r + 1 : ℕ) : ℤ) + 1)
      have hexp : dualAdjOp F (m + 1) (eigenVec F φ (.one β)) =
          (((φ * (Fintype.card F : ℝ) ^ (m - r) : ℝ) : ℂ) • embedVecOp F m w_m1 -
            (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) • thetaOp F m w_m1) +
          (((φ * (Fintype.card F : ℝ) ^ (m - r) : ℝ) : ℂ) • embedVecOp F m w_0 -
            (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) • thetaOp F m w_0) +
          (((φ * (Fintype.card F : ℝ) ^ (m - r) : ℝ) : ℂ) • embedVecOp F m w_p1 -
            (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) • thetaOp F m w_p1) := by
        rw [eigenVec_one, map_sub, map_smul, dualAdjOp_embedVecOp, dualAdjOp_thetaOp, ← heq1]
        simp only [map_add, smul_add]
        abel
      rw [nonzeroCount_one, hexp]
      refine T.add_mem (T.add_mem ?_ ?_) ?_
      · rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · have hbot : eigenspaceA F m φ ((r : ℤ) - 1) = ⊥ :=
            eigenspaceA_of_neg F φ (by omega)
          rw [hbot, Submodule.mem_bot] at hw_m1
          subst hw_m1
          simp
        · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
          have hs_le : s ≤ m := by omega
          have hw_s : w_m1 ∈ eigenspaceA F m φ (s : ℤ) := by
            have hcast : (r : ℤ) - 1 = (s : ℤ) := by omega
            rwa [hcast] at hw_m1
          have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hpow_sC : (Fintype.card F : ℂ) ^ (m - s) =
              (Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ (m - r) := by
            rw [show m - s = (m - r) + 1 by omega, pow_succ']
          have hfactor :
              ((φ * (Fintype.card F : ℝ) ^ (m - r) : ℝ) : ℂ) • embedVecOp F m w_m1 -
                (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) • thetaOp F m w_m1 =
              (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) •
                (((φ * (Fintype.card F : ℝ) ^ (m - s) : ℝ) : ℂ) • embedVecOp F m w_m1 -
                  thetaOp F m w_m1) := by
            rw [smul_sub, smul_smul]
            congr 2
            push_cast
            rw [← mul_assoc, mul_comm (Fintype.card F : ℂ)⁻¹ (φ : ℂ), mul_assoc]
            congr 1
            rw [hpow_sC, ← mul_assoc, inv_mul_cancel₀ hqC, one_mul]
          rw [hfactor]
          have h3 := mem_eigenspaceA_of_natCast F φ (Nat.succ_le_succ hs_le)
            (adjOp_sub_thetaOp_eigenvector F hs_le φ (eigenspaceA_natCast_eq F φ hs_le hw_s))
          have hcast3 : ((s + 1 : ℕ) : ℤ) = ((r + 1 : ℕ) : ℤ) - 1 := by omega
          rw [hcast3] at h3
          exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.smul_mem _ _ h3))
      · have hmem := twoByTwo_eigenspaceA_mem_sup F hφ hr hw_0
          ((φ * (Fintype.card F : ℝ) ^ (m - r) : ℝ) : ℂ) (-(((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ))
        have hcast1 : (r : ℤ) = ((r + 1 : ℕ) : ℤ) - 1 := by omega
        rw [hcast1] at hmem
        have hmem' : ((φ * (Fintype.card F : ℝ) ^ (m - r) : ℝ) : ℂ) • embedVecOp F m w_0 -
            (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) • thetaOp F m w_0 ∈
            eigenspaceA F (m + 1) φ (((r + 1 : ℕ) : ℤ) - 1) ⊔
              eigenspaceA F (m + 1) φ ((r + 1 : ℕ) : ℤ) := by
          simpa [sub_eq_add_neg, neg_smul, sub_add_cancel] using hmem
        exact Submodule.mem_sup_left hmem'
      · by_cases hrp : r + 1 ≤ m
        · have hw_rp : w_p1 ∈ eigenspaceA F m φ ((r + 1 : ℕ) : ℤ) := by
            simpa [Nat.cast_add] using hw_p1
          have hmem := twoByTwo_eigenspaceA_mem_sup F hφ hrp hw_rp
            ((φ * (Fintype.card F : ℝ) ^ (m - r) : ℝ) : ℂ) (-(((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ))
          rcases Submodule.mem_sup.mp hmem with ⟨v1, hv1, v2, hv2, hv_eq⟩
          have hv_eq' : ((φ * (Fintype.card F : ℝ) ^ (m - r) : ℝ) : ℂ) • embedVecOp F m w_p1 -
              (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) • thetaOp F m w_p1 = v1 + v2 := by
            simpa [sub_eq_add_neg, neg_smul] using hv_eq.symm
          rw [hv_eq']
          exact T.add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right hv1))
            (Submodule.mem_sup_right hv2)
        · have hbot : eigenspaceA F m φ ((r : ℤ) + 1) = ⊥ :=
            eigenspaceA_of_gt F φ (by omega)
          rw [hbot, Submodule.mem_bot] at hw_p1
          subst hw_p1
          simp
    | @char m β χ =>
      set r := nonzeroCount β
      have hih := ih m (by omega) β
      obtain ⟨u12, hu12, u_p1, hu_p1, heq1⟩ := Submodule.mem_sup.mp hih
      obtain ⟨u_m1, hu_m1, u_0, hu_0, heq2⟩ := Submodule.mem_sup.mp hu12
      rw [← heq2] at heq1
      let hk : Module.finrank F (uniqueHyperplaneOfChar F χ) = m := by
        simpa using (uniqueHyperplaneOfChar_spec F χ).1
      let Φ := fun u : Submodule F (Fin m → F) → ℂ ↦
        charSubspaceMap F χ (schubertVecEquiv F (uniqueHyperplaneOfChar F χ) hk u)
      have hexp : dualAdjOp F (m + 2) (eigenVec F φ (.char β χ)) =
          (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) • (Φ u_m1 + Φ u_0 + Φ u_p1) := by
        rw [eigenVec_char]
        change dualAdjOp F (m + 2) (Φ (eigenVec F φ β)) = _
        rw [dualAdjOp_charSubspaceMap_schubertVecEquiv, ← heq1]
        simp only [Φ, map_add]
      rw [nonzeroCount_char, hexp]
      let T := eigenspaceA F (m + 2) φ (((r + 1 : ℕ) : ℤ) - 1) ⊔
        eigenspaceA F (m + 2) φ ((r + 1 : ℕ) : ℤ) ⊔
        eigenspaceA F (m + 2) φ (((r + 1 : ℕ) : ℤ) + 1)
      refine T.smul_mem _ (T.add_mem (T.add_mem ?_ ?_) ?_)
      · have hm1 := charSubspaceMap_schubertVecEquiv_mem_eigenspaceA F χ hk φ ((r : ℤ) - 1) hu_m1
        have hcast : (r : ℤ) - 1 + 1 = ((r + 1 : ℕ) : ℤ) - 1 := by omega
        rw [hcast] at hm1
        exact Submodule.mem_sup_left (Submodule.mem_sup_left hm1)
      · have h0 := charSubspaceMap_schubertVecEquiv_mem_eigenspaceA F χ hk φ (r : ℤ) hu_0
        have hcast : (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) := by omega
        rw [hcast] at h0
        exact Submodule.mem_sup_left (Submodule.mem_sup_right h0)
      · have hp1 := charSubspaceMap_schubertVecEquiv_mem_eigenspaceA F χ hk φ ((r : ℤ) + 1) hu_p1
        have hcast : (r : ℤ) + 1 + 1 = ((r + 1 : ℕ) : ℤ) + 1 := by omega
        rw [hcast] at hp1
        exact Submodule.mem_sup_right hp1

/-- Theorem 1.2: for $\varphi > 0$ and $0 \le k \le n$, the dual adjacency
operator $A_n^*$ acts block-tridiagonally on the eigenspaces of $A_n$:
$$A_n^*(E_n(k)) \subseteq E_n(k - 1) \oplus E_n(k) \oplus E_n(k + 1).$$ -/
theorem dualAdjOp_eigenspaceA_le (n : ℕ) {φ : ℝ} (hφ : 0 < φ) {k : ℕ} (hk : k ≤ n) :
    Submodule.map (dualAdjOp F n) (eigenspaceA F n φ (k : ℤ)) ≤
      eigenspaceA F n φ ((k : ℤ) - 1) ⊔
        eigenspaceA F n φ (k : ℤ) ⊔
        eigenspaceA F n φ ((k : ℤ) + 1) := by
  classical
  rintro _ ⟨v, hv, rfl⟩
  let b := basis_eigenVec F hφ n
  have hw_rep := b.sum_repr v
  have hcoeff0 : ∀ α : EigenIndex F n, nonzeroCount α ≠ k → b.repr v α = 0 := by
    intro α hne
    have heig := eigenspaceA_natCast_eq F φ hk hv
    have hrepr_sum : ∀ s : Finset (EigenIndex F n),
        b.repr (∑ β ∈ s, b.repr v β • adjOp F n φ (b β)) α =
          ∑ β ∈ s, b.repr v β * b.repr (adjOp F n φ (b β)) α := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert β s hβ ihs =>
        rw [Finset.sum_insert hβ, map_add, map_smul, Finsupp.add_apply,
          Finsupp.smul_apply, smul_eq_mul, ihs, Finset.sum_insert hβ]
    have hlhs : b.repr (adjOp F n φ v) α =
        (eigenval F n φ (nonzeroCount α) : ℂ) * b.repr v α := by
      conv_lhs => rw [← hw_rep]
      rw [map_sum]
      simp_rw [map_smul]
      rw [hrepr_sum, Finset.sum_eq_single α]
      · have hbα : adjOp F n φ (b α) = (eigenval F n φ (nonzeroCount α) : ℂ) • b α := by
          dsimp only [b]
          rw [basis_eigenVec_apply]
          exact adjOp_eigenVec F φ α
        rw [hbα, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, mul_comm]
      · intro β _ hβα
        have hbβ : adjOp F n φ (b β) = (eigenval F n φ (nonzeroCount β) : ℂ) • b β := by
          dsimp only [b]
          rw [basis_eigenVec_apply]
          exact adjOp_eigenVec F φ β
        rw [hbβ, map_smul, Finsupp.smul_apply, b.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hβα), smul_eq_mul, mul_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ α) hm
    have hrhs : b.repr (adjOp F n φ v) α = (eigenval F n φ k : ℂ) * b.repr v α := by
      rw [heig, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hlhs] at hrhs
    have hdiff : ((eigenval F n φ (nonzeroCount α) : ℂ) - (eigenval F n φ k : ℂ)) *
        b.repr v α = 0 := by
      linear_combination hrhs
    refine (mul_eq_zero.mp hdiff).resolve_left fun h0 ↦ hne ?_
    have hreal : eigenval F n φ (nonzeroCount α) = eigenval F n φ k := by
      exact_mod_cast sub_eq_zero.mp h0
    exact eigenval_injective F hφ (nonzeroCount_le α) hk hreal
  rw [← hw_rep, map_sum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  by_cases hαk : nonzeroCount α = k
  · simp only [map_smul, b, basis_eigenVec_apply]
    refine Submodule.smul_mem _ _ ?_
    simpa [hαk] using dualAdjOp_eigenVec_mem_tridiag F hφ n α
  · simp [hcoeff0 α hαk]

end QPolynomialProperty

end Papers.arxiv_2407_17796
