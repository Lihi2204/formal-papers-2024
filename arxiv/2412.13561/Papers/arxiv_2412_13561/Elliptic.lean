module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan John Gerrard, Kohei Motegi, Kazumitsu
   Sakai, "Higher rank elliptic partition functions and multisymmetric elliptic functions",
   arXiv:2412.13561 (v1), https://arxiv.org/abs/2412.13561, DOI:
   https://doi.org/10.1016/j.nuclphysb.2025.116805. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13561.EllipticWeight
import Mathlib.Tactic.Ring

/-!
# Nested Elliptic Korepin Uniqueness

Formalizes the nested Izergin--Korepin uniqueness principle (`eq_of_korepin_ell`) for the elliptic
$\mathfrak{gl}_{M+1}$ partition function of Gerrard--Motegi--Sakai (`arXiv:2412.13561v1`,
Section 3.2), via lexicographic induction on `(m, L_top)` and Felder--Schorr elliptic
interpolation (`felder_schorr_uniqueness`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_13561.eq_of_korepin_ell`: nested elliptic Korepin uniqueness for families
  satisfying the theta-space membership, top-layer permutation symmetry, Case A and Case B
  recursions, initial-condition reductions, and empty-top-layer reductions.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_13561

private theorem topSiteCoord_last_eq_topRight_ell {m : ℕ} (L_I : Fin m → ℕ) (L' : ℕ) :
    topSiteCoord L_I (Fin.last L') = topRightCoord L_I (L' + 1) := by
  rw [topSiteCoord_def, leftOffset_last, topRightCoord_def, Fin.val_last]; omega

private theorem elliptic_caseA_interp {τ γ : ℂ} (hτ : 0 < τ.im) {m : ℕ}
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_top : Fin (L' + 1) → ℂ) (I : Fin (m + 1) → Finset ℕ) {lam : Fin (m + 2) → ℂ}
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last m))
    (hlam : IsGenericDynParam τ γ lam)
    (hz : ∀ a b, a ≠ b →
      z (Fin.last m) a - z (Fin.last m) b ∉ EllipticGamma.periodLattice τ)
    {P Q : ℂ → ℂ}
    (hP : P ∈ EllipticGamma.thetaSpace τ (k (Fin.last m))
      (psiEllTopChar τ γ k L_I L_II L' z I lam hτ))
    (hQ : Q ∈ EllipticGamma.thetaSpace τ (k (Fin.last m))
      (psiEllTopChar τ γ k L_I L_II L' z I lam hτ))
    (heval : ∀ j : Fin (k (Fin.last m)), P (z (Fin.last m) j - γ) = Q (z (Fin.last m) j - γ)) :
    P (w_top (Fin.last L')) = Q (w_top (Fin.last L')) := by
  let y : Fin (k (Fin.last m)) → ℂ := fun j ↦ z (Fin.last m) j - γ
  have hy_sep : ∀ j l : Fin (k (Fin.last m)), j ≠ l →
      y j - y l ∉ EllipticGamma.periodLattice τ := fun j l hjl ↦ by
    have hsub : y j - y l = z (Fin.last m) j - z (Fin.last m) l := by dsimp only [y]; ring
    rw [hsub]
    exact hz j l hjl
  set c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
  have hc : c ≠ Fin.last (m + 1) := by
    dsimp only [c]; rw [topSiteCoord_last_eq_topRight_ell]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr
      (not_not.mpr hmem)
  have hy_sum : (∑ j : Fin (k (Fin.last m)), y j) -
      psiEllTopAlpha τ γ k L_I L_II L' z I lam ∉ EllipticGamma.periodLattice τ := by
    let C := colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
      (Fin.last m) (topRightCoord L_I (L' + 1)) c
    have hsum : (∑ j : Fin (k (Fin.last m)), y j) =
        (∑ j : Fin (k (Fin.last m)), z (Fin.last m) j) - (k (Fin.last m) : ℂ) * γ := by
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hdiff : (∑ j : Fin (k (Fin.last m)), y j) -
          psiEllTopAlpha τ γ k L_I L_II L' z I lam =
        lam c - lam (Fin.last (m + 1)) +
          (((L' + 1 : ℤ) - (C : ℤ) - (k (Fin.last m) : ℤ) : ℤ) : ℂ) * γ := by
      rw [hsum, psiEllTopAlpha_def]
      dsimp only [c, C]
      push_cast
      ring
    rw [hdiff]
    exact (isGenericDynParam_iff τ γ lam).mp hlam c (Fin.last (m + 1)) hc _
  exact felder_schorr_uniqueness_apply hτ (psiEllTopChar_one τ γ k L_I L_II L' z I lam hτ)
    (psiEllTopChar_tau τ γ k L_I L_II L' z I lam hτ) hP hQ hy_sep hy_sum heval
    (w_top (Fin.last L'))

/-- Nested elliptic Korepin uniqueness (Section 3.2): for fixed `τ, γ : ℂ` with `0 < τ.im`,
any two families `F` and `G` satisfying theta-space membership (`ThetaSpace`), top-layer
permutation symmetry, Case A and Case B recursions, initial-condition reductions, and
empty-top-layer reductions coincide on every Foda--Manabe label tuple `I`, generic dynamical
parameter `lam`, and lattice-separated spectral tuple `z`. -/
theorem eq_of_korepin_ell (τ γ : ℂ) (hτ : 0 < τ.im)
    (F G : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ),
      ((p : Fin (m + 1)) → Fin (k p) → ℂ) →
      ((q : Fin m) → Fin (L_I q) → ℂ) →
      ((q : Fin m) → Fin (L_II q) → ℂ) →
      (Fin L_top → ℂ) → (Fin (m + 1) → Finset ℕ) → (Fin (m + 2) → ℂ) → ℂ)
    (hF_topZero : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (L_I L_II : Fin (m' + 1) → ℕ)
      (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ) (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
      (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ) (w_top : Fin 0 → ℂ)
      (I : Fin (m' + 2) → Finset ℕ) (lam : Fin (m' + 3) → ℂ),
      IsFodaManabeLabel k L_I L_II 0 I →
      let lamNext : Fin (m' + 2) → ℂ :=
        Fin.init (shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II 0 I) lam
          (Fin.last m').castSucc)
      F k L_I L_II 0 z w_I w_II w_top I lam =
        F (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
          (fun q a ↦ z q.castSucc (Fin.cast (initK_apply k q) a))
          (fun q j ↦ w_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
          (fun q j ↦ w_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
          (mergedVarFin (w_I (Fin.last m')) Fin.elim0 (w_II (Fin.last m')) ∘
            Fin.cast (topZeroL_top_def L_I L_II))
          (topZeroLabel I) lamNext)
    (hG_topZero : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (L_I L_II : Fin (m' + 1) → ℕ)
      (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ) (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
      (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ) (w_top : Fin 0 → ℂ)
      (I : Fin (m' + 2) → Finset ℕ) (lam : Fin (m' + 3) → ℂ),
      IsFodaManabeLabel k L_I L_II 0 I →
      let lamNext : Fin (m' + 2) → ℂ :=
        Fin.init (shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II 0 I) lam
          (Fin.last m').castSucc)
      G k L_I L_II 0 z w_I w_II w_top I lam =
        G (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
          (fun q a ↦ z q.castSucc (Fin.cast (initK_apply k q) a))
          (fun q j ↦ w_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
          (fun q j ↦ w_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
          (mergedVarFin (w_I (Fin.last m')) Fin.elim0 (w_II (Fin.last m')) ∘
            Fin.cast (topZeroL_top_def L_I L_II))
          (topZeroLabel I) lamNext)
    (hF_zero_topZero : ∀ (k : Fin 1 → ℕ) (z : (p : Fin 1) → Fin (k p) → ℂ)
      (w_top : Fin 0 → ℂ) (I : Fin 1 → Finset ℕ) (lam : Fin 2 → ℂ),
      IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 I →
      F k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 z
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam = 1)
    (hG_zero_topZero : ∀ (k : Fin 1 → ℕ) (z : (p : Fin 1) → Fin (k p) → ℂ)
      (w_top : Fin 0 → ℂ) (I : Fin 1 → Finset ℕ) (lam : Fin 2 → ℂ),
      IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 I →
      G k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 z
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam = 1)
    (hF_caseB : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
      (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_I : (q : Fin m) → Fin (L_I q) → ℂ)
      (w_II : (q : Fin m) → Fin (L_II q) → ℂ) (w_top : Fin (L' + 1) → ℂ)
      (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∉ I (Fin.last m) →
      F k L_I L_II (L' + 1) z w_I w_II w_top I lam =
        (∏ a : Fin (k (Fin.last m)),
            ellipticTheta τ (z (Fin.last m) a - w_top (Fin.last L') - γ)) *
          F k L_I L_II L' z w_I w_II (Fin.init w_top) (caseBLabel L_I (L' + 1) I) lam)
    (hG_caseB : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
      (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_I : (q : Fin m) → Fin (L_I q) → ℂ)
      (w_II : (q : Fin m) → Fin (L_II q) → ℂ) (w_top : Fin (L' + 1) → ℂ)
      (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∉ I (Fin.last m) →
      G k L_I L_II (L' + 1) z w_I w_II w_top I lam =
        (∏ a : Fin (k (Fin.last m)),
            ellipticTheta τ (z (Fin.last m) a - w_top (Fin.last L') - γ)) *
          G k L_I L_II L' z w_I w_II (Fin.init w_top) (caseBLabel L_I (L' + 1) I) lam)
    (hF_initCond : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) = 1)
      (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ) (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ)
      (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
      (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ) (w_top : Fin (L' + 1) → ℂ)
      (I : Fin (m' + 2) → Finset ℕ) {lam : Fin (m' + 3) → ℂ},
      IsGenericDynParam τ γ lam →
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)) →
      let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
      let M1 := Fin.last (m' + 2)
      let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
      let lamNext : Fin (m' + 2) → ℂ :=
        Fin.init (shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II (L' + 1) I) lam
          (Fin.last m').castSucc)
      F k L_I L_II (L' + 1) z w_I w_II w_top I lam =
        (ellipticTheta τ γ *
            ellipticTheta τ (z (Fin.last (m' + 1)) a0 - w_top (Fin.last L') +
              lam M1 - lam c - γ * (L' : ℂ)) /
            ellipticTheta τ (lam c - lam M1)) *
          (∏ j : Fin L', ellipticTheta τ (z (Fin.last (m' + 1)) a0 - w_top j.castSucc)) *
          F (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
            (fun q a ↦ z q.castSucc (Fin.cast (initK_apply k q) a))
            (fun q j ↦ w_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
            (fun q j ↦ w_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
            (mergedVarFin (w_I (Fin.last m')) (fun _ : Fin 1 ↦ z (Fin.last (m' + 1)) a0)
              (w_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
            (initCondLabel L_I (L' + 1) I) lamNext)
    (hG_initCond : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) = 1)
      (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ) (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ)
      (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
      (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ) (w_top : Fin (L' + 1) → ℂ)
      (I : Fin (m' + 2) → Finset ℕ) {lam : Fin (m' + 3) → ℂ},
      IsGenericDynParam τ γ lam →
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)) →
      let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
      let M1 := Fin.last (m' + 2)
      let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
      let lamNext : Fin (m' + 2) → ℂ :=
        Fin.init (shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II (L' + 1) I) lam
          (Fin.last m').castSucc)
      G k L_I L_II (L' + 1) z w_I w_II w_top I lam =
        (ellipticTheta τ γ *
            ellipticTheta τ (z (Fin.last (m' + 1)) a0 - w_top (Fin.last L') +
              lam M1 - lam c - γ * (L' : ℂ)) /
            ellipticTheta τ (lam c - lam M1)) *
          (∏ j : Fin L', ellipticTheta τ (z (Fin.last (m' + 1)) a0 - w_top j.castSucc)) *
          G (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
            (fun q a ↦ z q.castSucc (Fin.cast (initK_apply k q) a))
            (fun q j ↦ w_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
            (fun q j ↦ w_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
            (mergedVarFin (w_I (Fin.last m')) (fun _ : Fin 1 ↦ z (Fin.last (m' + 1)) a0)
              (w_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
            (initCondLabel L_I (L' + 1) I) lamNext)
    (hF_zero_initCond : ∀ (k : Fin 1 → ℕ) (hk : k 0 = 1) (L' : ℕ)
      (z : (p : Fin 1) → Fin (k p) → ℂ) (w_top : Fin (L' + 1) → ℂ) (I : Fin 1 → Finset ℕ)
      {lam : Fin 2 → ℂ}, IsGenericDynParam τ γ lam →
      IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I →
      L' + 1 ∈ I 0 →
      let a0 : Fin (k 0) := Fin.cast hk.symm 0
      F k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) z
          (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam =
        (ellipticTheta τ γ *
            ellipticTheta τ (z 0 a0 - w_top (Fin.last L') + lam 1 - lam 0 - γ * (L' : ℂ)) /
            ellipticTheta τ (lam 0 - lam 1)) *
          ∏ j : Fin L', ellipticTheta τ (z 0 a0 - w_top j.castSucc))
    (hG_zero_initCond : ∀ (k : Fin 1 → ℕ) (hk : k 0 = 1) (L' : ℕ)
      (z : (p : Fin 1) → Fin (k p) → ℂ) (w_top : Fin (L' + 1) → ℂ) (I : Fin 1 → Finset ℕ)
      {lam : Fin 2 → ℂ}, IsGenericDynParam τ γ lam →
      IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I →
      L' + 1 ∈ I 0 →
      let a0 : Fin (k 0) := Fin.cast hk.symm 0
      G k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) z
          (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam =
        (ellipticTheta τ γ *
            ellipticTheta τ (z 0 a0 - w_top (Fin.last L') + lam 1 - lam 0 - γ * (L' : ℂ)) /
            ellipticTheta τ (lam 0 - lam 1)) *
          ∏ j : Fin L', ellipticTheta τ (z 0 a0 - w_top j.castSucc))
    (hF_theta : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
      (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_I : (q : Fin m) → Fin (L_I q) → ℂ)
      (w_II : (q : Fin m) → Fin (L_II q) → ℂ) (w_top : Fin (L' + 1) → ℂ)
      (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last m) →
      IsGenericDynParam τ γ lam →
      (fun w : ℂ ↦ F k L_I L_II (L' + 1) z w_I w_II
          (Function.update w_top (Fin.last L') w) I lam) ∈
        EllipticGamma.thetaSpace τ (k (Fin.last m))
          (psiEllTopChar τ γ k L_I L_II L' z I lam hτ))
    (hG_theta : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
      (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_I : (q : Fin m) → Fin (L_I q) → ℂ)
      (w_II : (q : Fin m) → Fin (L_II q) → ℂ) (w_top : Fin (L' + 1) → ℂ)
      (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ),
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last m) →
      IsGenericDynParam τ γ lam →
      (fun w : ℂ ↦ G k L_I L_II (L' + 1) z w_I w_II
          (Function.update w_top (Fin.last L') w) I lam) ∈
        EllipticGamma.thetaSpace τ (k (Fin.last m))
          (psiEllTopChar τ γ k L_I L_II L' z I lam hτ))
    (hF_perm : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
      (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_I : (q : Fin m) → Fin (L_I q) → ℂ)
      (w_II : (q : Fin m) → Fin (L_II q) → ℂ) (w_top : Fin L_top → ℂ)
      (I : Fin (m + 1) → Finset ℕ) {lam : Fin (m + 2) → ℂ},
      IsGenericDynParam τ γ lam →
      ∀ σ : Equiv.Perm (Fin (k (Fin.last m))),
      F k L_I L_II L_top
          (Function.update z (Fin.last m) (z (Fin.last m) ∘ σ)) w_I w_II w_top I lam =
        F k L_I L_II L_top z w_I w_II w_top I lam)
    (hG_perm : ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
      (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_I : (q : Fin m) → Fin (L_I q) → ℂ)
      (w_II : (q : Fin m) → Fin (L_II q) → ℂ) (w_top : Fin L_top → ℂ)
      (I : Fin (m + 1) → Finset ℕ) {lam : Fin (m + 2) → ℂ},
      IsGenericDynParam τ γ lam →
      ∀ σ : Equiv.Perm (Fin (k (Fin.last m))),
      G k L_I L_II L_top
          (Function.update z (Fin.last m) (z (Fin.last m) ∘ σ)) w_I w_II w_top I lam =
        G k L_I L_II L_top z w_I w_II w_top I lam)
    (hF_caseA_succ : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (k' : ℕ)
      (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
      (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ),
      (∀ a b, a ≠ b →
        z (Fin.last (m' + 1)) a - z (Fin.last (m' + 1)) b ∉ EllipticGamma.periodLattice τ) →
      ∀ (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
        (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ) (w_top : Fin (L' + 1) → ℂ)
        (I : Fin (m' + 2) → Finset ℕ) {lam : Fin (m' + 3) → ℂ},
      IsGenericDynParam τ γ lam →
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)) →
      w_top (Fin.last L') = z (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) - γ →
      ∀ (zNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → ℂ),
      (∀ (a : Fin (caseAK k (Fin.last (m' + 1))))
        (b : Fin (k (Fin.last (m' + 1)))),
        a.1 = b.1 → zNew (Fin.last (m' + 1)) a = z (Fin.last (m' + 1)) b) →
      (∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc)) (b : Fin (k q.castSucc)),
        a.1 = b.1 → zNew q.castSucc a = z q.castSucc b) →
      ∀ (w_IINew : (q : Fin (m' + 1)) → Fin (caseAL_II L_II q) → ℂ),
      (∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
        (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
        w_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ ℂ)
          (z (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (w_II (Fin.last m')) idx') →
      (∀ (q : Fin m') (idx : Fin (caseAL_II L_II q.castSucc))
        (idx' : Fin (L_II q.castSucc)), idx.1 = idx'.1 →
        w_IINew q.castSucc idx = w_II q.castSucc idx') →
      let M1 := Fin.last (m' + 2)
      let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
      let zM : Fin (k' + 1) → ℂ := z (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
      let C := colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
        (Fin.last (m' + 1)) (topRightCoord L_I (L' + 1)) c
      F k L_I L_II (L' + 1) z w_I w_II w_top I lam =
        (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
          (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
          (ellipticTheta τ γ *
            ellipticTheta τ (lam M1 - lam c +
              γ * (((k (Fin.last (m' + 1)) : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
            ellipticTheta τ (lam c - lam M1 + γ * ((1 - (C : ℤ)) : ℂ))) *
          F (caseAK k) L_I (caseAL_II L_II) L' zNew w_I w_IINew (Fin.init w_top)
            (caseALabel L_I (L' + 1) I) lam)
    (hG_caseA_succ : ∀ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (k' : ℕ)
      (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
      (z : (p : Fin (m' + 2)) → Fin (k p) → ℂ),
      (∀ a b, a ≠ b →
        z (Fin.last (m' + 1)) a - z (Fin.last (m' + 1)) b ∉ EllipticGamma.periodLattice τ) →
      ∀ (w_I : (q : Fin (m' + 1)) → Fin (L_I q) → ℂ)
        (w_II : (q : Fin (m' + 1)) → Fin (L_II q) → ℂ) (w_top : Fin (L' + 1) → ℂ)
        (I : Fin (m' + 2) → Finset ℕ) {lam : Fin (m' + 3) → ℂ},
      IsGenericDynParam τ γ lam →
      IsFodaManabeLabel k L_I L_II (L' + 1) I →
      topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)) →
      w_top (Fin.last L') = z (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) - γ →
      ∀ (zNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → ℂ),
      (∀ (a : Fin (caseAK k (Fin.last (m' + 1))))
        (b : Fin (k (Fin.last (m' + 1)))),
        a.1 = b.1 → zNew (Fin.last (m' + 1)) a = z (Fin.last (m' + 1)) b) →
      (∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc)) (b : Fin (k q.castSucc)),
        a.1 = b.1 → zNew q.castSucc a = z q.castSucc b) →
      ∀ (w_IINew : (q : Fin (m' + 1)) → Fin (caseAL_II L_II q) → ℂ),
      (∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
        (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
        w_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ ℂ)
          (z (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (w_II (Fin.last m')) idx') →
      (∀ (q : Fin m') (idx : Fin (caseAL_II L_II q.castSucc))
        (idx' : Fin (L_II q.castSucc)), idx.1 = idx'.1 →
        w_IINew q.castSucc idx = w_II q.castSucc idx') →
      let M1 := Fin.last (m' + 2)
      let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
      let zM : Fin (k' + 1) → ℂ := z (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
      let C := colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
        (Fin.last (m' + 1)) (topRightCoord L_I (L' + 1)) c
      G k L_I L_II (L' + 1) z w_I w_II w_top I lam =
        (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
          (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
          (ellipticTheta τ γ *
            ellipticTheta τ (lam M1 - lam c +
              γ * (((k (Fin.last (m' + 1)) : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
            ellipticTheta τ (lam c - lam M1 + γ * ((1 - (C : ℤ)) : ℂ))) *
          G (caseAK k) L_I (caseAL_II L_II) L' zNew w_I w_IINew (Fin.init w_top)
            (caseALabel L_I (L' + 1) I) lam)
    (hF_caseA_zero : ∀ (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1) (L' : ℕ)
      (z : (p : Fin 1) → Fin (k p) → ℂ),
      (∀ a b, a ≠ b → z 0 a - z 0 b ∉ EllipticGamma.periodLattice τ) →
      ∀ (w_top : Fin (L' + 1) → ℂ) (I : Fin 1 → Finset ℕ) {lam : Fin 2 → ℂ},
      IsGenericDynParam τ γ lam →
      IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I →
      L' + 1 ∈ I 0 →
      w_top (Fin.last L') = z 0 (Fin.cast hk.symm (Fin.last k')) - γ →
      ∀ (zNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → ℂ),
      (∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → zNew 0 a = z 0 b) →
      let zM : Fin (k' + 1) → ℂ := z 0 ∘ Fin.cast hk.symm
      let C := colorCount (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1)
        (colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I) 0 (L' + 1) 0
      F k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) z
          (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam =
        (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
          (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
          (ellipticTheta τ γ *
            ellipticTheta τ (lam 1 - lam 0 +
              γ * (((k 0 : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
            ellipticTheta τ (lam 0 - lam 1 + γ * ((1 - (C : ℤ)) : ℂ))) *
          F (fun _ ↦ k 0 - 1) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) L' zNew
            (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (Fin.init w_top)
            (caseALabelZero (L' + 1) I) lam)
    (hG_caseA_zero : ∀ (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1) (L' : ℕ)
      (z : (p : Fin 1) → Fin (k p) → ℂ),
      (∀ a b, a ≠ b → z 0 a - z 0 b ∉ EllipticGamma.periodLattice τ) →
      ∀ (w_top : Fin (L' + 1) → ℂ) (I : Fin 1 → Finset ℕ) {lam : Fin 2 → ℂ},
      IsGenericDynParam τ γ lam →
      IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I →
      L' + 1 ∈ I 0 →
      w_top (Fin.last L') = z 0 (Fin.cast hk.symm (Fin.last k')) - γ →
      ∀ (zNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → ℂ),
      (∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → zNew 0 a = z 0 b) →
      let zM : Fin (k' + 1) → ℂ := z 0 ∘ Fin.cast hk.symm
      let C := colorCount (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1)
        (colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I) 0 (L' + 1) 0
      G k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) z
          (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam =
        (∏ j : Fin L', ellipticTheta τ (zM (Fin.last k') - w_top j.castSucc)) *
          (∏ a : Fin k', ellipticTheta τ (zM a.castSucc - zM (Fin.last k') + γ)) *
          (ellipticTheta τ γ *
            ellipticTheta τ (lam 1 - lam 0 +
              γ * (((k 0 : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
            ellipticTheta τ (lam 0 - lam 1 + γ * ((1 - (C : ℤ)) : ℂ))) *
          G (fun _ ↦ k 0 - 1) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) L' zNew
            (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (Fin.init w_top)
            (caseALabelZero (L' + 1) I) lam)
    {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
    (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
    (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) {lam : Fin (m + 2) → ℂ}
    (hI : IsFodaManabeLabel k L_I L_II L_top I) (hlam : IsGenericDynParam τ γ lam)
    (hz : ∀ p a b, a ≠ b → z p a - z p b ∉ EllipticGamma.periodLattice τ) :
    F k L_I L_II L_top z w_I w_II w_top I lam =
      G k L_I L_II L_top z w_I w_II w_top I lam := by
  suffices hmain : ∀ (m L_top : ℕ) (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
      (z : (p : Fin (m + 1)) → Fin (k p) → ℂ)
      (w_I : (q : Fin m) → Fin (L_I q) → ℂ) (w_II : (q : Fin m) → Fin (L_II q) → ℂ)
      (w_top : Fin L_top → ℂ) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ),
      IsFodaManabeLabel k L_I L_II L_top I → IsGenericDynParam τ γ lam →
      (∀ p a b, a ≠ b → z p a - z p b ∉ EllipticGamma.periodLattice τ) →
      F k L_I L_II L_top z w_I w_II w_top I lam =
        G k L_I L_II L_top z w_I w_II w_top I lam from
    hmain m L_top k L_I L_II z w_I w_II w_top I lam hI hlam hz
  intro m
  induction m with
  | zero =>
    intro L_top
    induction L_top with
    | zero =>
      intro k L_I L_II z w_I w_II w_top I lam hI _ _
      obtain rfl : L_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
      obtain rfl : L_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
      obtain rfl : w_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
      obtain rfl : w_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
      rw [hF_zero_topZero k z w_top I lam hI, hG_zero_topZero k z w_top I lam hI]
    | succ L' ihL =>
      intro k L_I L_II z w_I w_II w_top I lam hI hlam hz
      obtain rfl : L_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
      obtain rfl : L_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
      obtain rfl : w_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
      obtain rfl : w_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
      let z0 : Fin 0 → ℕ := fun q ↦ Fin.elim0 q
      let w0 : (q : Fin 0) → Fin (z0 q) → ℂ := fun q ↦ Fin.elim0 q
      by_cases hmem : topRightCoord z0 (L' + 1) ∈ I (Fin.last 0)
      · have hmem0 : L' + 1 ∈ I 0 := by simpa [topRightCoord_def, z0] using hmem
        have hkpos := k_last_pos_of_mem hI hmem
        change 1 ≤ k 0 at hkpos
        by_cases hk1 : k 0 = 1
        · rw [hF_zero_initCond k hk1 L' z w_top I hlam hI hmem0,
            hG_zero_initCond k hk1 L' z w_top I hlam hI hmem0]
        · rw [← Function.update_eq_self (Fin.last L') w_top]
          refine elliptic_caseA_interp hτ k z0 z0 L' z w_top I hI hmem hlam (hz 0)
            (hF_theta k z0 z0 L' z w0 w0 w_top I lam hI hmem hlam)
            (hG_theta k z0 z0 L' z w0 w0 w_top I lam hI hmem hlam) fun j ↦ ?_
          let k' := k 0 - 1
          have hk : k 0 = k' + 1 := by omega
          let σ : Equiv.Perm (Fin (k 0)) := Equiv.swap j (Fin.cast hk.symm (Fin.last k'))
          let z' := Function.update z 0 (z 0 ∘ σ)
          let w_top' := Function.update w_top (Fin.last L') (z (Fin.last 0) j - γ)
          have hz'0 : ∀ a b, a ≠ b → z' 0 a - z' 0 b ∉ EllipticGamma.periodLattice τ := by
            intro a b hab
            simpa [z'] using hz 0 (σ a) (σ b) (σ.injective.ne hab)
          have hw : w_top' (Fin.last L') = z' 0 (Fin.cast hk.symm (Fin.last k')) - γ := by
            simp [w_top', z', σ]
          let zNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → ℂ := fun _ a ↦
            z' 0 ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.sub_le (k 0) 1)⟩
          have hzNew : ∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → zNew 0 a = z' 0 b :=
            fun a b hab ↦ congrArg (z' 0) (Fin.ext hab)
          have hzNew_sep : ∀ p a b, a ≠ b →
              zNew p a - zNew p b ∉ EllipticGamma.periodLattice τ := fun p a b hab ↦ by
            rw [Fin.eq_zero p] at a b hab ⊢
            exact hz'0 _ _ fun h ↦ hab (Fin.ext (by simpa using Fin.mk.inj h))
          have hI_red := isFodaManabeLabel_caseALabelZero (Nat.succ_pos L') hI hmem0
          have hz'eq : Function.update z (Fin.last 0) (z (Fin.last 0) ∘ σ) = z' := rfl
          rw [← hF_perm k z0 z0 (L' + 1) z w0 w0 w_top' I hlam σ,
            ← hG_perm k z0 z0 (L' + 1) z w0 w0 w_top' I hlam σ, hz'eq]
          rw [hF_caseA_zero k k' hk L' z' hz'0 w_top' I hlam hI hmem0 hw zNew hzNew,
            hG_caseA_zero k k' hk L' z' hz'0 w_top' I hlam hI hmem0 hw zNew hzNew]
          congr 1
          exact ihL (fun _ ↦ k 0 - 1) z0 z0 zNew w0 w0 (Fin.init w_top')
            (caseALabelZero (L' + 1) I) lam hI_red hlam hzNew_sep
      · rw [hF_caseB k z0 z0 L' z w0 w0 w_top I lam hI hmem,
          hG_caseB k z0 z0 L' z w0 w0 w_top I lam hI hmem]
        congr 1
        exact ihL k z0 z0 z w0 w0 (Fin.init w_top) (caseBLabel z0 (L' + 1) I) lam
          (isFodaManabeLabel_caseBLabel (Nat.succ_pos L') hI hmem) hlam hz
  | succ m' ihm =>
    intro L_top
    induction L_top with
    | zero =>
      intro k L_I L_II z w_I w_II w_top I lam hI hlam hz
      rw [hF_topZero k L_I L_II z w_I w_II w_top I lam hI,
        hG_topZero k L_I L_II z w_I w_II w_top I lam hI]
      refine ihm _ _ _ _ _ _ _ _ _ _ (isFodaManabeLabel_topZeroLabel hI)
        ((hlam.shiftedLambdaOfColor L_I _ _).init) fun q a b hab ↦ ?_
      exact hz q.castSucc _ _ (fun h ↦ hab (Fin.ext (by simpa using Fin.mk.inj h)))
    | succ L' ihL =>
      intro k L_I L_II z w_I w_II w_top I lam hI hlam hz
      by_cases hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1))
      · by_cases hk1 : k (Fin.last (m' + 1)) = 1
        · rw [hF_initCond k hk1 L_I L_II L' z w_I w_II w_top I hlam hI hmem,
            hG_initCond k hk1 L_I L_II L' z w_I w_II w_top I hlam hI hmem]
          congr 1
          refine ihm _ _ _ _ _ _ _ _ _ _
            (isFodaManabeLabel_initCondLabel (Nat.succ_pos L') hI hk1 hmem)
            ((hlam.shiftedLambdaOfColor L_I _ _).init) fun q a b hab ↦ ?_
          exact hz q.castSucc _ _ (fun h ↦ hab (Fin.ext (by simpa using Fin.mk.inj h)))
        · rw [← Function.update_eq_self (Fin.last L') w_top]
          refine elliptic_caseA_interp hτ k L_I L_II L' z w_top I hI hmem hlam (hz (Fin.last _))
            (hF_theta k L_I L_II L' z w_I w_II w_top I lam hI hmem hlam)
            (hG_theta k L_I L_II L' z w_I w_II w_top I lam hI hmem hlam) fun j ↦ ?_
          let k' := k (Fin.last (m' + 1)) - 1
          have hkpos := k_last_pos_of_mem hI hmem
          have hk : k (Fin.last (m' + 1)) = k' + 1 := by omega
          let σ : Equiv.Perm (Fin (k (Fin.last (m' + 1)))) :=
            Equiv.swap j (Fin.cast hk.symm (Fin.last k'))
          let z' := Function.update z (Fin.last (m' + 1)) (z (Fin.last (m' + 1)) ∘ σ)
          let w_top' := Function.update w_top (Fin.last L') (z (Fin.last (m' + 1)) j - γ)
          have hz'_last : ∀ a b, a ≠ b →
              z' (Fin.last (m' + 1)) a - z' (Fin.last (m' + 1)) b ∉
                EllipticGamma.periodLattice τ := by
            intro a b hab
            simpa [z'] using hz (Fin.last (m' + 1)) (σ a) (σ b) (σ.injective.ne hab)
          have hw : w_top' (Fin.last L') =
              z' (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) - γ := by
            simp [w_top', z', σ]
          let zNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → ℂ :=
            Fin.lastCases
              (fun a ↦ z' (Fin.last (m' + 1))
                ⟨a.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq a.2 (caseAK_last k))
                  (Nat.sub_le _ 1)⟩)
              (fun q a ↦ z' q.castSucc (Fin.cast (caseAK_castSucc k q) a))
          have hzNew_last : ∀ (a : Fin (caseAK k (Fin.last (m' + 1))))
              (b : Fin (k (Fin.last (m' + 1)))),
              a.1 = b.1 → zNew (Fin.last (m' + 1)) a = z' (Fin.last (m' + 1)) b := by
            intro a b hab; simp only [zNew, Fin.lastCases_last]
            exact congrArg (z' (Fin.last (m' + 1))) (Fin.ext hab)
          have hzNew_cast : ∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc))
              (b : Fin (k q.castSucc)), a.1 = b.1 → zNew q.castSucc a = z' q.castSucc b := by
            intro q a b hab; simp only [zNew, Fin.lastCases_castSucc]
            exact congrArg (z' q.castSucc) (Fin.ext (by simpa using hab))
          have hzNew_sep : ∀ p a b, a ≠ b →
              zNew p a - zNew p b ∉ EllipticGamma.periodLattice τ := by
            refine Fin.lastCases (fun a b hab ↦ ?_) (fun q a b hab ↦ ?_)
            · simp only [zNew, Fin.lastCases_last]
              exact hz'_last _ _ (fun h ↦ hab (Fin.ext (Fin.mk.inj h)))
            · simp only [zNew, Fin.lastCases_castSucc]
              have hz'q : z' q.castSucc = z q.castSucc :=
                Function.update_of_ne (Fin.castSucc_lt_last q).ne _ _
              rw [hz'q]
              exact hz q.castSucc _ _ (Fin.cast_injective _ |>.ne hab)
          let w_IINew : (q : Fin (m' + 1)) → Fin (caseAL_II L_II q) → ℂ :=
            Fin.lastCases
              (fun idx ↦ Fin.cons (α := fun _ ↦ ℂ)
                (z' (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
                (w_II (Fin.last m')) (Fin.cast (caseAL_II_last L_II) idx))
              (fun q idx ↦ w_II q.castSucc
                (Fin.cast (caseAL_II_of_ne L_II (Fin.castSucc_lt_last q).ne) idx))
          have hwII_last : ∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
              (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
              w_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ ℂ)
                (z' (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
                (w_II (Fin.last m')) idx' := by
            intro idx idx' hidx; simp only [w_IINew, Fin.lastCases_last]
            exact congrArg _ (Fin.ext (by simpa using hidx))
          have hwII_cast : ∀ (q : Fin m') (idx : Fin (caseAL_II L_II q.castSucc))
              (idx' : Fin (L_II q.castSucc)), idx.1 = idx'.1 →
              w_IINew q.castSucc idx = w_II q.castSucc idx' := by
            intro q idx idx' hidx; simp only [w_IINew, Fin.lastCases_castSucc]
            exact congrArg (w_II q.castSucc) (Fin.ext (by simpa using hidx))
          have hI_red := isFodaManabeLabel_caseALabel L_I L_II I (Nat.succ_pos L') hmem hI
          rw [← hF_perm k L_I L_II (L' + 1) z w_I w_II w_top' I hlam σ,
            ← hG_perm k L_I L_II (L' + 1) z w_I w_II w_top' I hlam σ]
          change F k L_I L_II (L' + 1) z' w_I w_II w_top' I lam =
            G k L_I L_II (L' + 1) z' w_I w_II w_top' I lam
          rw [hF_caseA_succ k k' hk L_I L_II L' z' hz'_last w_I w_II w_top' I hlam hI hmem hw
              zNew hzNew_last hzNew_cast w_IINew hwII_last hwII_cast,
            hG_caseA_succ k k' hk L_I L_II L' z' hz'_last w_I w_II w_top' I hlam hI hmem hw
              zNew hzNew_last hzNew_cast w_IINew hwII_last hwII_cast]
          congr 1
          exact ihL (caseAK k) L_I (caseAL_II L_II) zNew w_I w_IINew (Fin.init w_top')
            (caseALabel L_I (L' + 1) I) lam hI_red hlam hzNew_sep
      · rw [hF_caseB k L_I L_II L' z w_I w_II w_top I lam hI hmem,
          hG_caseB k L_I L_II L' z w_I w_II w_top I lam hI hmem]
        congr 1
        exact ihL k L_I L_II z w_I w_II (Fin.init w_top) (caseBLabel L_I (L' + 1) I) lam
          (isFodaManabeLabel_caseBLabel (Nat.succ_pos L') hI hmem) hlam hz

end Papers.arxiv_2412_13561
