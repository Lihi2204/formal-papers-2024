module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Yi-Heng Liu, "On the Structure and
   Generators of the $n$th-order Chromatic Algebra", arXiv:2401.06095 (v1),
   https://arxiv.org/abs/2401.06095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2401_06095.ChromaticAlgebra
public import Papers.arxiv_2401_06095.TransferMatrix

import Mathlib.Dynamics.PeriodicPts.Lemmas
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Chromatic Flow Invariants, Linear Independence of $B_n$, and Section 3.2 Separation

This module proves that the nowhere-zero flow polynomials `flowPolyCD σ` satisfy all chromatic
relations (1)–(3) via the transfer-matrix representation `transferMat`, and descends them to
$\mathbb{C}((Q))$-linear functionals `chromaticFlowFunctional σ : ChromaticAlgebra n →ₗ[...] _`.
Combining these functionals with `monic_det_flowPoly_beta` establishes linear independence of $B_n$
in $\mathcal{C}_n$ for every $n \in \mathbb{N}$ (the linear-independence half of Proposition 3.6)
and nontriviality of $\mathcal{C}_n$, for Ethan Yi-Heng Liu, *On the Structure and Generators of the
$n$th-order Chromatic Algebra* (`arXiv:2401.06095v1`), proved under standard Lean axioms.

## Main declarations

* `ringQuotDescendLinear` and `ringQuotDescendLinear_mkAlgHom`: universal linear-map descent across
  `RingQuot` via right-regular endomorphism representations.
* `transferMatPre_nonLoopInnerEdge`, `transferMatPre_loopInnerEdge`,
  `transferMatPre_smoothTwoValentLoop`, `transferMatPre_smoothTwoValentEdge`,
  `chromaticFlowFunctional`, and `chromaticFlowFunctional_diagramClass`: invariance of transfer
  matrices and flow polynomials under chromatic surgeries and linear descent to $\mathcal{C}_n$.
* `aeval_chromaticQ_ne_zero_of_monic`, `basisElem`, `linearIndependent_basisElem`, and
  `instNontrivialChromaticAlgebra`: linear independence of $B_n$ in $\mathcal{C}_n$ and
  nontriviality of $\mathcal{C}_n$ for every `n : ℕ`.

## Source correspondence

* `arXiv:2401.06095v1`, Section 3.3 (Proposition 3.6, linear independence of $B_n$ in
  $\mathcal{C}_n$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv Polynomial

/-! ### 1. Universal Linear-Map Descent Across `RingQuot` -/

section RingQuotLinearDescent

private abbrev ringQuotInvSubmodule {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [AddCommMonoid M] [Module K M] (r : A → A → Prop) : Submodule K (A →ₗ[K] M) where
  carrier := {ψ : A →ₗ[K] M | ∀ ⦃u v : A⦄, r u v → ∀ p q : A, ψ (p * u * q) = ψ (p * v * q)}
  zero_mem' := fun _ _ _ _ _ ↦ rfl
  add_mem' := fun {_ _} h₁ h₂ _ _ hr p q ↦ congrArg₂ (· + ·) (h₁ hr p q) (h₂ hr p q)
  smul_mem' := fun c {_} h _ _ hr p q ↦ congrArg (c • ·) (h hr p q)

private def rightShiftEnd {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [AddCommMonoid M] [Module K M] (r : A → A → Prop) (a : A) :
    Module.End K (ringQuotInvSubmodule (K := K) (M := M) r) where
  toFun ψ :=
    ⟨{ toFun := fun z ↦ ψ.1 (z * a)
       map_add' := fun x y ↦ by rw [add_mul, map_add]
       map_smul' := fun c x ↦ by rw [smul_mul_assoc, map_smul]; rfl },
     fun u v hr p q ↦ by
       change ψ.1 ((p * u * q) * a) = ψ.1 ((p * v * q) * a)
       rw [mul_assoc (p * u) q a, mul_assoc (p * v) q a]
       exact ψ.2 hr p (q * a)⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

private def rightShiftAlgHom {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [AddCommMonoid M] [Module K M] (r : A → A → Prop) :
    A →ₐ[K] Module.End K (ringQuotInvSubmodule (K := K) (M := M) r) where
  toFun := rightShiftEnd r
  map_one' := LinearMap.ext fun ψ ↦ Subtype.ext (LinearMap.ext fun z ↦ by
    change ψ.1 (z * 1) = ψ.1 z; rw [mul_one])
  map_mul' a b := LinearMap.ext fun ψ ↦ Subtype.ext (LinearMap.ext fun z ↦ by
    change ψ.1 (z * (a * b)) = ψ.1 ((z * a) * b); rw [mul_assoc])
  map_zero' := LinearMap.ext fun ψ ↦ Subtype.ext (LinearMap.ext fun z ↦ by
    change ψ.1 (z * 0) = 0; rw [mul_zero, map_zero])
  map_add' a b := LinearMap.ext fun ψ ↦ Subtype.ext (LinearMap.ext fun z ↦ by
    change ψ.1 (z * (a + b)) = ψ.1 (z * a) + ψ.1 (z * b); rw [mul_add, map_add])
  commutes' c := LinearMap.ext fun ψ ↦ Subtype.ext (LinearMap.ext fun z ↦ by
    change ψ.1 (z * algebraMap K A c) = c • ψ.1 z
    rw [← Algebra.commutes c z, ← Algebra.smul_def, map_smul])

private theorem rightShiftAlgHom_rel {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [AddCommMonoid M] [Module K M] (r : A → A → Prop) {u v : A} (hr : r u v) :
    rightShiftAlgHom (K := K) (M := M) r u = rightShiftAlgHom (K := K) (M := M) r v :=
  LinearMap.ext fun ψ ↦ Subtype.ext (LinearMap.ext fun z ↦ by
    change ψ.1 (z * u) = ψ.1 (z * v)
    rw [← mul_one (z * u), ← mul_one (z * v)]
    exact ψ.2 hr z 1)

/-- Any `K`-linear map `φ : A →ₗ[K] M` satisfying `φ (p * u * q) = φ (p * v * q)` for all `r u v`
and `p, q : A` descends across `RingQuot.mkAlgHom K r` to `RingQuot r →ₗ[K] M`. -/
def ringQuotDescendLinear {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [AddCommMonoid M] [Module K M] (r : A → A → Prop) (φ : A →ₗ[K] M)
    (hφ : ∀ ⦃u v : A⦄, r u v → ∀ p q : A, φ (p * u * q) = φ (p * v * q)) :
    RingQuot r →ₗ[K] M :=
  let Q : RingQuot r →ₐ[K] Module.End K (ringQuotInvSubmodule (K := K) (M := M) r) :=
    RingQuot.liftAlgHom K ⟨rightShiftAlgHom r, fun _ _ hr ↦ rightShiftAlgHom_rel r hr⟩
  { toFun := fun x ↦ (Q x ⟨φ, hφ⟩).1 1
    map_add' := fun x y ↦ by
      change ((Q (x + y)) ⟨φ, hφ⟩).1 1 = ((Q x) ⟨φ, hφ⟩).1 1 + ((Q y) ⟨φ, hφ⟩).1 1
      rw [map_add]; rfl
    map_smul' := fun c x ↦ by
      change ((Q (c • x)) ⟨φ, hφ⟩).1 1 = c • ((Q x) ⟨φ, hφ⟩).1 1
      rw [map_smul]; rfl }

@[simp]
theorem ringQuotDescendLinear_mkAlgHom {K A M : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [AddCommMonoid M] [Module K M] (r : A → A → Prop) (φ : A →ₗ[K] M)
    (hφ : ∀ ⦃u v : A⦄, r u v → ∀ p q : A, φ (p * u * q) = φ (p * v * q)) (a : A) :
    ringQuotDescendLinear r φ hφ (RingQuot.mkAlgHom K r a) = φ a := by
  have h1 := RingQuot.liftAlgHom_mkAlgHom_apply K
    (rightShiftAlgHom (K := K) (M := M) r) (fun _ _ hr ↦ rightShiftAlgHom_rel r hr) a
  exact (congrArg (fun f : Module.End K (ringQuotInvSubmodule (K := K) (M := M) r) ↦
    (f ⟨φ, hφ⟩).1 1) h1).trans (by change φ (1 * a) = φ a; rw [one_mul])

end RingQuotLinearDescent

/-! ### 2. Chromatic Surgery Relations on `transferMatPre` and Linear Flow Functionals -/

section SurgeryInvariance

private lemma semiconj_zpow {α β : Type*} {f : α → β} {σ : Perm α} {τ : Perm β}
    (hf : ∀ x, f (σ x) = τ (f x)) (m : ℤ) (x : α) : f ((σ ^ m) x) = (τ ^ m) (f x) := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
      Perm.mul_apply, Perm.mul_apply, hf, ih]
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
      Perm.mul_apply, Perm.mul_apply]
    exact τ.injective (by simpa [← hf] using ih)

private theorem sameCycle_swap_mul_iff_of_not_sameCycle {D : Type*} [Finite D] [DecidableEq D]
    {ρ : Perm D} {d d' : D} (hnl : ¬ ρ.SameCycle d d') (x y : D) :
    (Equiv.swap d d' * ρ).SameCycle x y ↔
      ρ.SameCycle x y ∨ ((ρ.SameCycle x d ∨ ρ.SameCycle x d') ∧
        (ρ.SameCycle y d ∨ ρ.SameCycle y d')) := by
  refine ⟨fun h ↦ h.sameCycle_or_of_swap_mul, fun h ↦ ?_⟩
  have hab : (Equiv.swap d d' * ρ).SameCycle d d' :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (ρ.injective.mem_periodicPts d') hnl
  rcases h with hxy | ⟨hx, hy⟩
  · exact hab.swap_mul_of_sameCycle hxy
  · have hx' : (Equiv.swap d d' * ρ).SameCycle x d :=
      hx.elim (fun h1 ↦ hab.swap_mul_of_sameCycle h1)
        (fun h2 ↦ (hab.swap_mul_of_sameCycle h2).trans hab.symm)
    have hy' : (Equiv.swap d d' * ρ).SameCycle y d :=
      hy.elim (fun h1 ↦ hab.swap_mul_of_sameCycle h1)
        (fun h2 ↦ (hab.swap_mul_of_sameCycle h2).trans hab.symm)
    exact hx'.trans hy'.symm

private noncomputable def nonLoopRawFlowEquiv {n k : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (hnl : ¬ G.rot.SameCycle d d')
    (t b : Fin n → NzVec k) :
    RawBoundaryFlow k ((Equiv.swap d d' * G.rot).firstReturn (fun x ↦ x ≠ d ∧ x ≠ d'))
        (G.innerDeleteEdgeRev d d' hrev) t b ≃
      RawBoundaryFlow k G.rot G.edgeRev t b ⊕
        RawBoundaryFlow k (G.rot.firstReturn (fun x ↦ x ≠ d ∧ x ≠ d'))
          (G.innerDeleteEdgeRev d d' hrev) t b := by
  classical
  have hd_ne : d ≠ d' := fun h ↦ G.edgeRev_ne_self (Sum.inr d) (h ▸ hrev)
  have hrev' : G.edgeRev (Sum.inr d') = Sum.inr d := edgeRev_inr_symm G hrev
  let Surv := {x : G.D // x ≠ d ∧ x ≠ d'}
  let rotCon : Perm Surv := (Equiv.swap d d' * G.rot).firstReturn (fun x ↦ x ≠ d ∧ x ≠ d')
  let rotDel : Perm Surv := G.rot.firstReturn (fun x ↦ x ≠ d ∧ x ≠ d')
  let Sd : Finset Surv := Finset.univ.filter (fun y : Surv ↦ G.rot.SameCycle d y.1)
  let Sd' : Finset Surv := Finset.univ.filter (fun y : Surv ↦ G.rot.SameCycle d' y.1)
  have hdisj_S : Disjoint Sd Sd' := Finset.disjoint_left.mpr fun y h1 h2 ↦ by
    dsimp only [Sd, Sd'] at h1 h2
    exact hnl ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  have hcon_set_or : ∀ {w : Surv}, (G.rot.SameCycle w.1 d ∨ G.rot.SameCycle w.1 d') →
      Finset.univ.filter (fun y : Surv ↦ rotCon.SameCycle w y) = Sd ∪ Sd' := fun {w} hw_or ↦ by
    refine Finset.ext fun y ↦ ?_
    dsimp only [rotCon, Sd, Sd']
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [Perm.sameCycle_firstReturn_iff, sameCycle_swap_mul_iff_of_not_sameCycle hnl]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨hw_or, h.imp Perm.SameCycle.symm Perm.SameCycle.symm⟩⟩
    rcases h with hwy | ⟨_, hy⟩
    · exact hw_or.elim (fun hwd ↦ Or.inl (hwd.symm.trans hwy))
        (fun hwd' ↦ Or.inr (hwd'.symm.trans hwy))
    · exact hy.imp Perm.SameCycle.symm Perm.SameCycle.symm
  have hcon_set_other : ∀ {w : Surv}, ¬ G.rot.SameCycle w.1 d → ¬ G.rot.SameCycle w.1 d' →
      Finset.univ.filter (fun y : Surv ↦ rotCon.SameCycle w y) =
        Finset.univ.filter (fun y : Surv ↦ G.rot.SameCycle w.1 y.1) := fun {w} hwd hwd' ↦ by
    refine Finset.ext fun y ↦ ?_
    dsimp only [rotCon]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [Perm.sameCycle_firstReturn_iff, sameCycle_swap_mul_iff_of_not_sameCycle hnl]
    exact ⟨fun h ↦ h.resolve_right fun ⟨hw, _⟩ ↦ hw.elim hwd hwd', Or.inl⟩
  have hcon_sum : ∀ f₀ : RawBoundaryFlow k rotCon (G.innerDeleteEdgeRev d d' hrev) t b,
      ∑ y ∈ Sd, (f₀.1 (Sum.inr y)).1 = ∑ y ∈ Sd', (f₀.1 (Sum.inr y)).1 := fun f₀ ↦ by
    by_cases hne : (Sd ∪ Sd').Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      have hw_or : G.rot.SameCycle w₀.1 d ∨ G.rot.SameCycle w₀.1 d' := by
        rcases Finset.mem_union.mp hw₀ with h1 | h2
        · dsimp only [Sd] at h1; exact Or.inl (Finset.mem_filter.mp h1).2.symm
        · dsimp only [Sd'] at h2; exact Or.inr (Finset.mem_filter.mp h2).2.symm
      have hk := f₀.2.2.2 w₀
      rw [hcon_set_or hw_or, Finset.sum_union hdisj_S] at hk
      exact f2Vec_eq_of_add_eq_zero hk
    · obtain ⟨h1, h2⟩ := Finset.union_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
      rw [h1, h2]
  have hset_d : ∀ {w : G.D}, G.rot.SameCycle w d →
      Finset.univ.filter (fun x : G.D ↦ G.rot.SameCycle w x) =
        insert d (Sd.map ⟨Subtype.val, Subtype.val_injective⟩) := fun {w} hwd ↦ by
    ext x
    dsimp only [Sd]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun hwx ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxd : x = d
      · exact Or.inl hxd
      · exact Or.inr ⟨⟨x, ⟨hxd, fun hx' ↦ hnl (hwd.symm.trans (hx' ▸ hwx))⟩⟩,
          hwd.symm.trans hwx, rfl⟩
    · rcases h with rfl | ⟨y, hdy, rfl⟩
      · exact hwd
      · exact hwd.trans hdy
  have hset_d' : ∀ {w : G.D}, G.rot.SameCycle w d' →
      Finset.univ.filter (fun x : G.D ↦ G.rot.SameCycle w x) =
        insert d' (Sd'.map ⟨Subtype.val, Subtype.val_injective⟩) := fun {w} hwd' ↦ by
    ext x
    dsimp only [Sd']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun hwx ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxd' : x = d'
      · exact Or.inl hxd'
      · exact Or.inr ⟨⟨x, ⟨fun hx ↦ hnl ((hx ▸ (hwd'.symm.trans hwx)).symm), hxd'⟩⟩,
          hwd'.symm.trans hwx, rfl⟩
    · rcases h with rfl | ⟨y, hdy, rfl⟩
      · exact hwd'
      · exact hwd'.trans hdy
  have hd_not : d ∉ Sd.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    dsimp only [Sd]
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    rintro ⟨y, _, hy⟩; exact y.2.1 hy
  have hd'_not : d' ∉ Sd'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    dsimp only [Sd']
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    rintro ⟨y, _, hy⟩; exact y.2.2 hy
  refine
    { toFun := fun f₀ ↦
        if hs0 : ∑ y ∈ Sd, (f₀.1 (Sum.inr y)).1 = 0 then
          Sum.inr ⟨f₀.1, ⟨f₀.2.1, f₀.2.2.1, fun w ↦ by
            have hset : Finset.univ.filter (fun y : Surv ↦ rotDel.SameCycle w y) =
                Finset.univ.filter (fun y : Surv ↦ G.rot.SameCycle w.1 y.1) := by
              refine Finset.ext fun y ↦ ?_
              rw [Finset.mem_filter, Finset.mem_filter]
              exact and_congr_right fun _ ↦ G.rot.sameCycle_firstReturn_iff _
            rw [hset]
            by_cases hwd : G.rot.SameCycle w.1 d
            · have heq : Finset.univ.filter (fun y : Surv ↦ G.rot.SameCycle w.1 y.1) = Sd := by
                ext y; dsimp only [Sd]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hwd.symm.trans, hwd.trans⟩
              rwa [heq]
            · by_cases hwd' : G.rot.SameCycle w.1 d'
              · have heq : Finset.univ.filter (fun y : Surv ↦ G.rot.SameCycle w.1 y.1) = Sd' := by
                  ext y; dsimp only [Sd']; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨hwd'.symm.trans, hwd'.trans⟩
                rw [heq, ← hcon_sum f₀]; exact hs0
              · rw [← hcon_set_other hwd hwd']; exact f₀.2.2.2 w⟩⟩
        else
          let v : NzVec k := ⟨∑ y ∈ Sd, (f₀.1 (Sum.inr y)).1, hs0⟩
          let fG : Fin (2 * n) ⊕ G.D → NzVec k := fun
            | Sum.inl j => f₀.1 (Sum.inl j)
            | Sum.inr x =>
              if hxd : x = d then v
              else if hxd' : x = d' then v
              else f₀.1 (Sum.inr ⟨x, ⟨hxd, hxd'⟩⟩)
          have hfG_emb : ∀ y : Fin (2 * n) ⊕ Surv, fG (embedSurviving y) = f₀.1 y := by
            rintro (j | y)
            · rfl
            · change (if hxd : y.1 = d then v else if hxd' : y.1 = d' then v
                else f₀.1 (Sum.inr ⟨y.1, ⟨hxd, hxd'⟩⟩)) = f₀.1 (Sum.inr y)
              rw [dite_eq_right_of_eq_false (eq_false y.2.1),
                dite_eq_right_of_eq_false (eq_false y.2.2)]
          Sum.inl ⟨fG, ⟨fun z ↦ by
            rcases z with j | x
            · have hev := G.embedSurviving_innerDeleteEdgeRev d d' hrev (Sum.inl j)
              change fG (G.edgeRev (embedSurviving (d₁ := d) (d₂ := d') (Sum.inl j))) =
                f₀.1 (Sum.inl j)
              rw [← hev, hfG_emb]; exact f₀.2.1 (Sum.inl j)
            · by_cases hxd : x = d
              · subst hxd; rw [hrev]; dsimp only [fG]
                rw [dite_eq_right_of_eq_false (eq_false hd_ne.symm),
                  dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true rfl)]
              · by_cases hxd' : x = d'
                · subst hxd'; rw [hrev']; dsimp only [fG]
                  rw [dite_eq_left_of_eq_true (eq_true rfl),
                    dite_eq_right_of_eq_false (eq_false hd_ne.symm),
                    dite_eq_left_of_eq_true (eq_true rfl)]
                · let y₀ : Surv := ⟨x, ⟨hxd, hxd'⟩⟩
                  have hev := G.embedSurviving_innerDeleteEdgeRev d d' hrev (Sum.inr y₀)
                  change fG (G.edgeRev (embedSurviving (Sum.inr y₀))) =
                    fG (embedSurviving (Sum.inr y₀))
                  rw [← hev, hfG_emb, hfG_emb]; exact f₀.2.1 (Sum.inr y₀),
           fun j ↦ f₀.2.2.1 j,
           fun w ↦ by
            by_cases hwd : G.rot.SameCycle w d
            · rw [hset_d hwd, Finset.sum_insert hd_not, Finset.sum_map]
              dsimp only [Function.Embedding.coeFn_mk]
              have hd_val : (fG (Sum.inr d)).1 = v.1 := by
                dsimp only [fG]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
              have hmap_val : ∑ y ∈ Sd, (fG (Sum.inr y.1)).1 = ∑ y ∈ Sd, (f₀.1 (Sum.inr y)).1 :=
                Finset.sum_congr rfl fun y _ ↦ congrArg Subtype.val (hfG_emb (Sum.inr y))
              rw [hd_val, hmap_val]; exact f2Vec_add_self v.1
            · by_cases hwd' : G.rot.SameCycle w d'
              · rw [hset_d' hwd', Finset.sum_insert hd'_not, Finset.sum_map]
                dsimp only [Function.Embedding.coeFn_mk]
                have hd'_val : (fG (Sum.inr d')).1 = v.1 := by
                  dsimp only [fG]
                  rw [dite_eq_right_of_eq_false (eq_false hd_ne.symm),
                    dite_eq_left_of_eq_true (eq_true rfl)]
                have hmap_val : ∑ y ∈ Sd', (fG (Sum.inr y.1)).1 =
                    ∑ y ∈ Sd', (f₀.1 (Sum.inr y)).1 :=
                  Finset.sum_congr rfl fun y _ ↦ congrArg Subtype.val (hfG_emb (Sum.inr y))
                rw [hd'_val, hmap_val, ← hcon_sum f₀]; exact f2Vec_add_self v.1
              · let w₀ : Surv := ⟨w, ⟨fun hw ↦ hwd (hw ▸ Perm.SameCycle.refl _ _),
                  fun hw ↦ hwd' (hw ▸ Perm.SameCycle.refl _ _)⟩⟩
                have hset : Finset.univ.filter (fun x : G.D ↦ G.rot.SameCycle w x) =
                    (Finset.univ.filter (fun y : Surv ↦ G.rot.SameCycle w y.1)).map
                      ⟨Subtype.val, Subtype.val_injective⟩ := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                    Function.Embedding.coeFn_mk]
                  exact ⟨fun hwx ↦ ⟨⟨x, ⟨fun hx ↦ hwd (hx ▸ hwx), fun hx ↦ hwd' (hx ▸ hwx)⟩⟩,
                    hwx, rfl⟩, fun ⟨y, hwy, hy⟩ ↦ hy ▸ hwy⟩
                rw [hset, Finset.sum_map]
                refine (Finset.sum_congr rfl fun y _ ↦
                  congrArg Subtype.val (hfG_emb (Sum.inr y))).trans ?_
                change ∑ y ∈ Finset.univ.filter (fun y : Surv ↦ G.rot.SameCycle w₀.1 y.1),
                  (f₀.1 (Sum.inr y)).1 = 0
                rw [← hcon_set_other hwd hwd']; exact f₀.2.2.2 w₀⟩⟩
      invFun := fun s ↦
        match s with
        | Sum.inl f =>
          ⟨fun y ↦ f.1 (embedSurviving y),
            ⟨fun y ↦ by
              dsimp only
              rw [G.embedSurviving_innerDeleteEdgeRev]; exact f.2.1 (embedSurviving y),
             fun j ↦ f.2.2.1 j,
             fun w ↦ by
              dsimp only
              have hsd : ∑ y ∈ Sd, (f.1 (Sum.inr y.1)).1 = (f.1 (Sum.inr d)).1 := by
                have hk := f.2.2.2 d
                rw [hset_d (Perm.SameCycle.refl _ d), Finset.sum_insert hd_not,
                  Finset.sum_map] at hk
                dsimp only [Function.Embedding.coeFn_mk] at hk
                exact (f2Vec_eq_of_add_eq_zero hk).symm
              have hsd' : ∑ y ∈ Sd', (f.1 (Sum.inr y.1)).1 = (f.1 (Sum.inr d')).1 := by
                have hk := f.2.2.2 d'
                rw [hset_d' (Perm.SameCycle.refl _ d'), Finset.sum_insert hd'_not,
                  Finset.sum_map] at hk
                dsimp only [Function.Embedding.coeFn_mk] at hk
                exact (f2Vec_eq_of_add_eq_zero hk).symm
              have hdd' : f.1 (Sum.inr d') = f.1 (Sum.inr d) := by
                rw [← hrev]; exact f.2.1 (Sum.inr d)
              by_cases hw_or : G.rot.SameCycle w.1 d ∨ G.rot.SameCycle w.1 d'
              · rw [hcon_set_or hw_or, Finset.sum_union hdisj_S]
                change ∑ x ∈ Sd, (f.1 (Sum.inr x.1)).1 + ∑ x ∈ Sd', (f.1 (Sum.inr x.1)).1 = 0
                rw [hsd, hsd', hdd']
                exact f2Vec_add_self _
              · push Not at hw_or
                have hmap : (Finset.univ.filter (fun y : Surv ↦ G.rot.SameCycle w.1 y.1)).map
                    ⟨Subtype.val, Subtype.val_injective⟩ =
                    Finset.univ.filter (fun x : G.D ↦ G.rot.SameCycle w.1 x) := by
                  ext x
                  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                    Function.Embedding.coeFn_mk]
                  exact ⟨fun ⟨y, hwy, hy⟩ ↦ hy ▸ hwy,
                    fun hwx ↦ ⟨⟨x, ⟨fun hx ↦ hw_or.1 (hx ▸ hwx),
                      fun hx ↦ hw_or.2 (hx ▸ hwx)⟩⟩, hwx, rfl⟩⟩
                rw [hcon_set_other hw_or.1 hw_or.2]
                have hsm := Finset.sum_map
                  (Finset.univ.filter (fun y : Surv ↦ G.rot.SameCycle w.1 y.1))
                  ⟨Subtype.val, Subtype.val_injective⟩ (fun x ↦ (f.1 (Sum.inr x)).1)
                exact hsm.symm.trans (hmap ▸ f.2.2.2 w.1)⟩⟩
        | Sum.inr f₀ =>
          ⟨f₀.1, ⟨f₀.2.1, f₀.2.2.1, fun w ↦ by
            have hsd0 : ∑ y ∈ Sd, (f₀.1 (Sum.inr y)).1 = 0 := by
              by_cases hne : Sd.Nonempty
              · obtain ⟨w₀, hw₀⟩ := hne
                dsimp only [Sd] at hw₀
                have hw_d := (Finset.mem_filter.mp hw₀).2
                have hset : Finset.univ.filter (fun y : Surv ↦ rotDel.SameCycle w₀ y) = Sd := by
                  refine Finset.ext fun y ↦ ?_
                  dsimp only [rotDel, Sd]
                  rw [Finset.mem_filter, Finset.mem_filter]
                  exact and_congr_right fun _ ↦
                    (G.rot.sameCycle_firstReturn_iff _).trans ⟨hw_d.trans, hw_d.symm.trans⟩
                rw [← hset]; exact f₀.2.2.2 w₀
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
            have hsd'0 : ∑ y ∈ Sd', (f₀.1 (Sum.inr y)).1 = 0 := by
              by_cases hne : Sd'.Nonempty
              · obtain ⟨w₀, hw₀⟩ := hne
                dsimp only [Sd'] at hw₀
                have hw_d' := (Finset.mem_filter.mp hw₀).2
                have hset : Finset.univ.filter (fun y : Surv ↦ rotDel.SameCycle w₀ y) = Sd' := by
                  refine Finset.ext fun y ↦ ?_
                  dsimp only [rotDel, Sd']
                  rw [Finset.mem_filter, Finset.mem_filter]
                  exact and_congr_right fun _ ↦
                    (G.rot.sameCycle_firstReturn_iff _).trans ⟨hw_d'.trans, hw_d'.symm.trans⟩
                rw [← hset]; exact f₀.2.2.2 w₀
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
            by_cases hw_or : G.rot.SameCycle w.1 d ∨ G.rot.SameCycle w.1 d'
            · rw [hcon_set_or hw_or, Finset.sum_union hdisj_S, hsd0, hsd'0, add_zero]
            · push Not at hw_or
              have hset : Finset.univ.filter (fun y : Surv ↦ G.rot.SameCycle w.1 y.1) =
                  Finset.univ.filter (fun y : Surv ↦ rotDel.SameCycle w y) := by
                refine Finset.ext fun y ↦ ?_
                rw [Finset.mem_filter, Finset.mem_filter]
                exact and_congr_right fun _ ↦ (G.rot.sameCycle_firstReturn_iff _).symm
              rw [hcon_set_other hw_or.1 hw_or.2, hset]; exact f₀.2.2.2 w⟩⟩
      left_inv := fun f₀ ↦ by
        dsimp only
        by_cases hs0 : ∑ y ∈ Sd, (f₀.1 (Sum.inr y)).1 = 0
        · rw [dite_eq_left_of_eq_true (eq_true hs0)]
        · rw [dite_eq_right_of_eq_false (eq_false hs0)]
          apply Subtype.ext; refine _root_.funext fun z ↦ ?_; rcases z with j | y
          · rfl
          · change (if hxd : y.1 = d then _ else if hxd' : y.1 = d' then _ else _) =
              f₀.1 (Sum.inr y)
            rw [dite_eq_right_of_eq_false (eq_false y.2.1),
              dite_eq_right_of_eq_false (eq_false y.2.2)]
      right_inv := fun s ↦ by
        rcases s with f | f₀
        · have hsd : ∑ y ∈ Sd, (f.1 (embedSurviving (Sum.inr y))).1 = (f.1 (Sum.inr d)).1 := by
            have hk := f.2.2.2 d
            rw [hset_d (Perm.SameCycle.refl _ d), Finset.sum_insert hd_not, Finset.sum_map] at hk
            dsimp only [Function.Embedding.coeFn_mk] at hk
            exact (f2Vec_eq_of_add_eq_zero hk).symm
          have hne0 : ∑ y ∈ Sd, (f.1 (embedSurviving (Sum.inr y))).1 ≠ 0 := by
            rw [hsd]; exact (f.1 (Sum.inr d)).2
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hne0)]
          congr 1; apply Subtype.ext; refine _root_.funext fun z ↦ ?_; rcases z with j | x
          · rfl
          · change (if hxd : x = d then _ else if hxd' : x = d' then _ else f.1 (Sum.inr x)) =
              f.1 (Sum.inr x)
            by_cases hxd : x = d
            · rw [hxd, dite_eq_left_of_eq_true (eq_true rfl)]; exact Subtype.ext hsd
            · rw [dite_eq_right_of_eq_false (eq_false hxd)]
              by_cases hxd' : x = d'
              · rw [hxd', dite_eq_left_of_eq_true (eq_true rfl)]
                have hdd' : f.1 (Sum.inr d') = f.1 (Sum.inr d) := by
                  rw [← hrev]; exact f.2.1 (Sum.inr d)
                exact Subtype.ext (hsd.trans (congrArg Subtype.val hdd'.symm))
              · rw [dite_eq_right_of_eq_false (eq_false hxd')]
        · have hsd0 : ∑ y ∈ Sd, (f₀.1 (Sum.inr y)).1 = 0 := by
            by_cases hne : Sd.Nonempty
            · obtain ⟨w₀, hw₀⟩ := hne
              dsimp only [Sd] at hw₀
              have hw_d := (Finset.mem_filter.mp hw₀).2
              have hset : Finset.univ.filter (fun y : Surv ↦ rotDel.SameCycle w₀ y) = Sd := by
                refine Finset.ext fun y ↦ ?_
                dsimp only [rotDel, Sd]
                rw [Finset.mem_filter, Finset.mem_filter]
                exact and_congr_right fun _ ↦
                  (G.rot.sameCycle_firstReturn_iff _).trans ⟨hw_d.trans, hw_d.symm.trans⟩
              rw [← hset]; exact f₀.2.2.2 w₀
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hsd0)] }

theorem transferMatPre_nonLoopInnerEdge {n k : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (hnl : ¬ G.rot.SameCycle d d') :
    transferMatPre n k G =
      transferMatPre n k (G.contractNonLoopInnerEdge d d' hrev) -
        transferMatPre n k (G.deleteNonLoopInnerEdge d d' hrev) := by
  ext t b
  rw [Matrix.sub_apply]
  simp only [transferMatPre_apply]
  have hcir_con : Fintype.card (G.contractNonLoopInnerEdge d d' hrev).circles =
      Fintype.card G.circles := rfl
  have hcir_del : Fintype.card (G.deleteNonLoopInnerEdge d d' hrev).circles =
      Fintype.card G.circles := rfl
  have hcon_c : Fintype.card (BoundaryNzFlow k (G.contractNonLoopInnerEdge d d' hrev) t b) =
      Fintype.card (RawBoundaryFlow k
        ((Equiv.swap d d' * G.rot).firstReturn (fun x ↦ x ≠ d ∧ x ≠ d'))
        (G.innerDeleteEdgeRev d d' hrev) t b) := rfl
  have hdel_c : Fintype.card (BoundaryNzFlow k (G.deleteNonLoopInnerEdge d d' hrev) t b) =
      Fintype.card (RawBoundaryFlow k (G.rot.firstReturn (fun x ↦ x ≠ d ∧ x ≠ d'))
        (G.innerDeleteEdgeRev d d' hrev) t b) := rfl
  have hG_c : Fintype.card (BoundaryNzFlow k G t b) =
      Fintype.card (RawBoundaryFlow k G.rot G.edgeRev t b) := rfl
  rw [hcir_con, hcir_del, ← mul_sub]
  congr 1
  have hbij := Fintype.card_congr (nonLoopRawFlowEquiv G d d' hrev hnl t b)
  rw [Fintype.card_sum] at hbij
  rw [hcon_c, hdel_c, hG_c, hbij]
  push_cast
  ring

private noncomputable def loopRawFlowEquiv {n k : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (hloop : G.rot.SameCycle d d')
    (t b : Fin n → NzVec k) :
    RawBoundaryFlow k G.rot G.edgeRev t b ≃
      NzVec k × RawBoundaryFlow k (G.rot.firstReturn (fun x ↦ x ≠ d ∧ x ≠ d'))
        (G.innerDeleteEdgeRev d d' hrev) t b := by
  classical
  have hd_ne : d ≠ d' := fun h ↦ G.edgeRev_ne_self (Sum.inr d) (h ▸ hrev)
  have hrev' : G.edgeRev (Sum.inr d') = Sum.inr d := edgeRev_inr_symm G hrev
  let Surv := {x : G.D // x ≠ d ∧ x ≠ d'}
  let rotDel : Perm Surv := G.rot.firstReturn (fun x ↦ x ≠ d ∧ x ≠ d')
  refine
    { toFun := fun f ↦
        (f.1 (Sum.inr d), ⟨fun y ↦ f.1 (embedSurviving y),
          ⟨fun y ↦ by
            dsimp only
            rw [G.embedSurviving_innerDeleteEdgeRev]; exact f.2.1 (embedSurviving y),
           fun j ↦ f.2.2.1 j,
           fun w ↦ by
            dsimp only
            have hk := f.2.2.2 w.1
            have hdd' : f.1 (Sum.inr d') = f.1 (Sum.inr d) := by
              rw [← hrev]; exact f.2.1 (Sum.inr d)
            by_cases hwd : G.rot.SameCycle w.1 d
            · have hwd' : G.rot.SameCycle w.1 d' := hwd.trans hloop
              have hset : Finset.univ.filter (fun x : G.D ↦ G.rot.SameCycle w.1 x) =
                  insert d (insert d' ((Finset.univ.filter
                    (fun y : Surv ↦ rotDel.SameCycle w y)).map
                    ⟨Subtype.val, Subtype.val_injective⟩)) := by
                refine Finset.ext fun x ↦ ?_
                rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_map]
                simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
                refine ⟨fun hwx ↦ ?_, fun h ↦ ?_⟩
                · by_cases hxd : x = d
                  · exact Or.inl hxd
                  · by_cases hxd' : x = d'
                    · exact Or.inr (Or.inl hxd')
                    · refine Or.inr (Or.inr ⟨⟨x, ⟨hxd, hxd'⟩⟩, ?_, rfl⟩)
                      rw [Finset.mem_filter]
                      exact ⟨Finset.mem_univ _, (G.rot.sameCycle_firstReturn_iff _).mpr hwx⟩
                · rcases h with rfl | rfl | ⟨y, hwy, rfl⟩
                  · exact hwd
                  · exact hwd'
                  · exact (G.rot.sameCycle_firstReturn_iff _).mp (Finset.mem_filter.mp hwy).2
              have hd_not : d ∉ insert d' ((Finset.univ.filter
                  (fun y : Surv ↦ rotDel.SameCycle w y)).map
                  ⟨Subtype.val, Subtype.val_injective⟩) := by
                simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                  true_and, Function.Embedding.coeFn_mk]
                rintro (h1 | ⟨y, _, hy⟩)
                · exact hd_ne h1
                · exact y.2.1 hy
              have hd'_not : d' ∉ (Finset.univ.filter
                  (fun y : Surv ↦ rotDel.SameCycle w y)).map
                  ⟨Subtype.val, Subtype.val_injective⟩ := by
                simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                  Function.Embedding.coeFn_mk]
                rintro ⟨y, _, hy⟩; exact y.2.2 hy
              rw [hset, Finset.sum_insert hd_not, Finset.sum_insert hd'_not, Finset.sum_map,
                hdd', ← add_assoc, f2Vec_add_self, zero_add] at hk
              exact hk
            · have hwd' : ¬ G.rot.SameCycle w.1 d' := fun h ↦ hwd (h.trans hloop.symm)
              have hset : Finset.univ.filter (fun x : G.D ↦ G.rot.SameCycle w.1 x) =
                  (Finset.univ.filter (fun y : Surv ↦ rotDel.SameCycle w y)).map
                    ⟨Subtype.val, Subtype.val_injective⟩ := by
                refine Finset.ext fun x ↦ ?_
                rw [Finset.mem_filter, Finset.mem_map]
                simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
                refine ⟨fun hwx ↦ ⟨⟨x, ⟨fun hx ↦ hwd (hx ▸ hwx), fun hx ↦ hwd' (hx ▸ hwx)⟩⟩,
                  ?_, rfl⟩, fun ⟨y, hwy, hy⟩ ↦ hy ▸
                    (G.rot.sameCycle_firstReturn_iff _).mp (Finset.mem_filter.mp hwy).2⟩
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, (G.rot.sameCycle_firstReturn_iff _).mpr hwx⟩
              rwa [hset, Finset.sum_map] at hk⟩⟩)
      invFun := fun ⟨v, f₀⟩ ↦
        let fG : Fin (2 * n) ⊕ G.D → NzVec k := fun
          | Sum.inl j => f₀.1 (Sum.inl j)
          | Sum.inr x =>
            if hxd : x = d then v
            else if hxd' : x = d' then v
            else f₀.1 (Sum.inr ⟨x, ⟨hxd, hxd'⟩⟩)
        have hfG_emb : ∀ y : Fin (2 * n) ⊕ Surv, fG (embedSurviving y) = f₀.1 y := by
          rintro (j | y)
          · rfl
          · change (if hxd : y.1 = d then v else if hxd' : y.1 = d' then v
              else f₀.1 (Sum.inr ⟨y.1, ⟨hxd, hxd'⟩⟩)) = f₀.1 (Sum.inr y)
            rw [dite_eq_right_of_eq_false (eq_false y.2.1),
              dite_eq_right_of_eq_false (eq_false y.2.2)]
        ⟨fG, ⟨fun z ↦ by
          rcases z with j | x
          · have hev := G.embedSurviving_innerDeleteEdgeRev d d' hrev (Sum.inl j)
            change fG (G.edgeRev (embedSurviving (d₁ := d) (d₂ := d') (Sum.inl j))) =
              f₀.1 (Sum.inl j)
            rw [← hev, hfG_emb]; exact f₀.2.1 (Sum.inl j)
          · by_cases hxd : x = d
            · subst hxd; rw [hrev]; dsimp only [fG]
              rw [dite_eq_right_of_eq_false (eq_false hd_ne.symm),
                dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true rfl)]
            · by_cases hxd' : x = d'
              · subst hxd'; rw [hrev']; dsimp only [fG]
                rw [dite_eq_left_of_eq_true (eq_true rfl),
                  dite_eq_right_of_eq_false (eq_false hd_ne.symm),
                  dite_eq_left_of_eq_true (eq_true rfl)]
              · let y₀ : Surv := ⟨x, ⟨hxd, hxd'⟩⟩
                have hev := G.embedSurviving_innerDeleteEdgeRev d d' hrev (Sum.inr y₀)
                change fG (G.edgeRev (embedSurviving (Sum.inr y₀))) =
                  fG (embedSurviving (Sum.inr y₀))
                rw [← hev, hfG_emb, hfG_emb]; exact f₀.2.1 (Sum.inr y₀),
         fun j ↦ f₀.2.2.1 j,
         fun w ↦ by
          by_cases hwd : G.rot.SameCycle w d
          · have hwd' : G.rot.SameCycle w d' := hwd.trans hloop
            let Ssurv : Finset Surv := Finset.univ.filter (fun y : Surv ↦ G.rot.SameCycle w y.1)
            have hset : Finset.univ.filter (fun x : G.D ↦ G.rot.SameCycle w x) =
                insert d (insert d' (Ssurv.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
              ext x
              dsimp only [Ssurv]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_map, Function.Embedding.coeFn_mk]
              refine ⟨fun hwx ↦ ?_, fun h ↦ ?_⟩
              · by_cases hxd : x = d
                · exact Or.inl hxd
                · by_cases hxd' : x = d'
                  · exact Or.inr (Or.inl hxd')
                  · exact Or.inr (Or.inr ⟨⟨x, ⟨hxd, hxd'⟩⟩, hwx, rfl⟩)
              · rcases h with rfl | rfl | ⟨y, hwy, rfl⟩
                · exact hwd
                · exact hwd'
                · exact hwy
            have hd_not : d ∉ insert d' (Ssurv.map ⟨Subtype.val, Subtype.val_injective⟩) := by
              dsimp only [Ssurv]
              simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                true_and, Function.Embedding.coeFn_mk]
              rintro (h1 | ⟨y, _, hy⟩)
              · exact hd_ne h1
              · exact y.2.1 hy
            have hd'_not : d' ∉ Ssurv.map ⟨Subtype.val, Subtype.val_injective⟩ := by
              dsimp only [Ssurv]
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coeFn_mk]
              rintro ⟨y, _, hy⟩; exact y.2.2 hy
            rw [hset, Finset.sum_insert hd_not, Finset.sum_insert hd'_not, Finset.sum_map]
            dsimp only [Function.Embedding.coeFn_mk]
            have hd_v : (fG (Sum.inr d)).1 = v.1 := by
              dsimp only [fG]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
            have hd'_v : (fG (Sum.inr d')).1 = v.1 := by
              dsimp only [fG]
              rw [dite_eq_right_of_eq_false (eq_false hd_ne.symm),
                dite_eq_left_of_eq_true (eq_true rfl)]
            rw [hd_v, hd'_v, ← add_assoc, f2Vec_add_self, zero_add]
            have hsurv_val : ∑ y ∈ Ssurv, (fG (Sum.inr y.1)).1 =
                ∑ y ∈ Ssurv, (f₀.1 (Sum.inr y)).1 :=
              Finset.sum_congr rfl fun y _ ↦ congrArg Subtype.val (hfG_emb (Sum.inr y))
            rw [hsurv_val]
            by_cases hne : Ssurv.Nonempty
            · obtain ⟨y₀, hy₀⟩ := hne
              dsimp only [Ssurv] at hy₀
              have hwy₀ := (Finset.mem_filter.mp hy₀).2
              have heq : Ssurv = Finset.univ.filter (fun y : Surv ↦ rotDel.SameCycle y₀ y) := by
                refine Finset.ext fun y ↦ ?_
                dsimp only [Ssurv, rotDel]
                rw [Finset.mem_filter, Finset.mem_filter]
                exact and_congr_right fun _ ↦
                  ⟨fun h ↦ (G.rot.sameCycle_firstReturn_iff _).mpr (hwy₀.symm.trans h),
                   fun h ↦ hwy₀.trans ((G.rot.sameCycle_firstReturn_iff _).mp h)⟩
              rw [heq]; exact f₀.2.2.2 y₀
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          · have hwd' : ¬ G.rot.SameCycle w d' := fun h ↦ hwd (h.trans hloop.symm)
            let w₀ : Surv := ⟨w, ⟨fun hw ↦ hwd (hw ▸ Perm.SameCycle.refl _ _),
              fun hw ↦ hwd' (hw ▸ Perm.SameCycle.refl _ _)⟩⟩
            have hset : Finset.univ.filter (fun x : G.D ↦ G.rot.SameCycle w x) =
                (Finset.univ.filter (fun y : Surv ↦ rotDel.SameCycle w₀ y)).map
                  ⟨Subtype.val, Subtype.val_injective⟩ := by
              refine Finset.ext fun x ↦ ?_
              rw [Finset.mem_filter, Finset.mem_map]
              simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
              refine ⟨fun hwx ↦ ⟨⟨x, ⟨fun hx ↦ hwd (hx ▸ hwx), fun hx ↦ hwd' (hx ▸ hwx)⟩⟩,
                ?_, rfl⟩, fun ⟨y, hwy, hy⟩ ↦ hy ▸
                  (G.rot.sameCycle_firstReturn_iff _).mp (Finset.mem_filter.mp hwy).2⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, (G.rot.sameCycle_firstReturn_iff _).mpr hwx⟩
            rw [hset, Finset.sum_map]
            exact (Finset.sum_congr rfl fun y _ ↦
              congrArg Subtype.val (hfG_emb (Sum.inr y))).trans (f₀.2.2.2 w₀)⟩⟩
      left_inv := fun f ↦ Subtype.ext <| _root_.funext fun
        | Sum.inl _ => rfl
        | Sum.inr x => by
          change (if hxd : x = d then f.1 (Sum.inr d)
            else if hxd' : x = d' then f.1 (Sum.inr d)
            else f.1 (Sum.inr x)) = f.1 (Sum.inr x)
          by_cases hxd : x = d
          · subst hxd; rw [dite_eq_left_of_eq_true (eq_true rfl)]
          · rw [dite_eq_right_of_eq_false (eq_false hxd)]
            by_cases hxd' : x = d'
            · subst hxd'
              rw [dite_eq_left_of_eq_true (eq_true rfl), ← hrev]
              exact (f.2.1 (Sum.inr d)).symm
            · rw [dite_eq_right_of_eq_false (eq_false hxd')]
      right_inv := fun ⟨v, f₀⟩ ↦ by
        ext1
        · dsimp only; rw [dite_eq_left_of_eq_true (eq_true rfl)]
        · apply Subtype.ext; refine _root_.funext fun z ↦ ?_; rcases z with j | y
          · rfl
          · change (if hxd : y.1 = d then v else if hxd' : y.1 = d' then v else _) =
              f₀.1 (Sum.inr y)
            rw [dite_eq_right_of_eq_false (eq_false y.2.1),
              dite_eq_right_of_eq_false (eq_false y.2.2)] }

theorem transferMatPre_loopInnerEdge {n k : ℕ} (G : PreDiagram n) (d d' : G.D)
    (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (hloop : G.rot.SameCycle d d') :
    transferMatPre n k G =
      ((2 : ℤ) ^ k - 1) • transferMatPre n k (G.deleteLoopInnerEdge d d' hrev) := by
  ext t b
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [transferMatPre_apply]
  have hcir : Fintype.card (G.deleteLoopInnerEdge d d' hrev).circles = Fintype.card G.circles := rfl
  have hG_c : Fintype.card (BoundaryNzFlow k G t b) =
      Fintype.card (RawBoundaryFlow k G.rot G.edgeRev t b) := rfl
  have hdel_c : Fintype.card (BoundaryNzFlow k (G.deleteLoopInnerEdge d d' hrev) t b) =
      Fintype.card (RawBoundaryFlow k (G.rot.firstReturn (fun x ↦ x ≠ d ∧ x ≠ d'))
        (G.innerDeleteEdgeRev d d' hrev) t b) := rfl
  rw [hcir, hG_c, hdel_c, Fintype.card_congr (loopRawFlowEquiv G d d' hrev hloop t b),
    Fintype.card_prod, card_nzVec]
  have hsub : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
    rw [Int.ofNat_sub (Nat.one_le_pow k 2 (by decide))]; simp
  push_cast [hsub]
  ring

theorem transferMatPre_smoothTwoValentLoop {n k : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (_hne : d₁ ≠ d₂) (hr₁ : G.rot d₁ = d₂) (_hr₂ : G.rot d₂ = d₁)
    (hrev : G.edgeRev (Sum.inr d₁) = Sum.inr d₂) :
    transferMatPre n k G = transferMatPre n k (G.smoothTwoValentLoop d₁ d₂ hrev) := by
  have hloop : G.rot.SameCycle d₁ d₂ := ⟨1, by simpa using hr₁⟩
  ext t b
  simp only [transferMatPre_apply]
  have hG_c : Fintype.card (BoundaryNzFlow k G t b) =
      Fintype.card (RawBoundaryFlow k G.rot G.edgeRev t b) := rfl
  have hsm_c : Fintype.card (BoundaryNzFlow k (G.smoothTwoValentLoop d₁ d₂ hrev) t b) =
      Fintype.card (RawBoundaryFlow k (G.rot.firstReturn (fun x ↦ x ≠ d₁ ∧ x ≠ d₂))
        (G.innerDeleteEdgeRev d₁ d₂ hrev) t b) := rfl
  have hcir : Fintype.card (G.smoothTwoValentLoop d₁ d₂ hrev).circles =
      Fintype.card G.circles + 1 := by
    change Fintype.card (G.circles ⊕ Unit) = _
    rw [Fintype.card_sum, Fintype.card_unit]
  rw [hcir, hG_c, hsm_c, Fintype.card_congr (loopRawFlowEquiv G d₁ d₂ hrev hloop t b),
    Fintype.card_prod, card_nzVec, pow_succ]
  have hsub : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
    rw [Int.ofNat_sub (Nat.one_le_pow k 2 (by decide))]; simp
  push_cast [hsub]
  ring

private noncomputable def smoothEdgeRawFlowEquiv {n k : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
    (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂) (t b : Fin n → NzVec k) :
    RawBoundaryFlow k G.rot G.edgeRev t b ≃
      RawBoundaryFlow k (G.rot.subtypePerm (twoValent_rot_keep hr₁ hr₂))
        (G.smoothEdgeRev d₁ d₂ hne hnloop) t b := by
  classical
  let Surv := {x : G.D // x ≠ d₁ ∧ x ≠ d₂}
  let rotSm : Perm Surv := G.rot.subtypePerm (twoValent_rot_keep hr₁ hr₂)
  let revSm : Perm (Fin (2 * n) ⊕ Surv) := G.smoothEdgeRev d₁ d₂ hne hnloop
  have hmem := edgeRev_mem_keepAugPair_of_ne G hne hnloop
  let u₁ : Fin (2 * n) ⊕ Surv := keepAugEquiv d₁ d₂ ⟨G.edgeRev (Sum.inr d₁), hmem.1⟩
  let u₂ : Fin (2 * n) ⊕ Surv := keepAugEquiv d₁ d₂ ⟨G.edgeRev (Sum.inr d₂), hmem.2.1⟩
  have hu₁_emb : embedSurviving u₁ = G.edgeRev (Sum.inr d₁) :=
    embedSurviving_keepAugEquiv d₁ d₂ ⟨G.edgeRev (Sum.inr d₁), hmem.1⟩
  have hu₂_emb : embedSurviving u₂ = G.edgeRev (Sum.inr d₂) :=
    embedSurviving_keepAugEquiv d₁ d₂ ⟨G.edgeRev (Sum.inr d₂), hmem.2.1⟩
  have hsm_u₁ : revSm u₁ = u₂ := embedSurviving_injective <| by
    dsimp only [revSm]
    rw [G.embedSurviving_smoothEdgeRev, hu₁_emb,
      ite_eq_left_of_eq_true _ _ (eq_true rfl), hu₂_emb]
  have horb_pair : G.rot.permOrbit d₁ = {d₁, d₂} := by
    have hpow : ∀ m : ℤ, (G.rot ^ m) d₁ = d₁ ∨ (G.rot ^ m) d₁ = d₂ := fun m ↦ by
      induction m using Int.induction_on with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.elim
          (fun h ↦ Or.inr ((congrArg G.rot h).trans hr₁))
          (fun h ↦ Or.inl ((congrArg G.rot h).trans hr₂))
      | pred m ih =>
        rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
        have hsymm := G.rot.apply_symm_apply ((G.rot ^ (-m : ℤ)) d₁)
        exact ih.elim
          (fun h ↦ Or.inr (G.rot.injective (hsymm.trans (h.trans hr₂.symm))))
          (fun h ↦ Or.inl (G.rot.injective (hsymm.trans (h.trans hr₁.symm))))
    ext x
    simp only [Perm.mem_permOrbit, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨m, hm⟩ ↦ (hpow m).imp (fun h ↦ hm.symm.trans h) (fun h ↦ hm.symm.trans h),
      fun h ↦ h.elim (fun hx ↦ hx ▸ Perm.SameCycle.refl _ _) fun hx ↦ hx ▸ ⟨1, by simpa using hr₁⟩⟩
  have hsc_Gs : ∀ w y : Surv, rotSm.SameCycle w y ↔ G.rot.SameCycle w.1 y.1 := by
    have hpow : ∀ (m : ℤ) (w : Surv), ((rotSm ^ m) w).1 = (G.rot ^ m) w.1 :=
      semiconj_zpow (f := Subtype.val) (fun _ ↦ rfl)
    exact fun w y ↦ ⟨fun ⟨m, hm⟩ ↦ ⟨m, (hpow m w).symm.trans (congrArg Subtype.val hm)⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, Subtype.ext ((hpow m w).trans hm)⟩⟩
  refine
    { toFun := fun f ↦
        ⟨fun y ↦ f.1 (embedSurviving y),
          ⟨fun y ↦ by
            dsimp only [revSm]
            have hd12 : f.1 (Sum.inr d₁) = f.1 (Sum.inr d₂) := by
              have hk := f.2.2.2 d₁
              change ∑ x ∈ G.rot.permOrbit d₁, (f.1 (Sum.inr x)).1 = 0 at hk
              rw [horb_pair, Finset.sum_pair hne] at hk
              exact Subtype.ext (f2Vec_eq_of_add_eq_zero hk)
            have hu12 : f.1 (G.edgeRev (Sum.inr d₁)) = f.1 (G.edgeRev (Sum.inr d₂)) :=
              (f.2.1 (Sum.inr d₁)).trans (hd12.trans (f.2.1 (Sum.inr d₂)).symm)
            rw [G.embedSurviving_smoothEdgeRev]
            split_ifs with h1 h2
            · rw [h1, hu12]
            · rw [h2, hu12.symm]
            · exact f.2.1 (embedSurviving y),
           fun j ↦ f.2.2.1 j,
           fun w ↦ by
            dsimp only
            have hnw1 : ¬ G.rot.SameCycle w.1 d₁ := fun h ↦ by
              have hm : w.1 ∈ G.rot.permOrbit d₁ := Perm.mem_permOrbit.mpr h.symm
              rw [horb_pair] at hm
              rcases Finset.mem_insert.mp hm with h1 | h2
              · exact w.2.1 h1
              · exact w.2.2 (Finset.mem_singleton.mp h2)
            have hnw2 : ¬ G.rot.SameCycle w.1 d₂ := fun h ↦
              hnw1 (h.trans ⟨-1, by apply G.rot.injective; simp [hr₁]⟩)
            have hset : (Finset.univ.filter (fun y : Surv ↦ rotSm.SameCycle w y)).map
                ⟨Subtype.val, Subtype.val_injective⟩ =
                Finset.univ.filter (fun x : G.D ↦ G.rot.SameCycle w.1 x) := by
              ext x
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coeFn_mk, hsc_Gs]
              exact ⟨fun ⟨y, hwy, hy⟩ ↦ hy ▸ hwy,
                fun hwx ↦ ⟨⟨x, ⟨fun hx ↦ hnw1 (hx ▸ hwx), fun hx ↦ hnw2 (hx ▸ hwx)⟩⟩, hwx, rfl⟩⟩
            have hsm := Finset.sum_map (Finset.univ.filter (fun y : Surv ↦ rotSm.SameCycle w y))
              ⟨Subtype.val, Subtype.val_injective⟩ (fun x ↦ (f.1 (Sum.inr x)).1)
            exact hsm.symm.trans (hset ▸ f.2.2.2 w.1)⟩⟩
      invFun := fun f₀ ↦
        let fG : Fin (2 * n) ⊕ G.D → NzVec k := fun
          | Sum.inl j => f₀.1 (Sum.inl j)
          | Sum.inr x =>
            if hx1 : x = d₁ then f₀.1 u₁
            else if hx2 : x = d₂ then f₀.1 u₂
            else f₀.1 (Sum.inr ⟨x, ⟨hx1, hx2⟩⟩)
        have hfG_emb : ∀ y : Fin (2 * n) ⊕ Surv, fG (embedSurviving y) = f₀.1 y := by
          rintro (j | y)
          · rfl
          · change (if hx1 : y.1 = d₁ then f₀.1 u₁ else if hx2 : y.1 = d₂ then f₀.1 u₂
              else f₀.1 (Sum.inr ⟨y.1, ⟨hx1, hx2⟩⟩)) = f₀.1 (Sum.inr y)
            rw [dite_eq_right_of_eq_false (eq_false y.2.1),
              dite_eq_right_of_eq_false (eq_false y.2.2)]
        have hu12 : f₀.1 u₂ = f₀.1 u₁ := by rw [← hsm_u₁]; exact f₀.2.1 u₁
        ⟨fG, ⟨fun z ↦ by
          rcases z with j | x
          · have hv := f₀.2.1 (Sum.inl j)
            have hev := G.embedSurviving_smoothEdgeRev d₁ d₂ hne hnloop (Sum.inl j)
            change fG (G.edgeRev (embedSurviving (Sum.inl j : Fin (2 * n) ⊕ Surv))) =
              f₀.1 (Sum.inl j)
            by_cases h1 : embedSurviving (Sum.inl j : Fin (2 * n) ⊕ Surv) = G.edgeRev (Sum.inr d₁)
            · have hj_u1 : (Sum.inl j : Fin (2 * n) ⊕ Surv) = u₁ :=
                embedSurviving_injective (h1.trans hu₁_emb.symm)
              rw [h1, G.edgeRev_edgeRev, hj_u1]
              dsimp only [fG]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
            · by_cases h2 :
                embedSurviving (Sum.inl j : Fin (2 * n) ⊕ Surv) = G.edgeRev (Sum.inr d₂)
              · have hj_u2 : (Sum.inl j : Fin (2 * n) ⊕ Surv) = u₂ :=
                  embedSurviving_injective (h2.trans hu₂_emb.symm)
                rw [h2, G.edgeRev_edgeRev, hj_u2]
                dsimp only [fG]
                rw [dite_eq_right_of_eq_false (eq_false hne.symm),
                  dite_eq_left_of_eq_true (eq_true rfl)]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
                  ite_eq_right_of_eq_false _ _ (eq_false h2)] at hev
                rw [← hev, hfG_emb]; exact hv
          · by_cases hx1 : x = d₁
            · rw [hx1, ← hu₁_emb, hfG_emb]; dsimp only [fG]
              rw [dite_eq_left_of_eq_true (eq_true rfl)]
            · by_cases hx2 : x = d₂
              · rw [hx2, ← hu₂_emb, hfG_emb]; dsimp only [fG]
                rw [dite_eq_right_of_eq_false (eq_false hne.symm),
                  dite_eq_left_of_eq_true (eq_true rfl)]
              · let y₀ : Surv := ⟨x, ⟨hx1, hx2⟩⟩
                have hv := f₀.2.1 (Sum.inr y₀)
                have hev := G.embedSurviving_smoothEdgeRev d₁ d₂ hne hnloop (Sum.inr y₀)
                change fG (G.edgeRev (embedSurviving (Sum.inr y₀))) =
                  fG (embedSurviving (Sum.inr y₀))
                rw [hfG_emb]
                by_cases h1 : embedSurviving (Sum.inr y₀) = G.edgeRev (Sum.inr d₁)
                · have hy_u1 : (Sum.inr y₀ : Fin (2 * n) ⊕ Surv) = u₁ :=
                    embedSurviving_injective (h1.trans hu₁_emb.symm)
                  rw [h1, G.edgeRev_edgeRev, hy_u1]
                  dsimp only [fG]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
                · by_cases h2 : embedSurviving (Sum.inr y₀) = G.edgeRev (Sum.inr d₂)
                  · have hy_u2 : (Sum.inr y₀ : Fin (2 * n) ⊕ Surv) = u₂ :=
                      embedSurviving_injective (h2.trans hu₂_emb.symm)
                    rw [h2, G.edgeRev_edgeRev, hy_u2]
                    dsimp only [fG]
                    rw [dite_eq_right_of_eq_false (eq_false hne.symm),
                      dite_eq_left_of_eq_true (eq_true rfl)]
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
                      ite_eq_right_of_eq_false _ _ (eq_false h2)] at hev
                    rw [← hev, hfG_emb]; exact hv,
         fun j ↦ f₀.2.2.1 j,
         fun w ↦ by
          by_cases hw12 : w = d₁ ∨ w = d₂
          · have horb_w : G.rot.permOrbit w = {d₁, d₂} := by
              rcases hw12 with hw | hw
              · rw [hw]; exact horb_pair
              · rw [hw, ← horb_pair]
                exact Perm.permOrbit_eq_permOrbit_iff.mpr ⟨-1, by
                  apply G.rot.injective; simp [hr₁]⟩
            change ∑ x ∈ G.rot.permOrbit w, (fG (Sum.inr x)).1 = 0
            rw [horb_w, Finset.sum_pair hne]
            have h1 : fG (Sum.inr d₁) = f₀.1 u₁ := by
              dsimp only [fG]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
            have h2 : fG (Sum.inr d₂) = f₀.1 u₂ := by
              dsimp only [fG]
              rw [dite_eq_right_of_eq_false (eq_false hne.symm),
                dite_eq_left_of_eq_true (eq_true rfl)]
            rw [h1, h2, hu12]; exact f2Vec_add_self _
          · push Not at hw12
            let w₀ : Surv := ⟨w, hw12⟩
            have hnw1 : ¬ G.rot.SameCycle w d₁ := fun h ↦ by
              have hm : w ∈ G.rot.permOrbit d₁ := Perm.mem_permOrbit.mpr h.symm
              rw [horb_pair] at hm
              rcases Finset.mem_insert.mp hm with h1 | h2
              · exact hw12.1 h1
              · exact hw12.2 (Finset.mem_singleton.mp h2)
            have hnw2 : ¬ G.rot.SameCycle w d₂ := fun h ↦
              hnw1 (h.trans ⟨-1, by apply G.rot.injective; simp [hr₁]⟩)
            have hset : Finset.univ.filter (fun x : G.D ↦ G.rot.SameCycle w x) =
                (Finset.univ.filter (fun y : Surv ↦ rotSm.SameCycle w₀ y)).map
                  ⟨Subtype.val, Subtype.val_injective⟩ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Function.Embedding.coeFn_mk, hsc_Gs, w₀]
              exact ⟨fun hwx ↦ ⟨⟨x, ⟨fun hx ↦ hnw1 (hx ▸ hwx), fun hx ↦ hnw2 (hx ▸ hwx)⟩⟩,
                hwx, rfl⟩, fun ⟨y, hwy, hy⟩ ↦ hy ▸ hwy⟩
            rw [hset, Finset.sum_map]
            dsimp only [Function.Embedding.coeFn_mk]
            exact (Finset.sum_congr rfl fun y _ ↦
              congrArg Subtype.val (hfG_emb (Sum.inr y))).trans (f₀.2.2.2 w₀)⟩⟩
      left_inv := fun f ↦ Subtype.ext <| _root_.funext fun
        | Sum.inl _ => rfl
        | Sum.inr x => by
          change (if hx1 : x = d₁ then f.1 (embedSurviving u₁)
            else if hx2 : x = d₂ then f.1 (embedSurviving u₂)
            else f.1 (Sum.inr x)) = f.1 (Sum.inr x)
          by_cases hx1 : x = d₁
          · rw [dite_eq_left_of_eq_true (eq_true hx1), hu₁_emb, hx1]
            exact f.2.1 (Sum.inr d₁)
          · rw [dite_eq_right_of_eq_false (eq_false hx1)]
            by_cases hx2 : x = d₂
            · rw [dite_eq_left_of_eq_true (eq_true hx2), hu₂_emb, hx2]
              exact f.2.1 (Sum.inr d₂)
            · rw [dite_eq_right_of_eq_false (eq_false hx2)]
      right_inv := fun f₀ ↦ Subtype.ext <| _root_.funext fun
        | Sum.inl _ => rfl
        | Sum.inr y => by
          change (if hx1 : y.1 = d₁ then f₀.1 u₁
            else if hx2 : y.1 = d₂ then f₀.1 u₂
            else f₀.1 (Sum.inr y)) = f₀.1 (Sum.inr y)
          rw [dite_eq_right_of_eq_false (eq_false y.2.1),
            dite_eq_right_of_eq_false (eq_false y.2.2)] }

theorem transferMatPre_smoothTwoValentEdge {n k : ℕ} (G : PreDiagram n) (d₁ d₂ : G.D)
    (hne : d₁ ≠ d₂) (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
    (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂) :
    transferMatPre n k G =
      transferMatPre n k (G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop) := by
  ext t b
  simp only [transferMatPre_apply]
  have hcir : Fintype.card (G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop).circles =
      Fintype.card G.circles := rfl
  have hG_c : Fintype.card (BoundaryNzFlow k G t b) =
      Fintype.card (RawBoundaryFlow k G.rot G.edgeRev t b) := rfl
  have hsm_c : Fintype.card
      (BoundaryNzFlow k (G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop) t b) =
      Fintype.card (RawBoundaryFlow k (G.rot.subtypePerm (twoValent_rot_keep hr₁ hr₂))
        (G.smoothEdgeRev d₁ d₂ hne hnloop) t b) := rfl
  rw [hcir, hG_c, hsm_c, Fintype.card_congr (smoothEdgeRawFlowEquiv G d₁ d₂ hne hr₁ hr₂ hnloop t b)]

private noncomputable def freeFlowLinear {n : ℕ} (σ : SingletonFreeNoncrossingPartition (2 * n)) :
    FreeChromaticAlgebra n →ₗ[ChromaticField] ChromaticField :=
  (freeChromaticBasis n).constr ChromaticField fun D ↦
    Polynomial.aeval chromaticQ (flowPolyCD σ D)

private theorem freeFlowLinear_single {n : ℕ} (σ : SingletonFreeNoncrossingPartition (2 * n))
    (D : ChromaticDiagram n) (c : ChromaticField) :
    freeFlowLinear σ (MonoidAlgebra.single D c) =
      c * Polynomial.aeval chromaticQ (flowPolyCD σ D) := by
  have heq : MonoidAlgebra.single D c = c • freeChromaticBasis n D := by
    rw [freeChromaticBasis_apply, freeDiagramElem_apply, MonoidAlgebra.smul_single, smul_eq_mul,
      mul_one]
  rw [heq, map_smul, smul_eq_mul]
  congr 1
  exact (freeChromaticBasis n).constr_basis ChromaticField _ D

private theorem freeFlowLinear_freeDiagramElem {n : ℕ}
    (σ : SingletonFreeNoncrossingPartition (2 * n)) (D : ChromaticDiagram n) :
    freeFlowLinear σ (freeDiagramElem n D) = Polynomial.aeval chromaticQ (flowPolyCD σ D) := by
  rw [freeDiagramElem_apply, freeFlowLinear_single, one_mul]

private theorem flowPolyCD_nonLoopInnerEdge_mul {n : ℕ}
    (σ : SingletonFreeNoncrossingPartition (2 * n)) (L R : ChromaticDiagram n) (G : PreDiagram n)
    (d d' : G.D) (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (hnl : ¬ G.rot.SameCycle d d') :
    flowPolyCD σ (L * ChromaticDiagram.mk G * R) =
      flowPolyCD σ (L * ChromaticDiagram.mk (G.contractNonLoopInnerEdge d d' hrev) * R) -
        flowPolyCD σ (L * ChromaticDiagram.mk (G.deleteNonLoopInnerEdge d d' hrev) * R) := by
  apply poly_eq_of_eval_two_pow_eq; intro k
  rw [Polynomial.eval_sub, ← sum_sigma_transferMat_eq_eval_flowPoly,
    ← sum_sigma_transferMat_eq_eval_flowPoly, ← sum_sigma_transferMat_eq_eval_flowPoly,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun tb _ ↦ ?_
  simp only [map_mul, transferMat_mk, transferMatPre_nonLoopInnerEdge G d d' hrev hnl,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]

private theorem flowPolyCD_loopInnerEdge_mul {n : ℕ}
    (σ : SingletonFreeNoncrossingPartition (2 * n)) (L R : ChromaticDiagram n) (G : PreDiagram n)
    (d d' : G.D) (hrev : G.edgeRev (Sum.inr d) = Sum.inr d') (hloop : G.rot.SameCycle d d') :
    flowPolyCD σ (L * ChromaticDiagram.mk G * R) =
      (Polynomial.X - 1) *
        flowPolyCD σ (L * ChromaticDiagram.mk (G.deleteLoopInnerEdge d d' hrev) * R) := by
  apply poly_eq_of_eval_two_pow_eq; intro k
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    ← sum_sigma_transferMat_eq_eval_flowPoly, ← sum_sigma_transferMat_eq_eval_flowPoly,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun tb _ ↦ ?_
  simp only [map_mul, transferMat_mk, transferMatPre_loopInnerEdge G d d' hrev hloop,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

private theorem flowPolyCD_smoothTwoValentLoop_mul {n : ℕ}
    (σ : SingletonFreeNoncrossingPartition (2 * n)) (L R : ChromaticDiagram n) (G : PreDiagram n)
    (d₁ d₂ : G.D) (hne : d₁ ≠ d₂) (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
    (hrev : G.edgeRev (Sum.inr d₁) = Sum.inr d₂) :
    flowPolyCD σ (L * ChromaticDiagram.mk G * R) =
      flowPolyCD σ (L * ChromaticDiagram.mk (G.smoothTwoValentLoop d₁ d₂ hrev) * R) := by
  apply poly_eq_of_eval_two_pow_eq; intro k
  rw [← sum_sigma_transferMat_eq_eval_flowPoly, ← sum_sigma_transferMat_eq_eval_flowPoly]
  refine Finset.sum_congr rfl fun tb _ ↦ ?_
  simp only [map_mul, transferMat_mk,
    transferMatPre_smoothTwoValentLoop G d₁ d₂ hne hr₁ hr₂ hrev]

private theorem flowPolyCD_smoothTwoValentEdge_mul {n : ℕ}
    (σ : SingletonFreeNoncrossingPartition (2 * n)) (L R : ChromaticDiagram n) (G : PreDiagram n)
    (d₁ d₂ : G.D) (hne : d₁ ≠ d₂) (hr₁ : G.rot d₁ = d₂) (hr₂ : G.rot d₂ = d₁)
    (hnloop : G.edgeRev (Sum.inr d₁) ≠ Sum.inr d₂) :
    flowPolyCD σ (L * ChromaticDiagram.mk G * R) =
      flowPolyCD σ
        (L * ChromaticDiagram.mk (G.smoothTwoValentEdge d₁ d₂ hne hr₁ hr₂ hnloop) * R) := by
  apply poly_eq_of_eval_two_pow_eq; intro k
  rw [← sum_sigma_transferMat_eq_eval_flowPoly, ← sum_sigma_transferMat_eq_eval_flowPoly]
  refine Finset.sum_congr rfl fun tb _ ↦ ?_
  simp only [map_mul, transferMat_mk,
    transferMatPre_smoothTwoValentEdge G d₁ d₂ hne hr₁ hr₂ hnloop]

private theorem freeFlowLinear_relStep {n : ℕ} (σ : SingletonFreeNoncrossingPartition (2 * n))
    {u v : FreeChromaticAlgebra n} (hr : ChromaticRelStep n u v)
    (p q : FreeChromaticAlgebra n) :
    freeFlowLinear σ (p * u * q) = freeFlowLinear σ (p * v * q) := by
  have hsingle : ∀ (L R : ChromaticDiagram n),
      freeFlowLinear σ (freeDiagramElem n L * u * freeDiagramElem n R) =
        freeFlowLinear σ (freeDiagramElem n L * v * freeDiagramElem n R) := fun L R ↦ by
    cases hr with
    | nonLoopEdge G d d' hrev hnl =>
      rw [mul_sub, sub_mul, map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        ← map_mul, freeFlowLinear_freeDiagramElem, freeFlowLinear_freeDiagramElem,
        freeFlowLinear_freeDiagramElem, flowPolyCD_nonLoopInnerEdge_mul σ L R G d d' hrev hnl,
        map_sub]
    | loopEdge G d d' hrev hloop =>
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul, ← map_mul, ← map_mul,
        ← map_mul, ← map_mul, freeFlowLinear_freeDiagramElem, freeFlowLinear_freeDiagramElem,
        flowPolyCD_loopInnerEdge_mul σ L R G d d' hrev hloop, map_mul, map_sub,
        Polynomial.aeval_X, map_one, smul_eq_mul]
    | twoValentLoop G d₁ d₂ hne hr₁ hr₂ hrev =>
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, freeFlowLinear_freeDiagramElem,
        freeFlowLinear_freeDiagramElem,
        flowPolyCD_smoothTwoValentLoop_mul σ L R G d₁ d₂ hne hr₁ hr₂ hrev]
    | twoValentEdge G d₁ d₂ hne hr₁ hr₂ hnloop =>
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, freeFlowLinear_freeDiagramElem,
        freeFlowLinear_freeDiagramElem,
        flowPolyCD_smoothTwoValentEdge_mul σ L R G d₁ d₂ hne hr₁ hr₂ hnloop]
  refine Submodule.span_induction (p := fun x _ ↦ freeFlowLinear σ (x * u * q) =
      freeFlowLinear σ (x * v * q))
    (fun _ hx ↦ ?_) (by simp)
    (fun p₁ p₂ _ _ hp₁ hp₂ ↦ by rw [add_mul, add_mul, add_mul, add_mul, map_add, map_add, hp₁, hp₂])
    (fun c p₁ _ hp₁ ↦ by
      rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, hp₁])
    ((freeChromaticBasis n).mem_span p)
  obtain ⟨L, rfl⟩ := hx
  rw [freeChromaticBasis_apply]
  refine Submodule.span_induction (p := fun y _ ↦
      freeFlowLinear σ (freeDiagramElem n L * u * y) =
        freeFlowLinear σ (freeDiagramElem n L * v * y))
    (fun _ hy ↦ ?_) (by simp)
    (fun q₁ q₂ _ _ hq₁ hq₂ ↦ by rw [mul_add, mul_add, map_add, map_add, hq₁, hq₂])
    (fun c q₁ _ hq₁ ↦ by
      rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, map_smul, map_smul, hq₁])
    ((freeChromaticBasis n).mem_span q)
  obtain ⟨R, rfl⟩ := hy
  rw [freeChromaticBasis_apply]
  exact hsingle L R

/-- Well-defined $\mathbb{C}((Q))$-linear flow functional on `ChromaticAlgebra n` associated with a
singleton-free noncrossing partition `σ ∈ P_{2n}`. -/
noncomputable def chromaticFlowFunctional {n : ℕ} (σ : SingletonFreeNoncrossingPartition (2 * n)) :
    ChromaticAlgebra n →ₗ[ChromaticField] ChromaticField :=
  ringQuotDescendLinear (ChromaticRelStep n) (freeFlowLinear σ)
    (fun _ _ hr p q ↦ freeFlowLinear_relStep σ hr p q)

@[simp]
theorem chromaticFlowFunctional_diagramClass {n : ℕ}
    (σ : SingletonFreeNoncrossingPartition (2 * n)) (D : ChromaticDiagram n) :
    chromaticFlowFunctional σ (diagramClass n D) =
      Polynomial.aeval chromaticQ (flowPolyCD σ D) := by
  rw [diagramClass_apply, chromaticQuotientAlgHom_def, chromaticFlowFunctional,
    ringQuotDescendLinear_mkAlgHom, freeFlowLinear_freeDiagramElem]

end SurgeryInvariance

/-! ### 3. Linear Independence of $B_n$ and Nontriviality of $\mathcal{C}_n$ -/

section LinearIndependence

private theorem coeff_chromaticQ_pow (i : ℕ) (a : ℤ) :
    (chromaticQ ^ i).coeff a = if a = (i : ℤ) then 1 else 0 := by
  induction i generalizing a with
  | zero =>
    rw [pow_zero, Nat.cast_zero, HahnSeries.coeff_one]
    split_ifs <;> rfl
  | succ i ih =>
    have hq : chromaticQ ^ (i + 1) = chromaticQ ^ i * HahnSeries.single (1 : ℤ) (1 : ℂ) := by
      rw [pow_succ, chromaticQ_def]
    rw [hq, HahnSeries.coeff_mul_single, mul_one, ih, Nat.cast_succ]
    by_cases h : a = (i : ℤ) + 1
    · rw [h, add_sub_cancel_right, ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · have h' : a - 1 ≠ (i : ℤ) := fun hs ↦ h (sub_eq_iff_eq_add.mp hs)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h'),
        ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem aeval_chromaticQ_ne_zero_of_monic {p : Polynomial ℤ} (hp : p.Monic) :
    Polynomial.aeval chromaticQ p ≠ 0 := by
  intro h0
  let coeffHom (a : ℤ) : ChromaticField →+ ℂ :=
    { toFun := fun x ↦ x.coeff a
      map_zero' := HahnSeries.coeff_zero
      map_add' := fun _ _ ↦ rfl }
  have hsum : Polynomial.aeval chromaticQ p =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        algebraMap ℤ ChromaticField (p.coeff i) * chromaticQ ^ i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  have happ := congrArg (coeffHom (p.natDegree : ℤ)) (hsum.symm.trans h0)
  rw [map_zero, map_sum] at happ
  have hterm : ∀ i ∈ Finset.range (p.natDegree + 1),
      coeffHom (p.natDegree : ℤ) (algebraMap ℤ ChromaticField (p.coeff i) * chromaticQ ^ i) =
        if i = p.natDegree then (p.coeff p.natDegree : ℂ) else 0 := fun i _ ↦ by
    rw [eq_intCast (algebraMap ℤ ChromaticField) (p.coeff i)]
    change ((p.coeff i : ChromaticField) * chromaticQ ^ i).coeff (p.natDegree : ℤ) = _
    rw [← HahnSeries.single_zero_intCast (p.coeff i), HahnSeries.coeff_single_zero_mul,
      coeff_chromaticQ_pow]
    by_cases hi : i = p.natDegree
    · subst hi; simp
    · have hne : (p.natDegree : ℤ) ≠ (i : ℤ) := fun h ↦ hi (Int.ofNat.inj h.symm)
      simp [hi, hne]
  have hmem : p.natDegree ∈ Finset.range (p.natDegree + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_self _)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_of_eq_true _ _ (eq_true hmem), hp.coeff_natDegree, Int.cast_one] at happ
  exact one_ne_zero happ

/-- Canonical embedding of the chromatic basis carrier $B_n$ into $\mathcal{C}_n$. -/
@[expose] noncomputable def basisElem (n : ℕ) (b : ChromaticBasisDiagram n) : ChromaticAlgebra n :=
  diagramClass n b.1

theorem basisElem_apply (n : ℕ) (b : ChromaticBasisDiagram n) :
    basisElem n b = diagramClass n b.1 := by rfl

/-- For every order `n : ℕ`, the elements of $B_n$ are linearly independent in $\mathcal{C}_n$ over
$\mathbb{C}((Q))$. -/
theorem linearIndependent_basisElem (n : ℕ) :
    LinearIndependent ChromaticField (basisElem n) := by
  let P2n := SingletonFreeNoncrossingPartition (2 * n)
  suffices hbeta : LinearIndependent ChromaticField (fun π : P2n ↦ basisElem n (beta n π)) by
    have heq : basisElem n = (fun π : P2n ↦ basisElem n (beta n π)) ∘ alphaEquiv n :=
      _root_.funext fun b ↦ by simp [Function.comp, beta_alpha]
    rw [heq]
    exact hbeta.comp (alphaEquiv n) (alphaEquiv n).injective
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let Mpoly : Matrix P2n P2n (Polynomial ℤ) :=
    Matrix.of fun π σ ↦ flowPoly σ (betaPreDiagram π)
  have hdet_ne : Polynomial.aeval chromaticQ Mpoly.det ≠ 0 :=
    aeval_chromaticQ_ne_zero_of_monic (monic_det_flowPoly_beta n)
  have hcol0 : ∀ σ : P2n,
      ∑ π : P2n, c π * Polynomial.aeval chromaticQ (Mpoly π σ) = 0 := fun σ ↦ by
    have hf := congrArg (chromaticFlowFunctional σ) hc
    rw [map_sum, map_zero] at hf
    rw [← hf]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [map_smul, smul_eq_mul, basisElem_apply]
    have hb : (beta n π).1 = ChromaticDiagram.mk (betaPreDiagram π) :=
      congrArg Subtype.val (beta_def n π)
    rw [hb, chromaticFlowFunctional_diagramClass, flowPolyCD_mk]; rfl
  intro π₀
  have hadj_poly : ∀ π : P2n,
      ∑ σ : P2n, Mpoly π σ * Mpoly.adjugate σ π₀ =
        if π = π₀ then Mpoly.det else 0 := fun π ↦ by
    have hm := congrArg (fun N : Matrix P2n P2n (Polynomial ℤ) ↦ N π π₀)
      (Matrix.mul_adjugate Mpoly)
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
    rw [hm]; split_ifs <;> simp
  have hzero : c π₀ * Polynomial.aeval chromaticQ Mpoly.det = 0 := by
    have hrhs : ∑ π : P2n,
        c π * Polynomial.aeval chromaticQ (if π = π₀ then Mpoly.det else 0) =
        c π₀ * Polynomial.aeval chromaticQ Mpoly.det := by
      have hterm : ∀ π ∈ (Finset.univ : Finset P2n),
          c π * Polynomial.aeval chromaticQ (if π = π₀ then Mpoly.det else 0) =
            if π = π₀ then c π₀ * Polynomial.aeval chromaticQ Mpoly.det else 0 := fun π _ ↦ by
        by_cases h : π = π₀
        · rw [h, ite_eq_left_of_eq_true _ _ (eq_true rfl),
            ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h), map_zero, mul_zero,
            ite_eq_right_of_eq_false _ _ (eq_false h)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ π₀))]
    have hmul_sum : ∀ (s : Finset P2n) (a : ChromaticField) (f : P2n → ChromaticField),
        a * (∑ x ∈ s, f x) = ∑ x ∈ s, a * f x := fun s a f ↦ by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, mul_zero]
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]
    have hsum_mul : ∀ (s : Finset P2n) (f : P2n → ChromaticField) (b : ChromaticField),
        (∑ x ∈ s, f x) * b = ∑ x ∈ s, f x * b := fun s f b ↦ by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_mul]
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_mul, ih]
    rw [← hrhs]
    calc
      ∑ π : P2n, c π * Polynomial.aeval chromaticQ (if π = π₀ then Mpoly.det else 0)
          = ∑ π : P2n, ∑ σ : P2n,
              (c π * Polynomial.aeval chromaticQ (Mpoly π σ)) *
                Polynomial.aeval chromaticQ (Mpoly.adjugate σ π₀) := by
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            rw [← hadj_poly π, map_sum, hmul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [map_mul, mul_assoc]
      _ = ∑ σ : P2n, (∑ π : P2n, c π * Polynomial.aeval chromaticQ (Mpoly π σ)) *
            Polynomial.aeval chromaticQ (Mpoly.adjugate σ π₀) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun σ _ ↦ (hsum_mul _ _ _).symm
      _ = 0 := by
            refine Finset.sum_eq_zero fun σ _ ↦ ?_
            rw [hcol0 σ, zero_mul]
  exact (mul_eq_zero.mp hzero).resolve_right hdet_ne

/-- The $n$th-order chromatic algebra $\mathcal{C}_n$ is nontrivial for every `n : ℕ`. -/
instance instNontrivialChromaticAlgebra (n : ℕ) : Nontrivial (ChromaticAlgebra n) :=
  ⟨⟨basisElem n (ChromaticBasisDiagram.verticalIdentity n), 0,
    (linearIndependent_basisElem n).ne_zero (ChromaticBasisDiagram.verticalIdentity n)⟩⟩

end LinearIndependence

end Papers.arxiv_2401_06095
